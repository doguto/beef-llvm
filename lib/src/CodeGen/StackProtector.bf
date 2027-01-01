// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/StackProtector.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.CodeGen;

/// What selection has to know about the stack protector of a function.
class SSPLayoutInfo
{
	public const uint64 cDefaultBufferSize = 8;

	/// Where frame layout has to put the variables: arrays go next to the guard.
	public Dictionary<AllocaInst, FrameObject.SSPLayout> mLayout = new .() ~ delete _;
	public bool mIsRequired;
	/// The function stores the guard at its start.
	public bool mHasPrologue;
	/// The checks are there as IR, so selection must not add its own.
	public bool mHasIRCheck;

	public bool ShouldEmitSDCheck(BasicBlock block) => mHasPrologue && !mHasIRCheck && (block.Terminator.mOpcode == .Ret);

	public void CopyToFrame(MachineFrameInfo frame)
	{
		if (mLayout.IsEmpty)
			return;
		for (int i = 0; i < frame.IndexEnd; i++)
		{
			let alloca = frame[i].mAlloca;
			if (!frame[i].IsDead && (alloca != null) && mLayout.TryGetValue(alloca, let layout))
				frame[i].mSSPLayout = layout;
		}
	}
}

extension TargetLoweringBase
{
	/// The address of the guard if it has a fixed place that IR can name, or null. May add a variable to the module.
	public virtual Value GetIRStackGuard(Module module)
	{
		// OpenBSD has one for each module.
		let name = GetLibcallName(.STACK_CHECK_GUARD);
		if (name != "__guard_local")
			return null;
		let guard = (module.GetNamed(name) as GlobalVariable) ?? module.AddGlobal(name, module.mContext.GetPointer(0), false, .External, null);
		guard.mVisibility = .Hidden;
		return guard;
	}
	/// Declares the variable that holds the guard.
	public virtual void InsertSSPDeclarations(Module module)
	{
		let name = GetLibcallName(.STACK_CHECK_GUARD);
		if (name.IsEmpty || (module.GetNamed(name) != null))
			return;
		let guard = module.AddGlobal(name, module.mContext.GetPointer(0), false, .External, null);
		// Some systems define it in the C library.
		guard.mDSOLocal = StackProtector.HasDirectAccessToExternalData(module) && !Triple(mTM.mTriple).IsCygMing;
	}
	public Value GetSDagStackGuard(Module module)
	{
		let name = GetLibcallName(.STACK_CHECK_GUARD);
		return name.IsEmpty ? null : module.GetNamed(name);
	}
	/// The function of Microsoft's C runtime that validates the value of the slot, or null for a comparison in the code.
	public IRFunction GetSSPStackGuardCheck(Module module)
	{
		let name = GetLibcallName(.SECURITY_CHECK_COOKIE);
		return name.IsEmpty ? null : (module.GetNamed(name) as IRFunction);
	}
	/// Whether the guard gets combined with the frame pointer.
	public virtual bool UseStackGuardXorFP => false;
	public virtual SDValue EmitStackGuardXorFP(SelectionDAG dag, SDValue value, SDLoc loc)
	{
		Runtime.FatalError("the target does not mix the frame pointer into the stack guard");
	}
}

/// Puts a secret value next to the return address and checks it before the function returns.
static class StackProtector
{
	/// Finds out what the function needs and adds the code for it, except checks that selection adds. A function that has the code already is left as it is.
	public static void Run(IRFunction func, TargetLoweringBase lowering, SSPLayoutInfo info)
	{
		info.mIsRequired = IsRequired(func, info.mLayout);
		if (let start = FindIntrinsic(func))
		{
			info.mHasPrologue = true;
			// Checks load the slot.
			info.mHasIRCheck = ((Value)start.GetOperand(1)).NumUses > 1;
			return;
		}
		// Functions with funclets are not correctly supported.
		if (info.mIsRequired && ((func.Personality == null) || !EHPersonality.Classify(func.Personality).IsFunclet))
			Insert(func, lowering, info);
	}

	public static bool HasDirectAccessToExternalData(Module module)
	{
		if (let flag = module.GetModuleFlag("direct-access-external-data") as ConstantInt)
			return !flag.mValue.IsZero;
		let level = module.GetModuleFlag("PIC Level") as ConstantInt;
		return (level == null) || level.mValue.IsZero;
	}

	/// The string of a module flag, or an empty one.
	public static StringView GetStringFlag(Module module, StringView name)
	{
		for (let named in module.mNamedMetadata)
		{
			if (named.mName != "llvm.module.flags")
				continue;
			for (let flag in named.mOperands)
			{
				if ((flag.mOperands.Count >= 3) && (let key = flag.mOperands[1] as MDString) && (key.mString == name))
					return (flag.mOperands[2] as MDString)?.mString ?? "";
			}
		}
		return "";
	}

	// What needs a protector

	/// isLarge gets set if one of the arrays has at least bufferSize bytes.
	static bool ContainsProtectableArray(IRType type, Module module, uint64 bufferSize, ref bool isLarge, bool isStrong, bool isInStruct)
	{
		if (type.IsArray)
		{
			// Only arrays of characters count, or all of them in strong mode.
			let isCharacters = type.ElementType.IsInteger && (type.ElementType.ScalarSizeInBits == 8);
			if (!isCharacters && !isStrong && (isInStruct || !Triple(module.mTargetTriple).IsDarwin))
				return false;
			if (bufferSize <= module.mDataLayout.AllocSize(type))
			{
				isLarge = true;
				return true;
			}
			return isStrong;
		}
		if (!type.IsStruct)
			return false;
		bool isNeeded = false;
		for (let element in type.mContained)
		{
			if (ContainsProtectableArray(element, module, bufferSize, ref isLarge, isStrong, true))
			{
				if (isLarge)
					return true;
				isNeeded = true;
			}
		}
		return isNeeded;
	}

	/// The smallest rest of the allocation that a phi was seen with, and how often it got smaller. That is limited.
	struct PhiInfo
	{
		public const int cMaxDecreases = 3;
		public uint64 mSize;
		public int mDecreases;
	}

	/// Whether something may access the variable that cannot be seen here, or access memory behind it.
	static bool HasAddressTaken(Instruction address, uint64 size, Module module, Dictionary<Instruction, PhiInfo> phis)
	{
		for (let use in address.Uses)
		{
			let user = (Instruction)use.mUser;
			let location = MemoryLocation.GetOrNone(user);
			if ((location != null) && location.Value.mSize.HasValue && (location.Value.mSize.IsScalable || (size < location.Value.mSize.Value)))
				return true;
			switch (user.mOpcode)
			{
			case .Store:
				if (user.GetOperand(0) == address)
					return true;
			case .AtomicCmpXchg:
				// The value to store is what matters.
				if (user.GetOperand(2) == address)
					return true;
			case .AtomicRMW:
				if (user.GetOperand(1) == address)
					return true;
			case .Call:
				let call = (CallBase)user;
				if (!call.IsDebugOrPseudoInst && !call.IsLifetimeStartOrEnd)
					return true;
			case .GetElementPtr:
				// An unknown offset may be too large.
				let layout = module.mDataLayout;
				var offset = APInt((uint32)layout.GetIndexType(user.mType).ScalarSizeInBits, 0);
				if (!((GetElementPtrInst)user).AccumulateConstantOffset(layout, ref offset))
					return true;
				let distance = offset.LimitedValue();
				if (size <= distance)
					return true;
				if (HasAddressTaken(user, size - distance, module, phis))
					return true;
			case .BitCast, .Select, .AddrSpaceCast:
				if (HasAddressTaken(user, size, module, phis))
					return true;
			case .PHI:
				if (phis.TryGetValue(user, var known))
				{
					if (size >= known.mSize)
						break;
					if (known.mDecreases == PhiInfo.cMaxDecreases)
						return true;
					known.mSize = size;
					known.mDecreases++;
					phis[user] = known;
				}
				else
					phis[user] = .() { mSize = size };
				if (HasAddressTaken(user, size, module, phis))
					return true;
			case .Load, .Ret:
			default: return true;
			}
		}
		return false;
	}

	/// With ssp, variables with a character array of some size or a variable size need it. With sspstrong, all arrays and all variables whose address
	/// is taken do, and with sspreq every function.
	static bool IsRequired(IRFunction func, Dictionary<AllocaInst, FrameObject.SSPLayout> layout)
	{
		if (func.HasFnAttribute(.SafeStack))
			return false;
		var bufferSize = SSPLayoutInfo.cDefaultBufferSize;
		if (let attribute = func.GetFnAttribute("stack-protector-buffer-size"))
		{
			if (uint64.Parse(attribute.mString) case .Ok(let value))
				bufferSize = value;
		}
		bool isStrong = func.HasFnAttribute(.StackProtectStrong), isNeeded = false;
		if (func.HasFnAttribute(.StackProtectReq))
			isStrong = isNeeded = true;
		else if (!isStrong && !func.HasFnAttribute(.StackProtect))
			return false;

		let module = func.mModule;
		let kind = module.mContext.GetMDKind("stack-protector");
		let phis = scope Dictionary<Instruction, PhiInfo>();
		for (let block in func.Blocks)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				let alloca = inst as AllocaInst;
				if (alloca == null)
					continue;
				if (let setting = alloca.GetMetadata(kind))
				{
					if (((setting.mOperands[0] as ValueAsMetadata)?.Value as ConstantInt)?.mValue.IsZero == true)
						continue;
				}
				if (alloca.IsArrayAllocation)
				{
					let count = alloca.GetOperand(0) as ConstantInt;
					if ((count == null) || (count.mValue.LimitedValue(bufferSize) >= bufferSize))
						layout[alloca] = .LargeArray;
					else if (isStrong)
						layout[alloca] = .SmallArray;
					else
						continue;
					isNeeded = true;
					continue;
				}
				bool isLarge = false;
				if (ContainsProtectableArray(alloca.mAllocatedType, module, bufferSize, ref isLarge, isStrong, false))
				{
					layout[alloca] = isLarge ? .LargeArray : .SmallArray;
					isNeeded = true;
					continue;
				}
				if (isStrong && HasAddressTaken(alloca, module.mDataLayout.AllocSize(alloca.mAllocatedType), module, phis))
				{
					layout[alloca] = .AddrOf;
					isNeeded = true;
				}
				phis.Clear();
			}
		}
		return isNeeded;
	}

	// The code

	static CallBase FindIntrinsic(IRFunction func)
	{
		for (let block in func.Blocks)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				let call = inst as CallBase;
				if ((call != null) && (call.IntrinsicID == .Stackprotector))
					return call;
			}
		}
		return null;
	}

	/// Loads the guard. Without a place that IR can name, selection has to know it, and isSelected gets set.
	static Value GetStackGuard(TargetLoweringBase lowering, Module module, FoldingBuilder builder, ref bool isSelected)
	{
		let guard = lowering.GetIRStackGuard(module);
		let mode = GetStringFlag(module, "stack-protector-guard");
		if ((mode.IsEmpty || (mode == "tls")) && (guard != null))
			return builder.CreateAlignedLoad(module.mContext.GetPointer(0), guard, 0, true, "StackGuard");
		isSelected = true;
		lowering.InsertSSPDeclarations(module);
		return builder.CreateIntrinsic(.Stackguard, default, default);
	}

	/// Where the block needs a check: at a return, or in front of a call that leaves the function through an exception.
	static Instruction FindCheckPlace(BasicBlock block)
	{
		let last = block.Terminator;
		if (last.mOpcode == .Ret)
			return last;
		if (CodeGenTuning.sDisableNoReturnCheck)
			return null;
		for (var inst = block.mFirst; inst != null; inst = inst.mNext)
		{
			let call = inst as CallBase;
			if (call == null)
				continue;
			if ((call.IntrinsicID == .EhSjljCallsite) || (call.DoesNotReturn && !call.DoesNotThrow))
				return call;
		}
		return null;
	}

	static void Insert(IRFunction func, TargetLoweringBase lowering, SSPLayoutInfo info)
	{
		let module = func.mModule;
		let context = module.mContext;
		// Selection without a graph cannot add checks.
		bool isSelected = lowering.UseStackGuardXorFP || CodeGenTuning.sEnableSelectionDAGStackProtector && !lowering.mTM.EnablesFastISel;
		AllocaInst slot = null;
		BasicBlock failure = null;
		BasicBlock next;
		for (var block = func.mFirst; block != null; block = next)
		{
			next = block.mNext;
			if (block == failure)
				continue;
			var place = FindCheckPlace(block);
			if (place == null)
				continue;

			if (!info.mHasPrologue)
			{
				info.mHasPrologue = true;
				let builder = scope FoldingBuilder(func.mFirst.mFirst);
				slot = builder.CreateAlloca(context.GetPointer(0), 0, null, "StackGuardSlot");
				bool hasNoAddress = false;
				let guard = GetStackGuard(lowering, module, builder, ref hasNoAddress);
				builder.CreateIntrinsic(.Stackprotector, default, scope Value[](guard, slot));
				isSelected &= hasNoAddress;
			}
			if (isSelected)
				return;
			info.mHasIRCheck = true;

			// The check has to come before a tail call.
			let previous = place.mPrev as CallBase;
			if ((previous != null) && (previous.mOpcode == .Call) && previous.IsTailCall && CodeGenAnalysis.IsInTailCallPosition(previous, lowering))
				place = previous;

			if (let check = lowering.GetSSPStackGuardCheck(module))
			{
				let builder = scope FoldingBuilder(place);
				let guard = builder.CreateAlignedLoad(context.GetPointer(0), slot, 0, true, "Guard");
				let call = builder.CreateCall(check, scope Value[](guard));
				call.mAttributes = check.mAttributes;
				call.mCallingConv = check.mCallingConv;
				continue;
			}

			if (failure == null)
				failure = CreateFailBlock(func, lowering);
			let success = BasicBlockUtils.SplitBasicBlock(place);
			let old = block.Terminator;
			let builder = scope FoldingBuilder(old);
			bool ignored = false;
			let guard = GetStackGuard(lowering, module, builder, ref ignored);
			let stored = builder.CreateAlignedLoad(context.GetPointer(0), slot, 0, true);
			let isSame = builder.CreateICmpEQ(guard, stored);
			// Numerators of 1 - 2^-20 and 2^-20.
			let weights = ProfData.CreateBranchWeights(context, scope uint64[](0x7FFFF800, 0x800));
			let branch = builder.CreateCondBr(isSame, success, failure, weights);
			branch.DebugLoc = place.DebugLoc;
			success.SetName("SP_return");
			old.EraseFromParent();
		}
	}

	static BasicBlock CreateFailBlock(IRFunction func, TargetLoweringBase lowering)
	{
		let module = func.mModule;
		let context = module.mContext;
		let block = new BasicBlock(context);
		func.Insert(block, null);
		block.SetName("CallStackCheckFailBlk");
		let builder = scope FoldingBuilder(context);
		builder.SetInsertPoint(block);
		if (func.Subprogram != null)
			builder.mLocation = DebugInfo.GetLocation(context, 0, 0, func.Subprogram, null);
		let arguments = scope List<Value>();
		var name = lowering.GetLibcallName(.STACKPROTECTOR_CHECK_FAIL);
		if (name.IsEmpty)
		{
			// That of OpenBSD wants to know the function.
			name = lowering.GetLibcallName(.STACK_SMASH_HANDLER);
			if (name.IsEmpty)
				CodeGenError.Fatal(scope $"no libcall available for stack protector in the function '{func.Name}'");
			let text = context.GetString(scope $"{func.Name}\0");
			let global = module.AddGlobal("SSH", text.mType, true, .Private, text);
			global.mUnnamedAddr = .Global;
			global.mAlign = 1;
			arguments.Add(global);
		}
		let type = (arguments.Count > 0) ? context.GetFunction(context.VoidType, scope IRType[](context.GetPointer(0))) : context.GetFunction(context.VoidType, default);
		let handler = (module.GetNamed(name) as IRFunction) ?? module.AddFunction(name, type);
		builder.CreateCall(handler, arguments).AddFnAttr(.NoReturn);
		builder.CreateUnreachable();
		return block;
	}
}
