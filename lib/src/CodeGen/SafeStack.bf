// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SafeStack.cpp and the functions for the unsafe stack pointer in llvm/lib/CodeGen/TargetLoweringBase.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.CodeGen;

extension TargetLoweringBase
{
	/// The address of the variable that points at the top of the unsafe stack.
	public virtual Value GetSafeStackPointerLocation(FoldingBuilder builder)
	{
		if (Triple(mTM.mTriple).IsAndroid)
			CodeGenError.Fatal("safestack with a function that returns the address of the pointer");
		return GetDefaultSafeStackPointerLocation(builder, true);
	}

	protected static Value GetDefaultSafeStackPointerLocation(FoldingBuilder builder, bool useTLS)
	{
		// compiler-rt provides a variable with a magic name.
		let module = builder.Module;
		let name = "__safestack_unsafe_stack_ptr";
		let type = module.mContext.GetPointer(module.mDataLayout.mAllocaAddressSpace);
		if (let known = module.GetNamed(name) as GlobalVariable)
		{
			if (known.mValueType != type)
				CodeGenError.Fatal(scope $"{name} must have void* type");
			if (useTLS != (known.mThreadLocal != .None))
				CodeGenError.Fatal(scope $"{name} must {useTLS ? "" : "not "}be thread-local");
			return known;
		}
		// The initial-exec model will do because the variable cannot live anywhere other than in the main executable.
		let result = module.AddGlobal(name, type, false, .External, null);
		result.mThreadLocal = useTLS ? .InitialExec : .None;
		return result;
	}
}

/// Splits the stack of each function into the safe stack, which is only accessed through memory safe dereferences (as determined statically), and the
/// unsafe stack, which contains all local variables that are accessed in ways that we can't prove to be safe.
class SafeStack
{
	/// Each stack frame keeps the unsafe stack aligned to this value.
	const uint64 cStackAlign = 16;

	readonly IRFunction mFunc;
	readonly TargetLoweringBase mTLI;
	readonly DataLayout mLayout;
	readonly Context mContext;
	readonly ScalarEvolution mSE;
	readonly IRType mStackPtrType;
	readonly IRType mIntPtrType;
	Value mUnsafeStackPtr;

	List<AllocaInst> mStaticAllocas = new .() ~ delete _;
	List<AllocaInst> mDynamicAllocas = new .() ~ delete _;
	List<Argument> mByValArguments = new .() ~ delete _;
	List<Instruction> mReturns = new .() ~ delete _;
	/// Where the stack gets unwound by a runtime that is not aware of the unsafe stack: exception landing pads and calls of setjmp.
	List<Instruction> mRestorePoints = new .() ~ delete _;

	this(IRFunction func, TargetLoweringBase lowering, ScalarEvolution se)
	{
		mFunc = func;
		mTLI = lowering;
		mLayout = func.mModule.mDataLayout;
		mContext = func.mModule.mContext;
		mSE = se;
		mStackPtrType = mContext.GetPointer(mLayout.mAllocaAddressSpace);
		mIntPtrType = mLayout.GetIntPtrType(mContext.GetPointer(0));
	}

	public static bool Run(IRFunction func, TargetLoweringBase lowering, AnalysisManager analyses)
	{
		if (!func.HasFnAttribute(.SafeStack))
			return false;
		return scope SafeStack(func, lowering, analyses.Get<ScalarEvolution>(func)).Run();
	}

	// What is safe

	/// 0 if the size can not be statically determined.
	uint64 GetStaticSize(AllocaInst alloca)
	{
		var size = mLayout.AllocSize(alloca.mAllocatedType);
		if (alloca.IsArrayAllocation)
		{
			let count = alloca.GetOperand(0) as ConstantInt;
			if (count == null)
				return 0;
			size &*= count.mValue.ZExtValue;
		}
		return size;
	}

	static bool IsStatic(AllocaInst alloca) => (alloca.GetOperand(0) is ConstantInt) && alloca.mParent.IsEntry && !alloca.mInAlloca;

	bool IsAccessSafe(Value address, uint64 accessSize, Value object, uint64 objectSize)
	{
		let expr = mSE.GetSCEV(address);
		let origin = mSE.GetPointerBase(expr) as SCEVUnknown;
		if ((origin == null) || (origin.mValue != object))
			return false;
		let offset = mSE.RemovePointerBase(expr);
		let bits = (uint32)mSE.GetTypeSizeInBits(offset.mType);
		let accessRange = mSE.GetUnsignedRange(offset).Add(ConstantRange(APInt(bits, 0), APInt(bits, accessSize)));
		return ConstantRange(APInt(bits, 0), APInt(bits, objectSize)).Contains(accessRange);
	}

	bool IsMemIntrinsicSafe(CallBase call, Value pointer, Value object, uint64 objectSize)
	{
		if ((call.GetOperand(0) != pointer) && (!InstCast.IsMemTransferInst(call) || (call.GetOperand(1) != pointer)))
			return true;
		// Non-constant size => unsafe.
		let length = call.GetOperand(2) as ConstantInt;
		return (length != null) && IsAccessSafe(pointer, length.mValue.ZExtValue, object, objectSize);
	}

	/// Whether all accesses to the object are statically known to be memory safe.
	bool IsSafe(Value object, uint64 size)
	{
		let visited = scope HashSet<Value>();
		let work = scope List<Value>();
		work.Add(object);
		while (!work.IsEmpty)
		{
			let value = work.PopBack();
			for (let use in value.Uses)
			{
				let inst = (Instruction)use.mUser;
				switch (inst.mOpcode)
				{
				case .Load:
					if (!IsAccessSafe(value, mLayout.StoreSize(inst.mType), object, size))
						return false;
				case .VAArg:
				case .Store:
					// Stored the pointer - conservatively assume it may be unsafe.
					if (value == inst.GetOperand(0))
						return false;
					if (!IsAccessSafe(value, mLayout.StoreSize(inst.GetOperand(0).mType), object, size))
						return false;
				case .Ret:
					// Information leak.
					return false;
				case .Call, .Invoke:
					let call = (CallBase)inst;
					if (call.IsLifetimeStartOrEnd)
						break;
					if (InstCast.IsMemIntrinsic(call))
					{
						if (!IsMemIntrinsicSafe(call, value, object, size))
							return false;
						break;
					}
					// Passing a pointer to an object as a 'nocapture readnone' argument is assumed to be safe.
					for (int i < call.mNumArgs)
					{
						if ((call.GetOperand(i) == value) && !(call.DoesNotCapture(i) && (call.ParamHasAttr(i, .ReadNone) || call.DoesNotAccessMemory)))
							return false;
					}
				default:
					if (visited.Add(inst))
						work.Add(inst);
				}
			}
		}
		return true;
	}

	static CallBase GetTerminatingMustTailCall(BasicBlock block)
	{
		let ret = block.Terminator;
		var previous = ret.mPrev;
		if (previous == null)
			return null;
		if (ret.NumOperands > 0)
		{
			var result = ret.GetOperand(0);
			// Look through the optional bitcast.
			if ((result == previous) && (previous.mOpcode == .BitCast))
			{
				result = previous.GetOperand(0);
				previous = previous.mPrev;
				if ((previous == null) || (result != previous))
					return null;
			}
			else if ((result != previous) && !(result is UndefValue))
				return null;
		}
		let call = previous as CallBase;
		return ((call != null) && call.IsMustTailCall) ? call : null;
	}

	void FindInsts()
	{
		for (let block in mFunc.Blocks)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (let alloca = inst as AllocaInst)
				{
					if (!IsSafe(alloca, GetStaticSize(alloca)))
						(IsStatic(alloca) ? mStaticAllocas : mDynamicAllocas).Add(alloca);
				}
				else if (inst.mOpcode == .Ret)
					mReturns.Add(GetTerminatingMustTailCall(block) ?? inst);
				else if (inst.mOpcode == .Call)
				{
					// setjmps require stack restore.
					let call = (CallBase)inst;
					if ((call.CalledFunction != null) && call.HasFnAttr(.ReturnsTwice))
						mRestorePoints.Add(call);
				}
				else if (inst.mOpcode == .LandingPad)
					mRestorePoints.Add(inst);
			}
		}
		for (let arg in mFunc.mArgs)
		{
			if (arg.HasByValAttr && !IsSafe(arg, mLayout.StoreSize(GetByValType(arg))))
				mByValArguments.Add(arg);
		}
	}

	static IRType GetByValType(Argument arg) => arg.GetAttribute(.ByVal).mType;

	// The stack protector

	Value GetStackGuard(FoldingBuilder builder)
	{
		let guard = mTLI.GetIRStackGuard(mFunc.mModule);
		if (guard != null)
			return builder.CreateLoad(mStackPtrType, guard, "StackGuard");
		mTLI.InsertSSPDeclarations(mFunc.mModule);
		return builder.CreateIntrinsic(.Stackguard, default, default);
	}

	/// Load stack guard from the frame and check if it has changed.
	void CheckStackGuard(Instruction before, AllocaInst slot, Value guard)
	{
		let builder = scope FoldingBuilder(before);
		let isChanged = builder.CreateICmpNE(guard, builder.CreateLoad(mStackPtrType, slot));
		// Numerators of 2^-20 and 1 - 2^-20.
		let weights = ProfData.CreateBranchWeights(mContext, scope uint64[](0x7FFFF800, 0x800));
		BasicBlockUtils.SplitBlockAndInsertIfThenElse(isChanged, before, false, weights, let failure, ?);
		let branch = failure.Terminator;
		let failBuilder = scope FoldingBuilder(branch);
		let name = mTLI.GetLibcallName(.STACKPROTECTOR_CHECK_FAIL);
		if (name.IsEmpty)
			CodeGenError.Fatal("no libcall available for stackprotector check fail");
		let module = mFunc.mModule;
		let handler = (module.GetNamed(name) as IRFunction) ?? module.AddFunction(name, mContext.GetFunction(mContext.VoidType, default));
		failBuilder.CreateCall(handler, default);
		failBuilder.CreateUnreachable();
		branch.EraseFromParent();
	}

	// Moving

	void ReplaceDbgDeclare(Value address, Value replacement, int32 offset)
	{
		for (let record in DebugInfo.FindUsers(address, .. scope .()))
		{
			if (!record.IsDeclare)
				continue;
			record.SetArg(2, DIExpr.PrependOffset(record.Expression, offset));
			record.ReplaceLocationValue(address, replacement);
		}
	}

	/// Records of values that do anything but load from the alloca first stay as they are.
	void ReplaceDbgValue(AllocaInst alloca, Value replacement, int32 offset)
	{
		for (let record in DebugInfo.FindUsers(alloca, .. scope .()))
		{
			if ((!record.IsValue && !record.IsAssign) || (record.LocationValue != alloca))
				continue;
			let elements = DIExpr.GetElements(record.Expression, .. scope .());
			if (elements.IsEmpty || (elements[0] != DIExpr.cDeref))
				continue;
			if (offset != 0)
				record.SetArg(2, DIExpr.PrependOffset(record.Expression, offset));
			record.SetArg(0, mContext.GetValueMetadata(replacement));
		}
	}

	Constant GetOffset(uint32 offset) => mContext.GetInt(mContext.Int32Type, (uint64)(0 &- offset));

	/// Explicitly computes the layout of all unsafe static allocas and replaces them with pointers into the unsafe stack. Returns the top of the unsafe
	/// stack after all of them are allocated.
	Value MoveStaticAllocas(FoldingBuilder builder, Instruction stackPtr, AllocaInst guardSlot)
	{
		if (mStaticAllocas.IsEmpty && mByValArguments.IsEmpty)
			return stackPtr;
		var basePointer = stackPtr;
		let lifetime = scope StackLifetime(mFunc, mStaticAllocas, .May);
		lifetime.Run();
		for (let marker in lifetime.Markers)
			marker.EraseFromParent();

		// Unsafe stack always grows down.
		let layout = scope SafeStackLayout(cStackAlign, lifetime);
		let fullRange = lifetime.CreateFullLiveRange();
		defer delete fullRange;
		if (guardSlot != null)
			layout.Add(guardSlot, (uint32)GetStaticSize(guardSlot), Math.Max(mLayout.PreferredAlign(guardSlot.mAllocatedType), guardSlot.mAlign), fullRange);
		for (let arg in mByValArguments)
		{
			// Don't create zero-sized stack objects.
			let type = GetByValType(arg);
			layout.Add(arg, (uint32)Math.Max(mLayout.StoreSize(type), 1), Math.Max(mLayout.PreferredAlign(type), arg.ParamAlign), fullRange);
		}
		for (let alloca in mStaticAllocas)
		{
			layout.Add(alloca, (uint32)Math.Max(GetStaticSize(alloca), 1), Math.Max(mLayout.PreferredAlign(alloca.mAllocatedType), alloca.mAlign),
				lifetime.GetLiveRange(alloca));
		}
		layout.Compute();

		if (layout.FrameAlign > cStackAlign)
		{
			// Re-align the base pointer according to the max requested alignment.
			builder.SetInsertPoint(basePointer.mNext);
			basePointer = (Instruction)builder.CreateIntToPtr(builder.CreateAnd(builder.CreatePtrToInt(basePointer, mIntPtrType),
				~(layout.FrameAlign - 1)), mStackPtrType);
		}

		builder.SetInsertPoint(basePointer.mNext);
		if (guardSlot != null)
		{
			let address = builder.CreatePtrAdd(basePointer, GetOffset(layout.GetOffset(guardSlot)));
			guardSlot.ReplaceAllUsesWith(address);
			guardSlot.EraseFromParent();
		}
		for (let arg in mByValArguments)
		{
			let offset = layout.GetOffset(arg);
			let size = Math.Max(mLayout.StoreSize(GetByValType(arg)), 1);
			let address = builder.CreatePtrAdd(basePointer, GetOffset(offset));
			ReplaceDbgDeclare(arg, basePointer, (int32)(0 &- offset));
			arg.ReplaceAllUsesWith(address);
			builder.SetInsertPoint(((Instruction)address).mNext);
			builder.CreateMemCpy(address, layout.GetAlign(arg), arg, arg.ParamAlign, builder.GetInt64((int)size));
		}

		// Allocate space for every unsafe static alloca on the unsafe stack.
		for (let alloca in mStaticAllocas)
		{
			let offset = layout.GetOffset(alloca);
			ReplaceDbgDeclare(alloca, basePointer, (int32)(0 &- offset));
			ReplaceDbgValue(alloca, basePointer, (int32)(0 &- offset));

			// Insert the address calculation close to each use.
			let name = scope $"{alloca.Name}.unsafe";
			while (alloca.HasUses)
			{
				Use* use = alloca.mUseList;
				let user = (Instruction)use.mUser;
				// The markers have no use now that this is no longer an alloca.
				if ((user is CallBase) && ((CallBase)user).IsLifetimeStartOrEnd)
				{
					user.EraseFromParent();
					continue;
				}
				let phi = user as PHINode;
				let useBuilder = scope FoldingBuilder((phi != null) ? phi.GetIncomingBlock(use).Terminator : user);
				let address = useBuilder.CreateAddrSpaceCast(useBuilder.CreatePtrAdd(basePointer, GetOffset(offset)), alloca.mType, name);
				if (phi != null)
				{
					// All edges from the same block must be updated at once with the same incoming value.
					let from = phi.GetIncomingBlock(use);
					for (int i < phi.NumIncoming)
					{
						if (phi.GetIncomingBlock(i) == from)
							phi.SetIncomingValue(i, address);
					}
				}
				else
					use.Set(address);
			}
			alloca.EraseFromParent();
		}

		// Our callees should see the pointer aligned as expected.
		let frameSize = (uint32)MathExtras.AlignTo(layout.FrameSize, cStackAlign);
		mFunc.SetMetadata((.)MDKind.Annotation, mContext.GetTuple(mContext.GetMDString("unsafe-stack-size"),
			mContext.GetValueMetadata(mContext.GetInt(mContext.Int32Type, (uint64)frameSize))));

		// Update shadow stack pointer in the function epilogue.
		builder.SetInsertPoint(basePointer.mNext);
		let top = builder.CreatePtrAdd(basePointer, GetOffset(frameSize), "unsafe_stack_static_top");
		builder.CreateStore(top, mUnsafeStackPtr);
		return top;
	}

	/// Restores the stack pointer after a longjmp or a caught exception. Returns the variable with the dynamic top of the unsafe stack if one is needed.
	AllocaInst CreateRestorePoints(FoldingBuilder builder, Value staticTop)
	{
		if (mRestorePoints.IsEmpty)
			return null;
		AllocaInst dynamicTop = null;
		if (!mDynamicAllocas.IsEmpty)
		{
			// The value of the stack pointer changes throughout the function.
			dynamicTop = builder.CreateAlloca(mStackPtrType, mLayout.mAllocaAddressSpace, null, "unsafe_stack_dynamic_ptr");
			builder.CreateStore(staticTop, dynamicTop);
		}
		for (let inst in mRestorePoints)
		{
			builder.SetInsertPoint(inst.mNext);
			let top = (dynamicTop != null) ? builder.CreateLoad(mStackPtrType, dynamicTop) : staticTop;
			builder.CreateStore(top, mUnsafeStackPtr);
		}
		return dynamicTop;
	}

	void MoveDynamicAllocas(AllocaInst dynamicTop)
	{
		if (mDynamicAllocas.IsEmpty)
			return;
		for (let alloca in mDynamicAllocas)
		{
			let builder = scope FoldingBuilder(alloca);
			var count = alloca.GetOperand(0);
			if (count.mType != mIntPtrType)
				count = builder.CreateIntCast(count, mIntPtrType, false);
			let type = alloca.mAllocatedType;
			let size = builder.CreateMul(count, mContext.GetInt(mIntPtrType, mLayout.AllocSize(type)));
			var pointer = builder.CreatePtrToInt(builder.CreateLoad(mStackPtrType, mUnsafeStackPtr), mIntPtrType);
			pointer = builder.CreateSub(pointer, size);

			let align = Math.Max(Math.Max(mLayout.PreferredAlign(type), alloca.mAlign), cStackAlign);
			let top = builder.CreateIntToPtr(builder.CreateAnd(pointer, ~(align - 1)), mStackPtrType);
			builder.CreateStore(top, mUnsafeStackPtr);
			if (dynamicTop != null)
				builder.CreateStore(top, dynamicTop);

			let address = builder.CreatePointerCast(top, alloca.mType);
			if (alloca.HasName && (address is Instruction))
				((Instruction)address).TakeName(alloca);
			ReplaceDbgDeclare(alloca, address, 0);
			alloca.ReplaceAllUsesWith(address);
			alloca.EraseFromParent();
		}

		for (let block in mFunc.Blocks)
		{
			Instruction next;
			for (var inst = block.mFirst; inst != null; inst = next)
			{
				next = inst.mNext;
				let call = inst as CallBase;
				if (call == null)
					continue;
				if (call.IntrinsicID == .Stacksave)
				{
					let load = scope FoldingBuilder(call).CreateLoad(mStackPtrType, mUnsafeStackPtr);
					load.TakeName(call);
					call.ReplaceAllUsesWith(load);
					call.EraseFromParent();
				}
				else if (call.IntrinsicID == .Stackrestore)
				{
					scope FoldingBuilder(call).CreateStore(call.GetOperand(0), mUnsafeStackPtr);
					call.EraseFromParent();
				}
			}
		}
	}

	bool Run()
	{
		FindInsts();
		if (mStaticAllocas.IsEmpty && mDynamicAllocas.IsEmpty && mByValArguments.IsEmpty && mRestorePoints.IsEmpty)
			return false;

		let entry = mFunc.mFirst;
		let builder = scope FoldingBuilder(mContext);
		builder.SetInsertPoint(entry, entry.FirstInsertionPoint, true);
		// Calls must always have a debug location, or else inlining breaks.
		if (let program = mFunc.Subprogram)
			builder.mLocation = DebugInfo.GetLocation(mContext, DebugInfo.GetNumber(program, "scopeLine"), 0, program, null);
		mUnsafeStackPtr = mTLI.GetSafeStackPointerLocation(builder);

		// Load the current stack pointer (we'll also use it as a base pointer).
		let basePointer = builder.CreateLoad(mStackPtrType, mUnsafeStackPtr, "unsafe_stack_ptr");
		AllocaInst guardSlot = null;
		if (mFunc.HasFnAttribute(.StackProtect) || mFunc.HasFnAttribute(.StackProtectStrong) || mFunc.HasFnAttribute(.StackProtectReq))
		{
			let guard = GetStackGuard(builder);
			guardSlot = builder.CreateAlloca(mStackPtrType, mLayout.mAllocaAddressSpace, null);
			builder.CreateStore(guard, guardSlot);
			for (let inst in mReturns)
				CheckStackGuard(inst, guardSlot, guard);
		}

		let staticTop = MoveStaticAllocas(builder, basePointer, guardSlot);
		let dynamicTop = CreateRestorePoints(builder, staticTop);
		MoveDynamicAllocas(dynamicTop);
		// Restore the unsafe stack pointer before each return.
		for (let inst in mReturns)
		{
			builder.SetInsertPoint(inst);
			builder.CreateStore(basePointer, mUnsafeStackPtr);
		}
		return true;
	}
}
