// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.cpp (SelectionDAGISel::LowerArguments and what it needs)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

extension SelectionDAGISel
{
	/// Whether no other block needs the argument in a register. A switch may become several blocks.
	bool IsOnlyUsedInEntryBlock(Argument arg)
	{
		// Instructions that are selected without a graph need registers, also in the entry block.
		if (mUseFastISel)
			return !arg.HasUses;
		let entry = arg.mFunc.mFirst;
		for (let use in arg.Uses)
		{
			let user = (Instruction)use.mUser;
			if ((user.mParent != entry) || (user.mOpcode == .Switch))
				return false;
		}
		return true;
	}

	enum StaticAllocaInfo : uint8
	{
		case Unknown, Clobbered, Elidable;
	}

	/// Finds arguments that the entry block copies to an alloca. If such an argument comes in memory, the alloca can be that memory.
	void FindArgumentCopyElisionCandidates(DataLayout layout, Dictionary<Argument, (AllocaInst object, MemoryInst store)> candidates)
	{
		let states = scope Dictionary<AllocaInst, StaticAllocaInfo>();
		AllocaInst GetStaticAlloca(Value value)
		{
			let object = value.StripPointerCasts() as AllocaInst;
			return ((object != null) && object.IsStatic && mFuncInfo.mStaticAllocaMap.ContainsKey(object)) ? object : null;
		}
		// Any other use of an alloca than a store lets it escape, and a later store that nobody looks at might write to it.
		for (let inst in mMF.mSource.mFirst.Instructions)
		{
			if (inst.mOpcode != .Store)
			{
				if (inst.IsCast || inst.IsDebugOrPseudoInst)
					continue;
				for (int i < inst.NumOperands)
				{
					if (let object = GetStaticAlloca(inst.GetOperand(i)))
						states[object] = .Clobbered;
				}
				continue;
			}
			let store = (MemoryInst)inst;
			// An alloca whose address is stored has escaped.
			if (let object = GetStaticAlloca(store.GetOperand(0)))
				states[object] = .Clobbered;
			let object = GetStaticAlloca(store.GetOperand(1));
			if ((object == null) || (states.GetValueOrDefault(object) != .Unknown))
				continue;
			// The store has to write the whole alloca, and the argument must not have padding, which could contain anything.
			let arg = store.GetOperand(0).StripPointerCasts() as Argument;
			if ((arg == null) || arg.HasPassPointeeByValueCopyAttr || arg.mType.IsEmptyType || (layout.StoreSize(arg.mType) != layout.AllocSize(object.mAllocatedType)) ||
				(layout.SizeInBits(arg.mType) != layout.StoreSize(arg.mType) * 8) || candidates.ContainsKey(arg))
			{
				states[object] = .Clobbered;
				continue;
			}
			states[object] = .Elidable;
			candidates[arg] = (object, store);
			if (candidates.Count == mMF.mSource.mArgs.Count)
				break;
		}
	}

	/// Uses the memory in which an argument came for the alloca that it is copied to, if possible.
	void TryToElideArgumentCopy(List<SDValue> chains, (AllocaInst object, MemoryInst store) candidate, Span<SDValue> values)
	{
		let load = values[0].mNode as LoadSDNode;
		let address = load?.BasePtr.mNode as FrameIndexSDNode;
		if (address == null)
			return;
		let fixedIndex = address.mIndex;
		let oldIndex = mFuncInfo.mStaticAllocaMap[candidate.object];
		let frame = mMF.mFrame;
		// The alignment that the alloca asks for matters, not the one that its slot has.
		if ((frame[fixedIndex].mSize != frame[oldIndex].mSize) || (frame[fixedIndex].mAlign < candidate.object.mAlign))
			return;
		frame.RemoveObject(oldIndex);
		frame[fixedIndex].mIsImmutable = false;
		frame[fixedIndex].mIsAliased = true;
		mFuncInfo.mStaticAllocaMap[candidate.object] = fixedIndex;
		for (let value in values)
			chains.Add(value.GetValue(1));
		mElidedArgCopyInstrs.Add(candidate.store);
	}

	ArgFlags GetFlags(Argument arg, IRType type, bool isFirst, DataLayout layout)
	{
		var flags = ArgFlags();
		if (type.IsPointer)
		{
			flags.mIsPointer = true;
			flags.mPointerAddressSpace = (.)type.AddressSpace;
		}
		flags.mIsZExt = arg.HasAttribute(.ZExt);
		flags.mIsSExt = arg.HasAttribute(.SExt);
		if (arg.HasAttribute(.InReg))
		{
			// With vectorcall, this is a homogeneous vector aggregate.
			if ((mMF.mSource.mCallingConv == CallingConv.cX86VectorCall) && arg.mType.IsStruct)
			{
				flags.mIsHvaStart = isFirst;
				flags.mIsHva = true;
			}
			flags.mIsInReg = true;
		}
		flags.mIsSRet = arg.HasAttribute(.StructRet);
		flags.mIsSwiftSelf = arg.HasAttribute(.SwiftSelf);
		flags.mIsSwiftAsync = arg.HasAttribute(.SwiftAsync);
		flags.mIsSwiftError = arg.HasAttribute(.SwiftError);
		flags.mIsInAlloca = arg.HasAttribute(.InAlloca);
		flags.mIsPreallocated = arg.HasAttribute(.Preallocated);
		// Assignments that do not know the other two then still know how many bytes there are.
		flags.mIsByVal = arg.HasPassPointeeByValueCopyAttr;
		flags.mIsByRef = arg.HasAttribute(.ByRef);
		let originalAlign = mTLI.GetABIAlignmentForCallingConv(type, layout);
		flags.mOrigAlign = originalAlign;
		let stackAlign = arg.GetAttribute(.StackAlignment)?.mInt ?? 0;
		if (flags.mIsByVal || flags.mIsByRef)
		{
			let memoryType = arg.GetAttribute(arg.HasAttribute(.ByVal) ? .ByVal : (arg.HasAttribute(.ByRef) ? .ByRef : (arg.HasAttribute(.InAlloca) ? .InAlloca : .Preallocated))).mType;
			// Frontends should say the alignment. Otherwise this is a guess, which can be wrong.
			flags.mMemAlign = (stackAlign != 0) ? stackAlign : ((arg.ParamAlign != 0) ? arg.ParamAlign : mTLI.GetByValTypeAlignment(memoryType, layout));
			flags.mByValSize = (.)layout.AllocSize(memoryType);
		}
		else
			flags.mMemAlign = (stackAlign != 0) ? stackAlign : originalAlign;
		flags.mIsNest = arg.HasAttribute(.Nest);
		flags.mIsReturned = arg.HasAttribute(.Returned);
		return flags;
	}

	/// Gets the arguments of the function out of the places in which the caller puts them.
	void LowerArguments()
	{
		let func = mMF.mSource;
		let loc = mSDB.Loc;
		let layout = mDAG.mDataLayout;
		let convention = func.mCallingConv;
		let isVarArg = func.FunctionType.mVarArg;
		// Naked functions save no registers.
		if (func.HasFnAttribute(.Naked))
			return;
		let ins = scope List<InputArg>();
		if (!mFuncInfo.mCanLowerReturn)
		{
			// The caller passes the address for the result before all other arguments.
			let pointerVT = mTLI.GetPointerTy(layout, layout.mAllocaAddressSpace);
			var flags = ArgFlags();
			flags.mIsSRet = true;
			ins.Add(.(flags, mTLI.GetRegisterType(pointerVT), pointerVT, func.ReturnType, true, InputArg.cNoArgIndex, 0));
		}
		let candidates = scope Dictionary<Argument, (AllocaInst object, MemoryInst store)>();
		FindArgumentCopyElisionCandidates(layout, candidates);

		let types = scope List<EVT>();
		let irTypes = scope List<IRType>();
		for (let arg in func.mArgs)
		{
			irTypes.Clear();
			CodeGenAnalysis.ComputeValueTypes(layout, arg.mType, irTypes);
			let finalType = arg.HasByValAttr ? arg.GetAttribute(.ByVal).mType : arg.mType;
			let needsBlock = mTLI.FunctionArgumentNeedsConsecutiveRegisters(finalType, convention, isVarArg, layout);
			for (int index < irTypes.Count)
			{
				let type = mTLI.GetValueType(layout, irTypes[index]);
				var flags = GetFlags(arg, irTypes[index], index == 0, layout);
				flags.mIsInConsecutiveRegs = needsBlock;
				flags.mIsCopyElisionCandidate = candidates.ContainsKey(arg);
				let registerVT = mTLI.GetRegisterTypeForCallingConv(convention, type);
				let count = mTLI.GetNumRegistersForCallingConv(convention, type);
				for (int part < count)
				{
					var input = InputArg(flags, registerVT, type, irTypes[index], arg.HasUses, arg.mIndex, part * (int)EVT(registerVT).StoreSize);
					if ((count > 1) && (part == 0))
						input.mFlags.mIsSplit = true;
					else if (part > 0)
					{
						input.mFlags.mOrigAlign = 1;
						if (part == count - 1)
							input.mFlags.mIsSplitEnd = true;
					}
					ins.Add(input);
				}
				if (needsBlock && (index == irTypes.Count - 1))
					ins[ins.Count - 1].mFlags.mIsInConsecutiveRegsLast = true;
			}
		}

		let inValues = scope List<SDValue>();
		var root = mTLI.LowerFormalArguments(mDAG.Root, convention, isVarArg, ins, loc, mDAG, inValues);
		Runtime.Assert(root.IsValid && (root.Type == MVT.Other) && (inValues.Count == ins.Count), "the target did not lower the arguments");
		mDAG.SetRoot(root);

		int next = 0;
		if (!mFuncInfo.mCanLowerReturn)
		{
			// Returns use the address.
			let pointerVT = mTLI.GetPointerTy(layout, layout.mAllocaAddressSpace);
			let registerVT = mTLI.GetRegisterType(pointerVT);
			let value = mDAG.GetCopyFromParts(loc, .(&inValues[0], 1), registerVT, pointerVT, null, root, convention);
			mFuncInfo.mDemoteRegister = mMF.CreateVirtual(mTLI.GetRegClassFor(registerVT));
			root = mDAG.GetCopyToReg(root, loc, mFuncInfo.mDemoteRegister, value);
			mDAG.SetRoot(root);
			next++;
		}

		let chains = scope List<SDValue>();
		let parts = scope List<SDValue>();
		for (let arg in func.mArgs)
		{
			types.Clear();
			parts.Clear();
			CodeGenAnalysis.ComputeValueVTs(mTLI, layout, arg.mType, types);
			if (types.IsEmpty)
				continue;
			let hasUses = arg.HasUses;
			if (ins[next].mFlags.mIsCopyElisionCandidate)
			{
				int count = 0;
				for (let type in types)
					count += mTLI.GetNumRegistersForCallingConv(convention, type);
				TryToElideArgumentCopy(chains, candidates[arg], .(&inValues[next], count));
			}
			// Even an apparent 'unused' swifterror argument needs to be returned. So we do generate a copy for it that can be used on return from the function.
			let isSwiftError = arg == mSwiftError.mArgument;
			if (!hasUses && !isSwiftError)
			{
				mSDB.SetUnusedArgValue(arg, inValues[next]);
				if (let address = inValues[next].mNode as FrameIndexSDNode)
					mFuncInfo.SetArgumentFrameIndex(arg, address.mIndex);
			}
			for (let type in types)
			{
				let partVT = mTLI.GetRegisterTypeForCallingConv(convention, type);
				let count = mTLI.GetNumRegistersForCallingConv(convention, type);
				if (hasUses || isSwiftError)
				{
					let assertOpcode = arg.HasAttribute(.SExt) ? ISD.AssertSext : (arg.HasAttribute(.ZExt) ? ISD.AssertZext : 0);
					var value = mDAG.GetCopyFromParts(loc, .(&inValues[next], count), partVT, type, null, root, convention, assertOpcode);
					let classes = arg.NoFPClass;
					if (classes != .None)
						value = mDAG.GetNode(ISD.AssertNoFPClass, loc, value.Type, value, mDAG.GetTargetConstant((uint64)classes.Underlying, loc, MVT.i32));
					parts.Add(value);
				}
				next += count;
			}
			if (parts.IsEmpty)
				continue;
			if (let address = parts[0].mNode as FrameIndexSDNode)
				mFuncInfo.SetArgumentFrameIndex(arg, address.mIndex);
			var result = mDAG.GetMergeValues(parts, loc);
			mSDB.SetValue(arg, result);
			// A pair that was in memory starts with its low part there.
			if (!mUseFastISel && (result.Opcode == ISD.BUILD_PAIR))
			{
				if (let load = result[0].mNode as LoadSDNode)
				{
					if (let address = load.BasePtr.mNode as FrameIndexSDNode)
						mFuncInfo.SetArgumentFrameIndex(arg, address.mIndex);
				}
			}
			if (result.Opcode == ISD.AssertZext)
				result = result[0];
			if (isSwiftError && (result.Opcode == ISD.CopyFromReg))
			{
				let register = ((RegisterSDNode)result[1].mNode).mRegister;
				if (register.IsVirtual)
					mSwiftError.SetCurrent(mFuncInfo.mBlock, arg, register);
			}
			// If the argument is in a virtual register already, other blocks can use that one.
			if (result.Opcode == ISD.CopyFromReg)
			{
				let register = ((RegisterSDNode)result[1].mNode).mRegister;
				if (register.IsVirtual)
				{
					mFuncInfo.mValueMap[arg] = register;
					continue;
				}
			}
			if (!IsOnlyUsedInEntryBlock(arg))
			{
				mFuncInfo.InitializeRegForValue(arg);
				mSDB.CopyToExportRegsIfNeeded(arg);
			}
		}
		if (!chains.IsEmpty)
		{
			chains.Add(root);
			root = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, chains);
		}
		mDAG.SetRoot(root);
		EmitFunctionEntryCode();
	}
}
