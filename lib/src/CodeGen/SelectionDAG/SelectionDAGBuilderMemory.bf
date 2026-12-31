// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.cpp (accesses of memory and intrinsics of targets)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension SelectionDAGBuilder
{
	void VisitStoreToSwiftError(MemoryInst inst)
	{
		let value = GetValue(inst.GetOperand(0));
		// Create a virtual register, then update the virtual register.
		let register = mSwiftError.GetDef(inst, mFuncInfo.mBlock, inst.Pointer);
		mDAG.SetRoot(mDAG.GetCopyToReg(GetRoot(), Loc, register, value));
	}

	void VisitLoadFromSwiftError(MemoryInst inst)
	{
		let register = mSwiftError.GetUse(inst, mFuncInfo.mBlock, inst.Pointer);
		SetValue(inst, mDAG.GetCopyFromReg(GetRoot(), Loc, register, TLI.GetValueType(Layout, inst.mType)));
	}

	/// Combines chains, but only so many in one node. The next accesses depend on the ones before then.
	struct ChainCollector
	{
		SelectionDAGBuilder mBuilder;
		public SDValue mRoot;
		List<SDValue> mChains;
		SDLoc mLoc;

		public this(SelectionDAGBuilder builder, SDValue root, List<SDValue> chains, SDLoc loc)
		{
			mBuilder = builder;
			mRoot = root;
			mChains = chains;
			mLoc = loc;
		}

		/// Has to come before every access.
		public void Prepare() mut
		{
			if (mChains.Count == cMaxParallelChains)
			{
				mRoot = Finish();
				mChains.Clear();
			}
		}
		public SDValue Finish() => mBuilder.mDAG.GetNode(ISD.TokenFactor, mLoc, MVT.Other, mChains);
	}

	bool PointsToConstantMemory(MemoryLocation location) => (mAA != null) && mAA.PointsToConstantMemory(location);

	void VisitLoad(MemoryInst inst)
	{
		if (inst.IsAtomic)
		{
			VisitAtomicLoad(inst);
			return;
		}
		let pointer = inst.Pointer;
		if (TLI.SupportSwiftError && SwiftErrorValueTracking.IsSwiftError(pointer))
		{
			VisitLoadFromSwiftError(inst);
			return;
		}
		let address = GetValue(pointer);
		let types = scope List<EVT>(), memoryTypes = scope List<EVT>();
		let offsets = scope List<uint64>();
		CodeGenAnalysis.ComputeValueVTs(TLI, Layout, inst.mType, types, memoryTypes, offsets);
		if (types.IsEmpty)
			return;
		let aaInfo = AAMDNodes(inst);
		let ranges = inst.GetMetadata((.)MDKind.Range);
		var flags = TLI.GetLoadMemOperandFlags(inst, Layout, mAC, mLibInfo);
		SDValue root;
		bool isConstant = false;
		if (inst.IsVolatile)
			root = GetRoot();
		else if (types.Count > cMaxParallelChains)
			root = GetMemoryRoot();
		else if (PointsToConstantMemory(MemoryLocation(pointer, .Precise(Layout, inst.mType), aaInfo)))
		{
			// These do not need an order.
			root = mDAG.EntryNode;
			isConstant = true;
			flags |= .Invariant;
		}
		else
			// Loads do not depend on each other.
			root = mDAG.Root;
		let loc = Loc;
		if (inst.IsVolatile)
			root = TLI.PrepareVolatileOrAtomicLoad(root, loc, mDAG);

		let values = scope List<SDValue>(types.Count);
		let chains = scope List<SDValue>();
		var collector = ChainCollector(this, root, chains, loc);
		for (int i < types.Count)
		{
			collector.Prepare();
			let place = mDAG.GetObjectPtrOffset(loc, address, offsets[i]);
			var load = mDAG.GetLoad(memoryTypes[i], loc, collector.mRoot, place, .(pointer, (int64)offsets[i]), inst.mAlign, flags, aaInfo, ranges);
			chains.Add(load.GetValue(1));
			if (memoryTypes[i] != types[i])
				load = mDAG.GetPtrExtOrTrunc(load, loc, types[i]);
			values.Add(load);
		}
		if (!isConstant)
		{
			let chain = collector.Finish();
			if (inst.IsVolatile)
				mDAG.SetRoot(chain);
			else
				mPendingLoads.Add(chain);
		}
		SetValue(inst, mDAG.GetNode(ISD.MERGE_VALUES, loc, mDAG.GetVTList((Span<EVT>)types), values));
	}

	void VisitStore(MemoryInst inst)
	{
		if (inst.IsAtomic)
		{
			VisitAtomicStore(inst);
			return;
		}
		let stored = inst.GetOperand(0), pointer = inst.Pointer;
		if (TLI.SupportSwiftError && SwiftErrorValueTracking.IsSwiftError(pointer))
		{
			VisitStoreToSwiftError(inst);
			return;
		}
		let types = scope List<EVT>(), memoryTypes = scope List<EVT>();
		let offsets = scope List<uint64>();
		CodeGenAnalysis.ComputeValueVTs(TLI, Layout, stored.mType, types, memoryTypes, offsets);
		if (types.IsEmpty)
			return;
		// Before the root, since both may add to it.
		let value = GetValue(stored);
		let address = GetValue(pointer);
		let root = inst.IsVolatile ? GetRoot() : GetMemoryRoot();
		let loc = Loc;
		let aaInfo = AAMDNodes(inst);
		let flags = TLI.GetStoreMemOperandFlags(inst);
		let chains = scope List<SDValue>();
		var collector = ChainCollector(this, root, chains, loc);
		for (int i < types.Count)
		{
			collector.Prepare();
			let place = mDAG.GetObjectPtrOffset(loc, address, offsets[i]);
			var part = Part(value, i);
			if (memoryTypes[i] != types[i])
				part = mDAG.GetPtrExtOrTrunc(part, loc, memoryTypes[i]);
			chains.Add(mDAG.GetStore(collector.mRoot, loc, part, place, .(pointer, (int64)offsets[i]), inst.mAlign, flags, aaInfo));
		}
		let result = collector.Finish();
		SetValue(inst, result);
		mDAG.SetRoot(result);
	}

	// Masked accesses

	static uint64 AlignOfParam(CallBase call, int index) => Math.Max(call.GetParamAlign(index), 1);

	MachineMemOperand MakeMaskedOperand(CallBase call, int pointerIndex, MachineMemOperand.Flags access, MachinePointerInfo info, MDNode ranges = null)
	{
		var flags = access;
		if (info.mValue != null)
		{
			if (call.GetMetadata((.)MDKind.NonTemporal) != null)
				flags |= .NonTemporal;
			if ((access == .Load) && (call.GetMetadata((.)MDKind.InvariantLoad) != null))
				flags |= .Invariant;
		}
		return MF.CreateMemOperand(info, flags, .None, AlignOfParam(call, pointerIndex), AAMDNodes(call), ranges);
	}

	void VisitMaskedStore(CallBase call, bool isCompressing = false)
	{
		let loc = Loc;
		let address = GetValue(call.GetOperand(1));
		let value = GetValue(call.GetOperand(0));
		let mask = GetValue(call.GetOperand(2));
		let offset = mDAG.GetUndef(address.Type);
		let mmo = MakeMaskedOperand(call, 1, .Store, .(call.GetOperand(1)));
		let store = (!isCompressing && mTTI.HasConditionalLoadStoreForType(call.GetOperand(0).mType, true)) ?
			TLI.VisitMaskedStore(mDAG, loc, GetMemoryRoot(), mmo, address, value, mask) :
			mDAG.GetMaskedStore(GetMemoryRoot(), loc, value, address, offset, mask, value.Type, mmo, .Unindexed, false, isCompressing);
		mDAG.SetRoot(store);
		SetValue(call, store);
	}

	void VisitMaskedLoad(CallBase call, bool isExpanding = false)
	{
		let loc = Loc;
		let pointer = call.GetOperand(0), passThru = call.GetOperand(2);
		let address = GetValue(pointer);
		let other = GetValue(passThru);
		let mask = GetValue(call.GetOperand(1));
		let offset = mDAG.GetUndef(address.Type);
		let isOrdered = !PointsToConstantMemory(.GetAfter(pointer, AAMDNodes(call)));
		let chain = isOrdered ? mDAG.Root : mDAG.EntryNode;
		let mmo = MakeMaskedOperand(call, 0, .Load, .(pointer), call.GetMetadata((.)MDKind.Range));
		SDValue load, result;
		if (!isExpanding && mTTI.HasConditionalLoadStoreForType(passThru.mType, false))
			result = TLI.VisitMaskedLoad(mDAG, loc, chain, mmo, out load, address, other, mask);
		else
		{
			load = mDAG.GetMaskedLoad(other.Type, loc, chain, address, offset, mask, other, other.Type, mmo, .Unindexed, .NonExtLoad, isExpanding);
			result = load;
		}
		if (isOrdered)
			mPendingLoads.Add(load.GetValue(1));
		SetValue(call, result);
	}

	/// Splits a vector of pointers into a scalar base and a vector of indices. Any vector is one of indices from zero.
	void GetGatherAddress(Value pointers, BasicBlock block, uint64 elementSize, out SDValue base_, out SDValue index, out SDValue scale)
	{
		let loc = Loc;
		let pointerVT = EVT(TLI.GetPointerTy(Layout));
		if (let constant = pointers as Constant)
		{
			if (let splat = constant.GetSplatValue())
			{
				base_ = GetValue(splat);
				index = mDAG.GetConstant(0, loc, EVT.Vector(pointerVT, (int)pointers.mType.NumElements, pointers.mType.IsScalable));
				scale = mDAG.GetTargetConstant(1, loc, pointerVT);
				return;
			}
		}
		else if (let gep = pointers as GetElementPtrInst)
		{
			// Values of other blocks are only there as one vector.
			if ((gep.mParent == block) && (gep.NumOperands == 2) && !gep.GetOperand(0).mType.IsVector && gep.GetOperand(1).mType.IsVector && !gep.mSourceType.IsScalable)
			{
				let size = Layout.AllocSize(gep.mSourceType);
				if ((size == 1) || TLI.IsLegalScaleForGatherScatter(size, elementSize))
				{
					base_ = GetValue(gep.GetOperand(0));
					index = GetValue(gep.GetOperand(1));
					scale = mDAG.GetTargetConstant(size, loc, pointerVT);
					return;
				}
			}
		}
		base_ = mDAG.GetConstant(0, loc, pointerVT);
		index = GetValue(pointers);
		scale = mDAG.GetTargetConstant(1, loc, pointerVT);
	}

	SDValue ExtendGatherIndex(SDValue index)
	{
		var elementVT = index.Type.Scalar;
		if (!TLI.ShouldExtendGSIndex(index.Type, ref elementVT))
			return index;
		return mDAG.GetNode(ISD.SIGN_EXTEND, Loc, EVT.Vector(elementVT, index.Type.Count, index.Type.IsScalableVector), index);
	}

	void VisitMaskedScatter(CallBase call)
	{
		let loc = Loc;
		let pointers = call.GetOperand(1);
		let value = GetValue(call.GetOperand(0));
		let mask = GetValue(call.GetOperand(2));
		let type = value.Type;
		GetGatherAddress(pointers, call.mParent, (.)type.Scalar.StoreSize, let base_, var index, let scale);
		let mmo = MakeMaskedOperand(call, 1, .Store, .Unknown(pointers.mType.ScalarType.AddressSpace));
		index = ExtendGatherIndex(index);
		let scatter = mDAG.GetMaskedScatter(mDAG.GetVTList(MVT.Other), type, loc, SDValue[?](GetMemoryRoot(), value, mask, base_, index, scale), mmo, .SignedScaled, false);
		mDAG.SetRoot(scatter);
		SetValue(call, scatter);
	}

	void VisitMaskedGather(CallBase call)
	{
		let loc = Loc;
		let pointers = call.GetOperand(0);
		let other = GetValue(call.GetOperand(2));
		let mask = GetValue(call.GetOperand(1));
		let type = TypeOf(call);
		let root = mDAG.Root;
		GetGatherAddress(pointers, call.mParent, (.)type.Scalar.StoreSize, let base_, var index, let scale);
		let mmo = MakeMaskedOperand(call, 0, .Load, .Unknown(pointers.mType.ScalarType.AddressSpace), call.GetMetadata((.)MDKind.Range));
		index = ExtendGatherIndex(index);
		let gather = mDAG.GetMaskedGather(mDAG.GetVTList(type, MVT.Other), type, loc, SDValue[?](root, other, mask, base_, index, scale), mmo, .SignedScaled, .NonExtLoad);
		mPendingLoads.Add(gather.GetValue(1));
		SetValue(call, gather);
	}

	// Atomic accesses

	MachineMemOperand MakeAtomicOperand(MemoryInst inst, MachineMemOperand.Flags flags, EVT type, uint64 alignment, MDNode ranges = null) =>
		MF.CreateMemOperand(.(inst.Pointer), flags, .Scalar(8 * (int)type.StoreSize), alignment, default, ranges, inst.mSyncScope, inst.mOrdering, inst.mFailureOrdering);

	void VisitAtomicCmpXchg(MemoryInst inst)
	{
		let loc = Loc;
		let chain = GetRoot();
		let type = GetValue(inst.GetOperand(1)).Type;
		let mmo = MakeAtomicOperand(inst, TLI.GetAtomicMemOperandFlags(inst), type, mDAG.GetEVTAlign(type));
		let result = mDAG.GetAtomicCmpSwap(ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS, loc, type, mDAG.GetVTList(type, MVT.i1, MVT.Other), chain, GetValue(inst.GetOperand(0)),
			GetValue(inst.GetOperand(1)), GetValue(inst.GetOperand(2)), mmo);
		SetValue(inst, result);
		mDAG.SetRoot(result.GetValue(2));
	}

	static int32 GetAtomicOpcode(RMWOperation operation)
	{
		switch (operation)
		{
		case .Xchg: return ISD.ATOMIC_SWAP;
		case .Add: return ISD.ATOMIC_LOAD_ADD;
		case .Sub: return ISD.ATOMIC_LOAD_SUB;
		case .And: return ISD.ATOMIC_LOAD_AND;
		case .Nand: return ISD.ATOMIC_LOAD_NAND;
		case .Or: return ISD.ATOMIC_LOAD_OR;
		case .Xor: return ISD.ATOMIC_LOAD_XOR;
		case .Max: return ISD.ATOMIC_LOAD_MAX;
		case .Min: return ISD.ATOMIC_LOAD_MIN;
		case .UMax: return ISD.ATOMIC_LOAD_UMAX;
		case .UMin: return ISD.ATOMIC_LOAD_UMIN;
		case .FAdd: return ISD.ATOMIC_LOAD_FADD;
		case .FSub: return ISD.ATOMIC_LOAD_FSUB;
		case .FMax: return ISD.ATOMIC_LOAD_FMAX;
		case .FMin: return ISD.ATOMIC_LOAD_FMIN;
		case .FMaximum: return ISD.ATOMIC_LOAD_FMAXIMUM;
		case .FMinimum: return ISD.ATOMIC_LOAD_FMINIMUM;
		case .UIncWrap: return ISD.ATOMIC_LOAD_UINC_WRAP;
		case .UDecWrap: return ISD.ATOMIC_LOAD_UDEC_WRAP;
		case .USubCond: return ISD.ATOMIC_LOAD_USUB_COND;
		case .USubSat: return ISD.ATOMIC_LOAD_USUB_SAT;
		}
	}

	void VisitAtomicRMW(MemoryInst inst)
	{
		let loc = Loc;
		let chain = GetRoot();
		let type = GetValue(inst.GetOperand(1)).Type;
		let mmo = MakeAtomicOperand(inst, TLI.GetAtomicMemOperandFlags(inst), type, mDAG.GetEVTAlign(type));
		let result = mDAG.GetAtomic(GetAtomicOpcode(inst.mOperation), loc, type, chain, GetValue(inst.GetOperand(0)), GetValue(inst.GetOperand(1)), mmo);
		SetValue(inst, result);
		mDAG.SetRoot(result.GetValue(1));
	}

	/// The number of upstream.
	static uint64 GetSyncScopeID(String scope_)
	{
		if ((scope_ == null) || scope_.IsEmpty)
			return 1;
		if (scope_ == "singlethread")
			return 0;
		CodeGenError.Fatal(scope $"synchronization scope '{scope_}'");
	}

	void VisitFence(MemoryInst inst)
	{
		let loc = Loc;
		let type = TLI.GetFenceOperandTy(Layout);
		// Upstream leaves out the number of consume, which has no ordering in IR.
		let orderings = uint64[?](0, 1, 2, 4, 5, 6, 7);
		let fence = mDAG.GetNode(ISD.ATOMIC_FENCE, loc, MVT.Other, GetRoot(), mDAG.GetTargetConstant(orderings[(int)inst.mOrdering], loc, type),
			mDAG.GetTargetConstant(GetSyncScopeID(inst.mSyncScope), loc, type));
		SetValue(inst, fence);
		mDAG.SetRoot(fence);
	}

	void FailForUnaligned(MemoryInst inst, EVT type)
	{
		if (!TLI.mSupportsUnalignedAtomics && (inst.mAlign < (.)type.Bits / 8))
			CodeGenError.Fatal(scope $"cannot generate unaligned atomic {inst.mOpcode.Name}");
	}

	void VisitAtomicLoad(MemoryInst inst)
	{
		let loc = Loc;
		var chain = GetRoot();
		let type = TypeOf(inst);
		let memoryVT = TLI.GetMemValueType(Layout, inst.mType);
		FailForUnaligned(inst, memoryVT);
		let mmo = MakeAtomicOperand(inst, TLI.GetLoadMemOperandFlags(inst, Layout, mAC, mLibInfo), memoryVT, inst.mAlign, inst.GetMetadata((.)MDKind.Range));
		chain = TLI.PrepareVolatileOrAtomicLoad(chain, loc, mDAG);
		let load = mDAG.GetAtomicLoad(.NonExtLoad, loc, memoryVT, memoryVT, chain, GetValue(inst.Pointer), mmo);
		SetValue(inst, (memoryVT != type) ? mDAG.GetPtrExtOrTrunc(load, loc, type) : load);
		mDAG.SetRoot(load.GetValue(1));
	}

	void VisitAtomicStore(MemoryInst inst)
	{
		let loc = Loc;
		let chain = GetRoot();
		let memoryVT = TLI.GetMemValueType(Layout, inst.GetOperand(0).mType);
		FailForUnaligned(inst, memoryVT);
		let mmo = MakeAtomicOperand(inst, TLI.GetStoreMemOperandFlags(inst), memoryVT, inst.mAlign);
		var value = GetValue(inst.GetOperand(0));
		if (value.Type != memoryVT)
			value = mDAG.GetPtrExtOrTrunc(value, loc, memoryVT);
		// The value comes first, like in other stores.
		let result = mDAG.GetAtomic(ISD.ATOMIC_STORE, loc, memoryVT, chain, value, GetValue(inst.Pointer), mmo);
		SetValue(inst, result);
		mDAG.SetRoot(result);
	}

	// Intrinsics of targets

	void VisitTargetIntrinsic(CallBase call)
	{
		// What the declaration says matters, not attributes of the call.
		let func = call.CalledFunction;
		// They would all have the same number.
		if (call.IntrinsicID == .None)
			CodeGenError.Fatal(scope $"intrinsic '{func.mName}' in the code generator");
		let effects = func.GetFnAttribute(.Memory)?.mInt ?? IRAttribute.UniformMemory(3);
		let hasChain = (effects & 0xFFF) != 0;
		let onlyReads = hasChain && ((effects & 0xAAA) == 0) && func.HasFnAttribute(.WillReturn) && func.HasFnAttribute(.NoUnwind);
		let isMemory = TLI.GetTgtMemIntrinsic(call, MF, let info);

		let operands = scope List<SDValue>();
		// Loads do not depend on each other.
		if (hasChain)
			operands.Add(onlyReads ? mDAG.Root : GetRoot());
		if (!isMemory || (info.mOpcode == ISD.INTRINSIC_VOID) || (info.mOpcode == ISD.INTRINSIC_W_CHAIN))
			operands.Add(mDAG.GetTargetConstant((uint64)call.IntrinsicID.Underlying, Loc, TLI.GetPointerTy(Layout)));
		for (int i < call.mNumArgs)
		{
			let arg = call.GetOperand(i);
			if (!call.ParamHasAttr(i, .ImmArg))
			{
				operands.Add(GetValue(arg));
				continue;
			}
			let type = TLI.GetValueType(Layout, arg.mType, true);
			if (let integer = arg as ConstantInt)
				operands.Add(mDAG.GetTargetConstant(integer.mValue, .(), type));
			else
				operands.Add(mDAG.GetTargetConstantFP(((ConstantFP)arg).mValue, .(), type));
		}
		if (call.mBundles != null)
		{
			for (let bundle in call.mBundles)
			{
				if ((bundle.mTag == "deactivation-symbol") || (bundle.mTag == "convergencectrl"))
					CodeGenError.Fatal(scope $"operand bundle '{bundle.mTag}' in the code generator");
			}
		}

		let types = scope List<EVT>();
		CodeGenAnalysis.ComputeValueVTs(TLI, Layout, call.mType, types);
		if (hasChain)
			types.Add(MVT.Other);
		let typeList = mDAG.GetVTList((Span<EVT>)types);
		let inserter = scope SDFlagInserter(mDAG, FlagsOf(call));
		TLI.CollectTargetIntrinsicOperands(call, operands, mDAG);
		SDValue result;
		if (isMemory)
		{
			let size = (info.mSize != 0) ? info.mSize : (uint64)info.mMemoryVT.StoreSize;
			let mmo = MF.CreateMemOperand(info.mPointer, info.mFlags, .Scalar(8 * (int)size), (info.mAlign != 0) ? info.mAlign : mDAG.GetEVTAlign(info.mMemoryVT),
				AAMDNodes(call), null, info.mSyncScope, info.mOrdering, info.mFailureOrdering);
			result = mDAG.GetMemIntrinsicNode(info.mOpcode, Loc, typeList, operands, info.mMemoryVT, mmo);
		}
		else
			result = mDAG.GetNode(!hasChain ? ISD.INTRINSIC_WO_CHAIN : (call.mType.IsVoid ? ISD.INTRINSIC_VOID : ISD.INTRINSIC_W_CHAIN), Loc, typeList, operands);

		if (hasChain)
		{
			let chain = result.GetValue(result.mNode.NumValues - 1);
			if (onlyReads)
				mPendingLoads.Add(chain);
			else
				mDAG.SetRoot(chain);
		}
		if (!call.mType.IsVoid)
		{
			if (call.RetAlign != 0)
				result = mDAG.GetAssertAlign(Loc, result, call.RetAlign);
			else if (!call.mType.IsVector)
				result = LowerRangeToAssertZExt(call, result);
		}
		SetValue(call, result);
	}
}
