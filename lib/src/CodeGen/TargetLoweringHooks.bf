// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/TargetLowering.h and llvm/lib/CodeGen/TargetLoweringBase.cpp (what the builder of graphs asks a target)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension TargetLowering
{
	/// How much a second condition may cost to be computed without a branch before it.
	public struct CondMergingParams
	{
		/// Negative to always split.
		public int mBaseCost;
		/// Added if both conditions are likely needed.
		public int mLikelyBias;
		/// Subtracted if the second is likely not needed. Negative to always split then.
		public int mUnlikelyBias;

		public this(int baseCost, int likelyBias, int unlikelyBias)
		{
			mBaseCost = baseCost;
			mLikelyBias = likelyBias;
			mUnlikelyBias = unlikelyBias;
		}
	}

	/// An intrinsic of the target that accesses memory.
	public struct IntrinsicInfo
	{
		public int32 mOpcode;
		public EVT mMemoryVT;
		public MachinePointerInfo mPointer;
		/// 0 for the size of mMemoryVT.
		public uint64 mSize;
		/// 0 for the alignment of mMemoryVT.
		public uint64 mAlign = 1;
		public MachineMemOperand.Flags mFlags;
		public String mSyncScope;
		public AtomicOrdering mOrdering, mFailureOrdering;
	}

	public virtual bool IsJumpExpensive => false;
	/// Whether constants look negative after an extension.
	public virtual bool SignExtendConstant(ConstantInt value) => false;
	/// What the entries of jump tables are.
	public virtual MachineJumpTableInfo.EntryKind GetJumpTableEncoding() => mTM.IsPositionIndependent ? .LabelDifference32 : .BlockAddress;
	/// What relative entries of a jump table are relative to.
	public virtual SDValue GetPICJumpTableRelocBase(SDValue table, SelectionDAG dag) => table;
	public virtual CondMergingParams GetJumpConditionMergingParams(bool isAnd, Value lhs, Value rhs) => .(-1, -1, -1);
	public virtual MVT GetJumpTableRegTy(DataLayout layout) => GetPointerTy(layout);
	public virtual bool ShouldExtendGSIndex(EVT type, ref EVT elementType) => false;
	public virtual bool IsLegalScaleForGatherScatter(uint64 scale, uint64 elementSize) => (scale == elementSize) || (scale == 1);
	public virtual SDValue PrepareVolatileOrAtomicLoad(SDValue chain, SDLoc loc, SelectionDAG dag) => chain;
	/// Whether an intrinsic of the target becomes a node with a memory operand.
	public virtual bool GetTgtMemIntrinsic(CallBase call, MachineFunction func, out IntrinsicInfo info)
	{
		info = default;
		return false;
	}
	/// Operands that some intrinsics of a target need in addition.
	public virtual void CollectTargetIntrinsicOperands(CallBase call, List<SDValue> operands, SelectionDAG dag) {}
	public virtual MachineMemOperand.Flags GetTargetMMOFlags(Instruction inst) => .None;

	/// Registers that a landing pad gets its values in.
	public virtual Register GetExceptionPointerRegister(Constant personality) => default;
	public virtual Register GetExceptionSelectorRegister(Constant personality) => default;

	public MachineMemOperand.Flags GetLoadMemOperandFlags(MemoryInst load, DataLayout layout, AssumptionCache assumptions, TargetLibraryInfo libInfo)
	{
		var flags = MachineMemOperand.Flags.Load;
		if (load.IsVolatile)
			flags |= .Volatile;
		if (load.GetMetadata((.)MDKind.NonTemporal) != null)
			flags |= .NonTemporal;
		if (load.GetMetadata((.)MDKind.InvariantLoad) != null)
			flags |= .Invariant;
		if (Loads.IsDereferenceableAndAligned(load.Pointer, load.mType, load.mAlign, layout, load, assumptions, null))
			flags |= .Dereferenceable;
		return flags | GetTargetMMOFlags(load);
	}

	public MachineMemOperand.Flags GetStoreMemOperandFlags(MemoryInst store)
	{
		var flags = MachineMemOperand.Flags.Store;
		if (store.IsVolatile)
			flags |= .Volatile;
		if (store.GetMetadata((.)MDKind.NonTemporal) != null)
			flags |= .NonTemporal;
		return flags | GetTargetMMOFlags(store);
	}

	public MachineMemOperand.Flags GetAtomicMemOperandFlags(MemoryInst inst)
	{
		var flags = MachineMemOperand.Flags.Load | .Store;
		if (inst.IsVolatile)
			flags |= .Volatile;
		return flags | GetTargetMMOFlags(inst);
	}

	public MachineMemOperand.Flags GetVPIntrinsicMemOperandFlags(CallBase call)
	{
		MachineMemOperand.Flags flags;
		switch (call.IntrinsicID)
		{
		case .VpLoad, .VpGather, .ExperimentalVpStridedLoad: flags = .Load;
		case .VpStore, .VpScatter, .ExperimentalVpStridedStore: flags = .Store;
		default: CodeGenError.Fatal(scope $"memory operand of the intrinsic '{call.CalledFunction.Name}'");
		}
		if (call.GetMetadata((.)MDKind.NonTemporal) != null)
			flags |= .NonTemporal;
		return flags | GetTargetMMOFlags(call);
	}

	/// Whether clearing the sign costs nothing.
	public virtual bool IsFAbsFree(EVT type) => IsOperationLegal(ISD.FABS, type);
	public virtual bool IsFMAFasterThanFMulAndFAdd(MachineFunction func, EVT type) => false;
	/// Whether multiplications are better than a call for an integral power.
	public bool IsBeneficialToExpandPowI(int64 exponent, bool optForSize)
	{
		let magnitude = (uint64)Math.Abs(exponent);
		return !optForSize || (APInt(64, magnitude).PopCount() + APInt(64, magnitude).ActiveBits - 1 < 7);
	}

	public virtual bool ShouldExpandGetActiveLaneMask(EVT type, EVT operandType) => true;
	public virtual bool ShouldExpandGetVectorLength(EVT countType, int factor, bool isScalable) => true;
	public virtual bool ShouldExpandCttzElements(EVT type) => true;
	public virtual bool ShouldExpandVectorMatch(EVT type, int searchSize) => true;

	/// A type in which this many bits compare for equality in one operation, or Invalid.
	public virtual MVT HasFastEqualityCompare(int bits)
	{
		let type = MVT.Integer(bits);
		return ((type != .Invalid) && IsTypeLegal(type)) ? type : .Invalid;
	}

	/// Whether an operand of inline assembly is the target of a jump or call.
	public virtual bool IsInlineAsmTargetBranch(StringView text, int operandNo) => false;

	/// Conditional accesses of one element, for targets where TargetTransformInfo.HasConditionalLoadStoreForType is true.
	public virtual SDValue VisitMaskedLoad(SelectionDAG dag, SDLoc loc, SDValue chain, MachineMemOperand mmo, out SDValue load, SDValue pointer, SDValue passThru, SDValue mask) =>
		Runtime.FatalError("the target has no conditional load");
	public virtual SDValue VisitMaskedStore(SelectionDAG dag, SDLoc loc, SDValue chain, MachineMemOperand mmo, SDValue pointer, SDValue value, SDValue mask) =>
		Runtime.FatalError("the target has no conditional store");
}
