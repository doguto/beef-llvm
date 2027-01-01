// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlan.h, VPlanCFG.h and VPlan.cpp: recipes, blocks and the plan
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Vectorize;

/// Describes instructions of the vectorized code. Most recipes are at the same time the value they define.
abstract class VPRecipe : VPValue
{
	protected List<VPValue> mOperands = new .() ~ delete _;
	public VPBasicBlock mParent;
	public VPRecipe mPrev;
	public VPRecipe mNext;
	public MDNode mLocation;
	public VPOpcode mOpcode = .None;
	public VPIRFlags mFlags;
	public VPIRMetadata mMetadata ~ delete _.mItems;

	public this(VPKind kind, Span<VPValue> operands, Value underlying = null, MDNode location = null) : base(kind, underlying)
	{
		mLocation = location;
		for (let operand in operands)
			AddOperand(operand);
	}

	public override VPRecipe DefiningRecipe => this;
	public int NumOperands => mOperands.Count;
	public VPValue GetOperand(int index) => mOperands[index];
	public List<VPValue> Operands => mOperands;
	public VPValue LastOperand => mOperands.Back;

	public void AddOperand(VPValue operand)
	{
		mOperands.Add(operand);
		operand.mUsers.Add(this);
	}

	public void SetOperand(int index, VPValue value)
	{
		mOperands[index].RemoveUser(this);
		mOperands[index] = value;
		value.mUsers.Add(this);
	}

	public void RemoveOperand(int index)
	{
		mOperands[index].RemoveUser(this);
		mOperands.RemoveAt(index);
	}

	public void SwapOperands() => Swap!(mOperands[0], mOperands[1]);

	public void ReplaceUsesOfWith(VPValue from, VPValue to)
	{
		for (int i < mOperands.Count)
		{
			if (mOperands[i] == from)
				SetOperand(i, to);
		}
	}

	public void DropOperands()
	{
		for (let operand in mOperands)
			operand.RemoveUser(this);
		mOperands.Clear();
	}

	/// 1 for recipes that are their own value
	public virtual int NumDefinedValues => 1;
	public virtual VPValue GetDefinedValue(int index) => this;
	public bool IsSingleDef => NumDefinedValues == 1 && GetDefinedValue(0) == this;
	/// Defines exactly one value and cannot define more
	public virtual bool IsSingleDefKind => true;
	/// One of the recipes with flags of instructions
	public virtual bool HasIRFlags => false;
	public virtual bool HasIRMetadata => false;
	public Instruction UnderlyingInstr => (Instruction)mUnderlying;

	public abstract VPRecipe Clone();
	public abstract void Execute(VPTransformState state);
	public virtual InstructionCost ComputeCost(ElementCount count, VPCostContext context) => 0;

	public virtual bool UsesScalars(VPValue operand) => UsesFirstLaneOnly(operand);
	public virtual bool UsesFirstLaneOnly(VPValue operand) => false;
	public virtual bool UsesFirstPartOnly(VPValue operand) => false;

	public VPRegionBlock Region => mParent.mParent;

	public void InsertBefore(VPRecipe position) => position.mParent.Insert(this, position);
	/// At the end for null
	public void InsertBefore(VPBasicBlock block, VPRecipe position) => block.Insert(this, position);
	public void InsertAfter(VPRecipe position) => position.mParent.Insert(this, position.mNext);

	public void RemoveFromParent()
	{
		if (mPrev != null)
			mPrev.mNext = mNext;
		else
			mParent.mFirst = mNext;
		if (mNext != null)
			mNext.mPrev = mPrev;
		else
			mParent.mLast = mPrev;
		mPrev = null;
		mNext = null;
		mParent = null;
	}

	/// The recipe stays alive until the plan goes.
	public void EraseFromParent()
	{
		mParent.mPlan.mErased.Add(this);
		RemoveFromParent();
		DropOperands();
	}

	public void MoveAfter(VPRecipe position)
	{
		let next = (position.mNext == this) ? mNext : position.mNext;
		let block = position.mParent;
		RemoveFromParent();
		block.Insert(this, next);
	}

	/// At the end for null
	public void MoveBefore(VPBasicBlock block, VPRecipe position)
	{
		let next = (position == this) ? mNext : position;
		RemoveFromParent();
		block.Insert(this, next);
	}

	public void MoveBefore(VPRecipe position) => MoveBefore(position.mParent, position);

	// What upstream's VPPhiAccessors offers

	public virtual bool HasPhiAccessors => false;
	public virtual int NumIncoming => NumOperands;
	public VPValue GetIncomingValue(int index) => mOperands[index];
	public VPBasicBlock GetIncomingBlock(int index) => mParent.GetCFGPredecessor(index);

	public void RemoveIncomingValueFor(VPBlock block) => RemoveOperand(mParent.GetIndexForPredecessor(block));

	// Recipes that are copied for each unrolled part get the number of the part as an extra operand.

	protected VPValue GetUnrollPartOperand(int index) => (NumOperands == index + 1) ? mOperands[index] : null;

	protected int GetUnrollPartAt(int index)
	{
		let part = GetUnrollPartOperand(index);
		return (part != null) ? (int)((ConstantInt)part.LiveInIRValue).mValue.ZExtValue : 0;
	}
}

class VPInstruction : VPRecipe
{
	public String mName = new .() ~ delete _;
	/// Set for instructions whose type does not follow from the operands.
	public IRType mResultType;

	public this(VPOpcode opcode, Span<VPValue> operands, VPIRFlags flags = default, VPIRMetadata metadata = default, MDNode location = null, StringView name = default)
		: base(.Instruction, operands, null, location)
	{
		mOpcode = opcode;
		mFlags = flags;
		mMetadata.AddFrom(metadata);
		mName.Set(name);
	}

	public this(VPOpcode opcode, Span<VPValue> operands, IRType resultType, VPIRFlags flags = default, VPIRMetadata metadata = default, MDNode location = null,
		StringView name = default) : this(opcode, operands, flags, metadata, location, name)
	{
		mResultType = resultType;
	}

	public static VPInstruction NewPhi(Span<VPValue> incoming, MDNode location, StringView name = default) =>
		new VPInstruction(.PHI, incoming, VPIRFlags(), VPIRMetadata(), location, name);

	public override bool HasIRFlags => true;
	public override bool HasIRMetadata => true;
	public bool IsPhiOp => mOpcode == .PHI;
	public override bool HasPhiAccessors => IsPhiOp;

	/// Whether it is one that has a type of its own
	public bool IsWithType
	{
		get
		{
			switch (mOpcode)
			{
			case .WideIVStep, .StepVector, .VScale: return true;
			default: return mOpcode.IsCast;
			}
		}
	}

	public override VPRecipe Clone()
	{
		let copy = new VPInstruction(mOpcode, mOperands, mFlags, mMetadata, mLocation, mName);
		copy.mResultType = mResultType;
		copy.mUnderlying = mUnderlying;
		return copy;
	}

	public bool HasResult
	{
		get
		{
			switch (mOpcode)
			{
			case .Ret, .Br, .Store, .Switch, .IndirectBr, .Resume, .CatchRet, .Unreachable, .Fence, .AtomicRMW, .BranchOnCond, .BranchOnTwoConds, .BranchOnCount:
				return false;
			default: return true;
			}
		}
	}
}

/// An instruction that exists already, in one of the blocks around the loop. Operands are for its phi nodes.
class VPIRInstruction : VPRecipe
{
	public Instruction mInst;

	public this(Instruction inst) : base(.IRInstruction, default)
	{
		mInst = inst;
	}

	public bool IsPhiNode => mInst is PHINode;
	public override int NumDefinedValues => 0;
	public override bool IsSingleDefKind => false;
	public override bool HasPhiAccessors => IsPhiNode;
	public override bool UsesScalars(VPValue operand) => true;
	public override bool UsesFirstLaneOnly(VPValue operand) => true;
	public override bool UsesFirstPartOnly(VPValue operand) => true;

	public override VPRecipe Clone()
	{
		let copy = new VPIRInstruction(mInst);
		for (let operand in mOperands)
			copy.AddOperand(operand);
		return copy;
	}
}

/// The same operation on vectors
class VPWidenRecipe : VPRecipe
{
	public this(Instruction inst, Span<VPValue> operands, VPIRFlags flags = default, VPIRMetadata metadata = default, MDNode location = null)
		: base(.Widen, operands, inst, location)
	{
		mOpcode = .Of(inst.mOpcode);
		mFlags = flags;
		mMetadata.AddFrom(metadata);
	}

	public override bool HasIRFlags => true;
	public override bool HasIRMetadata => true;
	public override VPRecipe Clone() => new VPWidenRecipe(UnderlyingInstr, mOperands, mFlags, mMetadata, mLocation);
	public override bool UsesFirstLaneOnly(VPValue operand) =>
		(mOpcode == .Select) && (operand == mOperands[0]) && operand.IsDefinedOutsideLoopRegions;
}

class VPWidenCastRecipe : VPRecipe
{
	public IRType mResultType;

	public this(VPOpcode opcode, VPValue operand, IRType resultType, Instruction inst = null, VPIRFlags flags = default, VPIRMetadata metadata = default,
		MDNode location = null) : base(.WidenCast, .(scope VPValue[](operand)), inst, location)
	{
		mOpcode = opcode;
		mFlags = flags;
		mMetadata.AddFrom(metadata);
		mResultType = resultType;
	}

	public override bool HasIRFlags => true;
	public override bool HasIRMetadata => true;
	public override VPRecipe Clone() =>
		new VPWidenCastRecipe(mOpcode, mOperands[0], mResultType, mUnderlying as Instruction, mFlags, mMetadata, mLocation);
}

class VPWidenIntrinsicRecipe : VPRecipe
{
	public IntrinsicID mIntrinsic;
	public IRType mResultType;
	public bool mMayRead;
	public bool mMayWrite;
	public bool mHasSideEffects;

	public this(CallBase call, IntrinsicID id, Span<VPValue> arguments, IRType type, VPIRFlags flags = default, VPIRMetadata metadata = default, MDNode location = null)
		: base(.WidenIntrinsic, arguments, call, location)
	{
		mIntrinsic = id;
		mResultType = type;
		mFlags = flags;
		mMetadata.AddFrom(metadata);
		mMayRead = call.MayReadMemory;
		mMayWrite = call.MayWriteMemory;
		mHasSideEffects = call.MayHaveSideEffects;
	}

	public this(IntrinsicID id, Span<VPValue> arguments, IRType type, VPIRFlags flags = default, VPIRMetadata metadata = default, MDNode location = null)
		: base(.WidenIntrinsic, arguments, null, location)
	{
		mIntrinsic = id;
		mResultType = type;
		mFlags = flags;
		mMetadata.AddFrom(metadata);
		InitEffects();
	}

	public override bool HasIRFlags => true;
	public override bool HasIRMetadata => true;

	public override VPRecipe Clone()
	{
		let copy = new VPWidenIntrinsicRecipe(mIntrinsic, mOperands, mResultType, mFlags, mMetadata, mLocation);
		copy.mUnderlying = mUnderlying;
		copy.mMayRead = mMayRead;
		copy.mMayWrite = mMayWrite;
		copy.mHasSideEffects = mHasSideEffects;
		return copy;
	}
}

/// A call of the vector variant of a function. The last operand is the scalar function.
class VPWidenCallRecipe : VPRecipe
{
	public IRFunction mVariant;

	public this(Value underlying, IRFunction variant, Span<VPValue> arguments, VPIRFlags flags = default, VPIRMetadata metadata = default, MDNode location = null)
		: base(.WidenCall, arguments, underlying, location)
	{
		mVariant = variant;
		mFlags = flags;
		mMetadata.AddFrom(metadata);
	}

	public override bool HasIRFlags => true;
	public override bool HasIRMetadata => true;
	public IRFunction CalledScalarFunction => (IRFunction)mOperands.Back.LiveInIRValue;
	public int NumArgs => mOperands.Count - 1;
	public override VPRecipe Clone() => new VPWidenCallRecipe(mUnderlying, mVariant, mOperands, mFlags, mMetadata, mLocation);
}

class VPWidenGEPRecipe : VPRecipe
{
	public IRType mSourceType;

	public this(GetElementPtrInst gep, Span<VPValue> operands, VPIRFlags flags = default, MDNode location = null) : base(.WidenGEP, operands, gep, location)
	{
		mOpcode = .GetElementPtr;
		mSourceType = gep.mSourceType;
		mFlags = flags;
	}

	public override bool HasIRFlags => true;
	public bool IsPointerLoopInvariant => mOperands[0].IsDefinedOutsideLoopRegions;
	public bool IsIndexLoopInvariant(int index) => mOperands[index + 1].IsDefinedOutsideLoopRegions;
	public override VPRecipe Clone() => new VPWidenGEPRecipe((GetElementPtrInst)mUnderlying, mOperands, mFlags, mLocation);
}

/// The address of the last lane of a part, for accesses in reverse order
class VPVectorEndPointerRecipe : VPRecipe
{
	public IRType mIndexedType;
	/// Negative
	public int mStride;

	public this(VPValue pointer, VPValue count, IRType indexedType, int stride, GEPNoWrapFlags flags, MDNode location)
		: base(.VectorEndPointer, .(scope VPValue[](pointer, count)), null, location)
	{
		mIndexedType = indexedType;
		mStride = stride;
		mFlags = .(flags);
	}

	public override bool HasIRFlags => true;
	public VPValue VFValue => mOperands[1];
	public int UnrollPart => GetUnrollPartAt(2);
	public override bool UsesFirstLaneOnly(VPValue operand) => true;
	public override bool UsesFirstPartOnly(VPValue operand) => true;
	public override VPRecipe Clone() => new VPVectorEndPointerRecipe(mOperands[0], mOperands[1], mIndexedType, mStride, mFlags.GEPFlags, mLocation);
}

/// The address of the first lane of a part. The offset of parts after the first is a second operand.
class VPVectorPointerRecipe : VPRecipe
{
	public IRType mSourceType;

	public this(VPValue pointer, IRType sourceType, GEPNoWrapFlags flags, MDNode location)
		: base(.VectorPointer, .(scope VPValue[](pointer)), null, location)
	{
		mSourceType = sourceType;
		mFlags = .(flags);
	}

	public override bool HasIRFlags => true;
	public VPValue Offset => (NumOperands == 2) ? mOperands[1] : null;
	public override bool UsesFirstLaneOnly(VPValue operand) => true;
	public override bool UsesFirstPartOnly(VPValue operand) => true;

	public override VPRecipe Clone()
	{
		let copy = new VPVectorPointerRecipe(mOperands[0], mSourceType, mFlags.GEPFlags, mLocation);
		if (Offset != null)
			copy.AddOperand(Offset);
		return copy;
	}
}

/// A phi of the loop header. The first operand is the start, most have the value from the latch as the second.
abstract class VPHeaderPHIRecipe : VPRecipe
{
	public this(VPKind kind, Instruction underlying, VPValue start, MDNode location = null)
		: base(kind, .(scope VPValue[](start)), underlying, location)
	{
	}

	public override bool HasPhiAccessors => true;
	public VPValue StartValue { get => mOperands[0]; set => SetOperand(0, value); }
	public VPValue BackedgeValue { get => mOperands[1]; set => SetOperand(1, value); }
	public VPRecipe BackedgeRecipe => BackedgeValue.DefiningRecipe;
}

/// An induction variable as a vector; makes its own value for the next iteration.
abstract class VPWidenInductionRecipe : VPHeaderPHIRecipe
{
	public InductionDescriptor mDescriptor;

	public this(VPKind kind, PHINode phi, VPValue start, VPValue step, InductionDescriptor descriptor, MDNode location) : base(kind, phi, start, location)
	{
		mDescriptor = descriptor;
		AddOperand(step);
	}

	public VPValue StepValue { get => mOperands[1]; set => SetOperand(1, value); }
	public VPValue VFValue => mOperands[2];
	public override int NumIncoming => 1;
	public PHINode Phi => (PHINode)mUnderlying;
	public override bool UsesFirstLaneOnly(VPValue operand) => (operand == StartValue) || (operand == StepValue);
}

class VPWidenIntOrFpInductionRecipe : VPWidenInductionRecipe
{
	/// Set if the recipe stands for this truncation of the induction.
	public Instruction mTrunc;

	public this(PHINode phi, VPValue start, VPValue step, VPValue count, InductionDescriptor descriptor, Instruction trunc, VPIRFlags flags, MDNode location)
		: base(.WidenIntOrFpInduction, phi, start, step, descriptor, location)
	{
		mTrunc = trunc;
		mFlags = flags;
		AddOperand(count);
	}

	/// Unrolling adds the step of a part as a vector, and the value of the last part.
	public bool IsUnrolled => NumOperands == 5;
	public VPValue SplatVFValue => IsUnrolled ? mOperands[NumOperands - 2] : null;
	public VPValue LastUnrolledPartOperand => IsUnrolled ? mOperands[NumOperands - 1] : this;
	public IRType ScalarType => (mTrunc != null) ? mTrunc.mType : ((VPIRValue)StartValue).Type;
	public override VPRecipe Clone() =>
		new VPWidenIntOrFpInductionRecipe(Phi, StartValue, StepValue, VFValue, mDescriptor, mTrunc, mFlags, mLocation);
}

class VPWidenPointerInductionRecipe : VPWidenInductionRecipe
{
	public this(PHINode phi, VPValue start, VPValue step, VPValue numUnrolledElements, InductionDescriptor descriptor, MDNode location)
		: base(.WidenPointerInduction, phi, start, step, descriptor, location)
	{
		AddOperand(numUnrolledElements);
	}

	public bool OnlyScalarsGenerated(bool isScalable) => VPUtils.OnlyScalarValuesUsed(this) && (!isScalable || VPUtils.OnlyFirstLaneUsed(this));
	public override VPRecipe Clone() => new VPWidenPointerInductionRecipe(Phi, mOperands[0], mOperands[1], mOperands[2], mDescriptor, mLocation);
}

/// A phi outside of inner loop headers
class VPWidenPHIRecipe : VPRecipe
{
	public String mName = new .() ~ delete _;

	public this(PHINode phi, VPValue start = null, MDNode location = null, StringView name = default) : base(.WidenPHI, default, phi, location)
	{
		mName.Set(name);
		if (start != null)
			AddOperand(start);
	}

	public override bool HasPhiAccessors => true;

	public override VPRecipe Clone()
	{
		let copy = new VPWidenPHIRecipe((PHINode)mUnderlying, mOperands[0], mLocation, mName);
		for (int i = 1; i < mOperands.Count; i++)
			copy.AddOperand(mOperands[i]);
		return copy;
	}
}

class VPFirstOrderRecurrencePHIRecipe : VPHeaderPHIRecipe
{
	public this(PHINode phi, VPValue start, VPValue backedge) : base(.FirstOrderRecurrencePHI, phi, start)
	{
		AddOperand(backedge);
	}

	public override bool UsesFirstLaneOnly(VPValue operand) => operand == StartValue;
	public override VPRecipe Clone() => new VPFirstOrderRecurrencePHIRecipe((PHINode)mUnderlying, mOperands[0], mOperands[1]);
}

/// How a reduction is computed
enum ReductionStyleKind : uint8
{
	/// In the loop, strictly lane by lane
	Ordered,
	/// In the loop, a whole vector at a time
	InLoop,
	/// As a vector, with the reduction behind the loop
	Unordered
}

struct ReductionStyle
{
	public ReductionStyleKind mKind;
	/// How many lanes of the input go into one lane of a partial reduction
	public uint32 mScaleFactor;

	public this(bool isInLoop, bool isOrdered, uint32 scaleFactor)
	{
		mKind = isOrdered ? .Ordered : (isInLoop ? .InLoop : .Unordered);
		mScaleFactor = (mKind == .Unordered) ? scaleFactor : 1;
	}

	public bool IsInLoop => mKind != .Unordered;
}

class VPReductionPHIRecipe : VPHeaderPHIRecipe
{
	public RecurKind mRecurKind;
	public ReductionStyle mStyle;
	public bool mHasUsesOutsideReductionChain;

	public this(PHINode phi, RecurKind kind, VPValue start, VPValue backedge, ReductionStyle style, bool hasUsesOutsideReductionChain = false)
		: base(.ReductionPHI, phi, start)
	{
		mRecurKind = kind;
		mStyle = style;
		mHasUsesOutsideReductionChain = hasUsesOutsideReductionChain;
		AddOperand(backedge);
	}

	public uint32 VFScaleFactor { get => mStyle.mScaleFactor; set => mStyle = .(false, false, value); }
	public override int NumIncoming => 2;
	public bool IsOrdered => mStyle.mKind == .Ordered;
	public bool IsInLoop => mStyle.IsInLoop;
	public bool IsPartialReduction => VFScaleFactor > 1;
	public int UnrollPart => GetUnrollPartAt(2);
	public override bool UsesFirstLaneOnly(VPValue operand) => IsInLoop;
	public override VPRecipe Clone() =>
		new VPReductionPHIRecipe(mUnderlying as PHINode, mRecurKind, mOperands[0], mOperands[1], mStyle, mHasUsesOutsideReductionChain);
}

/// A phi of flattened control flow: values with their masks. The first one has no mask in the normalized form.
class VPBlendRecipe : VPRecipe
{
	public this(PHINode phi, Span<VPValue> operands, MDNode location) : base(.Blend, operands, phi, location)
	{
	}

	public bool IsNormalized => NumOperands % 2 != 0;
	int Shift => IsNormalized ? 1 : 0;
	public int NumIncomingValues => (NumOperands + Shift) / 2;
	public VPValue GetBlendValue(int index) => (index == 0) ? mOperands[0] : mOperands[index * 2 - Shift];
	int MaskIndex(int index) => (index == 0) ? 1 : index * 2 + 1 - Shift;
	public VPValue GetMask(int index) => mOperands[MaskIndex(index)];
	public void SetMask(int index, VPValue mask) => SetOperand(MaskIndex(index), mask);
	public override VPRecipe Clone() => new VPBlendRecipe(mUnderlying as PHINode, mOperands, mLocation);

	public override bool UsesFirstLaneOnly(VPValue operand)
	{
		// This ends at the phis of the loop header at the latest.
		for (let user in mUsers)
		{
			if (!user.UsesFirstLaneOnly(this))
				return false;
		}
		return true;
	}
}

/// The accesses of an interleave group as one. Operands are the address, the stored values, and the mask.
class VPInterleaveRecipe : VPRecipe
{
	public InterleaveGroup mGroup;
	public bool mHasMask;
	public bool mNeedsMaskForGaps;
	List<VPMemberValue> mValues = new .() ~ DeleteContainerAndItems!(_);

	public this(InterleaveGroup group, VPValue address, Span<VPValue> storedValues, VPValue mask, bool needsMaskForGaps, VPIRMetadata metadata, MDNode location)
		: base(.Interleave, .(scope VPValue[](address)), null, location)
	{
		mGroup = group;
		mNeedsMaskForGaps = needsMaskForGaps;
		mMetadata.AddFrom(metadata);
		if (storedValues.IsEmpty)
		{
			for (int i < (int)group.mFactor)
			{
				let member = group.GetMember((.)i);
				if (member != null)
					mValues.Add(new .(this, member));
			}
		}
		else
		{
			for (let value in storedValues)
				AddOperand(value);
		}
		if (mask != null)
		{
			mHasMask = true;
			AddOperand(mask);
		}
	}

	public override int NumDefinedValues => mValues.Count;
	public override VPValue GetDefinedValue(int index) => mValues[index];
	public override bool IsSingleDefKind => false;
	public override bool HasIRMetadata => true;
	public VPValue Address => mOperands[0];
	public VPValue Mask => mHasMask ? mOperands.Back : null;
	public int NumStoreOperands => NumOperands - (mHasMask ? 2 : 1);
	public Span<VPValue> StoredValues => .(mOperands.Ptr + 1, NumStoreOperands);

	public override bool UsesFirstLaneOnly(VPValue operand)
	{
		if (operand != Address)
			return false;
		for (let value in StoredValues)
		{
			if (value == operand)
				return false;
		}
		return true;
	}

	public override VPRecipe Clone() => new VPInterleaveRecipe(mGroup, Address, StoredValues, Mask, mNeedsMaskForGaps, mMetadata, mLocation);
}

/// Reduces a vector into a chain. Operands are the chain, the vector, and the condition.
class VPReductionRecipe : VPRecipe
{
	public RecurKind mRecurKind;
	public bool mIsConditional;
	public ReductionStyle mStyle;

	public this(RecurKind kind, FastMathFlags flags, Instruction inst, VPValue chain, VPValue vector, VPValue condition, ReductionStyle style, MDNode location = null)
		: base(.Reduction, .(scope VPValue[](chain, vector)), inst, location)
	{
		mRecurKind = kind;
		mFlags = .(flags);
		mStyle = style;
		if (condition != null)
		{
			mIsConditional = true;
			AddOperand(condition);
		}
	}

	public override bool HasIRFlags => true;
	public bool IsOrdered => mStyle.mKind == .Ordered;
	public bool IsInLoop => mStyle.IsInLoop;
	public uint32 VFScaleFactor => mStyle.mScaleFactor;
	public bool IsPartialReduction => VFScaleFactor > 1;
	public VPValue ChainOp => mOperands[0];
	public VPValue VecOp => mOperands[1];
	public VPValue CondOp => mIsConditional ? mOperands.Back : null;
	public override VPRecipe Clone() =>
		new VPReductionRecipe(mRecurKind, mFlags.FastMathFlags, mUnderlying as Instruction, ChainOp, VecOp, CondOp, mStyle, mLocation);
}

/// Scalar copies of an instruction, one for each lane or only one. The mask is the last operand.
class VPReplicateRecipe : VPRecipe
{
	public bool mIsSingleScalar;
	public bool mIsPredicated;

	public this(Instruction inst, Span<VPValue> operands, bool isSingleScalar, VPValue mask = null, VPIRFlags flags = default, VPIRMetadata metadata = default,
		MDNode location = null) : base(.Replicate, operands, inst, location)
	{
		mOpcode = .Of(inst.mOpcode);
		mFlags = flags;
		mMetadata.AddFrom(metadata);
		mIsSingleScalar = isSingleScalar;
		mIsPredicated = mask != null;
		if (mask != null)
			AddOperand(mask);
	}

	public override bool HasIRFlags => true;
	public override bool HasIRMetadata => true;
	public VPValue Mask => mOperands.Back;
	public override bool UsesFirstLaneOnly(VPValue operand) => mIsSingleScalar;
	public override bool UsesScalars(VPValue operand) => true;

	public override VPRecipe Clone()
	{
		let copy = new VPReplicateRecipe(UnderlyingInstr, mOperands, mIsSingleScalar, null, mFlags, mMetadata, mLocation);
		copy.mIsPredicated = mIsPredicated;
		return copy;
	}
}

/// Branches around the replicated code of a lane.
class VPBranchOnMaskRecipe : VPRecipe
{
	public this(VPValue mask, MDNode location) : base(.BranchOnMask, .(scope VPValue[](mask)), null, location)
	{
	}

	public override int NumDefinedValues => 0;
	public override bool IsSingleDefKind => false;
	public override bool UsesScalars(VPValue operand) => true;
	public override VPRecipe Clone() => new VPBranchOnMaskRecipe(mOperands[0], mLocation);
}

/// The phi behind replicated code of a lane
class VPPredInstPHIRecipe : VPRecipe
{
	public this(VPValue value, MDNode location) : base(.PredInstPHI, .(scope VPValue[](value)), null, location)
	{
	}

	public override bool UsesScalars(VPValue operand) => true;
	public override VPRecipe Clone() => new VPPredInstPHIRecipe(mOperands[0], mLocation);
}

enum VPExpressionKind : uint8
{
	ExtendedReduction,
	ExtMulAccReduction,
	MulAccReduction,
	ExtNegatedMulAccReduction
}

/// Several recipes that the target computes together. They are split up again before the plan is executed.
class VPExpressionRecipe : VPRecipe
{
	public VPExpressionKind mExpressionKind;
	/// The last one is the reduction. Belong to this recipe until it is decomposed.
	public List<VPRecipe> mRecipes = new .() ~ delete _;
	/// Stand for the operands of this recipe inside the expression.
	public List<VPValue> mPlaceholders = new .() ~ delete _;

	public this(VPExpressionKind kind, Span<VPRecipe> recipes) : base(.Expression, default)
	{
		mExpressionKind = kind;
		Init(recipes);
	}

	public ~this()
	{
		for (int i = mRecipes.Count - 1; i >= 0; i--)
		{
			if (mRecipes.IndexOf(mRecipes[i], i + 1) < 0)
				delete mRecipes[i];
		}
		for (let placeholder in mPlaceholders)
			delete placeholder;
	}

	public VPValue OperandOfResultType => mOperands[NumOperands - (((VPReductionRecipe)mRecipes.Back).mIsConditional ? 2 : 1)];
	public uint32 VFScaleFactor => ((VPReductionRecipe)mRecipes.Back).VFScaleFactor;

	public override VPRecipe Clone()
	{
		let copies = scope List<VPRecipe>();
		for (let recipe in mRecipes)
			copies.Add(recipe.Clone());
		for (let copy in copies)
		{
			for (int i < mRecipes.Count)
				copy.ReplaceUsesOfWith(mRecipes[i], copies[i]);
			for (int i < mPlaceholders.Count)
				copy.ReplaceUsesOfWith(mPlaceholders[i], mOperands[i]);
		}
		return new VPExpressionRecipe(mExpressionKind, copies);
	}
}

/// A widened load or store. The address is the first operand, the mask the last one.
abstract class VPWidenMemoryRecipe : VPRecipe
{
	public MemoryInst mIngredient;
	public uint64 mAlign;
	public bool mIsConsecutive;
	public bool mIsReverse;
	public bool mIsMasked;

	public this(VPKind kind, MemoryInst inst, Span<VPValue> operands, VPValue mask, bool isConsecutive, bool isReverse, VPIRMetadata metadata, MDNode location)
		: base(kind, operands, (kind == .WidenLoad) ? inst : null, location)
	{
		mIngredient = inst;
		mAlign = inst.mAlign;
		mIsConsecutive = isConsecutive;
		mIsReverse = isReverse;
		mMetadata.AddFrom(metadata);
		if (mask != null)
		{
			AddOperand(mask);
			mIsMasked = true;
		}
	}

	public override bool IsSingleDefKind => false;
	public override bool HasIRMetadata => true;
	public VPValue Address => mOperands[0];
	public VPValue Mask => mIsMasked ? mOperands.Back : null;
}

class VPWidenLoadRecipe : VPWidenMemoryRecipe
{
	public this(MemoryInst load, VPValue address, VPValue mask, bool isConsecutive, bool isReverse, VPIRMetadata metadata, MDNode location)
		: base(.WidenLoad, load, .(scope VPValue[](address)), mask, isConsecutive, isReverse, metadata, location)
	{
	}

	public override bool UsesFirstLaneOnly(VPValue operand) => (operand == Address) && mIsConsecutive;

	public override VPRecipe Clone()
	{
		let copy = new VPWidenLoadRecipe(mIngredient, Address, Mask, mIsConsecutive, mIsReverse, mMetadata, mLocation);
		copy.mAlign = mAlign;
		return copy;
	}
}

class VPWidenStoreRecipe : VPWidenMemoryRecipe
{
	public this(MemoryInst store, VPValue address, VPValue value, VPValue mask, bool isConsecutive, bool isReverse, VPIRMetadata metadata, MDNode location)
		: base(.WidenStore, store, .(scope VPValue[](address, value)), mask, isConsecutive, isReverse, metadata, location)
	{
	}

	public override int NumDefinedValues => 0;
	public VPValue StoredValue => mOperands[1];
	public override bool UsesFirstLaneOnly(VPValue operand) => (operand == Address) && mIsConsecutive && (operand != StoredValue);

	public override VPRecipe Clone()
	{
		let copy = new VPWidenStoreRecipe(mIngredient, Address, StoredValue, Mask, mIsConsecutive, mIsReverse, mMetadata, mLocation);
		copy.mAlign = mAlign;
		return copy;
	}
}

/// A SCEV expression computed in the entry block
class VPExpandSCEVRecipe : VPRecipe
{
	public SCEV mExpr;

	public this(SCEV expr) : base(.ExpandSCEV, default)
	{
		mExpr = expr;
	}

	public override VPRecipe Clone() => new VPExpandSCEVRecipe(mExpr);
}

/// Counts from the start in steps of the number of lanes and parts.
class VPCanonicalIVPHIRecipe : VPHeaderPHIRecipe
{
	public this(VPValue start, MDNode location) : base(.CanonicalIVPHI, null, start, location)
	{
	}

	public IRType ScalarType => ((VPIRValue)StartValue).Type;
	public override bool UsesFirstLaneOnly(VPValue operand) => true;
	public override bool UsesFirstPartOnly(VPValue operand) => true;

	public override VPRecipe Clone()
	{
		let copy = new VPCanonicalIVPHIRecipe(StartValue, mLocation);
		copy.AddOperand(BackedgeValue);
		return copy;
	}
}

class VPActiveLaneMaskPHIRecipe : VPHeaderPHIRecipe
{
	public this(VPValue start, MDNode location) : base(.ActiveLaneMaskPHI, null, start, location)
	{
	}

	public override VPRecipe Clone()
	{
		let copy = new VPActiveLaneMaskPHIRecipe(mOperands[0], mLocation);
		if (NumOperands == 2)
			copy.AddOperand(mOperands[1]);
		return copy;
	}
}

class VPWidenCanonicalIVRecipe : VPRecipe
{
	public this(VPCanonicalIVPHIRecipe canonicalIV) : base(.WidenCanonicalIV, .(scope VPValue[](canonicalIV)))
	{
	}

	public int UnrollPart => GetUnrollPartAt(1);
	public override VPRecipe Clone() => new VPWidenCanonicalIVRecipe((VPCanonicalIVPHIRecipe)mOperands[0]);
}

/// Another induction variable as a function of the canonical one: start + index * step
class VPDerivedIVRecipe : VPRecipe
{
	public InductionKind mInductionKind;
	public Instruction mFPBinOp;
	public String mName = new .() ~ delete _;

	public this(InductionKind kind, Instruction fpBinOp, VPValue start, VPValue index, VPValue step, StringView name = default)
		: base(.DerivedIV, .(scope VPValue[](start, index, step)))
	{
		mInductionKind = kind;
		mFPBinOp = fpBinOp;
		mName.Set(name);
	}

	public VPValue StartValue => mOperands[0];
	public VPValue StepValue => mOperands[2];
	public IRType ScalarType => ((VPIRValue)StartValue).Type;
	public override bool UsesFirstLaneOnly(VPValue operand) => true;
	public override VPRecipe Clone() => new VPDerivedIVRecipe(mInductionKind, mFPBinOp, mOperands[0], mOperands[1], mOperands[2]);
}

/// The scalar values of an induction for each lane
class VPScalarIVStepsRecipe : VPRecipe
{
	public Opcode mInductionOpcode;

	public this(VPValue iv, VPValue step, VPValue count, Opcode opcode, FastMathFlags flags, MDNode location)
		: base(.ScalarIVSteps, .(scope VPValue[](iv, step, count)), null, location)
	{
		mInductionOpcode = opcode;
		mFlags = .(flags);
	}

	public VPValue StepValue => mOperands[1];
	public int UnrollPart => GetUnrollPartAt(3);
	public override bool UsesFirstLaneOnly(VPValue operand) => true;
	public override VPRecipe Clone() =>
		new VPScalarIVStepsRecipe(mOperands[0], mOperands[1], mOperands[2], mInductionOpcode, mFlags.FastMathFlags, mLocation);
}

enum VPBlockKind : uint8
{
	Region,
	Basic,
	IRBasic
}

abstract class VPBlock : IHashable, IGraphNode<VPBlock>
{
	public readonly VPBlockKind mKind;
	public String mName = new .() ~ delete _;
	public VPRegionBlock mParent;
	public List<VPBlock> mPreds = new .() ~ delete _;
	public List<VPBlock> mSuccs = new .() ~ delete _;
	public VPlan mPlan;
	int mVisit;
	int mNumber;

	public this(VPlan plan, VPBlockKind kind, StringView name)
	{
		mPlan = plan;
		mKind = kind;
		mName.Set(name);
		mNumber = plan.mNumBlocks++;
	}

	public int GetHashCode() => (int)Internal.UnsafeCastToPtr(this) >> 4;
	/// For the dominator tree, which sees the blocks in regions too
	public void GetSuccessors(List<VPBlock> successors)
	{
		let found = DeepSuccessors(successors);
		if (found != successors)
			successors.AddRange(found);
	}

	public void GetPredecessors(List<VPBlock> predecessors) => predecessors.AddRange(mPreds);
	public void PrintName(String strBuffer) => strBuffer.Append(mName);

	public int GetNumber(out int end)
	{
		end = mPlan.mNumBlocks;
		return mNumber;
	}

	public int NumSuccessors => mSuccs.Count;
	public int NumPredecessors => mPreds.Count;
	public bool HasPredecessors => !mPreds.IsEmpty;
	public VPBlock SingleSuccessor => (mSuccs.Count == 1) ? mSuccs[0] : null;
	public VPBlock SinglePredecessor => (mPreds.Count == 1) ? mPreds[0] : null;

	public VPBasicBlock EntryBasicBlock
	{
		get
		{
			VPBlock block = this;
			while (block.mKind == .Region)
				block = ((VPRegionBlock)block).mEntry;
			return (VPBasicBlock)block;
		}
	}

	public VPBasicBlock ExitingBasicBlock
	{
		get
		{
			VPBlock block = this;
			while (block.mKind == .Region)
				block = ((VPRegionBlock)block).mExiting;
			return (VPBasicBlock)block;
		}
	}

	/// This block or the innermost region around it that has successors
	public VPBlock EnclosingBlockWithSuccessors => (!mSuccs.IsEmpty || (mParent == null)) ? this : mParent.EnclosingBlockWithSuccessors;
	public VPBlock EnclosingBlockWithPredecessors => (!mPreds.IsEmpty || (mParent == null)) ? this : mParent.EnclosingBlockWithPredecessors;
	public List<VPBlock> HierarchicalSuccessors => EnclosingBlockWithSuccessors.mSuccs;
	public List<VPBlock> HierarchicalPredecessors => EnclosingBlockWithPredecessors.mPreds;
	public VPBlock SingleHierarchicalSuccessor => EnclosingBlockWithSuccessors.SingleSuccessor;
	public VPBlock SingleHierarchicalPredecessor => EnclosingBlockWithPredecessors.SinglePredecessor;

	public void RemovePredecessor(VPBlock block) => mPreds.RemoveAt(mPreds.IndexOf(block));
	public void RemoveSuccessor(VPBlock block) => mSuccs.RemoveAt(mSuccs.IndexOf(block));
	public void ReplacePredecessor(VPBlock from, VPBlock to) => mPreds[mPreds.IndexOf(from)] = to;
	public void ReplaceSuccessor(VPBlock from, VPBlock to) => mSuccs[mSuccs.IndexOf(from)] = to;
	public void SwapPredecessors() => Swap!(mPreds[0], mPreds[1]);
	public void SwapSuccessors() => Swap!(mSuccs[0], mSuccs[1]);
	public int GetIndexForPredecessor(VPBlock block) => mPreds.IndexOf(block);
	public int GetIndexForSuccessor(VPBlock block) => mSuccs.IndexOf(block);

	public void SetTwoSuccessors(VPBlock ifTrue, VPBlock ifFalse)
	{
		Runtime.Assert(mSuccs.IsEmpty);
		mSuccs.Add(ifTrue);
		mSuccs.Add(ifFalse);
	}

	public abstract void Execute(VPTransformState state);
	public abstract InstructionCost Cost(ElementCount count, VPCostContext context);
	public abstract VPBlock Clone();

	// Connecting blocks; upstream has these in VPBlockUtils.

	public static void Connect(VPBlock from, VPBlock to, int predIndex = -1, int succIndex = -1)
	{
		Runtime.Assert(from.mParent == to.mParent);
		if (succIndex < 0)
			from.mSuccs.Add(to);
		else
			from.mSuccs[succIndex] = to;
		if (predIndex < 0)
			to.mPreds.Add(from);
		else
			to.mPreds[predIndex] = from;
	}

	public static void Disconnect(VPBlock from, VPBlock to)
	{
		from.RemoveSuccessor(to);
		to.RemovePredecessor(from);
	}

	public static void TransferSuccessors(VPBlock from, VPBlock to)
	{
		for (let succ in from.mSuccs)
			succ.ReplacePredecessor(from, to);
		Runtime.Assert(to.mSuccs.IsEmpty);
		to.mSuccs.AddRange(from.mSuccs);
		from.mSuccs.Clear();
	}

	public void InsertAfter(VPBlock block)
	{
		mParent = block.mParent;
		TransferSuccessors(block, this);
		Connect(block, this);
	}

	public void InsertBefore(VPBlock block)
	{
		mParent = block.mParent;
		for (let pred in block.mPreds)
		{
			pred.ReplaceSuccessor(block, this);
			mPreds.Add(pred);
		}
		block.mPreds.Clear();
		Connect(this, block);
	}

	public static void InsertTwoBlocksAfter(VPBlock ifTrue, VPBlock ifFalse, VPBlock block)
	{
		block.SetTwoSuccessors(ifTrue, ifFalse);
		ifTrue.mPreds.Add(block);
		ifFalse.mPreds.Add(block);
		ifTrue.mParent = block.mParent;
		ifFalse.mParent = block.mParent;
	}

	/// Puts `to` into the place of `from`.
	public static void Reassociate(VPBlock from, VPBlock to)
	{
		for (let pred in from.mPreds)
			pred.ReplaceSuccessor(from, to);
		for (let succ in from.mSuccs)
			succ.ReplacePredecessor(from, to);
		Runtime.Assert(to.mPreds.IsEmpty && to.mSuccs.IsEmpty);
		to.mPreds.AddRange(from.mPreds);
		to.mSuccs.AddRange(from.mSuccs);
		from.mPreds.Clear();
		from.mSuccs.Clear();
	}

	public static void InsertOnEdge(VPBlock from, VPBlock to, VPBlock block)
	{
		let succIndex = from.GetIndexForSuccessor(to);
		let predIndex = to.GetIndexForPredecessor(from);
		Connect(from, block, -1, succIndex);
		Connect(block, to, predIndex, -1);
	}

	public static bool IsHeader(VPBlock block, VPDominatorTree tree)
	{
		if (!(block is VPBasicBlock))
			return false;
		// In a region the loop has no edge back to its header.
		if (block.mParent != null)
			return !block.mParent.mIsReplicator && !block.HasPredecessors;
		return (block.mPreds.Count == 2) && tree.Dominates(block, block.mPreds[1]);
	}

	/// The header is the second successor of a latch.
	public static bool IsLatch(VPBlock block, VPDominatorTree tree) => (block.mSuccs.Count == 2) && IsHeader(block.mSuccs[1], tree);

	// Traversals. The shallow ones stay on the level of this block, the deep ones go into regions and out of them.

	/// Where a deep traversal goes from here
	List<VPBlock> DeepSuccessors(List<VPBlock> scratch)
	{
		if (let region = this as VPRegionBlock)
		{
			scratch.Add(region.mEntry);
			return scratch;
		}
		VPBlock block = this;
		while ((block != null) && block.mSuccs.IsEmpty)
			block = block.mParent;
		return (block != null) ? block.mSuccs : scratch;
	}

	void Visit<T>(List<T> result, int epoch, bool isDeep, bool isPostOrder) where T : VPBlock
	{
		mVisit = epoch;
		if (!isPostOrder)
		{
			if (let item = this as T)
				result.Add(item);
		}
		for (let succ in isDeep ? DeepSuccessors(scope .()) : mSuccs)
		{
			if (succ.mVisit != epoch)
				succ.Visit<T>(result, epoch, isDeep, isPostOrder);
		}
		if (isPostOrder)
		{
			if (let item = this as T)
				result.Add(item);
		}
	}

	public List<T> DepthFirst<T>(List<T> result) where T : VPBlock
	{
		Visit<T>(result, ++mPlan.mEpoch, false, false);
		return result;
	}

	public List<T> DepthFirstDeep<T>(List<T> result) where T : VPBlock
	{
		Visit<T>(result, ++mPlan.mEpoch, true, false);
		return result;
	}

	public List<T> PostOrder<T>(List<T> result) where T : VPBlock
	{
		Visit<T>(result, ++mPlan.mEpoch, false, true);
		return result;
	}

	public List<T> PostOrderDeep<T>(List<T> result) where T : VPBlock
	{
		Visit<T>(result, ++mPlan.mEpoch, true, true);
		return result;
	}

	public List<T> ReversePostOrder<T>(List<T> result) where T : VPBlock
	{
		PostOrder<T>(result);
		GraphUtils.Reverse(result);
		return result;
	}

	public List<T> ReversePostOrderDeep<T>(List<T> result) where T : VPBlock
	{
		PostOrderDeep<T>(result);
		GraphUtils.Reverse(result);
		return result;
	}
}

class VPBasicBlock : VPBlock
{
	public VPRecipe mFirst;
	public VPRecipe mLast;

	public this(VPlan plan, StringView name, VPBlockKind kind = .Basic) : base(plan, kind, name)
	{
	}

	public ~this()
	{
		for (var recipe = mFirst; recipe != null;)
		{
			let next = recipe.mNext;
			delete recipe;
			recipe = next;
		}
	}

	public bool IsEmpty => mFirst == null;

	public int Count
	{
		get
		{
			int count = 0;
			for (var recipe = mFirst; recipe != null; recipe = recipe.mNext)
				count++;
			return count;
		}
	}

	/// Goes on with the recipe that followed when the body of the loop began, which may thus erase the current one.
	public struct Enumerator : IEnumerator<VPRecipe>
	{
		VPRecipe mNext = null;
		VPRecipe mEnd = null;
		bool mIsReverse;

		public this(VPRecipe first, VPRecipe end, bool isReverse = false)
		{
			mNext = first;
			mEnd = end;
			mIsReverse = isReverse;
		}

		public Self GetEnumerator() => this;

		public Result<VPRecipe> GetNext() mut
		{
			if ((mNext == null) || (mNext == mEnd))
				return .Err;
			let result = mNext;
			mNext = mIsReverse ? result.mPrev : result.mNext;
			return result;
		}
	}

	public Enumerator Recipes => .(mFirst, null);
	public Enumerator ReverseRecipes => .(mLast, null, true);
	public Enumerator Phis => .(mFirst, FirstNonPhi);
	public static Enumerator RecipesFrom(VPRecipe first) => .(first, null);

	/// Null if there is none
	public VPRecipe FirstNonPhi
	{
		get
		{
			var recipe = mFirst;
			while ((recipe != null) && recipe.IsPhi)
				recipe = recipe.mNext;
			return recipe;
		}
	}

	/// At the end for null
	public void Insert(VPRecipe recipe, VPRecipe before)
	{
		Runtime.Assert(recipe.mParent == null);
		recipe.mParent = this;
		recipe.mNext = before;
		recipe.mPrev = (before != null) ? before.mPrev : mLast;
		if (recipe.mPrev != null)
			recipe.mPrev.mNext = recipe;
		else
			mFirst = recipe;
		if (before != null)
			before.mPrev = recipe;
		else
			mLast = recipe;
	}

	public void Append(VPRecipe recipe) => Insert(recipe, null);

	public VPRegionBlock EnclosingLoopRegion => ((mParent != null) && mParent.mIsReplicator) ? mParent.mParent : mParent;
	public bool IsExiting => (mParent != null) && (mParent.ExitingBasicBlock == this);

	/// The branch at the end, or null if there is only one way to go on
	public VPRecipe Terminator =>
		!IsEmpty && ((mSuccs.Count >= 2) || (IsExiting && !mParent.mIsReplicator)) ? mLast : null;

	/// Moves the recipes from the given one to a new block behind this one.
	public VPBasicBlock SplitAt(VPRecipe position)
	{
		let block = mPlan.CreateBasicBlock(scope $"{mName}.split");
		block.InsertAfter(this);
		for (let recipe in RecipesFrom(position))
			recipe.MoveBefore(block, null);
		return block;
	}

	/// The edge back to the header of a region comes from the region itself.
	public VPBasicBlock GetCFGPredecessor(int index)
	{
		if (HasPredecessors)
			return mPreds[index].ExitingBasicBlock;
		return ((index == 0) ? mParent.SinglePredecessor : mParent).ExitingBasicBlock;
	}

	public override VPBlock Clone()
	{
		let copy = mPlan.CreateBasicBlock(mName);
		for (var recipe = mFirst; recipe != null; recipe = recipe.mNext)
			copy.Append(recipe.Clone());
		return copy;
	}

	public override InstructionCost Cost(ElementCount count, VPCostContext context)
	{
		InstructionCost cost = 0;
		for (let recipe in Recipes)
			cost += recipe.Cost(count, context);
		return cost;
	}
}

/// Stands for a block of the function.
class VPIRBasicBlock : VPBasicBlock
{
	public BasicBlock mBlock;

	public this(VPlan plan, BasicBlock block) : base(plan, scope $"ir-bb<{block.Name}>", .IRBasic)
	{
		mBlock = block;
	}

	public override VPBlock Clone()
	{
		let copy = mPlan.CreateEmptyIRBasicBlock(mBlock);
		for (var recipe = mFirst; recipe != null; recipe = recipe.mNext)
			copy.Append(recipe.Clone());
		return copy;
	}
}

/// A single entry, single exit part: the vector loop, or code that is executed for each lane if it is a replicator
class VPRegionBlock : VPBlock
{
	public VPBlock mEntry;
	public VPBlock mExiting;
	public readonly bool mIsReplicator;

	public this(VPlan plan, VPBlock entry, VPBlock exiting, StringView name, bool isReplicator) : base(plan, .Region, name)
	{
		mIsReplicator = isReplicator;
		if (entry != null)
			SetEntry(entry);
		if (exiting != null)
			SetExiting(exiting);
	}

	public void SetEntry(VPBlock block)
	{
		mEntry = block;
		block.mParent = this;
	}

	public void SetExiting(VPBlock block)
	{
		mExiting = block;
		block.mParent = this;
	}

	public VPBasicBlock Preheader => SinglePredecessor.ExitingBasicBlock;

	public VPCanonicalIVPHIRecipe CanonicalIV
	{
		get
		{
			var entry = EntryBasicBlock;
			if (entry.IsEmpty)
				entry = (VPBasicBlock)entry.SingleSuccessor;
			return (VPCanonicalIVPHIRecipe)entry.mFirst;
		}
	}

	public IRType CanonicalIVType => CanonicalIV.ScalarType;

	public override VPBlock Clone()
	{
		VPBlock exiting;
		let entry = VPlan.CloneFrom(mEntry, out exiting);
		let region = mIsReplicator ? mPlan.CreateReplicateRegion(entry, exiting, mName) : mPlan.CreateLoopRegion(mName, entry, exiting);
		for (let block in entry.DepthFirst<VPBlock>(scope .()))
			block.mParent = region;
		return region;
	}

	/// Turns the region of a loop into blocks with an edge from the latch to the header.
	public void DissolveToCFGLoop()
	{
		let header = (VPBasicBlock)mEntry;
		if (let canonical = header.mFirst as VPCanonicalIVPHIRecipe)
		{
			let builder = scope VPBuilder(canonical);
			let phi = builder.CreateScalarPhi(.(scope VPValue[](canonical.StartValue, canonical.BackedgeValue)), canonical.mLocation, "index");
			canonical.ReplaceAllUsesWith(phi);
			canonical.EraseFromParent();
		}
		let preheader = SinglePredecessor;
		let latch = (VPBasicBlock)mExiting;
		Disconnect(preheader, this);
		for (let block in mEntry.DepthFirst<VPBlock>(scope .()))
			block.mParent = mParent;
		Connect(preheader, header);
		TransferSuccessors(this, latch);
		Connect(latch, header);
	}
}

/// A way to vectorize a loop, for one or more numbers of lanes: the code around the loop and in it, as a graph of blocks with recipes.
class VPlan
{
	public VPBasicBlock mEntry;
	public VPIRBasicBlock mScalarHeader;
	public List<VPIRBasicBlock> mExitBlocks = new .() ~ delete _;
	public List<ElementCount> mVFs = new .() ~ delete _;
	/// Empty until the number of parts is fixed
	public List<int> mUFs = new .() ~ delete _;
	public VPValue mTripCount;
	public VPSymbolicValue mBackedgeTakenCount ~ delete _;
	public VPSymbolicValue mVectorTripCount = new .() ~ delete _;
	public VPSymbolicValue mVF = new .() ~ delete _;
	public VPSymbolicValue mVFxUF = new .() ~ delete _;
	Dictionary<Value, VPIRValue> mLiveInMap = new .() ~ delete _;
	public List<VPIRValue> mLiveIns = new .() ~ DeleteContainerAndItems!(_);
	List<VPBlock> mCreatedBlocks = new .() ~ DeleteContainerAndItems!(_);
	public List<VPRecipe> mErased = new .() ~ DeleteContainerAndItems!(_);
	public int mEpoch;
	public int mNumBlocks;

	this()
	{
	}

	public this(Loop loop)
	{
		mEntry = CreateIRBasicBlock(loop.Preheader);
		mScalarHeader = CreateIRBasicBlock(loop.Header);
		let exits = scope List<BasicBlock>();
		loop.GetUniqueExitBlocks(exits);
		for (let exit in exits)
			mExitBlocks.Add(CreateIRBasicBlock(exit));
	}

	public Context Context => mScalarHeader.mBlock.Context;

	/// Null if the region was dissolved
	public VPRegionBlock VectorLoopRegion
	{
		get
		{
			for (let region in mEntry.DepthFirst<VPRegionBlock>(scope .()))
				return region.mIsReplicator ? null : region;
			return null;
		}
	}

	public VPBasicBlock VectorPreheader => (VPBasicBlock)VectorLoopRegion?.SinglePredecessor;
	/// The last successor of the region
	public VPBasicBlock MiddleBlock => (VPBasicBlock)VectorLoopRegion.mSuccs.Back;
	public VPBasicBlock ScalarPreheader => (VPBasicBlock)mScalarHeader.SinglePredecessor;

	public VPIRBasicBlock GetExitBlock(BasicBlock block)
	{
		for (let exit in mExitBlocks)
		{
			if (exit.mBlock == block)
				return exit;
		}
		Runtime.FatalError("no exit block found");
	}

	public bool IsExitBlock(VPBlock block)
	{
		for (let exit in mExitBlocks)
		{
			if (exit == block)
				return true;
		}
		return false;
	}

	public VPValue GetOrCreateBackedgeTakenCount()
	{
		if (mBackedgeTakenCount == null)
			mBackedgeTakenCount = new .();
		return mBackedgeTakenCount;
	}

	public void AddVF(ElementCount count)
	{
		if (!mVFs.Contains(count))
			mVFs.Add(count);
	}

	public void SetVF(ElementCount count)
	{
		mVFs.Clear();
		mVFs.Add(count);
	}

	public bool HasVF(ElementCount count) => mVFs.Contains(count);

	public bool HasScalableVF
	{
		get
		{
			for (let count in mVFs)
			{
				if (count.mScalable)
					return true;
			}
			return false;
		}
	}

	public bool HasScalarVFOnly => (mVFs.Count == 1) && mVFs[0].IsScalar;
	public bool HasUF(int count) => mUFs.IsEmpty || mUFs.Contains(count);
	public int UF => mUFs[0];
	public bool IsUnrolled => mUFs.Count == 1;

	public void SetUF(int count)
	{
		mUFs.Clear();
		mUFs.Add(count);
	}

	public VPIRValue GetOrAddLiveIn(Value value)
	{
		if (let known = GetLiveIn(value))
			return known;
		let result = new VPIRValue(value);
		mLiveInMap[value] = result;
		mLiveIns.Add(result);
		return result;
	}

	public VPIRValue GetLiveIn(Value value)
	{
		if (mLiveInMap.TryGetValue(value, let known))
			return known;
		return null;
	}

	public VPIRValue True => GetOrAddLiveIn(Context.GetInt(Context.Int1Type, 1));
	public VPIRValue False => GetOrAddLiveIn(Context.GetInt(Context.Int1Type, 0));
	public VPIRValue GetConstantInt(IRType type, uint64 value) => GetOrAddLiveIn(Context.GetInt(type, value));
	public VPIRValue GetConstantInt(int width, uint64 value) => GetOrAddLiveIn(Context.GetInt(Context.GetInt(width), value));

	T Own<T>(T block) where T : VPBlock
	{
		mCreatedBlocks.Add(block);
		return block;
	}

	public VPBasicBlock CreateBasicBlock(StringView name) => Own(new VPBasicBlock(this, name));
	public VPRegionBlock CreateLoopRegion(StringView name = default, VPBlock entry = null, VPBlock exiting = null) =>
		Own(new VPRegionBlock(this, entry, exiting, name, false));
	public VPRegionBlock CreateReplicateRegion(VPBlock entry, VPBlock exiting, StringView name = default) =>
		Own(new VPRegionBlock(this, entry, exiting, name, true));
	public VPIRBasicBlock CreateEmptyIRBasicBlock(BasicBlock block) => Own(new VPIRBasicBlock(this, block));

	public VPIRBasicBlock CreateIRBasicBlock(BasicBlock block)
	{
		let result = CreateEmptyIRBasicBlock(block);
		for (let inst in block.Instructions)
		{
			if (inst != block.Terminator)
				result.Append(new VPIRInstruction(inst));
		}
		return result;
	}

	public bool HasEarlyExit
	{
		get
		{
			int count = 0;
			for (let exit in mExitBlocks)
			{
				if (exit.HasPredecessors)
					count++;
			}
			return (count > 1) || ((mExitBlocks.Count == 1) && (mExitBlocks[0].NumPredecessors > 1));
		}
	}

	public bool HasScalarTail => ScalarPreheader.HasPredecessors && (ScalarPreheader.SinglePredecessor != mEntry);

	/// Copies the blocks that can be reached, with operands that still belong to the originals. Returns the new entry.
	public static VPBlock CloneFrom(VPBlock entry, out VPBlock exiting)
	{
		exiting = null;
		let copies = scope Dictionary<VPBlock, VPBlock>();
		let blocks = entry.DepthFirst<VPBlock>(scope .());
		for (let block in blocks)
		{
			let copy = block.Clone();
			copies[block] = copy;
			if ((entry.mParent != null) && block.mSuccs.IsEmpty)
				exiting = copy;
		}
		for (let block in blocks)
		{
			let copy = copies[block];
			for (let pred in block.mPreds)
				copy.mPreds.Add(copies[pred]);
			for (let succ in block.mSuccs)
				copy.mSuccs.Add(copies[succ]);
		}
		return copies[entry];
	}

	static void RemapOperands(VPBlock entry, VPBlock newEntry, Dictionary<VPValue, VPValue> values)
	{
		let blocks = entry.ReversePostOrderDeep<VPBasicBlock>(scope .());
		let newBlocks = newEntry.ReversePostOrderDeep<VPBasicBlock>(scope .());
		for (int i < blocks.Count)
		{
			var copy = newBlocks[i].mFirst;
			for (let recipe in blocks[i].Recipes)
			{
				for (int j < recipe.NumDefinedValues)
					values[recipe.GetDefinedValue(j)] = copy.GetDefinedValue(j);
				copy = copy.mNext;
			}
		}
		for (let block in newBlocks)
		{
			for (let recipe in block.Recipes)
			{
				for (int i < recipe.NumOperands)
					recipe.SetOperand(i, values[recipe.GetOperand(i)]);
			}
		}
	}

	public VPlan Duplicate()
	{
		let numBlocks = mCreatedBlocks.Count;
		let newEntry = (VPBasicBlock)CloneFrom(mEntry, ?);
		VPIRBasicBlock newScalarHeader = null;
		if (mScalarHeader.HasPredecessors)
		{
			for (let block in newEntry.DepthFirst<VPIRBasicBlock>(scope .()))
			{
				if (block.mBlock == mScalarHeader.mBlock)
				{
					newScalarHeader = block;
					break;
				}
			}
		}
		else
			newScalarHeader = CreateIRBasicBlock(mScalarHeader.mBlock);

		let plan = new VPlan();
		plan.mEntry = newEntry;
		plan.mScalarHeader = newScalarHeader;
		let values = scope Dictionary<VPValue, VPValue>();
		for (let value in mLiveIns)
			values[value] = plan.GetOrAddLiveIn(value.mUnderlying);
		values[mVectorTripCount] = plan.mVectorTripCount;
		values[mVF] = plan.mVF;
		values[mVFxUF] = plan.mVFxUF;
		if (mBackedgeTakenCount != null)
			values[mBackedgeTakenCount] = plan.GetOrCreateBackedgeTakenCount();
		if (let value = mTripCount as VPIRValue)
			values[value] = plan.GetOrAddLiveIn(value.mUnderlying);
		RemapOperands(mEntry, newEntry, values);

		plan.mVFs.AddRange(mVFs);
		plan.mUFs.AddRange(mUFs);
		if (mTripCount != null)
			plan.mTripCount = values[mTripCount];
		for (int i = numBlocks; i < mCreatedBlocks.Count; i++)
		{
			let block = mCreatedBlocks[i];
			block.mPlan = plan;
			plan.mCreatedBlocks.Add(block);
			if (block.mSuccs.IsEmpty && (block != newScalarHeader))
			{
				if (let exit = block as VPIRBasicBlock)
					plan.mExitBlocks.Add(exit);
			}
		}
		plan.mNumBlocks = mNumBlocks;
		plan.mEpoch = mEpoch;
		mCreatedBlocks.RemoveRange(numBlocks, mCreatedBlocks.Count - numBlocks);
		return plan;
	}

	public InstructionCost Cost(ElementCount count, VPCostContext context)
	{
		// Only the loop counts, but nothing around it may be impossible.
		let cost = VectorLoopRegion.Cost(count, context);
		if (!cost.IsValid)
			return .Invalid;
		for (let block in mEntry.DepthFirst<VPBasicBlock>(scope .()))
		{
			if (!block.Cost(count, context).IsValid)
				return .Invalid;
		}
		return cost;
	}
}

class VPDominatorTree : GenericDomTree<VPBlock>
{
	public this(VPlan plan) : base(false)
	{
		Recalculate(plan);
	}

	public void Recalculate(VPlan plan)
	{
		// The entry is the root, the others follow in any order.
		let blocks = plan.mEntry.DepthFirst<VPBlock>(scope .());
		Calculate(blocks);
	}

	public bool ProperlyDominates(VPRecipe a, VPRecipe b)
	{
		if (a == b)
			return false;
		if (a.mParent != b.mParent)
			return ProperlyDominates(a.mParent, b.mParent);
		for (var recipe = a.mNext; recipe != null; recipe = recipe.mNext)
		{
			if (recipe == b)
				return true;
		}
		return false;
	}
}
