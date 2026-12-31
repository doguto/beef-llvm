// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of further parts of llvm/lib/IR/{Instruction,Instructions,Constants,Metadata,Dominators}.cpp and llvm/include/llvm/IR/IntrinsicInst.h
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

extension BasicBlockEdge : IHashable
{
	public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mStart) &* 31 &+ (int)Internal.UnsafeCastToPtr(mEnd);
	public static bool operator==(Self a, Self b) => (a.mStart == b.mStart) && (a.mEnd == b.mEnd);
}

extension DominatorTree
{
	/// Whether the end of the block dominates a use.
	public bool Dominates(BasicBlock block, Use* use)
	{
		if (let phi = use.mUser as PHINode)
			return Dominates(block, phi.GetIncomingBlock(use));
		return ProperlyDominates(block, ((Instruction)use.mUser).mParent);
	}

	public bool Dominates(BasicBlockEdge a, BasicBlockEdge b) => (a == b) || Dominates(a, b.mStart);
}

extension Algorithms
{
	/// The range without its first element.
	public static PhiValueEnumerator DropBegin(PhiValueEnumerator range)
	{
		var range;
		range.GetNext().IgnoreError();
		return range;
	}

	public static OperandEnumerator DropBegin(OperandEnumerator range)
	{
		var range;
		range.GetNext().IgnoreError();
		return range;
	}

	public static Span<T> DropBegin<T>(List<T> range) => ((Span<T>)range).Slice(1);

	public static int CountIf(OperandEnumerator values, delegate bool(Value) condition)
	{
		int count = 0;
		for (let value in values)
		{
			if (condition(value))
				count++;
		}
		return count;
	}
}

extension InstCast
{
	/// llvm.ucmp or llvm.scmp.
	public static CallBase AsCmpIntrinsic(Value value)
	{
		let id = (value as CallBase)?.IntrinsicID ?? .None;
		return ((id == .Ucmp) || (id == .Scmp)) ? (CallBase)value : null;
	}
	public static bool IsCmpIntrinsic(Value value) => AsCmpIntrinsic(value) != null;

	/// Also atomic variants of memory intrinsics.
	public static CallBase AsAnyMemSetInst(Value value)
	{
		let id = (value as CallBase)?.IntrinsicID ?? .None;
		return ((id == .Memset) || (id == .MemsetInline) || (id == .MemsetElementUnorderedAtomic)) ? (CallBase)value : null;
	}

	public static CallBase AsAnyMemMoveInst(Value value)
	{
		let id = (value as CallBase)?.IntrinsicID ?? .None;
		return ((id == .Memmove) || (id == .MemmoveElementUnorderedAtomic)) ? (CallBase)value : null;
	}

	public static CallBase AsAnyMemTransferInst(Value value)
	{
		let id = (value as CallBase)?.IntrinsicID ?? .None;
		return ((AsAnyMemMoveInst(value) != null) || (id == .Memcpy) || (id == .MemcpyInline) || (id == .MemcpyElementUnorderedAtomic)) ?
			(CallBase)value : null;
	}

	/// This is one of the element.unordered.atomic intrinsics.
	public static bool IsAtomicMemIntrinsic(CallBase call) => (call.IntrinsicID == .MemcpyElementUnorderedAtomic) ||
		(call.IntrinsicID == .MemmoveElementUnorderedAtomic) || (call.IntrinsicID == .MemsetElementUnorderedAtomic);

	public static CallBase AsAnyMemIntrinsic(Value value) => AsAnyMemTransferInst(value) ?? AsAnyMemSetInst(value);
}

extension CallBase
{
	/// The predicates that llvm.ucmp and llvm.scmp stand for.
	public CmpPredicate LTPredicate => (IntrinsicID == .Scmp) ? .ISLT : .IULT;
	public CmpPredicate GTPredicate => (IntrinsicID == .Scmp) ? .ISGT : .IUGT;

	/// The memory of the argument goes with the call.
	public bool IsInAllocaArgument(int index) => ParamHasAttr(index, .InAlloca);
	/// The callee keeps nothing of this operand.
	public bool DoesNotCapture(int index) => GetCaptureInfo(index) == 0;

	/// Gives a new call without bundles those of another one, whose arguments have the same count.
	public void CopyOperandBundles(CallBase from)
	{
		if (from.mBundles == null)
			return;
		for (let bundle in from.mBundles)
		{
			let inputs = scope List<Value>();
			for (int i < bundle.mCount)
				inputs.Add(from.GetOperand(bundle.mBegin + i));
			AddBundle(bundle.mTag, inputs);
		}
	}

	public int NumOperandBundles => mBundles?.Count ?? 0;
	public OperandBundle GetOperandBundleAt(int index) => mBundles[index];
	public OperandBundle? GetOperandBundle(StringView tag)
	{
		let index = FindBundle(tag);
		return (index >= 0) ? mBundles[index] : null;
	}
	public Value GetBundleInput(OperandBundle bundle, int index) => GetOperand(bundle.mBegin + index);

	/// Whether the constant is what signing its pointer with the key and discriminator results in.
	public static bool IsPtrAuthCompatible(ConstantPtrAuth value, Value key, Value discriminator, DataLayout layout)
	{
		// This function may only be validly called to analyze a ptrauth operation
		// with no deactivation symbol, so if we have one it isn't compatible.
		if ((value.NumOperands > 4) && !((Constant)value.GetOperand(4)).IsNullValue)
			return false;
		if (value.GetOperand(1) != key)
			return false;

		// The discriminator is an integer, an address, or a blend of both.
		let integer = (Constant)value.GetOperand(2);
		let address = (Constant)value.GetOperand(3);
		if (address.IsNullValue)
			return integer == discriminator;

		var other = discriminator;
		if (!integer.IsNullValue)
		{
			let blend = discriminator as CallBase;
			if ((blend == null) || (blend.IntrinsicID != .PtrauthBlend) || (blend.GetOperand(1) != integer))
				return false;
			other = blend.GetOperand(0);
		}
		if (let cast_ = InstCast.AsPtrToIntOperator(other))
			other = cast_.GetOperand(0);
		if (address.mType != other.mType)
			return false;
		if (address == other)
			return true;

		// Finally, they may be equivalent base+offset expressions.
		var offset1 = APInt(layout.IndexBits(address.mType.AddressSpace), 0);
		var offset2 = APInt(layout.IndexBits(other.mType.AddressSpace), 0);
		return (address.StripAndAccumulateConstantOffsets(layout, ref offset1, true) == other.StripAndAccumulateConstantOffsets(layout, ref offset2, true)) &&
			(offset1 == offset2);
	}

	/// A call of something else with the same opcode, destinations, tail kind and calling convention. Not in a block.
	public CallBase CreateLike(IRType functionType, Value callee, Span<Value> args)
	{
		let copy = new CallBase(mOpcode, functionType, callee, args);
		if (NumSuccessors > 0)
		{
			let blocks = scope List<Value>();
			for (int i < NumSuccessors)
				blocks.Add(GetSuccessor(i));
			copy.AddDestinations(params blocks);
		}
		copy.mCallingConv = mCallingConv;
		copy.mTailKind = mTailKind;
		return copy;
	}

	/// The same call without operand bundles and metadata, except its debug location. Not in a block.
	public CallBase CloneWithoutBundles()
	{
		let args = scope List<Value>();
		for (int i < mNumArgs)
			args.Add(GetOperand(i));
		let copy = CreateLike(mFunctionType, Callee, args);
		copy.mFlags = mFlags;
		copy.mAttributes.CopyFrom(mAttributes);
		copy.DebugLoc = DebugLoc;
		return copy;
	}

	/// Adds the bundles of another call.
	public void CopyBundles(CallBase from)
	{
		if (from.mBundles == null)
			return;
		for (let bundle in from.mBundles)
		{
			let inputs = scope List<Value>();
			for (int i < bundle.mCount)
				inputs.Add(from.GetOperand(bundle.mBegin + i));
			AddBundle(bundle.mTag, inputs);
		}
	}

	/// The same without the bundles that have the tag.
	public CallBase CloneWithoutBundle(StringView tag)
	{
		let copy = CloneWithoutBundles();
		for (let bundle in mBundles)
		{
			if (bundle.mTag == tag)
				continue;
			let inputs = scope List<Value>();
			for (int i < bundle.mCount)
				inputs.Add(GetOperand(bundle.mBegin + i));
			copy.AddBundle(bundle.mTag, inputs);
		}
		return copy;
	}

	public bool OnlyAccessesInaccessibleMemory => (MemoryEffects & 0xFFF & ~(uint64)0xC) == 0;

	public void SetAttributes(AttributeList list) => mAttributes.CopyFrom(list);
}

extension Instruction
{
	/// Some operand has no other user.
	public bool IsOnlyUserOfAnyOperand
	{
		get
		{
			for (let operand in Operands)
			{
				if (operand.HasOneUser)
					return true;
			}
			return false;
		}
	}

	public void ApplyMergedLocation(MDNode a, MDNode b) { DebugLoc = DebugInfo.GetMergedLocation(a, b); }
}

extension MDNode
{
	/// The !fpmath node with the higher demands on accuracy.
	public static MDNode MostGenericFPMath(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		let first = ((ConstantFP)((ValueAsMetadata)a.mOperands[0]).mValue).mValue;
		let second = ((ConstantFP)((ValueAsMetadata)b.mOperands[0]).mValue).mValue;
		return (first < second) ? a : b;
	}
}

extension ConstantExpr
{
	/// The logarithm of a power of 2, or of a vector of such, or null.
	public static Constant ExactLogBase2(Constant value)
	{
		let type = value.mType;
		APInt bits = default;
		if (PatternMatch.Match(value, PatternMatch.m_APInt(ref bits)) && bits.IsPowerOf2)
			return ConstantInt.Get(type, (uint64)bits.LogBase2);

		// FIXME: We can extract pow of 2 of splat constant for scalable vectors.
		if (!type.IsFixedVector)
			return null;
		let elements = scope List<Constant>();
		for (int i < (int)type.NumElements)
		{
			let element = value.GetAggregateElement(i);
			if (element == null)
				return null;
			// Note that log2(iN undef) is *NOT* iN undef, because log2(iN undef) u< N.
			if (element is UndefValue)
			{
				elements.Add(Constant.NullValue(type.ScalarType));
				continue;
			}
			if (!PatternMatch.Match(element, PatternMatch.m_APInt(ref bits)) || !bits.IsPowerOf2)
				return null;
			elements.Add(ConstantInt.Get(type.ScalarType, (uint64)bits.LogBase2));
		}
		return ConstantAggregate.Get(elements);
	}
}

extension IRFunction
{
	AttributeSet With(AttributeSet set, IRAttribute attr)
	{
		let builder = scope AttrBuilder();
		builder.AddAll(set);
		builder.Remove(attr.mKind);
		builder.Add(attr);
		return builder.Build(mModule.mContext);
	}

	public void AddFnAttr(AttrKind kind, uint64 value = 0) { mAttributes.mFn = With(mAttributes.mFn, new .(kind, value)); }
	public void AddFnAttr(StringView key, StringView value)
	{
		let builder = scope AttrBuilder();
		builder.AddAll(mAttributes.mFn);
		builder.Add(new .(key, value));
		mAttributes.mFn = builder.Build(mModule.mContext);
	}
	public void AddRetAttr(AttrKind kind, uint64 value = 0) { mAttributes.mRet = With(mAttributes.mRet, new .(kind, value)); }
	public void AddRangeRetAttr(ConstantRange range) { mAttributes.mRet = With(mAttributes.mRet, .MakeRange(ReturnType.ScalarType, range)); }
	public void AddParamAttr(int index, AttrKind kind, uint64 value = 0) =>
		mAttributes.SetParam(index, With(mAttributes.GetParam(index), new .(kind, value)));
}
