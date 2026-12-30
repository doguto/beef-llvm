// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/CmpPredicate.h and the predicate functions of CmpInst, ICmpInst and FCmpInst in llvm/lib/IR/Instructions.cpp
using System;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

extension CmpPredicate
{
	public bool IsFP => !IsInt;
	/// oeq, one, ueq and une.
	public bool IsFPEquality => (this == .OEQ) || (this == .ONE) || (this == .UEQ) || (this == .UNE);
	/// False when an operand is NaN. (ord counts as such.)
	public bool IsOrdered => (this >= .OEQ) && (this <= .ORD);
	/// True when an operand is NaN.
	public bool IsUnordered => (this >= .UNO) && (this <= .UNE);
	public bool IsTrueWhenEqual => ConstantFold.IsTrueWhenEqual(this);
	public bool IsFalseWhenEqual
	{
		get
		{
			switch (this)
			{
			case .INE, .IUGT, .IULT, .ISGT, .ISLT, .FFalse, .ONE, .OGT, .OLT: return true;
			default: return false;
			}
		}
	}

	public bool IsGT => (this == .ISGT) || (this == .IUGT);
	public bool IsGE => (this == .ISGE) || (this == .IUGE);
	public bool IsLT => (this == .ISLT) || (this == .IULT);
	public bool IsLE => (this == .ISLE) || (this == .IULE);
	/// Greater or less, without equality.
	public bool IsStrict => IsAnyOf(.IUGT, .IULT, .ISGT, .ISLT) || IsAnyOf(.OGT, .OLT, .UGT, .ULT);
	public bool IsNonStrict => IsAnyOf(.IUGE, .IULE, .ISGE, .ISLE) || IsAnyOf(.OGE, .OLE, .UGE, .ULE);

	[Inline]
	bool IsAnyOf(CmpPredicate a, CmpPredicate b, CmpPredicate c, CmpPredicate d) => (this == a) || (this == b) || (this == c) || (this == d);

	/// Turns < into <= and so on, and the reverse.
	public CmpPredicate FlippedStrictness
	{
		get
		{
			switch (this)
			{
			case .IUGT: return .IUGE;
			case .IUGE: return .IUGT;
			case .IULT: return .IULE;
			case .IULE: return .IULT;
			case .ISGT: return .ISGE;
			case .ISGE: return .ISGT;
			case .ISLT: return .ISLE;
			case .ISLE: return .ISLT;
			case .OGT: return .OGE;
			case .OGE: return .OGT;
			case .OLT: return .OLE;
			case .OLE: return .OLT;
			case .UGT: return .UGE;
			case .UGE: return .UGT;
			case .ULT: return .ULE;
			case .ULE: return .ULT;
			default: return this;
			}
		}
	}

	public CmpPredicate Strict => IsNonStrict ? FlippedStrictness : this;
	public CmpPredicate NonStrict => IsStrict ? FlippedStrictness : this;

	/// Equality stays as it is.
	public CmpPredicate Signed
	{
		get
		{
			switch (this)
			{
			case .IUGT: return .ISGT;
			case .IUGE: return .ISGE;
			case .IULT: return .ISLT;
			case .IULE: return .ISLE;
			default: return this;
			}
		}
	}

	public CmpPredicate Unsigned
	{
		get
		{
			switch (this)
			{
			case .ISGT: return .IUGT;
			case .ISGE: return .IUGE;
			case .ISLT: return .IULT;
			case .ISLE: return .IULE;
			default: return this;
			}
		}
	}

	public CmpPredicate FlippedSignedness => IsSigned ? Unsigned : Signed;
	/// Floating-point predicates are bit sets, where 8 stands for unordered.
	public CmpPredicate Ordered => (.)((int)this & 7);
	public CmpPredicate Unordered => (.)((int)this | 8);
}

/// An integer predicate with the knowledge that both operands have the same sign, or any other predicate.
/// (Upstream calls this CmpPredicate and ours CmpInst::Predicate.)
struct SameSignPredicate
{
	public CmpPredicate mPredicate = .FFalse;
	public bool mSameSign = false;

	public this() { }

	public this(CmpPredicate predicate, bool sameSign = false)
	{
		mPredicate = predicate;
		mSameSign = sameSign;
	}

	public static operator Self(CmpPredicate predicate) => .(predicate);
	public static Self IEQ => .(.IEQ);
	public static Self INE => .(.INE);
	public static Self IUGT => .(.IUGT);
	public static Self IUGE => .(.IUGE);
	public static Self IULT => .(.IULT);
	public static Self IULE => .(.IULE);
	public static Self ISGT => .(.ISGT);
	public static Self ISGE => .(.ISGE);
	public static Self ISLT => .(.ISLT);
	public static Self ISLE => .(.ISLE);
	public static operator CmpPredicate(Self self) => self.mPredicate;
	public static bool operator==(Self a, CmpPredicate b) => a.mPredicate == b;
	public static bool operator!=(Self a, CmpPredicate b) => a.mPredicate != b;

	public bool HasSameSign => mSameSign;
	public CmpPredicate DropSameSign() => mPredicate;
	/// The signed counterpart when samesign allows it.
	public CmpPredicate PreferredSignedPredicate => mSameSign ? mPredicate.Signed : mPredicate;
	public Self Swapped => .(mPredicate.Swapped, mSameSign);
	public Self Inverse => .(mPredicate.Inverse, mSameSign);

	public bool IsInt => mPredicate.IsInt;
	public bool IsSigned => mPredicate.IsSigned;
	public bool IsUnsigned => mPredicate.IsUnsigned;
	public bool IsEquality => mPredicate.IsEquality;
	public bool IsFPEquality => mPredicate.IsFPEquality;
	public bool IsOrdered => mPredicate.IsOrdered;
	public bool IsUnordered => mPredicate.IsUnordered;
	public bool IsTrueWhenEqual => mPredicate.IsTrueWhenEqual;
	public bool IsFalseWhenEqual => mPredicate.IsFalseWhenEqual;
	public bool IsGT => mPredicate.IsGT;
	public bool IsGE => mPredicate.IsGE;
	public bool IsLT => mPredicate.IsLT;
	public bool IsLE => mPredicate.IsLE;
	public bool IsStrict => mPredicate.IsStrict;
	public bool IsNonStrict => mPredicate.IsNonStrict;
	public CmpPredicate FlippedStrictness => mPredicate.FlippedStrictness;
	public CmpPredicate FlippedSignedness => mPredicate.FlippedSignedness;
	public CmpPredicate Strict => mPredicate.Strict;
	public CmpPredicate NonStrict => mPredicate.NonStrict;
	public CmpPredicate Signed => mPredicate.Signed;
	public CmpPredicate Unsigned => mPredicate.Unsigned;
	public CmpPredicate Ordered => mPredicate.Ordered;
	public CmpPredicate Unordered => mPredicate.Unordered;

	/// The predicate that both stand for, using samesign to bridge signed and unsigned ones, or null.
	public static Self? Matching(Self a, Self b)
	{
		if (a.mPredicate == b.mPredicate)
			return (a.mSameSign == b.mSameSign) ? a : Self(a.mPredicate);
		if (!a.IsInt || !b.IsInt)
			return null;
		if (a.mSameSign && (a.mPredicate == b.mPredicate.FlippedSignedness))
			return Self(b.mPredicate);
		if (b.mSameSign && (b.mPredicate == a.mPredicate.FlippedSignedness))
			return Self(a.mPredicate);
		return null;
	}
}

extension CmpInst
{
	/// The predicate with the samesign flag.
	public SameSignPredicate CmpPredicate => .(mPredicate, mFlags.HasFlag(.SameSign));

	/// i1, or a vector of i1 for vectors.
	public static IRType ResultType(IRType operand) => operand.WithScalarType(operand.mContext.Int1Type);

	/// The operands may change places without a change of the predicate.
	public new bool IsCommutative => mPredicate.IsInt ? mPredicate.IsEquality :
		(mPredicate.IsFPEquality || (mPredicate == .FFalse) || (mPredicate == .FTrue) || (mPredicate == .ORD) || (mPredicate == .UNO));

	/// ICmpInst of LLVM is made from a plain predicate, so samesign is not carried over.
	public static CmpInst Create(SameSignPredicate predicate, Value lhs, Value rhs) =>
		new CmpInst(predicate.mPredicate, ResultType(lhs.mType), lhs, rhs);

	public static bool Compare(APInt a, APInt b, CmpPredicate predicate) => ConstantFold.CompareIntegers(predicate, a, b);
	public static bool Compare(APFloat a, APFloat b, CmpPredicate predicate) => ConstantFold.CompareFloats(predicate, a, b);

	/// Exchanges operands and adapts the predicate.
	public void SwapOperands()
	{
		mPredicate = mPredicate.Swapped;
		let left = GetOperand(0);
		SetOperand(0, GetOperand(1));
		SetOperand(1, left);
	}

	/// Whether the first comparison being true makes the second true or false, for the same operands. Null when it does not.
	public static bool? IsImpliedByMatchingCmp(SameSignPredicate a, SameSignPredicate b)
	{
		if (IsImpliedTrue(a, b))
			return true;
		if (IsImpliedTrue(a, b.Inverse))
			return false;
		return null;
	}

	static bool IsImpliedTrue(SameSignPredicate a, SameSignPredicate b)
	{
		// If the predicates match, then we know the first condition implies the second is true.
		if (SameSignPredicate.Matching(a, b).HasValue)
			return true;
		var first = a.mPredicate;
		var second = b.mPredicate;
		if (a.mSameSign && second.IsSigned)
			first = first.FlippedSignedness;
		else if (b.mSameSign && first.IsSigned)
			second = second.FlippedSignedness;
		switch (first)
		{
		case .IEQ: return (second == .IUGE) || (second == .IULE) || (second == .ISGE) || (second == .ISLE);
		case .IUGT: return (second == .INE) || (second == .IUGE);
		case .IULT: return (second == .INE) || (second == .IULE);
		case .ISGT: return (second == .INE) || (second == .ISGE);
		case .ISLT: return (second == .INE) || (second == .ISLE);
		default: return false;
		}
	}
}
