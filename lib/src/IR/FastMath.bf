// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/{FMF,GEPNoWrapFlags}.h and llvm/include/llvm/ADT/FloatingPointMode.h
using System;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

/// The fast-math part of instruction flags.
struct FastMathFlags
{
	public InstFlags mFlags;

	public this() { mFlags = .None; }
	public this(InstFlags flags) { mFlags = flags & .FastMath; }

	public static Self Fast => .(.FastMath);

	[Inline]
	bool Get(InstFlags flag) => (mFlags & flag) != 0;

	[Inline]
	void Set(InstFlags flag, bool value) mut
	{
		mFlags = value ? (mFlags | flag) : (mFlags & ~flag);
	}

	public bool AllowReassoc { get => Get(.Reassoc); set mut => Set(.Reassoc, value); }
	public bool NoNaNs { get => Get(.NoNaNs); set mut => Set(.NoNaNs, value); }
	public bool NoInfs { get => Get(.NoInfs); set mut => Set(.NoInfs, value); }
	public bool NoSignedZeros { get => Get(.NoSignedZeros); set mut => Set(.NoSignedZeros, value); }
	public bool AllowReciprocal { get => Get(.AllowReciprocal); set mut => Set(.AllowReciprocal, value); }
	public bool AllowContract { get => Get(.AllowContract); set mut => Set(.AllowContract, value); }
	public bool ApproxFunc { get => Get(.ApproxFunc); set mut => Set(.ApproxFunc, value); }
	public bool IsFast { get => mFlags == .FastMath; set mut => Set(.FastMath, value); }
	public bool Any => mFlags != 0;
	public bool None => mFlags == 0;

	public static Self operator|(Self a, Self b) => .(a.mFlags | b.mFlags);
	public static Self operator&(Self a, Self b) => .(a.mFlags & b.mFlags);
	public static bool operator==(Self a, Self b) => a.mFlags == b.mFlags;

	/// Flags that allow a rewrite have to be on both instructions.
	public static Self IntersectRewrite(Self a, Self b) => .(a.mFlags & b.mFlags & (.Reassoc | .AllowReciprocal | .AllowContract | .ApproxFunc));
	/// Flags that state something about values may be on either.
	public static Self UnionValue(Self a, Self b) => .((a.mFlags | b.mFlags) & (.NoNaNs | .NoInfs | .NoSignedZeros));
}

/// The flags of getelementptr. inbounds implies nusw.
struct GEPNoWrapFlags
{
	public InstFlags mFlags;

	const InstFlags cMask = .InBounds | .NUSW | .NUW;

	public this() { mFlags = .None; }
	public this(InstFlags flags)
	{
		mFlags = flags & cMask;
		if (mFlags.HasFlag(.InBounds))
			mFlags |= .NUSW;
	}

	public static Self All() => .(cMask);
	public static Self None() => .(.None);
	public static Self InBounds() => .(.InBounds);
	public static Self NoUnsignedWrap() => .(.NUW);
	public static Self NoUnsignedSignedWrap() => .(.NUSW);

	public bool IsInBounds => mFlags.HasFlag(.InBounds);
	public bool HasNoUnsignedSignedWrap => mFlags.HasFlag(.NUSW);
	public bool HasNoUnsignedWrap => mFlags.HasFlag(.NUW);
	public Self WithoutInBounds() => .(mFlags & ~.InBounds);
	public Self WithoutNoUnsignedSignedWrap() => .(mFlags & .NUW);
	public Self WithoutNoUnsignedWrap() => .(mFlags & ~.NUW);

	/// The flags for gep p, x + y given the flags of gep (gep p, x), y.
	public Self IntersectForOffsetAdd(Self other)
	{
		// Without inbounds, nusw would need x + y not to wrap.
		let result = Self(mFlags & other.mFlags);
		return result.IsInBounds ? result : result.WithoutNoUnsignedSignedWrap();
	}

	/// The flags for gep (gep p, y), x given the flags of gep (gep p, x), y.
	public Self IntersectForReassociate(Self other)
	{
		// inbounds and nusw need nuw as well.
		let result = Self(mFlags & other.mFlags);
		return result.HasNoUnsignedWrap ? result : None();
	}

	public static Self operator|(Self a, Self b) => .(a.mFlags | b.mFlags);
	public static Self operator&(Self a, Self b) => .(a.mFlags & b.mFlags);
	public static bool operator==(Self a, Self b) => a.mFlags == b.mFlags;
	public static operator InstFlags(Self self) => self.mFlags;
}

/// What an operation does with denormal numbers.
enum DenormalModeKind
{
	Invalid = -1,
	IEEE,
	/// Flushed to a zero of the same sign.
	PreserveSign,
	PositiveZero,
	/// Not known at compile time.
	Dynamic
}

struct DenormalMode
{
	public DenormalModeKind mOutput = .Invalid;
	public DenormalModeKind mInput = .Invalid;

	public this() { }

	public this(DenormalModeKind output, DenormalModeKind input)
	{
		mOutput = output;
		mInput = input;
	}

	public static Self Invalid() => .();
	public static Self IEEE() => .(.IEEE, .IEEE);
	public static Self Default() => IEEE();
	public static Self PreserveSign() => .(.PreserveSign, .PreserveSign);
	public static Self PositiveZero() => .(.PositiveZero, .PositiveZero);
	public static Self Dynamic() => .(.Dynamic, .Dynamic);

	public bool IsValid => (mOutput != .Invalid) && (mInput != .Invalid);
	public bool InputsAreZero => (mInput == .PreserveSign) || (mInput == .PositiveZero);
	public bool InputsMayBeZero => InputsAreZero || (mInput == .Dynamic);
	public bool OutputsAreZero => (mOutput == .PreserveSign) || (mOutput == .PositiveZero);
	public static bool operator==(Self a, Self b) => (a.mOutput == b.mOutput) && (a.mInput == b.mInput);
	public static bool operator!=(Self a, Self b) => !(a == b);

	static DenormalModeKind ParseKind(StringView text)
	{
		switch (text)
		{
		case "", "ieee": return .IEEE;
		case "preserve-sign": return .PreserveSign;
		case "positive-zero": return .PositiveZero;
		case "dynamic": return .Dynamic;
		default: return .Invalid;
		}
	}

	/// Reads the attribute "denormal-fp-math". A single part stands for both.
	public static Self Parse(StringView text)
	{
		let comma = text.IndexOf(',');
		if (comma < 0)
			return .(ParseKind(text), ParseKind(text));
		let input = text.Substring(comma + 1);
		let output = ParseKind(text.Substring(0, comma));
		return .(output, input.IsEmpty ? output : ParseKind(input));
	}
}

/// Classes of floating-point values, as in llvm.is.fpclass.
enum FPClassTest : uint32
{
	None = 0,
	SNaN = 1,
	QNaN = 2,
	NegInf = 4,
	NegNormal = 8,
	NegSubnormal = 0x10,
	NegZero = 0x20,
	PosZero = 0x40,
	PosSubnormal = 0x80,
	PosNormal = 0x100,
	PosInf = 0x200,
	NaN = SNaN | QNaN,
	Inf = PosInf | NegInf,
	Normal = PosNormal | NegNormal,
	Subnormal = PosSubnormal | NegSubnormal,
	Zero = PosZero | NegZero,
	PosFinite = PosNormal | PosSubnormal | PosZero,
	NegFinite = NegNormal | NegSubnormal | NegZero,
	Finite = PosFinite | NegFinite,
	Positive = PosFinite | PosInf,
	Negative = NegFinite | NegInf,
	All = NaN | Inf | Finite
}

static class FPClasses
{
	/// The classes of -x for x in the mask. Classes other than NaN are a mirrored list.
	public static FPClassTest Fneg(FPClassTest mask)
	{
		var result = (uint32)(mask & .NaN);
		for (int i = 2; i < 10; i++)
		{
			if (((uint32)mask & ((uint32)1 << i)) != 0)
				result |= (uint32)1 << (11 - i);
		}
		return (.)result;
	}

	/// The classes x may have when fabs(x) is in the mask.
	public static FPClassTest InverseFabs(FPClassTest mask) => (mask & (.NaN | .Positive)) | Fneg(mask & .Positive);

	/// The mask without regard to signs.
	public static FPClassTest UnknownSign(FPClassTest mask) => mask | Fneg(mask);

	/// The class of a constant.
	public static FPClassTest Classify(APFloat value)
	{
		if (value.IsNaN)
			return value.IsSignaling ? .SNaN : .QNaN;
		let isNegative = value.IsNegative;
		if (value.IsInfinity)
			return isNegative ? .NegInf : .PosInf;
		if (value.IsZero)
			return isNegative ? .NegZero : .PosZero;
		if (value.IsDenormal)
			return isNegative ? .NegSubnormal : .PosSubnormal;
		return isNegative ? .NegNormal : .PosNormal;
	}
}

/// How exact constrained operations are about floating-point exceptions.
enum ExceptionBehavior
{
	Ignore,
	MayTrap,
	Strict
}

/// Port of llvm/include/llvm/IR/FPEnv.h
static class FPEnv
{
	public static bool IsDefaultFPEnvironment(ExceptionBehavior exceptions, RoundingMode rounding) => (exceptions == .Ignore) && (rounding == .NearestTiesToEven);
	/// Whether the rounding mode may be the given one when the program runs.
	public static bool CanRoundingModeBe(RoundingMode rounding, RoundingMode asked) => (rounding == asked) || (rounding == .Dynamic);
	public static bool CanIgnoreSNaN(ExceptionBehavior exceptions, FastMathFlags flags) => (exceptions == .Ignore) || flags.NoNaNs;
}
