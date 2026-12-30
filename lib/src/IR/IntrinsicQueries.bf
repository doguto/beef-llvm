// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the queries of llvm/include/llvm/IR/IntrinsicInst.h that are not simple class checks
using System;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.IR;

extension IntrinsicID
{
	/// Predicate that compares like an integer minimum or maximum.
	public CmpPredicate MinMaxPredicate
	{
		get
		{
			switch (this)
			{
			case .Smin: return .ISLT;
			case .Umin: return .IULT;
			case .Smax: return .ISGT;
			case .Umax: return .IUGT;
			default: Runtime.FatalError("Invalid intrinsic");
			}
		}
	}

	public bool IsSignedMinMax => (this == .Smin) || (this == .Smax);
	public bool IsMin => (this == .Smin) || (this == .Umin);
	public bool IsMax => (this == .Smax) || (this == .Umax);
	public bool IsIntMinMax => IsMin || IsMax;

	/// The value that makes any other operand irrelevant.
	public APInt GetSaturationPoint(int width)
	{
		switch (this)
		{
		case .Smin: return APInt.SignedMin(width);
		case .Umin: return APInt.Zero(width);
		case .Smax: return APInt.SignedMax(width);
		case .Umax: return APInt.AllOnes(width);
		default: Runtime.FatalError("Invalid intrinsic");
		}
	}

	/// The minimum for a maximum and the other way around.
	public IntrinsicID InverseMinMax
	{
		get
		{
			switch (this)
			{
			case .Umax: return .Umin;
			case .Umin: return .Umax;
			case .Smax: return .Smin;
			case .Smin: return .Smax;
			case .Maximum: return .Minimum;
			case .Minimum: return .Maximum;
			case .Maxnum: return .Minnum;
			case .Minnum: return .Maxnum;
			case .Maximumnum: return .Minimumnum;
			case .Minimumnum: return .Maximumnum;
			default: Runtime.FatalError("Unexpected intrinsic");
			}
		}
	}

	/// The operation of *.with.overflow and *.sat intrinsics.
	public Opcode BinaryOp
	{
		get
		{
			switch (this)
			{
			case .UaddWithOverflow, .SaddWithOverflow, .UaddSat, .SaddSat: return .Add;
			case .UsubWithOverflow, .SsubWithOverflow, .UsubSat, .SsubSat: return .Sub;
			case .UmulWithOverflow, .SmulWithOverflow: return .Mul;
			default: Runtime.FatalError("Invalid intrinsic");
			}
		}
	}

	/// *.with.overflow and *.sat of signed numbers.
	public bool IsSignedOverflow
	{
		get
		{
			switch (this)
			{
			case .SaddWithOverflow, .SsubWithOverflow, .SmulWithOverflow, .SaddSat, .SsubSat: return true;
			default: return false;
			}
		}
	}
}

extension CallBase
{
	StringView MetadataArgument(int index) => (((GetOperand(index) as MetadataAsValue)?.mMetadata as MDString)?.mString) ?? "";

	/// Of constrained floating-point operations; null for those that have none.
	/// The pointer that operand 1 (the base) or 2 of llvm.experimental.gc.relocate stands for, or undef.
	public Value GetRelocated(int operand)
	{
		var token = GetOperand(0);
		if (token.mType.IsToken && (token is UndefValue))
			return token;
		// On the unwind path, the token is the landing pad of the statepoint.
		if (let pad = token as LandingPadInst)
			token = pad.mParent.UniquePredecessor.Terminator;
		let statepoint = (CallBase)token;
		let index = (int)((ConstantInt)GetOperand(operand)).ZExtValue;
		if (statepoint.mBundles != null)
		{
			for (let bundle in statepoint.mBundles)
			{
				if (bundle.mTag == "gc-live")
					return statepoint.GetOperand(bundle.mBegin + index);
			}
		}
		return statepoint.GetOperand(index);
	}

	public RoundingMode? RoundingMode
	{
		get
		{
			switch (MetadataArgument(mNumArgs - 2))
			{
			case "round.dynamic": return .Dynamic;
			case "round.tonearest": return .NearestTiesToEven;
			case "round.tonearestaway": return .NearestTiesToAway;
			case "round.downward": return .TowardNegative;
			case "round.upward": return .TowardPositive;
			case "round.towardzero": return .TowardZero;
			default: return null;
			}
		}
	}

	public ExceptionBehavior? ExceptionBehavior
	{
		get
		{
			switch (MetadataArgument(mNumArgs - 1))
			{
			case "fpexcept.ignore": return .Ignore;
			case "fpexcept.maytrap": return .MayTrap;
			case "fpexcept.strict": return .Strict;
			default: return null;
			}
		}
	}

	/// Of llvm.experimental.constrained.fcmp and fcmps.
	public CmpPredicate ConstrainedPredicate
	{
		get
		{
			let name = MetadataArgument(2);
			for (int i = 0; i < 16; i++)
			{
				if ((name.Length > 0) && (((CmpPredicate)i).Name == name))
					return (.)i;
			}
			Runtime.FatalError("invalid predicate of a constrained comparison");
		}
	}

	/// Raises an exception for quiet NaNs too.
	public bool IsSignalingCompare => IntrinsicID == .ExperimentalConstrainedFcmps;

	/// Violating these attributes is undefined behaviour, not just poison.
	public bool HasUBImplyingAttrs
	{
		get
		{
			for (int i = -1; i < mNumArgs; i++)
			{
				let attributes = (i < 0) ? mAttributes.mRet : mAttributes.GetParam(i);
				if ((attributes != null) && ((attributes.Get(.NoUndef) != null) || (attributes.Get(.Dereferenceable) != null) ||
					(attributes.Get(.DereferenceableOrNull) != null)))
					return true;
			}
			return false;
		}
	}

	public IRFunction Caller => Func;

	/// Marks something for the optimizer and computes nothing.
	public bool IsAssumeLikeIntrinsic
	{
		get
		{
			switch (IntrinsicID)
			{
			case .Assume, .Sideeffect, .Pseudoprobe, .DbgAssign, .DbgDeclare, .DbgValue, .DbgLabel, .InvariantStart, .InvariantEnd, .LifetimeStart,
				.LifetimeEnd, .ExperimentalNoaliasScopeDecl, .Objectsize, .PtrAnnotation, .VarAnnotation:
				return true;
			default:
				return false;
			}
		}
	}

	public CmpPredicate MinMaxPredicate => IntrinsicID.MinMaxPredicate;
	public Opcode IntrinsicBinaryOp => IntrinsicID.BinaryOp;
	public bool IsSignedIntrinsic => IntrinsicID.IsSignedOverflow || IntrinsicID.IsSignedMinMax;
	/// The flag that the operation could have if it does not overflow.
	public InstFlags IntrinsicNoWrapKind => IntrinsicID.IsSignedOverflow ? .NSW : .NUW;
	public Value LHS => GetOperand(0);
	public Value RHS => GetOperand(1);

	/// Bounds of the result, from the call or the function called.
	public ConstantRange? Range
	{
		get
		{
			let own = mAttributes.mRet?.Get(.Range);
			let callee = CalledFunction?.mAttributes.mRet?.Get(.Range);
			if ((own != null) && (callee != null))
				return ConstantRange(own.mBounds[0], own.mBounds[1]).IntersectWith(ConstantRange(callee.mBounds[0], callee.mBounds[1]));
			let attr = own ?? callee;
			if (attr == null)
				return null;
			return ConstantRange(attr.mBounds[0], attr.mBounds[1]);
		}
	}

	public bool IsReturnNonNull
	{
		get
		{
			if (HasRetAttr(.NonNull))
				return true;
			return (RetDereferenceableBytes > 0) && !IRFunction.IsNullPointerDefined(Func, mType.AddressSpace);
		}
	}

	/// The argument is known not to be null.
	public bool ParamHasNonNullAttr(int index, bool allowUndefOrPoison)
	{
		if ((GetParamAttr(index, .NonNull) != null) && (allowUndefOrPoison || (GetParamAttr(index, .NoUndef) != null)))
			return true;
		return (GetParamDereferenceableBytes(index) > 0) && !IRFunction.IsNullPointerDefined(Func, GetOperand(index).mType.AddressSpace);
	}
}

/// Matches calls that llvm.*.with.overflow stands for.
struct WithOverflowPattern : IPattern
{
	CallBase* mCall;

	public this(CallBase* call) { mCall = call; }

	public bool Match(Value value)
	{
		let call = InstCast.AsWithOverflowInst(value);
		if (call == null)
			return false;
		*mCall = call;
		return true;
	}
}

extension PatternMatch
{
	public static WithOverflowPattern m_WithOverflowInst(ref CallBase call) => .(&call);
}

extension InstCast
{
	/// llvm.experimental.guard
	public static bool IsGuard(Value value) => (value as CallBase)?.IntrinsicID == .ExperimentalGuard;

	/// The address that a load or store accesses, or null for other instructions.
	public static Value GetLoadStorePointerOperand(Value value)
	{
		let inst = value as MemoryInst;
		return ((inst != null) && ((inst.mOpcode == .Load) || (inst.mOpcode == .Store))) ? inst.Pointer : null;
	}

	/// The same, and for GEPs the base.
	public static Value GetPointerOperand(Value value) => GetLoadStorePointerOperand(value) ?? AsGEPOperator(value)?.GetOperand(0);
}

extension IRFunction
{
	public bool IsPresplitCoroutine => HasFnAttribute(.PresplitCoroutine);
}
