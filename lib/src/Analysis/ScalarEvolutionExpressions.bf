// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/ScalarEvolutionExpressions.h and the recurrences of llvm/lib/Analysis/ScalarEvolution.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// The kinds of expressions. Their order decides the order of operands in sums and products.
enum SCEVKind : uint8
{
	case Constant, VScale, Truncate, ZeroExtend, SignExtend, Add, Mul, UDiv, AddRec, UMax, SMax, UMin, SMin, SequentialUMin, PtrToInt,
		Unknown, CouldNotCompute;

	public bool IsMinMax => this == .SMax || this == .UMax || this == .SMin || this == .UMin;
}

/// What is known about the arithmetic of an expression.
///
/// Sums and products may have no-unsigned-wrap and no-signed-wrap properties, which are derived from the IR operator.
/// Recurrences may have a no-self-wraparound (NW) property if, in the integer domain, abs(step) * max-iteration(loop) <=
/// unsigned-max(bitwidth): the recurrence never reaches its start value when the step is not zero. NW does not depend on
/// the sign of the step or the start value. Each of NUW and NSW on a recurrence implies NW.
///
/// The flags apply to the entire scope in which the expression is defined: an unknown is at the definition of its value,
/// constants are defined everywhere, a recurrence starts with the header of its loop, and all others are defined at the
/// earliest point where all operands are.
enum SCEVFlags : uint8
{
	AnyWrap = 0,
	NW = 1,
	NUW = 2,
	NSW = 4,
	All = 7
}

/// An analyzed expression in the program. ScalarEvolution makes each expression once, so they are compared by reference.
abstract class SCEV
{
	public SCEVKind mKind;
	public SCEVFlags mFlags;
	/// 1 + the sizes of the operands, saturated: an estimate of the time a traversal without memoization takes.
	public uint16 mSize;
	public IRType mType;
	/// The memory belongs to ScalarEvolution.
	public Span<SCEV> mOperands;

	protected this(SCEVKind kind, IRType type, Span<SCEV> operands)
	{
		mKind = kind;
		mType = type;
		mOperands = operands;
		int size = 1;
		for (let operand in operands)
			size += operand.mSize;
		mSize = (uint16)Math.Min(size, uint16.MaxValue);
	}

	/// The flags that are also in mask.
	[Inline]
	public SCEVFlags GetFlags(SCEVFlags mask) => mFlags & mask;

	[Inline]
	public bool HasFlag(SCEVFlags flag) => mFlags & flag != .AnyWrap;

	public void SetFlags(SCEVFlags flags)
	{
		mFlags |= flags;
		if (mKind == .AddRec && flags & (.NUW | .NSW) != .AnyWrap)
			mFlags |= .NW;
	}

	public bool IsZero
	{
		get
		{
			let constant = this as SCEVConstant;
			return constant != null && constant.mValue.mValue.IsZero;
		}
	}

	public bool IsOne
	{
		get
		{
			let constant = this as SCEVConstant;
			return constant != null && constant.mValue.mValue.IsOne;
		}
	}

	public bool IsAllOnesValue
	{
		get
		{
			let constant = this as SCEVConstant;
			return constant != null && constant.mValue.mValue.IsAllOnes;
		}
	}

	/// Whether this is a product with a negative constant factor.
	public bool IsNonConstantNegative
	{
		get
		{
			let product = this as SCEVMulExpr;
			if (product == null)
				return false;
			let constant = product.mOperands[0] as SCEVConstant;
			return constant != null && constant.mValue.mValue.IsNegative;
		}
	}
}

class SCEVConstant : SCEV
{
	public ConstantInt mValue;

	public this(ConstantInt value) : base(.Constant, value.mType, default) { mValue = value; }
}

class SCEVVScale : SCEV
{
	public this(IRType type) : base(.VScale, type, default) {}
}

abstract class SCEVCastExpr : SCEV
{
	protected this(SCEVKind kind, Span<SCEV> operands, IRType type) : base(kind, type, operands) {}
}

class SCEVPtrToIntExpr : SCEVCastExpr
{
	public this(Span<SCEV> operands, IRType type) : base(.PtrToInt, operands, type) {}
}

abstract class SCEVIntegralCastExpr : SCEVCastExpr
{
	protected this(SCEVKind kind, Span<SCEV> operands, IRType type) : base(kind, operands, type) {}
}

class SCEVTruncateExpr : SCEVIntegralCastExpr
{
	public this(Span<SCEV> operands, IRType type) : base(.Truncate, operands, type) {}
}

class SCEVZeroExtendExpr : SCEVIntegralCastExpr
{
	public this(Span<SCEV> operands, IRType type) : base(.ZeroExtend, operands, type) {}
}

class SCEVSignExtendExpr : SCEVIntegralCastExpr
{
	public this(Span<SCEV> operands, IRType type) : base(.SignExtend, operands, type) {}
}

/// A commutative operation or a recurrence.
abstract class SCEVNAryExpr : SCEV
{
	protected this(SCEVKind kind, IRType type, Span<SCEV> operands) : base(kind, type, operands) {}
}

abstract class SCEVCommutativeExpr : SCEVNAryExpr
{
	protected this(SCEVKind kind, IRType type, Span<SCEV> operands) : base(kind, type, operands) {}
}

/// A sum. At most one operand is a pointer, which makes the sum one.
class SCEVAddExpr : SCEVCommutativeExpr
{
	public this(Span<SCEV> operands) : base(.Add, GetSumType(operands), operands) {}

	static IRType GetSumType(Span<SCEV> operands)
	{
		for (let operand in operands)
		{
			if (operand.mType.IsPointer)
				return operand.mType;
		}
		return operands[0].mType;
	}
}

class SCEVMulExpr : SCEVCommutativeExpr
{
	public this(Span<SCEV> operands) : base(.Mul, operands[0].mType, operands) {}
}

class SCEVUDivExpr : SCEV
{
	/// The dividend may be a pointer in old expressions; the divisor always has the type of the result.
	public this(Span<SCEV> operands) : base(.UDiv, operands[1].mType, operands) {}
}

/// A polynomial recurrence of the loop's iteration number {A,+,B,+,C...}: the value starts with A and grows in each
/// iteration by the value that {B,+,C...} has in it. All operands are invariant in the loop.
class SCEVAddRecExpr : SCEVNAryExpr
{
	public Loop mLoop;

	public this(Span<SCEV> operands, Loop loop) : base(.AddRec, operands[0].mType, operands) { mLoop = loop; }

	public SCEV GetStepRecurrence(ScalarEvolution se)
	{
		if (IsAffine)
			return mOperands[1];
		return se.GetAddRecExpr(scope List<SCEV>()..AddRange(mOperands.Slice(1)), mLoop, .AnyWrap);
	}

	/// Whether the recurrence is A + B * x with B invariant in the loop.
	public bool IsAffine => mOperands.Length == 2;
	public bool IsQuadratic => mOperands.Length == 3;
}

abstract class SCEVMinMaxExpr : SCEVCommutativeExpr
{
	/// The operands must live as long as the allocator.
	public static SCEVMinMaxExpr Create(BumpAllocator alloc, SCEVKind kind, Span<SCEV> operands)
	{
		switch (kind)
		{
		case .SMax: return new:alloc SCEVSMaxExpr(operands);
		case .UMax: return new:alloc SCEVUMaxExpr(operands);
		case .SMin: return new:alloc SCEVSMinExpr(operands);
		case .UMin: return new:alloc SCEVUMinExpr(operands);
		default: Runtime.FatalError("Not a minimum or maximum.");
		}
	}

	protected this(SCEVKind kind, Span<SCEV> operands) : base(kind, operands[0].mType, operands)
	{
		// Min and max never overflow.
		mFlags = .NUW | .NSW;
	}

	public static bool IsMinMaxType(SCEVKind kind) => kind.IsMinMax;

	/// The kind for the opposite operation, as in ~max(~a, ~b) = min(a, b).
	public static SCEVKind Negate(SCEVKind kind)
	{
		switch (kind)
		{
		case .SMax: return .SMin;
		case .SMin: return .SMax;
		case .UMax: return .UMin;
		case .UMin: return .UMax;
		default: Runtime.FatalError("Not a min or max SCEV type!");
		}
	}
}

class SCEVSMaxExpr : SCEVMinMaxExpr
{
	public this(Span<SCEV> operands) : base(.SMax, operands) {}
}

class SCEVUMaxExpr : SCEVMinMaxExpr
{
	public this(Span<SCEV> operands) : base(.UMax, operands) {}
}

class SCEVSMinExpr : SCEVMinMaxExpr
{
	public this(Span<SCEV> operands) : base(.SMin, operands) {}
}

class SCEVUMinExpr : SCEVMinMaxExpr
{
	public this(Span<SCEV> operands) : base(.UMin, operands) {}
}

/// A minimum that evaluates its operands in order until one is saturated, so that later ones may be poison. Not commutative.
abstract class SCEVSequentialMinMaxExpr : SCEVNAryExpr
{
	protected this(SCEVKind kind, Span<SCEV> operands) : base(kind, operands[0].mType, operands)
	{
		mFlags = .NUW | .NSW;
	}

	public static bool IsSequentialMinMaxType(SCEVKind kind) => kind == .SequentialUMin;

	public static SCEVKind GetEquivalentNonSequentialSCEVType(SCEVKind kind)
	{
		if (kind != .SequentialUMin)
			Runtime.FatalError("Not a sequential min/max type.");
		return .UMin;
	}

	public SCEVKind EquivalentNonSequentialSCEVType => GetEquivalentNonSequentialSCEVType(mKind);
}

class SCEVSequentialUMinExpr : SCEVSequentialMinMaxExpr
{
	public this(Span<SCEV> operands) : base(.SequentialUMin, operands) {}
}

/// A value that the analysis knows nothing more about. It follows replacements of the value and is null once the value is erased.
class SCEVUnknown : SCEV
{
	public Value mValue;

	public this(Value value) : base(.Unknown, value.mType, default) { mValue = value; }
}

/// The answer to queries that have none. No other operation is valid on it.
class SCEVCouldNotCompute : SCEV
{
	public this() : base(.CouldNotCompute, null, default) {}
}

/// Calls a method by the kind of an expression.
abstract class SCEVVisitor<R>
{
	protected R Dispatch(SCEV s)
	{
		switch (s.mKind)
		{
		case .Constant: return VisitConstant((SCEVConstant)s);
		case .VScale: return VisitVScale((SCEVVScale)s);
		case .PtrToInt: return VisitPtrToIntExpr((SCEVPtrToIntExpr)s);
		case .Truncate: return VisitTruncateExpr((SCEVTruncateExpr)s);
		case .ZeroExtend: return VisitZeroExtendExpr((SCEVZeroExtendExpr)s);
		case .SignExtend: return VisitSignExtendExpr((SCEVSignExtendExpr)s);
		case .Add: return VisitAddExpr((SCEVAddExpr)s);
		case .Mul: return VisitMulExpr((SCEVMulExpr)s);
		case .UDiv: return VisitUDivExpr((SCEVUDivExpr)s);
		case .AddRec: return VisitAddRecExpr((SCEVAddRecExpr)s);
		case .SMax: return VisitSMaxExpr((SCEVSMaxExpr)s);
		case .UMax: return VisitUMaxExpr((SCEVUMaxExpr)s);
		case .SMin: return VisitSMinExpr((SCEVSMinExpr)s);
		case .UMin: return VisitUMinExpr((SCEVUMinExpr)s);
		case .SequentialUMin: return VisitSequentialUMinExpr((SCEVSequentialUMinExpr)s);
		case .Unknown: return VisitUnknown((SCEVUnknown)s);
		case .CouldNotCompute: return VisitCouldNotCompute((SCEVCouldNotCompute)s);
		}
	}

	public virtual R Visit(SCEV s) => Dispatch(s);

	protected abstract R VisitConstant(SCEVConstant s);
	protected abstract R VisitVScale(SCEVVScale s);
	protected abstract R VisitPtrToIntExpr(SCEVPtrToIntExpr s);
	protected abstract R VisitTruncateExpr(SCEVTruncateExpr s);
	protected abstract R VisitZeroExtendExpr(SCEVZeroExtendExpr s);
	protected abstract R VisitSignExtendExpr(SCEVSignExtendExpr s);
	protected abstract R VisitAddExpr(SCEVAddExpr s);
	protected abstract R VisitMulExpr(SCEVMulExpr s);
	protected abstract R VisitUDivExpr(SCEVUDivExpr s);
	protected abstract R VisitAddRecExpr(SCEVAddRecExpr s);
	protected abstract R VisitSMaxExpr(SCEVSMaxExpr s);
	protected abstract R VisitUMaxExpr(SCEVUMaxExpr s);
	protected abstract R VisitSMinExpr(SCEVSMinExpr s);
	protected abstract R VisitUMinExpr(SCEVUMinExpr s);
	protected abstract R VisitSequentialUMinExpr(SCEVSequentialUMinExpr s);
	protected abstract R VisitUnknown(SCEVUnknown s);
	protected virtual R VisitCouldNotCompute(SCEVCouldNotCompute s) => Runtime.FatalError("Invalid use of SCEVCouldNotCompute!");
}

/// Rewrites an expression. Each result is kept, so that shared parts are rewritten once.
abstract class SCEVRewriteVisitor : SCEVVisitor<SCEV>
{
	protected ScalarEvolution mSE;
	protected Dictionary<SCEV, SCEV> mResults = new .() ~ delete _;

	protected this(ScalarEvolution se) { mSE = se; }

	public override SCEV Visit(SCEV s)
	{
		if (mResults.TryGetValue(s, let known))
			return known;
		let result = Dispatch(s);
		mResults[s] = result;
		return result;
	}

	/// Whether an operand changed.
	protected bool VisitOperands(SCEV s, List<SCEV> operands)
	{
		bool changed = false;
		for (let operand in s.mOperands)
		{
			let result = Visit(operand);
			changed |= result != operand;
			operands.Add(result);
		}
		return changed;
	}

	protected override SCEV VisitConstant(SCEVConstant s) => s;
	protected override SCEV VisitVScale(SCEVVScale s) => s;
	protected override SCEV VisitUnknown(SCEVUnknown s) => s;
	protected override SCEV VisitCouldNotCompute(SCEVCouldNotCompute s) => s;

	protected override SCEV VisitPtrToIntExpr(SCEVPtrToIntExpr s)
	{
		let operand = Visit(s.mOperands[0]);
		return operand == s.mOperands[0] ? s : mSE.GetPtrToIntExpr(operand, s.mType);
	}

	protected override SCEV VisitTruncateExpr(SCEVTruncateExpr s)
	{
		let operand = Visit(s.mOperands[0]);
		return operand == s.mOperands[0] ? s : mSE.GetTruncateExpr(operand, s.mType);
	}

	protected override SCEV VisitZeroExtendExpr(SCEVZeroExtendExpr s)
	{
		let operand = Visit(s.mOperands[0]);
		return operand == s.mOperands[0] ? s : mSE.GetZeroExtendExpr(operand, s.mType);
	}

	protected override SCEV VisitSignExtendExpr(SCEVSignExtendExpr s)
	{
		let operand = Visit(s.mOperands[0]);
		return operand == s.mOperands[0] ? s : mSE.GetSignExtendExpr(operand, s.mType);
	}

	protected override SCEV VisitAddExpr(SCEVAddExpr s)
	{
		let operands = scope List<SCEV>();
		return VisitOperands(s, operands) ? mSE.GetAddExpr(operands) : s;
	}

	protected override SCEV VisitMulExpr(SCEVMulExpr s)
	{
		let operands = scope List<SCEV>();
		return VisitOperands(s, operands) ? mSE.GetMulExpr(operands) : s;
	}

	protected override SCEV VisitUDivExpr(SCEVUDivExpr s)
	{
		let operands = scope List<SCEV>();
		return VisitOperands(s, operands) ? mSE.GetUDivExpr(operands[0], operands[1]) : s;
	}

	protected override SCEV VisitAddRecExpr(SCEVAddRecExpr s)
	{
		let operands = scope List<SCEV>();
		return VisitOperands(s, operands) ? mSE.GetAddRecExpr(operands, s.mLoop, s.mFlags) : s;
	}

	protected override SCEV VisitSMaxExpr(SCEVSMaxExpr s) => VisitMinMax(s);
	protected override SCEV VisitUMaxExpr(SCEVUMaxExpr s) => VisitMinMax(s);
	protected override SCEV VisitSMinExpr(SCEVSMinExpr s) => VisitMinMax(s);
	protected override SCEV VisitUMinExpr(SCEVUMinExpr s) => VisitMinMax(s);

	SCEV VisitMinMax(SCEV s)
	{
		let operands = scope List<SCEV>();
		return VisitOperands(s, operands) ? mSE.GetMinMaxExpr(s.mKind, operands) : s;
	}

	protected override SCEV VisitSequentialUMinExpr(SCEVSequentialUMinExpr s)
	{
		let operands = scope List<SCEV>();
		return VisitOperands(s, operands) ? mSE.GetUMinExpr(operands, true) : s;
	}
}

/// Replaces unknowns by the values they stand for.
class SCEVParameterRewriter : SCEVRewriteVisitor
{
	Dictionary<Value, SCEV> mMap;

	public this(ScalarEvolution se, Dictionary<Value, SCEV> map) : base(se) { mMap = map; }

	public static SCEV Rewrite(SCEV s, ScalarEvolution se, Dictionary<Value, SCEV> map) => scope Self(se, map).Visit(s);

	protected override SCEV VisitUnknown(SCEVUnknown s)
	{
		if (mMap.TryGetValue(s.mValue, let replacement))
			return replacement;
		return s;
	}
}

/// Evaluates the recurrences of loops at the iteration given for each.
class SCEVLoopAddRecRewriter : SCEVRewriteVisitor
{
	Dictionary<Loop, SCEV> mMap;

	public this(ScalarEvolution se, Dictionary<Loop, SCEV> map) : base(se) { mMap = map; }

	public static SCEV Rewrite(SCEV s, Dictionary<Loop, SCEV> map, ScalarEvolution se) => scope Self(se, map).Visit(s);

	protected override SCEV VisitAddRecExpr(SCEVAddRecExpr s)
	{
		let operands = scope List<SCEV>();
		VisitOperands(s, operands);
		if (mMap.TryGetValue(s.mLoop, let iteration))
			return SCEVAddRecExpr.EvaluateAtIteration(operands, iteration, mSE);
		return mSE.GetAddRecExpr(operands, s.mLoop, s.mFlags);
	}
}

static class SCEVTraversal
{
	/// Visits each expression in the tree of root once. follow says whether to go on to the operands, isDone ends the visit.
	public static void VisitAll<TFollow, TDone>(SCEV root, TFollow follow, TDone isDone)
		where TFollow : delegate bool(SCEV s) where TDone : delegate bool()
	{
		if (!follow(root) || isDone())
			return;
		let work = scope List<SCEV>()..Add(root);
		let visited = scope HashSet<SCEV>()..Add(root);
		while (!work.IsEmpty)
		{
			for (let operand in work.PopBack().mOperands)
			{
				if (visited.Add(operand) && follow(operand))
					work.Add(operand);
				if (isDone())
					return;
			}
		}
	}

	/// Whether predicate holds for a node of the tree.
	public static bool Contains<TPredicate>(SCEV root, TPredicate predicate) where TPredicate : delegate bool(SCEV s)
	{
		if (predicate(root))
			return true;
		if (root.mOperands.IsEmpty)
			return false;
		let work = scope List<SCEV>()..Add(root);
		let visited = scope HashSet<SCEV>()..Add(root);
		while (!work.IsEmpty)
		{
			for (let operand in work.PopBack().mOperands)
			{
				if (!visited.Add(operand))
					continue;
				if (predicate(operand))
					return true;
				if (!operand.mOperands.IsEmpty)
					work.Add(operand);
			}
		}
		return false;
	}
}

extension SCEVAddRecExpr
{
	/// Return the value of this chain of recurrences at the specified iteration
	/// number.  We can evaluate this recurrence by multiplying each element in the
	/// chain by the binomial coefficient corresponding to it.  In other words, we
	/// can evaluate {A,+,B,+,C,+,D} as:
	///
	///   A*BC(It, 0) + B*BC(It, 1) + C*BC(It, 2) + D*BC(It, 3)
	///
	/// where BC(It, k) stands for binomial coefficient.
	public SCEV EvaluateAtIteration(SCEV it, ScalarEvolution se)
	{
		return SCEVAddRecExpr.EvaluateAtIteration(this.mOperands, it, se);
	}

	/// Return the value of this chain of recurrences at the specified iteration
	/// number. Takes an explicit list of operands to represent an AddRec.
	public static SCEV EvaluateAtIteration(Span<SCEV> operands, SCEV it, ScalarEvolution se)
	{
		var result = operands[0];
		for (int i = 1, int e = operands.Length; i != e; i++)
		{
			// The computation is correct in the face of overflow provided that the
			// multiplication is performed _after_ the evaluation of the binomial
			// coefficient.
			let coeff = ScalarEvolution.BinomialCoefficient(it, i, se, result.mType);
			if (coeff is SCEVCouldNotCompute)
				return coeff;

			result = se.GetAddExpr(result, se.GetMulExpr(operands[i], coeff));
		}
		return result;
	}

	/// Return the number of iterations of this loop that produce
	/// values in the specified constant range.  Another way of
	/// looking at this is that it returns the first iteration number
	/// where the value is not in the condition, thus computing the
	/// exit count.  If the iteration count can't be computed, an
	/// instance of SCEVCouldNotCompute is returned.
	public SCEV GetNumIterationsInRange(ConstantRange range, ScalarEvolution se)
	{
		if (range.IsFullSet)
		{
			// Infinite loop.
			return se.CouldNotCompute;
		}

		// If the start is a non-zero constant, shift the range to simplify things.
		if (let sc = this.mOperands[0] as SCEVConstant)
		{
			if (!sc.mValue.mValue.IsZero)
			{
				let operands = scope List<SCEV>()..AddRange(this.mOperands);
				operands[0] = se.GetZero(sc.mType);
				let shifted = se.GetAddRecExpr(operands, this.mLoop, this.GetFlags(.NW));
				if (let shiftedAddRec = shifted as SCEVAddRecExpr)
					return shiftedAddRec.GetNumIterationsInRange(range.Subtract(sc.mValue.mValue), se);
				// This is strange and shouldn't happen.
				return se.CouldNotCompute;
			}
		}

		// The only time we can solve this is when we have all constant indices.
		// Otherwise, we cannot determine the overflow conditions.
		if (Algorithms.AnyOf(this.mOperands, scope (op) => !(op is SCEVConstant)))
			return se.CouldNotCompute;

		// Okay at this point we know that all elements of the chrec are constants and
		// that the start element is zero.
		// First check to see if the range contains zero.  If not, the first
		// iteration exits.
		int bitWidth = (int)se.GetTypeSizeInBits(this.mType);
		if (!range.Contains(APInt(bitWidth, 0)))
			return se.GetZero(this.mType);

		if (IsAffine)
		{
			// If this is an affine expression then we have this situation:
			//   Solve {0,+,A} in Range  ===  Ax in Range
			// We know that zero is in the range.  If A is positive then we know that
			// the upper value of the range must be the first possible exit value.
			// If A is negative then the lower of the range is the last possible loop
			// value.  Also note that we already checked for a full range.
			let a = ((SCEVConstant)this.mOperands[1]).mValue.mValue;
			let end = a.SGe(1) ? range.Upper - APInt(range.Upper.Width, 1) : range.Lower;

			// The exit value should be (End+A)/A.
			let exitVal = (end + a).UDiv(a);
			let exitValue = ConstantInt.Get(se.Context, exitVal);

			// Evaluate at the exit value.  If we really did fall out of the valid
			// range, then we computed our trip count, otherwise wrap around or other
			// things must have happened.
			let val = ScalarEvolution.EvaluateConstantChrecAtConstant(this, exitValue, se);
			if (range.Contains(val.mValue))
				return se.CouldNotCompute;

			// Something strange happened
			// Ensure that the previous value is in the range.
			return se.GetConstant(exitValue);
		}

		if (IsQuadratic)
		{
			if (let s = ScalarEvolution.SolveQuadraticAddRecRange(this, range, se))
				return se.GetConstant(s);
		}

		return se.CouldNotCompute;
	}

	/// Return an expression representing the value of this expression
	/// one iteration of the loop ahead.
	public SCEVAddRecExpr GetPostIncExpr(ScalarEvolution se)
	{
		// There is a temptation to just call getAddExpr(this, getStepRecurrence(SE)),
		// but in this case we cannot guarantee that the value returned will be an
		// AddRec because SCEV does not have a fixed point where it stops
		// simplification: it is legal to return ({rec1} + {rec2}). For example, it
		// may happen if we reach arithmetic depth limit while simplifying. So we
		// construct the returned value explicitly.
		let ops = scope List<SCEV>();
		// If this is {A,+,B,+,C,...,+,N}, then its step is {B,+,C,+,...,+,N}, and
		// (this + Step) is {A+B,+,B+C,+...,+,N}.
		for (int i = 0, int e = this.mOperands.Length - 1; i < e; i++)
			ops.Add(se.GetAddExpr(this.mOperands[i], this.mOperands[i + 1]));
		// We know that the last operand is not a constant zero (otherwise it would
		// have been popped out earlier). This guarantees us that if the result has
		// the same last operand, then it will also not be popped out, meaning that
		// the returned value will be an AddRec.
		let last = this.mOperands[this.mOperands.Length - 1];
		ops.Add(last);
		return (SCEVAddRecExpr)se.GetAddRecExpr(ops, this.mLoop, .AnyWrap);
	}
}
