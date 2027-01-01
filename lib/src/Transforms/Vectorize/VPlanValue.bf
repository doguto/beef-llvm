// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VPlanValue.h and the flag classes of llvm/lib/Transforms/Vectorize/VPlan.h
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Vectorize;

/// The opcodes of instructions, followed by the ones that exist only in plans.
enum VPOpcode
{
	case Ret, Br, Switch, IndirectBr, Invoke, Resume, Unreachable, CleanupRet, CatchRet, CatchSwitch, CallBr;
	case FNeg;
	case Add, FAdd, Sub, FSub, Mul, FMul, UDiv, SDiv, FDiv, URem, SRem, FRem, Shl, LShr, AShr, And, Or, Xor;
	case Alloca, Load, Store, GetElementPtr, Fence, AtomicCmpXchg, AtomicRMW;
	case Trunc, ZExt, SExt, FPToUI, FPToSI, UIToFP, SIToFP, FPTrunc, FPExt, PtrToInt, PtrToAddr, IntToPtr, BitCast, AddrSpaceCast;
	case CleanupPad, CatchPad;
	case ICmp, FCmp, PHI, Call, Select, VAArg, ExtractElement, InsertElement, ShuffleVector, ExtractValue, InsertValue, LandingPad, Freeze;

	/// Combines the previous and current values of a fixed order recurrence.
	case FirstOrderRecurrenceSplice, Not;
	/// Lanes are on while the first operand plus their index is below the second one.
	case ActiveLaneMask, ExplicitVectorLength, CalculateTripCountMinusVF, CanonicalIVIncrementForPart;
	case BranchOnCount, BranchOnCond;
	/// The first condition leads to the first successor, the second to the second; otherwise the third is next.
	case BranchOnTwoConds;
	case Broadcast, BuildStructVector, BuildVector, Unpack;
	case ComputeAnyOfResult, ComputeFindIVResult, ComputeReductionResult;
	case ExtractLastPart, ExtractLastLane, ExtractPenultimateElement;
	case LogicalAnd, PtrAdd, WidePtrAdd;
	case AnyOf, FirstActiveLane, LastActiveLane, Reverse;
	case WideIVStep, ReductionStartVector, StepVector, ExtractLane, ResumeForEpilogue, VScale;
	case None;

	public static Self Of(Opcode opcode) => (.)(int)opcode;
	public bool IsIR => this <= .Freeze;
	public Opcode IR => (.)(int)this;
	public bool IsBinaryOp => (this >= .Add) && (this <= .Xor);
	public bool IsCast => (this >= .Trunc) && (this <= .AddrSpaceCast);
	public bool IsUnaryOp => this == .FNeg;
}

/// The order matters: phi recipes are at the end, and the ones of loop headers after them.
enum VPKind : uint8
{
	IRValue,
	Symbolic,
	/// Of a recipe that defines more than one
	Member,
	BranchOnMask,
	DerivedIV,
	ExpandSCEV,
	Expression,
	IRInstruction,
	Instruction,
	Interleave,
	Reduction,
	Replicate,
	ScalarIVSteps,
	VectorPointer,
	VectorEndPointer,
	WidenCall,
	WidenCanonicalIV,
	WidenCast,
	WidenGEP,
	WidenIntrinsic,
	WidenLoad,
	WidenStore,
	Widen,
	Blend,
	WidenPHI,
	PredInstPHI,
	CanonicalIVPHI,
	ActiveLaneMaskPHI,
	FirstOrderRecurrencePHI,
	WidenIntOrFpInduction,
	WidenPointerInduction,
	ReductionPHI
}

/// A class of its own, as the compiler gets the size of recipes wrong if their base class has a field of a generic type with them.
class VPUserList : List<VPRecipe>
{
}

/// What a plan computes with: an IR value from outside the loop, a number that is known later, or the result of a recipe.
class VPValue
{
	public readonly VPKind mKind;
	/// In the order of the uses; a recipe that uses the value twice is here twice.
	public VPUserList mUsers = new .() ~ delete _;
	/// The value of the original loop it stands for, if any
	public Value mUnderlying;

	public this(VPKind kind, Value underlying = null)
	{
		mKind = kind;
		mUnderlying = underlying;
	}

	public virtual VPRecipe DefiningRecipe => null;
	/// Not defined by a recipe
	public bool IsLiveIn => mKind <= .Symbolic;
	public Value LiveInIRValue => ((VPIRValue)this).mUnderlying;
	public int NumUsers => mUsers.Count;
	public bool HasOneUse => mUsers.Count == 1;
	public VPRecipe SingleUser => HasOneUse ? mUsers[0] : null;

	public bool HasMoreThanOneUniqueUser
	{
		get
		{
			for (let user in mUsers)
			{
				if (user != mUsers[0])
					return true;
			}
			return false;
		}
	}

	public void RemoveUser(VPRecipe user)
	{
		let index = mUsers.IndexOf(user);
		if (index >= 0)
			mUsers.RemoveAt(index);
	}

	public void SetUnderlying(Value value)
	{
		Runtime.Assert(mUnderlying == null);
		mUnderlying = value;
	}

	public void ReplaceAllUsesWith(VPValue value)
	{
		if (value == this)
			return;
		while (!mUsers.IsEmpty)
		{
			let user = mUsers[0];
			for (int i < user.NumOperands)
			{
				if (user.GetOperand(i) == this)
					user.SetOperand(i, value);
			}
		}
	}

	public void ReplaceUsesWithIf(VPValue value, delegate bool(VPRecipe user, int index) shouldReplace)
	{
		if (value == this)
			return;
		for (int i = 0; i < mUsers.Count;)
		{
			let user = mUsers[i];
			bool isRemoved = false;
			for (int j < user.NumOperands)
			{
				if ((user.GetOperand(j) != this) || !shouldReplace(user, j))
					continue;
				isRemoved = true;
				user.SetOperand(j, value);
			}
			// The next user has moved here if this one is gone.
			if (!isRemoved)
				i++;
		}
	}

	public bool IsDefinedOutsideLoopRegions
	{
		get
		{
			let recipe = DefiningRecipe;
			return (recipe == null) || ((recipe.mParent.mPlan.VectorLoopRegion != null) && (recipe.mParent.EnclosingLoopRegion == null));
		}
	}

	// Patterns. MatchOp looks at all recipes that compute one instruction per lane, MatchInst only at VPInstruction.

	public bool IsInst(VPOpcode opcode) => (DefiningRecipe?.mKind == .Instruction) && (DefiningRecipe.mOpcode == opcode);

	/// Without the mask of a predicated recipe, whose number of operands is never right
	public bool IsOp(VPOpcode opcode, int numOperands)
	{
		let recipe = DefiningRecipe;
		if ((recipe == null) || (recipe.mOpcode != opcode) || (recipe.NumOperands != numOperands))
			return false;
		switch (recipe.mKind)
		{
		case .Widen, .Replicate, .WidenCast, .Instruction: return true;
		default: return false;
		}
	}

	public bool MatchInst(VPOpcode opcode, out VPValue a)
	{
		a = null;
		if (!IsInst(opcode) || (DefiningRecipe.NumOperands != 1))
			return false;
		a = DefiningRecipe.GetOperand(0);
		return true;
	}

	public bool MatchInst(VPOpcode opcode, out VPValue a, out VPValue b)
	{
		a = null;
		b = null;
		if (!IsInst(opcode) || (DefiningRecipe.NumOperands != 2))
			return false;
		a = DefiningRecipe.GetOperand(0);
		b = DefiningRecipe.GetOperand(1);
		return true;
	}

	public bool MatchInst(VPOpcode opcode, out VPValue a, out VPValue b, out VPValue c)
	{
		a = null;
		b = null;
		c = null;
		if (!IsInst(opcode) || (DefiningRecipe.NumOperands != 3))
			return false;
		a = DefiningRecipe.GetOperand(0);
		b = DefiningRecipe.GetOperand(1);
		c = DefiningRecipe.GetOperand(2);
		return true;
	}

	public bool MatchOp(VPOpcode opcode, out VPValue a)
	{
		a = null;
		if (!IsOp(opcode, 1))
			return false;
		a = DefiningRecipe.GetOperand(0);
		return true;
	}

	public bool MatchOp(VPOpcode opcode, out VPValue a, out VPValue b)
	{
		a = null;
		b = null;
		if (!IsOp(opcode, 2))
			return false;
		a = DefiningRecipe.GetOperand(0);
		b = DefiningRecipe.GetOperand(1);
		return true;
	}

	public bool MatchOp(VPOpcode opcode, out VPValue a, out VPValue b, out VPValue c)
	{
		a = null;
		b = null;
		c = null;
		if (!IsOp(opcode, 3))
			return false;
		a = DefiningRecipe.GetOperand(0);
		b = DefiningRecipe.GetOperand(1);
		c = DefiningRecipe.GetOperand(2);
		return true;
	}

	public bool MatchExtend(out VPValue a) => MatchOp(.ZExt, out a) || MatchOp(.SExt, out a);

	public bool MatchNot(out VPValue a)
	{
		if (MatchInst(.Not, out a))
			return true;
		VPValue b = null;
		if (!MatchOp(.Xor, out a, out b))
			return false;
		if (b.IsAllOnes)
			return true;
		if (!a.IsAllOnes)
			return false;
		a = b;
		return true;
	}

	public bool MatchICmp(out CmpPredicate predicate, out VPValue a, out VPValue b)
	{
		predicate = default;
		if (!MatchOp(.ICmp, out a, out b))
			return false;
		predicate = DefiningRecipe.mFlags.mPredicate;
		return true;
	}

	public bool MatchGEP(out VPValue a, out VPValue b)
	{
		a = null;
		b = null;
		let recipe = DefiningRecipe;
		if ((recipe == null) || (recipe.NumOperands != 2))
			return false;
		switch (recipe.mKind)
		{
		case .WidenGEP:
		case .Replicate:
			if (recipe.mOpcode != .GetElementPtr)
				return false;
		case .Instruction:
			if ((recipe.mOpcode != .PtrAdd) && (recipe.mOpcode != .WidePtrAdd))
				return false;
		default: return false;
		}
		a = recipe.GetOperand(0);
		b = recipe.GetOperand(1);
		return true;
	}

	/// a && b, also as a select or as a plan instruction
	public bool MatchLogicalAnd(out VPValue a, out VPValue b)
	{
		if (MatchInst(.LogicalAnd, out a, out b))
			return true;
		VPValue c = null;
		return MatchOp(.Select, out a, out b, out c) && c.IsFalse;
	}

	public bool MatchLogicalOr(out VPValue a, out VPValue b)
	{
		VPValue t = null;
		return MatchOp(.Select, out a, out t, out b) && t.IsTrue;
	}

	public bool MatchIntrinsic(IntrinsicID id, out VPValue a, out VPValue b)
	{
		a = null;
		b = null;
		if (!IsIntrinsic(id) || (DefiningRecipe.NumOperands < 2))
			return false;
		a = DefiningRecipe.GetOperand(0);
		b = DefiningRecipe.GetOperand(1);
		return true;
	}

	public bool IsIntrinsic(IntrinsicID id)
	{
		let recipe = DefiningRecipe;
		if (recipe == null)
			return false;
		switch (recipe.mKind)
		{
		case .WidenIntrinsic: return ((VPWidenIntrinsicRecipe)recipe).mIntrinsic == id;
		case .Replicate, .Instruction, .WidenCall:
			if ((recipe.mKind != .WidenCall) && (recipe.mOpcode != .Call))
				return false;
			// The function is the last operand, before the mask.
			int last = recipe.NumOperands - 1;
			if ((recipe is VPReplicateRecipe) && ((VPReplicateRecipe)recipe).mIsPredicated)
				last--;
			if (last < 0)
				return false;
			let func = recipe.GetOperand(last).mUnderlying as IRFunction;
			return (func != null) && (func.IntrinsicID == id);
		default: return false;
		}
	}

	public ConstantInt IntConstant => (mKind == .IRValue) ? mUnderlying as ConstantInt : null;

	/// An integer constant, also broadcast
	public ConstantInt SplatConstant
	{
		get
		{
			VPValue inner = null;
			return MatchInst(.Broadcast, out inner) ? inner.IntConstant : IntConstant;
		}
	}

	/// Also true if it is broadcast
	public bool IsIntConstant(uint64 number)
	{
		let constant = SplatConstant;
		return (constant != null) && (constant.mValue.ActiveBits <= 64) && (constant.mValue.ZExtValue == number);
	}

	public bool IsTrue => (SplatConstant != null) && (SplatConstant.mType.BitWidth == 1) && IsIntConstant(1);
	public bool IsFalse => (SplatConstant != null) && (SplatConstant.mType.BitWidth == 1) && IsIntConstant(0);
	public bool IsAllOnes => (SplatConstant != null) && SplatConstant.mValue.IsAllOnes;
}

/// A value from outside the loop
class VPIRValue : VPValue
{
	public this(Value value) : base(.IRValue, value)
	{
	}

	public Value Value => mUnderlying;
	public IRType Type => mUnderlying.mType;
}

/// Gets its value when the plan is executed.
class VPSymbolicValue : VPValue
{
	public this() : base(.Symbolic)
	{
	}
}

/// One of the results of an interleave group
class VPMemberValue : VPValue
{
	public VPRecipe mRecipe;

	public this(VPRecipe recipe, Value underlying) : base(.Member, underlying)
	{
		mRecipe = recipe;
	}

	public override VPRecipe DefiningRecipe => mRecipe;
}

enum VPFlagKind : uint8
{
	Other,
	Cmp,
	FCmp,
	OverflowingBinOp,
	Trunc,
	DisjointOp,
	PossiblyExactOp,
	GEPOp,
	FPMathOp,
	NonNegOp
}

/// The flags of an instruction, together with what kind of flags it can have.
struct VPIRFlags
{
	public VPFlagKind mKind = .Other;
	public CmpPredicate mPredicate = default;
	public InstFlags mFlags = .None;

	public this()
	{
	}

	public this(VPFlagKind kind, InstFlags flags)
	{
		mKind = kind;
		mFlags = flags & MaskOf(kind);
	}

	public this(CmpPredicate predicate)
	{
		mKind = .Cmp;
		mPredicate = predicate;
	}

	public this(CmpPredicate predicate, FastMathFlags flags)
	{
		mKind = .FCmp;
		mPredicate = predicate;
		mFlags = flags.mFlags;
	}

	public this(FastMathFlags flags) : this(.FPMathOp, flags.mFlags)
	{
	}

	public this(GEPNoWrapFlags flags) : this(.GEPOp, flags.mFlags)
	{
	}

	public this(Instruction inst)
	{
		if (let cmp = inst as CmpInst)
			mPredicate = cmp.mPredicate;
		switch (inst.mOpcode)
		{
		case .FCmp: mKind = .FCmp;
		case .ICmp: mKind = .Cmp;
		case .Or: mKind = .DisjointOp;
		case .Add, .Sub, .Mul, .Shl: mKind = .OverflowingBinOp;
		case .Trunc: mKind = .Trunc;
		case .UDiv, .SDiv, .LShr, .AShr: mKind = .PossiblyExactOp;
		case .GetElementPtr: mKind = .GEPOp;
		case .ZExt, .UIToFP: mKind = .NonNegOp;
		default: mKind = inst.IsFPMathOperator ? .FPMathOp : .Other;
		}
		mFlags = inst.mFlags & MaskOf(mKind);
	}

	public static Self Wrap(bool nuw, bool nsw) => .(.OverflowingBinOp, (nuw ? .NUW : .None) | (nsw ? .NSW : .None));

	static InstFlags MaskOf(VPFlagKind kind)
	{
		switch (kind)
		{
		case .Other, .Cmp: return .None;
		case .FCmp, .FPMathOp: return .FastMath;
		case .OverflowingBinOp, .Trunc: return .NUW | .NSW;
		case .DisjointOp: return .Disjoint;
		case .PossiblyExactOp: return .Exact;
		case .GEPOp: return .InBounds | .NUSW | .NUW;
		case .NonNegOp: return .NonNeg;
		}
	}

	public void DropPoisonGeneratingFlags() mut
	{
		if (HasFastMathFlags)
			mFlags &= ~(.NoNaNs | .NoInfs);
		else
			mFlags = .None;
	}

	/// Keeps what holds for both instructions.
	public void Intersect(Self other) mut
	{
		// The other fast-math flags do not make poison.
		mFlags &= HasFastMathFlags ? other.mFlags | ~(.NoNaNs | .NoInfs) : other.mFlags;
	}

	public void Apply(Instruction inst)
	{
		inst.mFlags = (inst.mFlags & ~MaskOf(mKind)) | mFlags;
	}

	public bool HasPredicate => (mKind == .Cmp) || (mKind == .FCmp);
	public bool HasFastMathFlags => (mKind == .FPMathOp) || (mKind == .FCmp);
	public FastMathFlags FastMathFlags => .(mFlags);
	public GEPNoWrapFlags GEPFlags => .(mFlags);
	public bool HasNonNegFlag => mKind == .NonNegOp;
	public bool IsNonNeg => mFlags.HasFlag(.NonNeg);
	public bool HasNUW => mFlags.HasFlag(.NUW);
	public bool HasNSW => mFlags.HasFlag(.NSW);
	public bool IsDisjoint => mFlags.HasFlag(.Disjoint);
}

/// The metadata that a widened instruction takes over
struct VPIRMetadata
{
	/// Null for none; belongs to the recipe that has this.
	public List<MDAttachment> mItems;

	static bool IsPropagated(int kind)
	{
		switch ((MDKind)kind)
		{
		case .TBAA, .AliasScope, .NoAlias, .FPMath, .NonTemporal, .InvariantLoad, .AccessGroup, .MMRA: return true;
		default: return false;
		}
	}

	public void AddFrom(Instruction inst) mut
	{
		if (inst.mMetadata == null)
			return;
		for (let item in inst.mMetadata)
		{
			if (IsPropagated(item.mKind))
				Set(item.mKind, item.mNode);
		}
	}

	public void AddFrom(Self other) mut
	{
		if (other.mItems == null)
			return;
		for (let item in other.mItems)
			Set(item.mKind, item.mNode);
	}

	public void Set(int kind, MDNode node) mut
	{
		if (mItems == null)
			mItems = new .();
		for (var item in ref mItems)
		{
			if (item.mKind == kind)
			{
				item.mNode = node;
				return;
			}
		}
		mItems.Add(.() { mKind = kind, mNode = node });
	}

	public MDNode Get(int kind)
	{
		if (mItems != null)
		{
			for (let item in mItems)
			{
				if (item.mKind == kind)
					return item.mNode;
			}
		}
		return null;
	}

	public void Apply(Instruction inst)
	{
		if (mItems != null)
		{
			for (let item in mItems)
				inst.SetMetadata(item.mKind, item.mNode);
		}
	}

	/// Keeps what both have.
	public void Intersect(Self other) mut
	{
		if (mItems == null)
			return;
		for (int i = mItems.Count - 1; i >= 0; i--)
		{
			if (other.Get(mItems[i].mKind) != mItems[i].mNode)
				mItems.RemoveAt(i);
		}
	}
}
