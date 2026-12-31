// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopStrengthReduce.cpp (LSRFixup, LSRUse, Cost and what folds into users)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.Analysis.SCEVPatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// The type and address space of a memory access. The type is void if it is not known.
struct MemAccessTy
{
	public const int cUnknownAddressSpace = -1;
	public IRType mType;
	public int mAddressSpace;

	public this(IRType type, int addressSpace = cUnknownAddressSpace)
	{
		mType = type;
		mAddressSpace = addressSpace;
	}

	public static bool operator==(Self a, Self b) => (a.mType == b.mType) && (a.mAddressSpace == b.mAddressSpace);
}

/// An operand value in an instruction which is to be replaced with some equivalent, possibly strength-reduced, replacement.
class LSRFixup
{
	/// The instruction which will be updated.
	public Instruction mUser;
	/// The operand of the instruction which will be replaced. The operand may be used more than once; every instance will be
	/// replaced.
	public Value mOperand;
	/// If this user is to use the post-incremented value of an induction variable, this set is non-empty and holds the loops
	/// associated with the induction variable.
	public List<Loop> mPostIncLoops = new .() ~ delete _;
	/// A constant offset to be added to the LSRUse expression. This allows multiple fixups to share the same LSRUse with
	/// different offsets, for example in an unrolled loop.
	public Immediate mOffset = .Zero;

	/// Test whether this fixup always uses its value outside of the given loop.
	public bool IsFullyOutside(Loop loop)
	{
		// PHI nodes use their value in their incoming blocks.
		if (let phi = mUser as PHINode)
		{
			for (int i < phi.NumIncoming)
			{
				if ((phi.GetIncomingValue(i) == mOperand) && loop.Contains(phi.GetIncomingBlock(i)))
					return false;
			}
			return true;
		}
		return !loop.Contains(mUser.mParent);
	}
}

/// An enum for a kind of use, indicating what types of scaled and immediate operands it might support.
enum LSRUseKind
{
	/// A normal use, with no folding.
	Basic,
	/// A special case of basic, allowing -1 scales.
	Special,
	/// An address use; folding according to the target
	Address,
	/// An equality icmp with both operands folded into one.
	ICmpZero
}

/// Registers in some order that is the same for equal sets.
struct RegisterSet : IHashable
{
	public List<SCEV> mRegs;

	/// Sorts the list. It stays with the caller.
	public this(List<SCEV> regs)
	{
		mRegs = regs;
		mRegs.Sort(scope (a, b) => a.mId <=> b.mId);
	}

	/// The registers of a formula in a new list, which the caller has to delete.
	public static Self Of(Formula formula)
	{
		let regs = new List<SCEV>();
		regs.AddRange(formula.mBaseRegs);
		if (formula.mScaledReg != null)
			regs.Add(formula.mScaledReg);
		return .(regs);
	}

	public int GetHashCode()
	{
		int hash = 17;
		for (let reg in mRegs)
			hash = hash &* 31 &+ reg.mId;
		return hash;
	}

	public static bool operator==(Self a, Self b)
	{
		if (a.mRegs.Count != b.mRegs.Count)
			return false;
		for (int i < a.mRegs.Count)
		{
			if (a.mRegs[i] != b.mRegs[i])
				return false;
		}
		return true;
	}
}

/// Fixups whose values differ only by constants, and the ways to compute them.
class LSRUse
{
	HashSet<RegisterSet> mUniquifier = new .() ~ { for (let key in _) delete key.mRegs; delete _; };

	public LSRUseKind mKind;
	public MemAccessTy mAccessTy;
	/// The list of operands which are to be replaced.
	public List<LSRFixup> mFixups = new .() ~ DeleteContainerAndItems!(_);
	/// Keep track of the min and max offsets of the fixups.
	public Immediate mMinOffset = .(int64.MaxValue);
	public Immediate mMaxOffset = .(int64.MinValue);
	/// This records whether all of the fixups using this LSRUse are outside of the loop, in which case some special-case
	/// heuristics may be used.
	public bool mAllOutsideLoop = true;
	/// This records whether all of the fixups using this LSRUse are unconditional within the loop, meaning they will be
	/// executed on every path to the loop latch. This includes fixups before early exits.
	public bool mAllUnconditional = true;
	/// RigidFormula is set to true to guarantee that this use will be associated with a single formula--the one that initially
	/// matched. Some SCEV expressions cannot be expanded. This allows LSR to consider the registers used by those expressions
	/// without the need to expand them later after changing the formula.
	public bool mIsRigid;
	/// This records the widest use type for any fixup using this LSRUse. FindUseWithSimilarFormula can't consider uses with
	/// different max fixup widths to be equivalent, because the narrower one may be relying on the implicit truncation to
	/// truncate away bogus bits.
	public IRType mWidestFixupType;
	/// A list of ways to build a value that can satisfy this user. After the list is populated, one of these is selected
	/// heuristically and used to formulate a replacement for the operand in the user.
	public List<Formula> mFormulae = new .() ~ DeleteContainerAndItems!(_);
	/// The set of register candidates used by all formulae in this LSRUse.
	public HashSet<SCEV> mRegs = new .() ~ delete _;

	public this(LSRUseKind kind, MemAccessTy accessTy)
	{
		mKind = kind;
		mAccessTy = accessTy;
	}

	/// Takes over the fixup.
	public void PushFixup(LSRFixup fixup)
	{
		mFixups.Add(fixup);
		if (fixup.mOffset.IsKnownGreater(mMaxOffset))
			mMaxOffset = fixup.mOffset;
		if (fixup.mOffset.IsKnownLess(mMinOffset))
			mMinOffset = fixup.mOffset;
	}

	/// Test whether this use as a formula which has the same registers as the given formula.
	public bool HasFormulaWithSameRegs(Formula formula)
	{
		let key = RegisterSet.Of(formula);
		defer delete key.mRegs;
		return mUniquifier.Contains(key);
	}

	/// The function returns a probability of selecting formula without Reg.
	public float GetNotSelectedProbability(SCEV reg)
	{
		int count = 0;
		for (let formula in mFormulae)
		{
			if (formula.References(reg))
				count++;
		}
		return (float)(mFormulae.Count - count) / (float)mFormulae.Count;
	}

	/// If the given formula has not yet been inserted, add a copy to the list, and return true. Return false otherwise. The
	/// formula must be in canonical form.
	public bool InsertFormula(Formula formula, Loop loop)
	{
		Runtime.Assert(formula.IsCanonical(loop), "Invalid canonical representation");
		if (!mFormulae.IsEmpty && mIsRigid)
			return false;
		let key = RegisterSet.Of(formula);
		if (!mUniquifier.Add(key))
		{
			delete key.mRegs;
			return false;
		}
		mFormulae.Add(new .(formula));
		AddRegsOf(formula);
		return true;
	}

	void AddRegsOf(Formula formula)
	{
		for (let reg in formula.mBaseRegs)
			mRegs.Add(reg);
		if (formula.mScaledReg != null)
			mRegs.Add(formula.mScaledReg);
	}

	/// Remove the given formula from this use's list. The last one takes its place.
	public void DeleteFormula(int index)
	{
		delete mFormulae[index];
		mFormulae.RemoveAtFast(index);
	}

	/// Recompute the registers after formulae were deleted, and tell the tracker.
	public void RecomputeRegs(int use, RegUseTracker uses)
	{
		let old = scope List<SCEV>(mRegs.GetEnumerator());
		mRegs.Clear();
		for (let formula in mFormulae)
			AddRegsOf(formula);
		for (let reg in old)
		{
			if (!mRegs.Contains(reg))
				uses.Drop(reg, use);
		}
	}
}

extension LSRInstance
{
	// What folds into users

	/// Returns true if the specified instruction is using the specified value as an address. Targets with memory intrinsics of
	/// their own would have to be asked here.
	static bool IsAddressUse(Instruction inst, Value operand)
	{
		switch (inst.mOpcode)
		{
		case .Load: return true;
		case .Store: return inst.GetOperand(1) == operand;
		case .AtomicRMW, .AtomicCmpXchg: return inst.GetOperand(0) == operand;
		case .Call:
			switch (inst.IntrinsicID)
			{
			case .Memset, .Prefetch, .MaskedLoad: return inst.GetOperand(0) == operand;
			case .MaskedStore: return inst.GetOperand(1) == operand;
			case .Memmove, .Memcpy: return (inst.GetOperand(0) == operand) || (inst.GetOperand(1) == operand);
			default: return false;
			}
		default: return false;
		}
	}

	/// The type an instruction loads or stores, or null. (Instruction::getAccessType)
	static IRType GetMemoryType(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Load: return inst.mType;
		case .Store: return inst.GetOperand(0).mType;
		case .AtomicRMW, .AtomicCmpXchg: return inst.GetOperand(1).mType;
		case .Call:
			switch (inst.IntrinsicID)
			{
			case .MaskedLoad, .MaskedGather, .MaskedExpandload, .VpLoad, .VpGather, .ExperimentalVpStridedLoad: return inst.mType;
			case .MaskedStore, .MaskedScatter, .MaskedCompressstore, .VpStore, .VpScatter, .ExperimentalVpStridedStore: return inst.GetOperand(0).mType;
			default: return null;
			}
		default: return null;
		}
	}

	/// Return the type of the memory being accessed.
	static MemAccessTy GetAccessType(Instruction inst, Value operand)
	{
		var result = MemAccessTy(inst.Context.VoidType);
		if (let type = GetMemoryType(inst))
			result.mType = type;
		switch (inst.mOpcode)
		{
		case .Store: result.mAddressSpace = inst.GetOperand(1).mType.AddressSpace;
		case .Load, .AtomicRMW, .AtomicCmpXchg: result.mAddressSpace = inst.GetOperand(0).mType.AddressSpace;
		case .Call:
			switch (inst.IntrinsicID)
			{
			case .Prefetch, .Memset:
				result.mAddressSpace = inst.GetOperand(0).mType.AddressSpace;
				result.mType = operand.mType;
			case .Memmove, .Memcpy:
				result.mAddressSpace = operand.mType.AddressSpace;
				result.mType = operand.mType;
			case .MaskedLoad: result.mAddressSpace = inst.GetOperand(0).mType.AddressSpace;
			case .MaskedStore: result.mAddressSpace = inst.GetOperand(1).mType.AddressSpace;
			default:
			}
		default:
		}
		return result;
	}

	bool IsLegalAddress(MemAccessTy accessTy, GlobalValue global, Immediate offset, bool hasBase, int scale) =>
		mTTI.IsLegalAddressingMode(accessTy.mType, global, offset.mIsScalable ? 0 : offset.mValue, hasBase, scale, accessTy.mAddressSpace);

	/// Check if the addressing mode is completely folded into the use at isel time. This includes address-mode folding and
	/// special icmp tricks. This function returns true if the use can accommodate what a formula defines and up to 1 base + 1
	/// scaled + offset. In other words, if a formula has several base registers, this function may still return true.
	/// Therefore, users still need to account for additional base registers and/or unfolded offsets to derive an accurate cost
	/// model.
	bool IsFolded(LSRUseKind kind, MemAccessTy accessTy, GlobalValue global, Immediate offset, bool hasBase, int scale)
	{
		switch (kind)
		{
		case .Address: return IsLegalAddress(accessTy, global, offset, hasBase, scale);
		case .ICmpZero:
			// There's not even a target hook for querying whether it would be legal to fold a GV into an ICmp.
			if (global != null)
				return false;
			// ICmp only has two operands; don't allow more than two non-trivial parts.
			if ((scale != 0) && hasBase && !offset.IsZero)
				return false;
			// ICmp only supports no scale or a -1 scale, as we can "fold" a -1 scale by putting the scaled register in the other
			// operand of the icmp.
			if ((scale != 0) && (scale != -1))
				return false;
			// ICmpZero BaseReg + -1*ScaleReg => ICmp BaseReg, ScaleReg
			if (offset.IsZero)
				return true;
			if (offset.mIsScalable)
				return false;
			// ICmpZero     BaseReg + BaseOffset => ICmp BaseReg, -BaseOffset
			// ICmpZero -1*ScaleReg + BaseOffset => ICmp ScaleReg, BaseOffset
			return mTTI.IsLegalICmpImmediate((scale == 0) ? 0 &- offset.mValue : offset.mValue);
		// Only handle single-register values.
		case .Basic: return (global == null) && (scale == 0) && offset.IsZero;
		// Special case Basic to handle -1 scales.
		case .Special: return (global == null) && ((scale == 0) || (scale == -1)) && offset.IsZero;
		}
	}

	/// The same for all offsets between two others.
	bool IsFolded(Immediate minOffset, Immediate maxOffset, LSRUseKind kind, MemAccessTy accessTy, GlobalValue global, Immediate offset,
		bool hasBase, int scale)
	{
		if (!offset.IsZero && ((offset.mIsScalable != minOffset.mIsScalable) || (offset.mIsScalable != maxOffset.mIsScalable)))
			return false;
		// Check for overflow.
		let baseValue = offset.mValue;
		let min = baseValue &+ minOffset.mValue;
		if ((min > baseValue) != (minOffset.mValue > 0))
			return false;
		let max = baseValue &+ maxOffset.mValue;
		if ((max > baseValue) != (maxOffset.mValue > 0))
			return false;
		return IsFolded(kind, accessTy, global, .(min, minOffset.mIsScalable), hasBase, scale) &&
			IsFolded(kind, accessTy, global, .(max, maxOffset.mIsScalable), hasBase, scale);
	}

	bool IsFolded(LSRUse use, Formula formula) => IsFolded(use.mMinOffset, use.mMaxOffset, use.mKind, use.mAccessTy, formula.mBaseGV, formula.mBaseOffset,
		formula.mHasBaseReg, formula.mScale);

	/// Test whether we know how to expand the current formula.
	bool IsLegalUse(Immediate minOffset, Immediate maxOffset, LSRUseKind kind, MemAccessTy accessTy, GlobalValue global, Immediate offset, bool hasBase,
		int scale)
	{
		// We know how to expand completely foldable formulae.
		return IsFolded(minOffset, maxOffset, kind, accessTy, global, offset, hasBase, scale) ||
			// Or formulae that use a base register produced by a sum of base registers.
			((scale == 1) && IsFolded(minOffset, maxOffset, kind, accessTy, global, offset, true, 0));
	}

	bool IsLegalUse(LSRUse use, Formula formula) => IsLegalUse(use.mMinOffset, use.mMaxOffset, use.mKind, use.mAccessTy, formula);

	bool IsLegalUse(Immediate minOffset, Immediate maxOffset, LSRUseKind kind, MemAccessTy accessTy, Formula formula) =>
		IsLegalUse(minOffset, maxOffset, kind, accessTy, formula.mBaseGV, formula.mBaseOffset, formula.mHasBaseReg, formula.mScale);

	bool IsLegalAddImmediate(Immediate offset) =>
		offset.mIsScalable ? mTTI.IsLegalAddScalableImmediate(offset.mValue) : mTTI.IsLegalAddImmediate(offset.mValue);

	bool IsAlwaysFoldable(LSRUseKind kind, MemAccessTy accessTy, GlobalValue global, Immediate offset, bool hasBaseReg)
	{
		var hasBase = hasBaseReg;
		// Fast-path: zero is always foldable.
		if (offset.IsZero && (global == null))
			return true;
		// Conservatively, create an address with an immediate and a base and a scale.
		int scale = (kind == .ICmpZero) ? -1 : 1;
		// Canonicalize a scale of 1 to a base register if the formula doesn't already have a base register.
		if (!hasBase && (scale == 1))
		{
			scale = 0;
			hasBase = true;
		}
		if (hasBase && !offset.IsZero && (kind != .ICmpZero) && (accessTy.mType != null) && (accessTy.mType.mKind == .ScalableVector) && mDropScaledForVScale)
			scale = 0;
		return IsFolded(kind, accessTy, global, offset, hasBase, scale);
	}

	bool IsAlwaysFoldable(Immediate minOffset, Immediate maxOffset, LSRUseKind kind, MemAccessTy accessTy, SCEV s, bool hasBase)
	{
		// Fast-path: zero is always foldable.
		if (s.IsZero)
			return true;
		var rest = s;
		let offset = ExtractImmediate(ref rest);
		let global = LSRExpressions.ExtractSymbol(ref rest, mSE);
		// If there's anything else involved, it's not foldable.
		if (!rest.IsZero)
			return false;
		if (offset.IsZero && (global == null))
			return true;
		if (offset.mIsScalable)
			return false;
		// Conservatively, create an address with an immediate and a base and a scale.
		return IsFolded(minOffset, maxOffset, kind, accessTy, global, offset, hasBase, (kind == .ICmpZero) ? -1 : 1);
	}

	// Costs

	/// Get the cost of the scaling factor used in F for LU.
	int GetScalingFactorCost(LSRUse use, Formula formula)
	{
		if (formula.mScale == 0)
			return 0;
		// If the use is not completely folded in that instruction, we will have to pay an extra cost only for scale != 1.
		if (!IsFolded(use, formula))
			return (formula.mScale != 1) ? 1 : 0;
		// Otherwise everything is folded into the instruction.
		if (use.mKind != .Address)
			return 0;
		// Check the scaling factor cost with both the min and max offsets.
		int Cost(Immediate offset)
		{
			let sum = formula.mBaseOffset + offset;
			let cost = mTTI.GetScalingFactorCost(use.mAccessTy.mType, formula.mBaseGV, formula.mBaseOffset.mIsScalable ? 0 : sum.mValue, formula.mHasBaseReg,
				formula.mScale, use.mAccessTy.mAddressSpace);
			Runtime.Assert(cost.IsValid, "Legal addressing mode has an illegal cost!");
			return cost.mValue;
		}
		return Math.Max(Cost(use.mMinOffset), Cost(use.mMaxOffset));
	}

	/// How many values there are to compute in front of the loop.
	static uint32 GetSetupCost(SCEV reg, int depth)
	{
		if ((reg is SCEVUnknown) || (reg is SCEVConstant))
			return 1;
		if (depth == 0)
			return 0;
		switch (reg.mKind)
		{
		case .AddRec, .Truncate, .ZeroExtend, .SignExtend: return GetSetupCost(reg.mOperands[0], depth - 1);
		case .Add, .Mul, .UDiv, .SMax, .UMax, .SMin, .UMin, .SequentialUMin:
			uint32 sum = 0;
			for (let operand in reg.mOperands)
				sum = sum &+ GetSetupCost(operand, depth - 1);
			return sum;
		default: return 0;
		}
	}

	/// Tally up interesting quantities from the given register.
	void RateRegister(ref LSRCost cost, Formula formula, SCEV reg, HashSet<SCEV> regs, LSRUse use)
	{
		if (let recurrence = reg as SCEVAddRecExpr)
		{
			// If this is an addrec for another loop, it should be an invariant with respect to L since L is the innermost loop (at
			// least for now LSR only handles innermost loops).
			if (recurrence.mLoop != mLoop)
			{
				// If the AddRec exists, consider it's register free and leave it alone.
				if (LSRExpressions.IsExistingPhi(recurrence, mSE) && !mAMK.HasFlag(.PostIndexed))
					return;
				// It is bad to allow LSR for current loop to add induction variables for its sibling loops.
				if (!recurrence.mLoop.Contains(mLoop))
				{
					cost.Lose();
					return;
				}
				// Otherwise, it will be an invariant with respect to Loop L.
				cost.mNumRegs++;
				return;
			}

			uint32 loopCost = 1;
			if (mTTI.IsIndexedLoadLegal(recurrence.mType) || mTTI.IsIndexedStoreLegal(recurrence.mType))
			{
				if (recurrence.IsAffine && (let step = recurrence.mOperands[1] as SCEVConstant))
				{
					// If the step size matches the base offset, we could use pre-indexed addressing.
					let canPreIndex = mAMK.HasFlag(.PreIndexed) && !formula.mBaseOffset.mIsScalable && (step.mValue.mValue.SExtValue == formula.mBaseOffset.mValue);
					let start = recurrence.mOperands[0];
					let canPostIndex = mAMK.HasFlag(.PostIndexed) && !(start is SCEVConstant) && mSE.IsLoopInvariant(start, mLoop);
					// We can only pre or post index when the load/store is unconditional.
					if ((canPreIndex || canPostIndex) && use.mAllUnconditional)
						loopCost = 0;
				}
			}
			// Targets with hardware loops would not count a recurrence that counts down to zero here.
			cost.mAddRecCost += loopCost;

			// Add the step value register, if it needs one.
			// TODO: The non-affine case isn't precisely modeled here.
			if ((!recurrence.IsAffine || !(recurrence.mOperands[1] is SCEVConstant)) && !regs.Contains(recurrence.mOperands[1]))
			{
				RateRegister(ref cost, formula, recurrence.mOperands[1], regs, use);
				if (cost.IsLoser)
					return;
			}
		}
		cost.mNumRegs++;

		// Rough heuristic; favor registers which don't require extra setup instructions in the preheader.
		// Ensure we don't, even with the recusion limit, produce invalid costs.
		cost.mSetupCost = Math.Min(cost.mSetupCost &+ GetSetupCost(reg, mSetupCostDepthLimit), 1 << 16);
		if ((reg is SCEVMulExpr) && mSE.HasComputableLoopEvolution(reg, mLoop))
			cost.mNumIVMuls++;
	}

	/// Record this register in the set. If we haven't seen it before, rate it. Optional losers provides a way to declare any
	/// formula that refers to one of those regs an instant loser.
	void RatePrimaryRegister(ref LSRCost cost, Formula formula, SCEV reg, HashSet<SCEV> regs, LSRUse use, HashSet<SCEV> losers)
	{
		if ((losers != null) && losers.Contains(reg))
		{
			cost.Lose();
			return;
		}
		if (!regs.Add(reg))
			return;
		RateRegister(ref cost, formula, reg, regs, use);
		if ((losers != null) && cost.IsLoser)
			losers.Add(reg);
	}

	/// Adds the cost of the formula, with registers beyond those that are there already.
	void RateFormula(ref LSRCost cost, Formula formula, HashSet<SCEV> regs, HashSet<SCEV> visited, LSRUse use, HashSet<SCEV> losers = null)
	{
		if (cost.IsLoser)
			return;
		// Tally up the registers.
		let old = cost;
		if (formula.mScaledReg != null)
		{
			if (visited.Contains(formula.mScaledReg))
			{
				cost.Lose();
				return;
			}
			RatePrimaryRegister(ref cost, formula, formula.mScaledReg, regs, use, losers);
			if (cost.IsLoser)
				return;
		}
		for (let reg in formula.mBaseRegs)
		{
			if (visited.Contains(reg))
			{
				cost.Lose();
				return;
			}
			RatePrimaryRegister(ref cost, formula, reg, regs, use, losers);
			if (cost.IsLoser)
				return;
		}

		// Determine how many (unfolded) adds we'll need inside the loop.
		let parts = formula.NumRegs;
		if (parts > 1)
		{
			// Do not count the base and a possible second register if the target allows to fold 2 registers.
			cost.mNumBaseAdds += (uint32)(parts - (((formula.mScale != 0) && IsFolded(use, formula)) ? 2 : 1));
		}
		if (!formula.mUnfoldedOffset.IsZero)
			cost.mNumBaseAdds++;

		// Accumulate non-free scaling amounts.
		cost.mScaleCost += (uint32)GetScalingFactorCost(use, formula);

		// Tally up the non-zero immediates.
		for (let fixup in use.mFixups)
		{
			if (!fixup.mOffset.IsCompatible(formula.mBaseOffset))
			{
				// Incompatible immediate type, increase cost to avoid using
				cost.mImmCost += 2048;
				continue;
			}
			let offset = fixup.mOffset.AddUnsigned(formula.mBaseOffset);
			if (formula.mBaseGV != null)
				cost.mImmCost += 64; // Handle symbolic values conservatively.
			else if (!offset.IsZero)
				cost.mImmCost += (uint32)APInt(64, (uint64)offset.mValue, true).SignificantBits;
			// Check with target if this offset with this instruction is specifically not supported.
			if ((use.mKind == .Address) && !offset.IsZero &&
				!IsFolded(.Address, use.mAccessTy, formula.mBaseGV, offset, formula.mHasBaseReg, formula.mScale))
				cost.mNumBaseAdds++;
		}

		// If we don't count instruction cost exit here.
		if (!mInsnsCost)
			return;
		// Treat every new register that exceeds TTI.getNumberOfRegisters() - 1 as additional instruction (at least fill).
		let available = (uint32)(mTTI.GetNumberOfScalarRegisters(formula.Type) - 1);
		if (cost.mNumRegs > available)
		{
			// Cost already exceeded TTIRegNum, then only newly added register can add new instructions.
			cost.mInsns += cost.mNumRegs - ((old.mNumRegs > available) ? old.mNumRegs : available);
		}
		// If ICmpZero formula ends with not 0, it could not be replaced by just add or sub. We'll need to compare final result of
		// AddRec. That means we'll need an additional instruction. But if the target can macro-fuse a compare with a branch,
		// don't count this extra instruction.
		// For -10 + {0, +, 1}:
		// i = i + 1;
		// cmp i, 10
		//
		// For {-10, +, 1}:
		// i = i + 1;
		if ((use.mKind == .ICmpZero) && !formula.HasZeroEnd && !mTTI.CanMacroFuseCmp)
			cost.mInsns++;
		// Each new AddRec adds 1 instruction to calculation.
		cost.mInsns += cost.mAddRecCost - old.mAddRecCost;
		// BaseAdds adds instructions for unfolded registers.
		if (use.mKind != .ICmpZero)
			cost.mInsns += cost.mNumBaseAdds - old.mNumBaseAdds;
	}

	/// Choose the lower cost.
	bool IsLess(LSRCost a, LSRCost b)
	{
		if (mComparesInsns && (a.mInsns != b.mInsns))
			return a.mInsns < b.mInsns;
		return mTTI.IsLSRCostLess(a, b);
	}

	Immediate ExtractImmediate(ref SCEV s) => LSRExpressions.ExtractImmediate(ref s, mSE);
}
