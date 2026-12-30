// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the part of llvm/lib/Transforms/Scalar/LoopIdiomRecognize.cpp for loops without a known number of iterations
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.Analysis.SCEVPatternMatch;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

extension LoopIdiomRecognize
{
	/// A loop that counts its iterations, while it shifts bits out of a value until few are left.
	struct ShiftLoop
	{
		/// llvm.ctlz or llvm.cttz, which tells the number of iterations.
		public StringView mIntrinsic;
		public Value mStart;
		public Instruction mShift;
		public PHINode mCounter;
		/// Adds 1 or -1 to the counter.
		public Instruction mCount;
	}

	bool IsSingleBlock => (mLoop.mBlocks.Count == 1) && (mLoop.NumBackEdges == 1);

	bool RunOnNoncountable()
	{
		// Every idiom but one of these needs a single block, and that one asks for it, too.
		if (!IsSingleBlock)
			return false;
		return RecognizePopcount() || RecognizeShiftToZero() || RecognizeShiftUntilBitTest() || RecognizeShiftUntilZero()
			|| RecognizeShiftUntilLessThan() || RecognizeStrLen();
	}

	/// Uses in other blocks, also by debug records, refer to the replacement.
	public static void ReplaceUsesOutside(Instruction inst, Value replacement, BasicBlock block)
	{
		for (let record in DebugInfo.FindUsers(inst, .. scope .()))
		{
			if (record.mInst.mParent != block)
				record.ReplaceLocationValue(inst, replacement);
		}
		for (let use in inst.Uses)
		{
			if ((use.mUser as Instruction)?.mParent != block)
				use.Set(replacement);
		}
	}

	bool IsUsedOutside(Instruction inst)
	{
		for (let use in inst.Uses)
		{
			if (!mLoop.Contains(((Instruction)use.mUser).mParent))
				return true;
		}
		return false;
	}

	static bool IsConditionalBranch(Instruction inst) => (inst.mOpcode == .Br) && (inst.NumSuccessors == 2);

	/// If the branch goes to the target exactly when a value is not zero, returns the value, or else null.
	static Value GetTestedForNonZero(Instruction branch, BasicBlock target)
	{
		if (!IsConditionalBranch(branch))
			return null;
		let condition = InstCast.AsICmpInst(branch.GetOperand(0));
		let zero = condition?.GetOperand(1) as ConstantInt;
		if ((zero == null) || !zero.mValue.IsZero)
			return null;
		let isMatch = ((condition.mPredicate == .INE) && (branch.GetSuccessor(0) == target))
			|| ((condition.mPredicate == .IEQ) && (branch.GetSuccessor(1) == target));
		return isMatch ? condition.GetOperand(0) : null;
	}

	/// If the branch goes to the target when a value is not below a constant, returns the value, or else null.
	static Value GetTestedForNotBelow(Instruction branch, BasicBlock target, out APInt threshold)
	{
		threshold = default;
		if (!IsConditionalBranch(branch))
			return null;
		let condition = InstCast.AsICmpInst(branch.GetOperand(0));
		let limit = condition?.GetOperand(1) as ConstantInt;
		if ((limit == null) || (condition.mPredicate != .IULT) || (branch.GetSuccessor(1) != target))
			return null;
		threshold = limit.mValue;
		return condition.GetOperand(0);
	}

	/// The value if it is a phi node of the block that gets next from somewhere.
	static PHINode GetRecurrence(Value value, Instruction next, BasicBlock block)
	{
		let phi = value as PHINode;
		return ((phi != null) && (phi.mParent == block) && ((phi.GetIncomingValue(0) == next) || ((phi.NumIncoming > 1) && (phi.GetIncomingValue(1) == next)))) ? phi : null;
	}

	/// Finds the addition that counts iterations up or, if that is allowed, down.
	static bool FindCounter(BasicBlock block, bool allowDown, bool usedOutside, out Instruction count, out PHINode counter)
	{
		for (let inst in block.Instructions)
		{
			if (inst.mOpcode != .Add)
				continue;
			let step = inst.GetOperand(1) as ConstantInt;
			if ((step == null) || (!step.mValue.IsOne && !(allowDown && step.mValue.IsAllOnes)))
				continue;
			let phi = GetRecurrence(inst.GetOperand(0), inst, block);
			if (phi == null)
				continue;
			if (usedOutside)
			{
				bool isUsed = false;
				for (let use in inst.Uses)
					isUsed |= ((Instruction)use.mUser).mParent != block;
				if (!isUsed)
					continue;
			}
			count = inst;
			counter = phi;
			return true;
		}
		count = null;
		counter = null;
		return false;
	}

	/// The block in front of the preheader if that has no other predecessor and is left by a branch.
	Instruction GuardBranch
	{
		get
		{
			let end = mLoop.Preheader.SinglePredecessor?.Terminator;
			return ((end != null) && (end.mOpcode == .Br)) ? end : null;
		}
	}

	/// Makes the loop end when a counter, which starts with count, comes to zero.
	void CountDown(Value count, CmpPredicate whileTrue, CmpPredicate whileFalse, MDNode location)
	{
		let block = mLoop.Header;
		let branch = block.Terminator;
		let condition = (CmpInst)branch.GetOperand(0);
		let type = count.mType, context = type.mContext;
		let phi = new PHINode(type);
		block.Insert(phi, block.mFirst, true);
		phi.SetName("tcphi");
		let builder = scope FoldingBuilder(condition);
		if (location != null)
			builder.mLocation = location;
		let next = builder.Binary(.Sub, phi, 1, "tcdec", .NSW);
		phi.AddIncoming(count, mLoop.Preheader);
		phi.AddIncoming(next, block);
		condition.mPredicate = (branch.GetSuccessor(0) == block) ? whileTrue : whileFalse;
		condition.SetOperand(0, next);
		condition.SetOperand(1, context.GetNull(type));
	}

	// Counting set bits: do { count++; x &= x - 1; } while (x != 0);

	bool RecognizePopcount()
	{
		if (!mTarget.HasFastPopcount(32))
			return false;
		// Its few instructions only matter in a compact loop.
		let block = mLoop.Header, preheader = mLoop.Preheader;
		int size = 0;
		for (let inst in block.Instructions)
			size++;
		if ((size >= 20) || (preheader.mFirst != preheader.Terminator) || (preheader.Terminator.mOpcode != .Br))
			return false;
		let guard = GuardBranch;
		if ((guard == null) || !IsConditionalBranch(guard))
			return false;

		let next = GetTestedForNonZero(block.Terminator, block) as Instruction;
		if ((next == null) || (next.mOpcode != .And))
			return false;
		Value current = next.GetOperand(1);
		var minusOne = next.GetOperand(0) as Instruction;
		if ((minusOne == null) || !minusOne.IsBinaryOp)
		{
			current = next.GetOperand(0);
			minusOne = next.GetOperand(1) as Instruction;
		}
		if ((minusOne == null) || !minusOne.IsBinaryOp || (minusOne.GetOperand(0) != current))
			return false;
		let step = minusOne.GetOperand(1) as ConstantInt;
		if ((step == null) || !(((minusOne.mOpcode == .Sub) && step.mValue.IsOne) || ((minusOne.mOpcode == .Add) && step.mValue.IsAllOnes)))
			return false;
		let phi = GetRecurrence(current, next, block);
		if (!FindCounter(block, false, true, let count, let counter) || (phi == null))
			return false;
		let start = GetTestedForNonZero(guard, preheader);
		if ((start == null) || ((start != phi.GetIncomingValue(0)) && (start != phi.GetIncomingValue(1))))
			return false;

		let location = count.DebugLoc;
		let builder = scope FoldingBuilder(guard);
		let branchLocation = builder.mLocation;
		builder.mLocation = location;
		let bits = builder.CallIntrinsic("llvm.ctpop", scope IRType[](start.mType), scope Value[](start));
		let iterations = Resize(builder, bits, counter.mType);
		var total = iterations;
		let initial = counter.GetValueFor(preheader);
		if ((initial as ConstantInt)?.mValue.IsZero != true)
			total = builder.Binary(.Add, total, initial);
		builder.mLocation = branchLocation;
		// The guard tests the number of bits, so that they are not computed in vain if it does not lead to the loop.
		let condition = (CmpInst)guard.GetOperand(0);
		let zero = builder.mContext.GetNull(iterations.mType);
		guard.SetOperand(0, (condition.GetOperand(0) == start) ? builder.Compare(condition.mPredicate, iterations, zero) :
			builder.Compare(condition.mPredicate, zero, iterations));
		Local.RecursivelyDeleteTriviallyDeadInstructions(condition, mLibrary);
		CountDown(iterations, .IUGT, .ISLE, null);
		ReplaceUsesOutside(count, total, block);
		mEvolution.ForgetLoop(mLoop);
		return true;
	}

	static Value Resize(FoldingBuilder builder, Value value, IRType type) =>
		builder.Cast((value.mType.BitWidth < type.BitWidth) ? .ZExt : .Trunc, value, type);

	// Finding the first or last set bit: do { count++; x >>= 1; } while (x != 0);

	bool RecognizeShiftToZero()
	{
		let block = mLoop.Header;
		var idiom = ShiftLoop();
		idiom.mShift = GetTestedForNonZero(block.Terminator, block) as Instruction;
		if ((idiom.mShift == null) || !IsShiftByOne(idiom.mShift))
			return false;
		idiom.mIntrinsic = (idiom.mShift.mOpcode == .Shl) ? "llvm.cttz" : "llvm.ctlz";
		let phi = GetRecurrence(idiom.mShift.GetOperand(0), idiom.mShift, block);
		if (phi == null)
			return false;
		idiom.mStart = phi.GetValueFor(mLoop.Preheader);
		// A negative number never becomes zero.
		if ((idiom.mShift.mOpcode == .AShr) && !ValueTracking.IsKnownNonNegative(idiom.mStart, .(mLayout)))
			return false;
		return FindCounter(block, true, false, out idiom.mCount, out idiom.mCounter) && InsertFindBit(idiom);
	}

	static bool IsShiftByOne(Instruction inst) => ((inst.mOpcode == .Shl) || (inst.mOpcode == .LShr) || (inst.mOpcode == .AShr))
		&& ((inst.GetOperand(1) as ConstantInt)?.mValue.IsOne == true);

	/// The loop can most likely be deleted, or the intrinsic is cheap.
	bool IsFindBitProfitable(ShiftLoop idiom, bool isZeroPoison)
	{
		int size = 0;
		for (let inst in mLoop.Header.Instructions)
			size++;
		// Two phi nodes, the shift, the count, the comparison and the branch.
		return (size == 6) || (mTarget.GetIntrinsicInstrCost(idiom.mIntrinsic, idiom.mStart.mType,
			scope Value[](idiom.mStart, idiom.mStart.mType.mContext.GetBool(isZeroPoison)), null, .SizeAndLatency) <= TargetTransformInfo.cBasic);
	}

	bool InsertFindBit(ShiftLoop idiom)
	{
		let isCounterUsed = IsUsedOutside(idiom.mCounter);
		if (isCounterUsed && IsUsedOutside(idiom.mCount))
			return false;
		// The loop runs once for 0 as well as for 1, so a count from after the increment is right only behind a test for zero.
		bool isZeroPoison = false;
		if (!isCounterUsed)
		{
			let guard = GuardBranch;
			if ((guard == null) || (GetTestedForNonZero(guard, mLoop.Preheader) != idiom.mStart))
				return false;
			isZeroPoison = true;
		}
		if (!IsFindBitProfitable(idiom, isZeroPoison))
			return false;
		MakeCountable(idiom, isZeroPoison, isCounterUsed, false);
		return true;
	}

	/// Computes the number of iterations, by which the loop then ends, and from that the count for users behind the loop.
	void MakeCountable(ShiftLoop idiom, bool isZeroPoison, bool isCounterUsed, bool stopsEarly)
	{
		let preheader = mLoop.Preheader, block = mLoop.Header;
		let builder = scope FoldingBuilder(preheader.Terminator);
		if (idiom.mShift.DebugLoc != null)
			builder.mLocation = idiom.mShift.DebugLoc;
		else
			builder.mLocation = null;
		// The counter has the value from before the last increment.
		let start = isCounterUsed ? builder.Binary(idiom.mShift.mOpcode, idiom.mStart, 1) : idiom.mStart;
		let type = start.mType;
		let zeros = builder.CallIntrinsic(idiom.mIntrinsic, scope IRType[](type), scope Value[](start, builder.mContext.GetBool(isZeroPoison)));
		var iterations = builder.Binary(.Sub, builder.GetInt(type, (.)type.BitWidth), zeros);
		if (stopsEarly)
			iterations = builder.Binary(.Sub, iterations, 1);
		var total = iterations;
		if (isCounterUsed)
			iterations = builder.Binary(.Add, iterations, 1);
		total = Resize(builder, total, idiom.mCount.mType);
		let initial = idiom.mCounter.GetValueFor(preheader);
		if (((ConstantInt)idiom.mCount.GetOperand(1)).mValue.IsOne)
		{
			if ((initial as ConstantInt)?.mValue.IsZero != true)
				total = builder.Binary(.Add, total, initial);
		}
		else
			total = builder.Binary(.Sub, initial, total);
		CountDown(iterations, .INE, .IEQ, null);
		ReplaceUsesOutside(isCounterUsed ? idiom.mCounter : idiom.mCount, total, block);
		mEvolution.ForgetLoop(mLoop);
	}

	// As before with an earlier end, for example at x < 4 where the result is the rounded logarithm.

	bool RecognizeShiftUntilLessThan()
	{
		let block = mLoop.Header, preheader = mLoop.Preheader;
		let phi = GetTestedForNotBelow(block.Terminator, block, let threshold) as PHINode;
		if ((phi == null) || (phi.GetValueFor(block) == null))
			return false;
		var idiom = ShiftLoop() { mIntrinsic = "llvm.ctlz" };
		idiom.mShift = phi.GetValueFor(block) as Instruction;
		if ((idiom.mShift == null) || (idiom.mShift.mOpcode != .LShr) || (idiom.mShift.GetOperand(0) != phi) || !IsShiftByOne(idiom.mShift))
			return false;
		idiom.mStart = phi.GetValueFor(preheader);
		if (!FindCounter(block, true, false, out idiom.mCount, out idiom.mCounter))
			return false;
		if (IsSameNumber(threshold, 2))
			return InsertFindBit(idiom);
		if (!IsSameNumber(threshold, 4) || IsUsedOutside(idiom.mCounter))
			return false;
		let guard = GuardBranch;
		if (guard == null)
			return false;
		if ((GetTestedForNotBelow(guard, preheader, let guardThreshold) != idiom.mStart) || !IsSameNumber(guardThreshold, 2))
			return false;
		if (!IsFindBitProfitable(idiom, true))
			return false;
		MakeCountable(idiom, true, false, true);
		return true;
	}

	/// The branch weights as they are for a branch with exchanged targets or not.
	static MDNode GetWeights(Instruction branch, bool isSwapped)
	{
		if (!ProfData.Extract(branch, var first, var second))
			return null;
		if (isSwapped)
			Swap!(first, second);
		return ProfData.CreateBranchWeights(branch.Context, scope uint64[](first, second));
	}

	// Searching for a set bit downwards: while ((x & mask) == 0) x <<= 1;

	bool RecognizeShiftUntilBitTest()
	{
		let block = mLoop.Header, preheader = mLoop.Preheader;
		let oldBranch = block.Terminator;
		if (!IsConditionalBranch(oldBranch))
			return false;
		let condition = InstCast.AsICmpInst(oldBranch.GetOperand(0));
		if (condition == null)
			return false;
		var predicate = condition.mPredicate;
		Value current = null, mask = null, position = null;
		let left = condition.GetOperand(0), right = condition.GetOperand(1);
		bool isMatch = predicate.IsEquality && Match(right, m_Zero())
			&& (MatchMask(left, 0, ref current, ref mask, ref position) || MatchMask(left, 1, ref current, ref mask, ref position));
		if (!isMatch)
		{
			let test = CmpInstAnalysis.DecomposeBitTestICmp(left, right, predicate, true, false, true);
			if (!test.HasValue || !test.Value.mMask.IsPowerOf2)
				return false;
			predicate = test.Value.mPred;
			current = test.Value.mX;
			mask = current.mType.mContext.GetInt(current.mType, test.Value.mMask);
			position = current.mType.mContext.GetInt(current.mType, (.)test.Value.mMask.LogBase2);
		}
		let phi = current as PHINode;
		if ((phi == null) || (phi.mParent != block))
			return false;
		let start = phi.GetValueFor(preheader);
		let next = phi.GetValueFor(block) as Instruction;
		if ((next == null) || !Match(next, m_Shl(m_Specific(phi), m_One())))
			return false;
		if (oldBranch.GetSuccessor((predicate == .IEQ) ? 0 : 1) != block)
			return false;

		let exit = mLoop.ExitBlock;
		let type = start.mType, context = type.mContext;
		let width = type.ScalarSizeInBits;
		if (mTarget.GetIntrinsicInstrCost("llvm.ctlz", type, scope Value[](context.GetPoison(type), context.GetBool(true)), null, .SizeAndLatency) > TargetTransformInfo.cBasic)
			return false;
		if (mTarget.GetArithmeticInstrCost(.Shl, type, .SizeAndLatency) > TargetTransformInfo.cBasic)
			return false;

		if (!ValueTracking.IsGuaranteedNotToBeUndefOrPoison(position))
		{
			let frozen = Freeze(position);
			if (frozen == null)
				return true;
			position = frozen;
		}

		let builder = scope FoldingBuilder(preheader.Terminator);
		builder.mLocation = phi.DebugLoc;
		let ones = context.GetAllOnes(type);
		let lowMask = builder.Binary(.Add, mask, ones, scope $"{position.Name}.lowbitmask");
		let fullMask = builder.Binary(.Or, lowMask, mask, scope $"{position.Name}.mask");
		let masked = builder.Binary(.And, start, fullMask, scope $"{start.Name}.masked");
		let zeros = builder.CallIntrinsic("llvm.ctlz", scope IRType[](type), scope Value[](masked, context.GetBool(true)), scope $"{masked.Name}.numleadingzeros");
		let wrap = (width != 2) ? InstFlags.NUW | InstFlags.NSW : InstFlags.NUW;
		let activeBits = builder.Binary(.Sub, builder.GetInt(type, (.)width), zeros, scope $"{masked.Name}.numactivebits", wrap);
		let leadingOne = builder.Binary(.Add, activeBits, ones, scope $"{masked.Name}.leadingonepos", (width > 2) ? .NSW : .None);
		let backedges = builder.Binary(.Sub, position, leadingOne, scope $"{block.Name}.backedgetakencount", .NUW | .NSW);
		let tripCount = builder.Binary(.Add, backedges, 1, scope $"{block.Name}.tripcount", wrap);

		// The values from the last iteration.
		let lastValue = builder.Binary(.Shl, start, backedges);
		Local.TakeName(lastValue, phi);
		(lastValue as Instruction)?.CopyIRFlags(next);
		// Shifting by the trip count at once is poison if all bits are shifted out.
		let mayUseTripCount = next.mFlags.HasFlag(.NSW) || next.mFlags.HasFlag(.NUW)
			|| Match(position, m_SpecificInt_ICMP(.INE, APInt(width, (.)(width - 1))));
		let lastNext = mayUseTripCount ? builder.Binary(.Shl, start, tripCount) : builder.Binary(.Shl, lastValue, 1);
		Local.TakeName(lastNext, next);
		(lastNext as Instruction)?.CopyIRFlags(next);
		ReplaceUsesOutside(phi, lastValue, block);
		ReplaceUsesOutside(next, lastNext, block);

		let induction = InsertInduction(type);
		builder.SetInsertPoint(oldBranch);
		let inductionNext = builder.Binary(.Add, induction, 1, scope $"{induction.Name}.next", wrap);
		let check = builder.Compare(.IEQ, inductionNext, tripCount, scope $"{block.Name}.ivcheck");
		let branch = builder.CondBr(check, exit, block);
		branch.SetMetadata((.)MDKind.Prof, GetWeights(oldBranch, exit == oldBranch.GetSuccessor(1)));
		oldBranch.EraseFromParent();
		induction.AddIncoming(context.GetNull(type), preheader);
		induction.AddIncoming(inductionNext, block);
		mEvolution.ForgetLoop(mLoop);
		return true;
	}

	/// An and with 1 << position, where that does not change in the loop, as the other operand.
	bool MatchMask(Value value, int index, ref Value current, ref Value mask, ref Value position)
	{
		if (value.OperatorOpcode != .And)
			return false;
		let and = (User)value;
		if (!mLoop.IsInvariant(and.GetOperand(1 - index)) || !Match(and.GetOperand(1 - index), m_Shl(m_One(), m_Value(ref position))))
			return false;
		current = and.GetOperand(index);
		mask = and.GetOperand(1 - index);
		return true;
	}

	/// Freezes a value where it is defined and lets all users use that. Null if there is no place for it.
	Value Freeze(Value value)
	{
		Instruction before;
		bool atHead = true;
		if (let inst = value as Instruction)
		{
			switch (inst.mOpcode)
			{
			case .PHI: before = inst.mParent.FirstInsertionPoint;
			case .Invoke: before = inst.GetSuccessor(0).FirstInsertionPoint;
			case .CallBr: return null;
			default: before = inst.mNext;
			}
			if (before == null)
				return null;
		}
		else
		{
			let entry = mLoop.Header.mFunc.mFirst;
			before = entry.FirstNonPhi;
			while ((before.mOpcode == .Alloca) && (before.GetOperand(0) is ConstantInt))
				before = before.mNext;
			atHead = false;
		}
		let frozen = new Instruction(.Freeze, value.mType, value);
		before.mParent.Insert(frozen, before, atHead);
		frozen.SetName(scope $"{value.Name}.fr");
		for (let record in DebugInfo.FindUsers(value, .. scope .()))
			record.ReplaceLocationValue(value, frozen);
		for (let use in value.Uses)
		{
			if (use.mUser != frozen)
				use.Set(frozen);
		}
		return frozen;
	}

	PHINode InsertInduction(IRType type)
	{
		let block = mLoop.Header;
		let phi = new PHINode(type);
		block.Insert(phi, block.mFirst, true);
		phi.SetName(scope $"{block.Name}.iv");
		return phi;
	}

	// Counting the active bits of a value: while ((value >> (i + offset)) != 0) i++;

	bool RecognizeShiftUntilZero()
	{
		let block = mLoop.Header, preheader = mLoop.Preheader;
		let oldBranch = block.Terminator;
		if (!IsConditionalBranch(oldBranch))
			return false;
		let condition = InstCast.AsICmpInst(oldBranch.GetOperand(0));
		if ((condition == null) || !condition.mPredicate.IsEquality || !Match(condition.GetOperand(1), m_Zero()))
			return false;
		Value value = null;
		Instruction amount = null;
		let shifted = condition.GetOperand(0) as Instruction;
		if ((shifted == null) || !Match(shifted, m_Shift(m_Value(ref value), m_Instruction(ref amount))) || !mLoop.IsInvariant(value))
			return false;
		let intrinsic = (shifted.mOpcode == .Shl) ? "llvm.cttz" : "llvm.ctlz";

		// The induction variable, and what is subtracted from it.
		var old = amount;
		var offset = mEvolution.GetZero(amount.mType);
		if (((amount.mOpcode == .Add) || (amount.mOpcode == .Sub)) && (amount.mFlags.HasFlag(.NSW) || ((amount.mOpcode == .Add) && amount.mFlags.HasFlag(.NUW))))
		{
			for (int i < ((amount.mOpcode == .Add) ? 2 : 1))
			{
				let variable = amount.GetOperand(i) as Instruction;
				let other = amount.GetOperand(1 - i);
				if ((variable == null) || !mLoop.IsInvariant(other))
					continue;
				old = variable;
				offset = mEvolution.GetSCEV(other);
				if (amount.mOpcode == .Add)
					offset = mEvolution.GetNegativeSCEV(offset);
				break;
			}
		}
		let phi = old as PHINode;
		if ((phi == null) || (phi.mParent != block))
			return false;
		let start = phi.GetValueFor(preheader);
		let next = phi.GetValueFor(block) as Instruction;
		if ((next == null) || !Match(next, m_Add(m_Specific(phi), m_One())))
			return false;
		let isInverted = condition.mPredicate == .INE;
		if (oldBranch.GetSuccessor(isInverted ? 0 : 1) != block)
			return false;
		// The new loop is finite, so the old one must have been.
		if ((shifted.mOpcode == .AShr) && !block.mFunc.HasFnAttribute(.MustProgress) && !mLoop.HasMustProgress
			&& !mEvolution.IsKnownNonNegative(mEvolution.GetSCEV(value)))
			return false;

		let exit = mLoop.ExitBlock;
		let type = value.mType, context = type.mContext;
		let width = type.ScalarSizeInBits;
		if (mTarget.GetIntrinsicInstrCost(intrinsic, type, scope Value[](context.GetPoison(type), context.GetBool(false)), null, .SizeAndLatency) > TargetTransformInfo.cBasic)
			return false;

		let hasNoOffset = offset.IsZero;
		let wrap = (width != 2) ? InstFlags.NUW | InstFlags.NSW : InstFlags.NUW;
		let offsetWrap = hasNoOffset ? InstFlags.NUW | InstFlags.NSW : InstFlags.NSW;
		let builder = scope FoldingBuilder(preheader.Terminator);
		builder.mLocation = phi.DebugLoc;
		let zeros = builder.CallIntrinsic(intrinsic, scope IRType[](type), scope Value[](value, context.GetBool(false)), scope $"{value.Name}.numleadingzeros");
		let activeBits = builder.Binary(.Sub, builder.GetInt(type, (.)width), zeros, scope $"{value.Name}.numactivebits", wrap);
		let offsetValue = scope SCEVExpander(mEvolution, "loop-idiom").ExpandCodeFor(offset, offset.mType, builder.mBefore);
		let withOffset = builder.Binary(.Add, activeBits, offsetValue, scope $"{activeBits.Name}.offset", offsetWrap);
		let last = builder.CallIntrinsic("llvm.smax", scope IRType[](type), scope Value[](withOffset, start), "iv.final");
		let backedges = builder.Binary(.Sub, last, start, scope $"{block.Name}.backedgetakencount", offsetWrap);
		let tripCount = builder.Binary(.Add, backedges, 1, scope $"{block.Name}.tripcount", wrap);
		ReplaceUsesOutside(phi, last, block);

		let induction = InsertInduction(type);
		builder.SetInsertPoint(block, block.FirstNonPhi, true);
		let inductionNext = builder.Binary(.Add, induction, 1, scope $"{induction.Name}.next", wrap);
		let check = builder.Compare(.IEQ, inductionNext, tripCount, scope $"{block.Name}.ivcheck");
		var newCondition = check;
		if (isInverted)
		{
			newCondition = builder.Binary(.Xor, check, context.GetBool(true));
			Local.TakeName(newCondition, condition);
		}
		let replacement = builder.Binary(.Add, induction, start, default, .NSW);
		Local.TakeName(replacement, phi);
		builder.SetInsertPoint(oldBranch);
		let branch = builder.CondBr(check, exit, block);
		branch.SetMetadata((.)MDKind.Prof, GetWeights(oldBranch, isInverted));
		oldBranch.EraseFromParent();
		induction.AddIncoming(context.GetNull(type), preheader);
		induction.AddIncoming(inductionNext, block);
		mEvolution.ForgetLoop(mLoop);

		phi.ReplaceAllUsesWith(replacement);
		phi.EraseFromParent();
		condition.ReplaceAllUsesWith(newCondition);
		condition.EraseFromParent();
		return true;
	}

	// Finding the end of a string: while (*p != 0) p++;

	bool RecognizeStrLen()
	{
		let block = mLoop.Header, preheader = mLoop.Preheader;
		if ((mLoop.UniqueExitBlock == null) || (preheader.Terminator.mOpcode != .Br))
			return false;
		int size = 0;
		for (let inst in block.Instructions)
		{
			if ((++size >= 15) || inst.MayHaveSideEffects)
				return false;
		}
		let load = InstCast.AsLoadInst(GetTestedForNonZero(block.Terminator, block));
		if ((load == null) || (load.Pointer.mType.AddressSpace != 0) || !load.mType.IsInteger)
			return false;
		SCEV start = null;
		APInt step = default;
		if (!Match(mEvolution.GetSCEV(load.Pointer), m_scev_AffineAddRec(m_SCEV(ref start), m_scev_APInt(ref step))))
			return false;
		// The steps are one character long.
		let width = load.mType.BitWidth;
		let module = block.mFunc.mModule;
		if ((width != (int)(uint32)step.ZExtOrTrunc(64).ZExtValue * 8) || ((width != 8) && (width != 16) && (width != 32)))
			return false;
		if ((width != 8) && (width != mLibrary.GetWCharSize(module) * 8))
			return false;
		// Every value from the loop has to depend on the length alone.
		let exit = mLoop.ExitBlock;
		if (exit == null)
			return false;
		for (let phi in exit.Phis)
		{
			if (!mEvolution.IsSCEVable(phi.mType))
				return false;
			let recurrence = mEvolution.GetSCEV(phi) as SCEVAddRecExpr;
			if ((recurrence == null) || !recurrence.IsAffine || !(recurrence.mOperands[1] is SCEVConstant))
				return false;
		}
		if (mAnalyses.HasFlag((width == 8) ? "disable-loop-idiom-strlen" : "disable-loop-idiom-wcslen"))
			return false;
		if (module.GetModuleFlag("NumRegisterParameters") != null)
		{
			mAnalyses.ReportUnsupported("loop-idiom: library functions with arguments in registers");
			return false;
		}
		if (!BuildLibCalls.IsLibFuncEmittable(module, mLibrary, (width == 8) ? LibFunc.Strlen : .Wcslen))
			return false;

		let end = preheader.Terminator;
		let builder = scope FoldingBuilder(end);
		builder.mLocation = mLoop.StartLocation;
		let expander = scope SCEVExpander(mEvolution, "strlen_idiom");
		let text = expander.ExpandCodeFor(start, start.mType, end);
		let length = (width == 8) ? BuildLibCalls.EmitStrLen(text, builder, module.mDataLayout, mLibrary) : BuildLibCalls.EmitWcsLen(text, builder, module.mDataLayout, mLibrary);
		let lengthSCEV = mEvolution.GetSCEV(length);
		let dead = scope List<PHINode>();
		for (let phi in exit.Phis)
		{
			let recurrence = (SCEVAddRecExpr)mEvolution.GetSCEV(phi);
			let base_ = recurrence.mOperands[0];
			// Where the base is narrower than the length, so is the result in the source.
			let total = mEvolution.GetAddExpr(base_, mEvolution.GetMulExpr(recurrence.mOperands[1], mEvolution.GetTruncateOrSignExtend(lengthSCEV, base_.mType)));
			let result = expander.ExpandCodeFor(total, total.mType, end);
			expander.Clear();
			phi.ReplaceAllUsesWith(result);
			dead.Add(phi);
		}
		for (let phi in dead)
			Local.RecursivelyDeleteDeadPHINode(phi);
		// loop-deletion only deletes loops with a known trip count.
		let branch = block.Terminator;
		branch.SetOperand(0, builder.mContext.GetBool(branch.GetSuccessor(0) != block));
		mEvolution.ForgetLoop(mLoop);
		return true;
	}
}
