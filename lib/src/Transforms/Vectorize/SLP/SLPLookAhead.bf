// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: LookAheadHeuristics, VLOperands
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.Transforms.Vectorize.SLPUtils;

namespace BeefLLVM.Transforms.Vectorize;

extension BoUpSLP
{
	// The hard-coded scores listed here are not very important, though it shall be higher for better matches to improve the resulting cost. When
	// computing the scores of matching one sub-tree with another, we are basically counting the number of values that are matching. So even if
	// all scores are set to 1, we would still get a decent matching result. However, sometimes we have to break ties. For example we may have
	// to choose between matching loads vs matching opcodes. This is what these scores are helping us with: they provide the order of
	// preference. Also, this is important if the scalar is externally used or used in another tree entry node in the different lane.

	/// Loads from consecutive memory addresses, e.g. load(A[i]), load(A[i+1]).
	const int cScoreConsecutiveLoads = 4;
	/// The same load multiple times. This should have a better score than cScoreSplat because it in x86 for a 2-lane vector we can represent it
	/// with `movddup (%reg), xmm0` which has a throughput of 0.5 versus 0.5 for a vector load and 1.0 for a broadcast.
	const int cScoreSplatLoads = 3;
	/// Loads from reversed memory addresses, e.g. load(A[i+1]), load(A[i]).
	const int cScoreReversedLoads = 3;
	const int cScoreMaskedGatherCandidate = 1;
	/// Extractions from same vector and consecutive indexes.
	const int cScoreConsecutiveExtracts = 4;
	const int cScoreReversedExtracts = 3;
	const int cScoreConstants = 2;
	const int cScoreSameOpcode = 2;
	/// Instructions with alt opcodes (e.g, add + sub).
	const int cScoreAltOpcodes = 1;
	/// Identical instructions (a.k.a. splat or broadcast).
	const int cScoreSplat = 1;
	/// Matching with an undef is preferable to failing.
	const int cScoreUndef = 1;
	const int cScoreFail = 0;
	const int cScoreAllUserVectorized = 1;

	/// Scores candidates for two consecutive lanes.
	struct LookAheadHeuristics
	{
		BoUpSLP mR;
		/// Total number of lanes (aka vectorization factor).
		int mNumLanes;
		/// The maximum recursion depth for accumulating score.
		int mMaxLevel;

		public this(BoUpSLP r, int numLanes, int maxLevel)
		{
			mR = r;
			mNumLanes = numLanes;
			mMaxLevel = maxLevel;
		}

		bool AreAllUsersVectorized(Value value, Instruction user1, Instruction user2)
		{
			for (let use in value.Uses)
			{
				if ((use.mUser != user1) && (use.mUser != user2) && !mR.IsVectorized(use.mUser))
					return false;
			}
			return true;
		}

		/// The values are in the same node.
		int ScoreSameEntryOrFail(Value v1, Value v2)
		{
			for (let entry in mR.GetTreeEntries(v2))
			{
				if (ContainsEntry(mR.GetTreeEntries(v1), entry))
					return cScoreSplatLoads;
			}
			return cScoreFail;
		}

		/// The score of placing the values in consecutive lanes. The instructions are their users. Also, checks if the values are compatible with
		/// instructions in mainAltOps.
		int GetShallowScore(Value v1, Value v2, Instruction user1, Instruction user2, Span<Value> mainAltOps)
		{
			if (!mR.IsValidElementType(v1.mType) || !mR.IsValidElementType(v2.mType))
				return cScoreFail;
			if (v1 == v2)
			{
				// A broadcast of a load can be cheaper on some targets, if its users won't need to be extracted.
				if (IsOpcode(v1, .Load) && mR.mTarget.IsLegalBroadcastLoad(v1.mType, mNumLanes) &&
					((v1.NumUses == mNumLanes) || (!v1.HasNUsesOrMore(cUsesLimit) && AreAllUsersVectorized(v1, user1, user2))))
					return cScoreSplatLoads;
				return cScoreSplat;
			}
			if (IsOpcode(v1, .Load) && IsOpcode(v2, .Load))
			{
				let load1 = (MemoryInst)v1, load2 = (MemoryInst)v2;
				if ((load1.mParent != load2.mParent) || !load1.IsSimple || !load2.IsSimple)
					return ScoreSameEntryOrFail(v1, v2);
				let distance = PointerDistance.GetPointersDiff(load1.mType, load1.Pointer, load2.mType, load2.Pointer, mR.mLayout, mR.mEvolution, true) ?? 0;
				if (distance == 0)
				{
					if ((ValueTracking.GetUnderlyingObject(load1.Pointer) == ValueTracking.GetUnderlyingObject(load2.Pointer)) &&
						mR.mTarget.IsLegalMaskedGather(GetWidenedType(load1.mType, mNumLanes), load1.mAlign))
						return cScoreMaskedGatherCandidate;
					return ScoreSameEntryOrFail(v1, v2);
				}
				// The distance is too large - still may be profitable to use masked loads/gathers.
				if (Math.Abs(distance) > mNumLanes / 2)
					return cScoreMaskedGatherCandidate;
				// This still will detect consecutive loads, but we might have "holes" in some cases. It is ok for non-power-2 vectorization and may
				// produce better results. It should not affect current vectorization.
				return (distance > 0) ? cScoreConsecutiveLoads : cScoreReversedLoads;
			}
			let c1 = v1 as Constant, c2 = v2 as Constant;
			// Consider constants and buildvector compatible.
			if (((c1 != null) && ((c2 != null) || IsOpcode(v2, .InsertElement))) || ((c2 != null) && IsOpcode(v1, .InsertElement)))
				return cScoreConstants;
			// Extracts from consecutive indexes of the same vector better score as the extracts could be optimized away.
			if (IsOpcode(v1, .ExtractElement) && (((User)v1).GetOperand(1) is ConstantInt))
			{
				let vector1 = ((User)v1).GetOperand(0);
				// Undefs are always profitable for extractelements. Compiler can easily combine poison and extractelement <non-poison> or undef and
				// extractelement <poison>. But combining undef + extractelement <non-poison-but-may-produce-poison> requires some extra operations.
				if (v2 is UndefValue)
					return ((v2 is PoisonValue) || IsUndefVector(vector1)) ? cScoreConsecutiveExtracts : cScoreSameOpcode;
				if (IsOpcode(v2, .ExtractElement))
				{
					let vector2 = ((User)v2).GetOperand(0), position2 = ((User)v2).GetOperand(1);
					if (position2 is UndefValue)
						return cScoreConsecutiveExtracts;
					if (let index2 = position2 as ConstantInt)
					{
						if (IsUndefVector(vector2) && (vector2.mType == vector1.mType))
							return cScoreConsecutiveExtracts;
						if (vector2 != vector1)
							return cScoreAltOpcodes;
						let distance = (int32)(index2.mValue.ZExtValue - ((ConstantInt)((User)v1).GetOperand(1)).mValue.ZExtValue);
						if (distance == 0)
							return cScoreSplat;
						// The distance is too large - still may be profitable to use shuffles.
						if (Math.Abs(distance) > mNumLanes / 2)
							return cScoreSameOpcode;
						return (distance > 0) ? cScoreConsecutiveExtracts : cScoreReversedExtracts;
					}
				}
				return ScoreSameEntryOrFail(v1, v2);
			}
			let i1 = v1 as Instruction, i2 = v2 as Instruction;
			if ((i1 != null) && (i2 != null))
			{
				if (i1.mParent != i2.mParent)
					return ScoreSameEntryOrFail(v1, v2);
				let ops = scope List<Value>();
				ops.AddRange(mainAltOps);
				ops.Add(i1);
				ops.Add(i2);
				let state = mR.GetSameOpcode(ops);
				// Note: Only consider instructions with <= 2 operands to avoid complexity explosion.
				if (state.IsValid && ((OperandCountOf(state.mMainOp) <= 2) || !mainAltOps.IsEmpty || !state.IsAltShuffle))
				{
					bool haveSameCount = true;
					for (let op in ops)
						haveSameCount &= (op is PoisonValue) || (OperandCountOf((Instruction)op) == OperandCountOf(state.mMainOp));
					if (haveSameCount)
						return state.IsAltShuffle ? cScoreAltOpcodes : cScoreSameOpcode;
				}
			}
			if ((i1 != null) && (v2 is PoisonValue))
				return cScoreSameOpcode;
			if (v2 is UndefValue)
				return cScoreUndef;
			return ScoreSameEntryOrFail(v1, v2);
		}

		/// Go through the operands recursively until the maximum level, and return the cumulative score. The users are null at the beginning of
		/// the recursion.
		///
		/// For example:
		///  A[0]  B[0]  A[1]  B[1]  C[0] D[0]  B[1] A[1]
		///     \ /         \ /         \ /        \ /
		///      +           +           +          +
		///     G1          G2          G3         G4
		/// The function will try to match the nodes at each level recursively, accumulating the score. It starts from matching the additions at
		/// level 0, then moves on to the loads (level 1). The score of G1 and G2 is higher than G1 and G3, because {A[0],A[1]} and {B[0],B[1]}
		/// match with cScoreConsecutiveLoads, while {A[0],C[0]} has a score of cScoreFail. Please note that the order of the operands does not
		/// matter, as we evaluate the score of all profitable combinations of operands. In other words the score of G1 and G4 is the same as G1
		/// and G2. This heuristic is based on ideas described in:
		///   Look-ahead SLP: Auto-vectorization in the presence of commutative operations, CGO 2018 by Vasileios Porpodas, Rodrigo C. O. Rocha,
		///   Luis F. W. Goes
		public int GetScoreAtLevelRec(Value left, Value right, Instruction user1, Instruction user2, int level, Span<Value> mainAltOps)
		{
			var score = GetShallowScore(left, right, user1, user2, mainAltOps);
			// If reached MaxLevel, or if the values are not instructions, or if they are SPLAT, or if they are not consecutive, or if profitable to
			// vectorize loads or extractelements, early return the current cost.
			let i1 = left as Instruction, i2 = right as Instruction;
			if ((level == mMaxLevel) || (i1 == null) || (i2 == null) || (i1 == i2) || (score == cScoreFail))
				return score;
			let count1 = OperandCountOf(i1), count2 = OperandCountOf(i2);
			if (((i1.mOpcode == .Load) && (i2.mOpcode == .Load)) || ((count1 > 2) && (count2 > 2)) ||
				((i1.mOpcode == .ExtractElement) && (i2.mOpcode == .ExtractElement)))
				return score;
			// Contains the I2 operand indexes that got matched with I1 operands.
			let used = scope HashSet<int>();
			// Recursion towards the operands. We are trying all possible operand pairs, and keeping track of the best score.
			let isCommutative = IsCommutative(i2);
			for (int index1 < count1)
			{
				// Try to pair op1I with the best operand of I2. If I2 is commutative try all combinations.
				int bestScore = 0, best = -1;
				let from = isCommutative ? 0 : index1;
				let to = isCommutative ? count2 : Math.Min(count2, index1 + 1);
				for (int index2 = from; index2 < to; index2++)
				{
					// Skip operands already paired.
					if (used.Contains(index2))
						continue;
					let current = GetScoreAtLevelRec(OperandOf(i1, index1), OperandOf(i2, index2), i1, i2, level + 1, default);
					if ((current > cScoreFail) && (current > bestScore))
					{
						bestScore = current;
						best = index2;
					}
				}
				if (best >= 0)
				{
					// This pair was found to be best. Never revisit it.
					used.Add(best);
					score += bestScore;
				}
			}
			return score;
		}
	}

	/// Evaluate each pair and return the index of the one that has highest score deemed to have best chance to form root of profitable tree to
	/// vectorize. -1 if no candidate scored above the limit.
	public int FindBestRootPair(Span<(Value first, Value second)> candidates, int limit = cScoreFail)
	{
		let lookAhead = LookAheadHeuristics(this, 2, mOptions.mRootLookAheadMaxDepth);
		int best = limit, index = -1;
		for (int i < candidates.Length)
		{
			let score = lookAhead.GetScoreAtLevelRec(candidates[i].first, candidates[i].second, null, null, 1, default);
			if (score > best)
			{
				best = score;
				index = i;
			}
		}
		return index;
	}

	/// Holds the operands of a vector of instructions. This supports a fixed vector length for all operand vectors.
	class VLOperands
	{
		/// For each operand we need (i) the value, and (ii) the opcode that it would be attached to if the expression was in a left-linearized
		/// form. This is required to avoid illegal operand reordering.
		/// For example:
		///                         0 Op1
		///                         |/
		/// Op1 Op2   Linearized    + Op2
		///   \ /     ---------->   |/
		///    -                    -
		///
		/// Op1 - Op2            (0 + Op1) - Op2
		///
		/// Value Op1 is attached to a '+' operation, and Op2 to a '-'.
		///
		/// Another way to think of this is to track all the operations across the path from the operand all the way to the root of the tree and
		/// to calculate the operation that corresponds to this path. For example, the path from Op2 to the root crosses the RHS of the '-',
		/// therefore the corresponding operation is a '-' (which matches the one in the linearized tree, as shown above).
		///
		/// For lack of a better term, we refer to this operation as Accumulated Path Operation (APO).
		struct OperandData
		{
			public Value mV;
			/// TreeEntries only allow a single opcode, or an alternate sequence of them (e.g, +, -). Therefore, we can safely use a boolean value
			/// for the APO. It is set if the value is attached to an inverse operation in the left-linearized form (e.g., Sub/Div).
			public bool mAPO;
			/// Helper data for the reordering function.
			public bool mIsUsed;

			public this(Value v, bool apo)
			{
				mV = v;
				mAPO = apo;
				mIsUsed = false;
			}
		}

		/// During operand reordering, we are trying to select the operand at lane that matches best with the operand at the neighboring lane. Our
		/// selection is based on the type of value we are looking for. For example, if the neighboring lane has a load, we need to look for a
		/// load that is accessing a consecutive address.
		enum ReorderingMode
		{
			/// Matching loads to consecutive memory addresses
			Load,
			/// Matching instructions based on opcode (same or alternate)
			Opcode,
			Constant,
			/// Matching the same instruction multiple times (broadcast)
			Splat,
			/// We failed to create a vectorizable group
			Failed
		}

		BoUpSLP mR;
		Loop mLoop;
		int mNumOperands, mNumLanes;
		OperandData[] mData ~ delete _;
		/// Best defined scores per operand and lane between the passes. Used to choose the best operand (with the highest score).
		int[] mBestScores ~ delete _;

		ref OperandData Data(int operand, int lane) => ref mData[operand * mNumLanes + lane];
		ref int BestScore(int operand, int lane) => ref mBestScores[operand * mNumLanes + lane];
		public Value GetValue(int operand, int lane) => mData[operand * mNumLanes + lane].mV;

		public this(Span<Value> values, List<List<Value>> operands, InstructionsState state, BoUpSLP r)
		{
			mR = r;
			let main = state.mMainOp;
			mLoop = r.mLoops.GetLoop(main.mParent);
			// Swapping the first "two" arguments to a commutative intrinsic produces the same result.
			mNumOperands = GetNumberOfPotentiallyCommutativeOps(main);
			mNumLanes = values.Length;
			mData = new .[mNumOperands * mNumLanes];
			mBestScores = new .[mNumOperands * mNumLanes];
			let ignored = scope List<Value>();
			for (int lane < mNumLanes)
			{
				// Our tree has just 3 nodes: the root and two operands. It is therefore trivial to get the APO. We only need to check the opcode of V
				// and whether the operand is the LHS or RHS operand. The LHS operand of both add and sub is never attached to an inverse operation in
				// the linearized form, therefore its APO is false. The RHS is true only if V is an inverse operation. Since operand reordering is
				// performed on groups of commutative operations or alternating sequences (e.g., +, -), we can safely tell the inverse operations by
				// checking commutativity.
				let value = values[lane];
				if (value is PoisonValue)
				{
					for (int i < mNumOperands)
						Data(i, lane) = .(operands[i][lane], true);
					continue;
				}
				bool isInverse;
				if (state.IsCopyableElement(value))
					isInverse = !IsCommutative(main, value, true);
				else
				{
					// We cannot check commutativity by the converted instruction because IsCommutative also examines def-use relationships.
					var stateCopy = state;
					isInverse = !IsCommutative(stateCopy.ConvertTo((Instruction)value, ignored), value);
				}
				for (int i < mNumOperands)
					Data(i, lane) = .(operands[i][lane], (i != 0) && isInverse);
			}
		}

		/// The additional score due to possible broadcasting of the elements in the lane. It is more profitable to have power-of-2 unique elements
		/// in the lane, it will be vectorized with higher probability after removing duplicates. Currently the SLP vectorizer supports only
		/// vectorization of the power-of-2 number of unique scalars.
		int GetSplatScore(int lane, int operand, int index, BitVector usedLanes)
		{
			let candidate = GetValue(index, lane), current = GetValue(operand, lane);
			if (!(candidate is Instruction) || (candidate == current) || IsOpcode(candidate, .ExtractElement))
				return 0;
			let uniques = scope Dictionary<Value, int>();
			for (int i < mNumLanes)
			{
				if (i == lane)
					continue;
				let other = GetValue(operand, i);
				if (!(other is Instruction))
					return 0;
				uniques.TryAdd(other, i);
			}
			int candidateLane = -1;
			if (uniques.TryGetValue(candidate, let found))
				candidateLane = found;
			let withCandidate = (candidateLane >= 0) ? uniques.Count : uniques.Count + 1;
			let withCurrent = uniques.ContainsKey(current) ? uniques.Count : uniques.Count + 1;
			if (withCandidate == withCurrent)
				return 0;
			return Math.Min(BitCeil(withCurrent) - withCurrent, withCurrent - BitFloor(withCurrent)) -
				(((candidateLane >= 0) && usedLanes[candidateLane]) ? withCandidate - BitFloor(withCandidate) : BitCeil(withCandidate) - withCandidate);
		}

		/// The additional score for the scalar which users are all vectorized.
		int GetExternalUseScore(int lane, int operand, int index)
		{
			let candidate = GetValue(index, lane), current = GetValue(operand, lane);
			// Do not care about number of uses for vector-like instructions (extractelement/extractvalue with constant indices), they are extracts
			// themselves and already externally used. Vectorization of such instructions does not add extra extractelement instruction, just may
			// remove it.
			if (IsVectorLikeInstWithConstOps(candidate) && IsVectorLikeInstWithConstOps(current))
				return cScoreAllUserVectorized;
			let inst = candidate as Instruction;
			return ((inst != null) && (current is Instruction) && mR.AreAllUsersVectorized(inst)) ? cScoreAllUserVectorized : 0;
		}

		/// Score scaling factor for fully compatible instructions but with different number of external uses. Allows better selection of the
		/// instructions with less external uses.
		const int cScoreScaleFactor = 10;

		/// The look-ahead score, which tells us how much the sub-trees match, the more they match the higher the score. This helps break ties in an
		/// informed way when we cannot decide on the order of the operands by just considering the immediate predecessors.
		int GetLookAheadScore(Value left, Value right, Span<Value> mainAltOps, int lane, int operand, int index, ref bool isUsed, BitVector usedLanes)
		{
			let lookAhead = LookAheadHeuristics(mR, mNumLanes, mR.mOptions.mLookAheadMaxDepth);
			let score = lookAhead.GetScoreAtLevelRec(left, right, null, null, 1, mainAltOps);
			if (score == 0)
				return 0;
			let splatScore = GetSplatScore(lane, operand, index, usedLanes);
			if (score <= -splatScore)
				return 0;
			isUsed = true;
			// Scale score to see the difference between different operands and similar operands but all vectorized/not all vectorized uses. It does
			// not affect actual selection of the best compatible operand in general, just allows to select the operand with all vectorized uses.
			return (score + splatScore) * cScoreScaleFactor + GetExternalUseScore(lane, operand, index);
		}

		/// Search all operands of the lane for the one that matches best the operand of the last lane and return its index. If no good match can be
		/// found, return -1.
		int GetBestOperand(int operand, int lane, int lastLane, Span<ReorderingMode> modes, Span<Value> mainAltOps, BitVector usedLanes)
		{
			let last = GetValue(operand, lastLane);
			let mode = modes[operand];
			if (mode == .Failed)
				return -1;
			// The linearized opcode of the operand.
			let apo = Data(operand, lane).mAPO;
			// The best operand index and its score. Sometimes we have more than one option (e.g., Opcode and Undefs), so we are using the score to
			// differentiate between the two.
			int best = -1;
			int bestScore = BestScore(operand, lane);
			// Track if the operand must be marked as used. If the operand is set to Score 1 explicitly (because of non power-of-2 unique scalars, we
			// may want to reestimate the operands again on the following iterations).
			bool isUsed = (mode == .Splat) || (mode == .Constant) || (mode == .Load);
			for (int i < mNumOperands)
			{
				let data = Data(i, lane);
				let op = data.mV;
				// Skip already selected operands. Skip if we are trying to move the operand to a position with a different opcode in the linearized
				// tree form. This would break the semantics.
				if (data.mIsUsed || (data.mAPO != apo))
					continue;
				// Look for an operand that matches the current mode.
				switch (mode)
				{
				case .Load, .Opcode:
					let isLeftToRight = lane > lastLane;
					let score = GetLookAheadScore(isLeftToRight ? last : op, isLeftToRight ? op : last, mainAltOps, lane, operand, i, ref isUsed, usedLanes);
					if ((score > bestScore) || ((score > 0) && (score == bestScore) && (i == operand)))
					{
						best = i;
						bestScore = score;
						BestScore(operand, lane) = score;
					}
				case .Constant:
					if ((op is Constant) || ((bestScore == 0) && (mLoop != null) && mLoop.IsInvariant(op)))
					{
						best = i;
						if (op is Constant)
						{
							bestScore = cScoreConstants;
							BestScore(operand, lane) = cScoreConstants;
						}
						if ((op is UndefValue) || !(op is Constant))
							isUsed = false;
					}
				case .Splat:
					if ((op == last) || ((bestScore == 0) && (op is Constant)))
					{
						isUsed = op == last;
						if (isUsed)
						{
							bestScore = cScoreSplat;
							BestScore(operand, lane) = cScoreSplat;
						}
						best = i;
					}
				default:
				}
			}
			if (best >= 0)
				Data(best, lane).mIsUsed = isUsed;
			return best;
		}

		/// The lane that we should start reordering from. This is the one which has the least number of operands that can freely move about or less
		/// profitable because it already has the most optimal set of operands.
		int GetBestLaneToStartReordering()
		{
			int min = int.MaxValue;
			int sameOpNumber = 0;
			// A simple voting algorithm to choose the lane with the least number of operands that can freely move about or less profitable because it
			// already has the most optimal set of operands. The keys stand for orders of operands.
			let keys = scope List<String>();
			defer { ClearAndDeleteItems!(keys); }
			let votes = scope List<(int count, int lane)>();
			// Try to be closer to the original results, if we have multiple lanes with same cost. If 2 lanes have the same cost, use the one with the
			// highest index.
			for (int lane = mNumLanes - 1; lane >= 0; lane--)
			{
				let key = scope String();
				let (numOfAPOs, numWithSameOpcodeParent) = GetMaxNumOperandsThatCanBeReordered(lane, key);
				int Find()
				{
					for (let known in keys)
					{
						if (known == key)
							return @known.Index;
					}
					keys.Add(new .(key));
					votes.Add((0, lane));
					return keys.Count - 1;
				}
				// Compare the number of operands that can move and choose the one with the least number.
				if (numOfAPOs < min)
				{
					min = numOfAPOs;
					sameOpNumber = numWithSameOpcodeParent;
					ClearAndDeleteItems!(keys);
					votes.Clear();
					votes[Find()] = (1, lane);
				}
				else if ((numOfAPOs == min) && (numWithSameOpcodeParent < sameOpNumber))
				{
					// Select the most optimal lane in terms of number of operands that should be moved around.
					sameOpNumber = numWithSameOpcodeParent;
					let position = Find();
					votes[position] = (1, lane);
				}
				else if ((numOfAPOs == min) && (numWithSameOpcodeParent == sameOpNumber))
				{
					let position = Find();
					votes[position].count++;
				}
			}
			// Select the lane with the minimum counter.
			int best = 0, minCount = int.MaxValue;
			for (int i = votes.Count - 1; i >= 0; i--)
			{
				if (votes[i].count < minCount)
				{
					minCount = votes[i].count;
					best = votes[i].lane;
				}
			}
			return best;
		}

		/// What getValueID of upstream tells apart.
		static int KindOf(Value value) => (value is Instruction) ? 1000000 + (int)OpcodeOf(value) : value.GetType().GetTypeId();

		/// The maximum number of operands that are allowed to be reordered for the lane and the number of compatible instructions (with the same
		/// parent/opcode). This is used as a heuristic for selecting the first lane to start operand reordering. The key describes the order of
		/// the operands.
		(int numOfAPOs, int numWithSameOpcodeParent) GetMaxNumOperandsThatCanBeReordered(int lane, String key)
		{
			// Operands with the same APO can be reordered. We therefore need to count how many of them we have for each APO. Operands with the same
			// instruction opcode and parent are more profitable since we don't need to move them in many cases, with a high probability such lane
			// already can be vectorized effectively.
			int trueCount = 0;
			bool allUndefs = true;
			int numWithSameOpcodeParent = 0;
			Instruction opcodeInst = null;
			BasicBlock parent = null;
			for (int i < mNumOperands)
			{
				let data = Data(i, lane);
				if (data.mAPO)
					trueCount++;
				// Use Boyer-Moore majority voting for finding the majority opcode and the number of times it occurs.
				if (let inst = data.mV as Instruction)
				{
					if ((opcodeInst == null) || !mR.GetSameOpcode(scope Value[](opcodeInst, inst)).IsValid || (inst.mParent != parent))
					{
						if (numWithSameOpcodeParent == 0)
						{
							numWithSameOpcodeParent = 1;
							opcodeInst = inst;
							parent = inst.mParent;
						}
						else
							numWithSameOpcodeParent--;
					}
					else
						numWithSameOpcodeParent++;
				}
				key.AppendF($"{KindOf(data.mV)},");
				allUndefs &= data.mV is UndefValue;
			}
			if (allUndefs)
			{
				key.Clear();
				return (int.MaxValue, 0);
			}
			return (Math.Max(trueCount, mNumOperands - trueCount), numWithSameOpcodeParent);
		}

		/// There are enough operands identical to the value to fill the whole vector (it is mixed with constants or loop invariant values).
		/// Note: This modifies the used flags.
		bool ShouldBroadcast(Value op, int operand, int lane)
		{
			// Small number of loads - try load matching.
			if (IsOpcode(op, .Load) && (mNumLanes == 2) && (mNumOperands == 2))
				return false;
			let apo = Data(operand, lane).mAPO;
			let isInvariant = (mLoop != null) && mLoop.IsInvariant(op);
			int count = 0;
			for (int ln < mNumLanes)
			{
				if (ln == lane)
					continue;
				// This is set to true if we found a candidate for broadcast at Lane.
				bool isFound = false;
				for (int i < mNumOperands)
				{
					ref OperandData data = ref Data(i, ln);
					if ((data.mAPO != apo) || data.mIsUsed)
						continue;
					let isConstantOp = GetValue(i, lane) is Constant;
					// Consider the broadcast candidate if:
					// 1. Same value is found in one of the operands.
					// 2. The operand in the given lane is not constant but there is a constant operand in another lane (which can be moved to the given
					// lane). In this case we can represent it as a simple permutation of constant and broadcast.
					// 2.1. If we have only 2 lanes, need to check that value in the next lane does not build same opcode sequence.
					// 3. The operand in the current lane is loop invariant (can be hoisted out) and another operand is also a loop invariant (though not a
					// constant). In this case the whole vector can be hoisted out.
					// FIXME: need to teach the cost model about this case for better estimation.
					if ((data.mV == op) ||
						(!isConstantOp && (((mNumLanes > 2) && (data.mV is Constant)) ||
							((mNumLanes == 2) && !mR.GetSameOpcode(scope Value[](op, GetValue((i + 1) % mNumOperands, ln))).IsValid && (data.mV is Constant)))) ||
						(isInvariant && !(data.mV is Constant) && !mR.GetSameOpcode(scope Value[](op, data.mV)).IsValid && mLoop.IsInvariant(data.mV)))
					{
						isFound = true;
						data.mIsUsed = data.mV == op;
						if (data.mIsUsed)
							count++;
						break;
					}
				}
				if (!isFound)
					return false;
			}
			return (mNumLanes == 2) || (count > 1);
		}

		/// There is at least single compatible operand in other lanes.
		bool CanBeVectorized(Instruction op, int operand, int lane)
		{
			let apo = Data(operand, lane).mAPO;
			for (int ln < mNumLanes)
			{
				if (ln == lane)
					continue;
				for (int i < mNumOperands)
				{
					let data = Data(i, ln);
					if ((data.mAPO != apo) || data.mIsUsed || ((mLoop != null) && mLoop.IsInvariant(data.mV)) ||
						(mR.GetSameOpcode(scope Value[](op, data.mV)).IsValid && AllSameBlock(scope Value[](op, data.mV))))
						return true;
				}
			}
			return false;
		}

		public int NumOperands => mNumOperands;

		/// The operands across all lanes.
		public void GetVL(int operand, List<Value> result)
		{
			result.Clear();
			for (int lane < mNumLanes)
				result.Add(GetValue(operand, lane));
		}

		/// No need to reorder if operands are just perfect diamond or shuffled diamond match. Do not do it only for possible broadcasts or
		/// non-power of 2 number of scalars (just for now).
		bool SkipReordering()
		{
			let unique = scope HashSet<Value>();
			for (int lane < mNumLanes)
				unique.Add(GetValue(0, lane));
			for (int i = 1; i < mNumOperands; i++)
			{
				for (int lane < mNumLanes)
				{
					if (!unique.Contains(GetValue(i, lane)))
						return false;
				}
			}
			// TODO: Check if we can remove a check for non-power-2 number of scalars after full support of non-power-2 vectorization.
			return (unique.Count != 2) && mR.HasFullVectorsOrPowerOf2(GetValue(0, 0).mType, unique.Count);
		}

		/// Performs operand reordering for 2 or more operands.
		public void Reorder()
		{
			// Each operand has its own mode. We are using this mode to help us select the instructions for each lane, so that they match best with
			// the ones we have selected so far.
			let modes = scope ReorderingMode[mNumOperands];
			// This is a greedy single-pass algorithm. We are going over each lane once and deciding on the best order right away with no
			// back-tracking. However, in order to increase its effectiveness, we start with the lane that has operands that can move the least. For
			// example, given the following lanes:
			//  Lane 0 : A[0] = B[0] + C[0]   // Visited 3rd
			//  Lane 1 : A[1] = C[1] - B[1]   // Visited 1st
			//  Lane 2 : A[2] = B[2] + C[2]   // Visited 2nd
			//  Lane 3 : A[3] = C[3] - B[3]   // Visited 4th
			// we will start at Lane 1, since the operands of the subtraction cannot be reordered. Then we will visit the rest of the lanes in a
			// circular fashion. That is, Lanes 2, then Lane 0, and finally Lane 3.
			let firstLane = GetBestLaneToStartReordering();
			for (int i < mNumOperands)
			{
				let value = GetValue(i, firstLane);
				// Keep track if we have instructions with all the same opcode on one side.
				if (let inst = value as Instruction)
				{
					if (ShouldBroadcast(inst, i, firstLane) || !CanBeVectorized(inst, i, firstLane))
						modes[i] = .Splat;
					else
						modes[i] = (inst.mOpcode == .Load) ? .Load : .Opcode;
				}
				else
				{
					// For an argument our best hope is a Splat. It may save some cost in some cases.
					modes[i] = (value is Constant) ? .Constant : .Splat;
				}
			}
			// If the initial strategy fails for any of the operand indexes, then we perform reordering again in a second pass. This helps avoid
			// assigning high priority to the failed strategy, and should improve reordering for the non-failed operand indexes.
			for (int pass < 2)
			{
				// Need to do it to avoid extra external use cost counting for shuffled matches, which may cause regressions.
				if (SkipReordering())
					break;
				bool isFailed = false;
				for (var data in ref mData)
					data.mIsUsed = false;
				// We keep the original operand order for the first lane, so reorder the rest of the lanes. We are visiting the nodes in a circular
				// fashion, using the first lane as the center point and increasing the radius distance.
				let mainAltOps = scope List<(Value first, Value second)>();
				for (int i < mNumOperands)
					mainAltOps.Add((GetValue(i, firstLane), null));
				let usedLanes = scope BitVector(mNumLanes);
				usedLanes.Add(firstLane);
				for (int distance = 1; distance < mNumLanes; distance++)
				{
					// Visit the lane on the right and then the lane on the left.
					for (int direction = 1; direction >= -1; direction -= 2)
					{
						let lane = firstLane + direction * distance;
						if ((lane < 0) || (lane >= mNumLanes))
							continue;
						usedLanes.Add(lane);
						for (int i < mNumOperands)
						{
							var ops = mainAltOps[i];
							Value[2] known = .(ops.first, ops.second);
							let best = GetBestOperand(i, lane, lane - direction, modes, .(&known[0], (ops.second != null) ? 2 : 1), usedLanes);
							// By not selecting a value, we allow the operands that follow to select a better matching value. We will get a good value in the
							// next run.
							if (best >= 0)
								Swap!(Data(i, lane), Data(best, lane));
							else
								isFailed = true;
							// Try to get the alternate opcode and follow it during analysis.
							if (ops.second == null)
							{
								let alternate = GetValue(i, lane);
								let state = mR.GetSameOpcode(scope Value[](ops.first, alternate));
								if (state.IsValid && state.IsAltShuffle)
									mainAltOps[i].second = alternate;
							}
						}
					}
				}
				// Skip second pass if the strategy did not fail.
				if (!isFailed)
					break;
			}
		}
	}
}
