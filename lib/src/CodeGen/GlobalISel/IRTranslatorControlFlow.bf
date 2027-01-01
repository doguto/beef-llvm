// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/GlobalISel/IRTranslator.cpp (terminators and what belongs to them)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.CodeGen;

extension IRTranslator
{
	/// One comparison and a branch, for a part of a switch or of a condition that was split.
	struct BranchCase
	{
		public CmpPredicate mPredicate;
		/// Always goes to the true block.
		public bool mNeedsNoCompare;
		/// If mMiddle is not null, the test is mLeft <= mMiddle && mMiddle <= mRight.
		public Value mLeft, mRight, mMiddle;
		public MachineBasicBlock mTrueBlock, mFalseBlock;
		/// The block that this goes into.
		public MachineBasicBlock mBlock;
		public MDNode mDebugLoc;
		public BranchProbability mTrueProbability = .Unknown, mFalseProbability = .Unknown;
	}

	/// What is left for the end of the block.
	List<BranchCase> mCases = new .() ~ delete _;

	bool TranslateRet(Instruction inst)
	{
		var value = (inst.NumOperands != 0) ? inst.GetOperand(0) : null;
		if ((value != null) && (mLayout.StoreSize(value.mType) == 0))
			value = null;
		Span<Register> registers = default;
		if (value != null)
			registers = GetRegisters(value);
		// The target may mess up with the insertion point, but this is not important as a return is the last instruction of the block anyway.
		return mCallLowering.LowerReturn(mBuilder, value, registers, mFuncInfo.mCanLowerReturn, mFuncInfo.mDemoteRegister);
	}

	// Edges

	void AddSuccessor(MachineBasicBlock source, MachineBasicBlock dest, BranchProbability probability = .Unknown)
	{
		if (mFuncInfo.mBPI == null)
			source.AddSuccessorWithoutProbability(dest);
		else
			source.AddSuccessor(dest, probability.IsUnknown ? GetEdgeProbability(source, dest) : probability);
	}

	BranchProbability GetEdgeProbability(MachineBasicBlock source, MachineBasicBlock dest)
	{
		// If BPI is not available, set the default probability as 1 / N, where N is the number of successors.
		if (mFuncInfo.mBPI == null)
			return .Get(1, (uint64)Math.Max(source.mSource.Terminator.NumSuccessors, 1));
		return mFuncInfo.mBPI.GetEdgeProbability(source.mSource, dest.mSource);
	}

	// Branches

	static bool IsInBlock(Value value, BasicBlock block)
	{
		let inst = value as Instruction;
		return (inst == null) || (inst.mParent == block);
	}

	/// Notes a branch for a leaf of a condition with and/or.
	void EmitBranchForMergedCondition(Value condition, MachineBasicBlock trueBlock, MachineBasicBlock falseBlock, MachineBasicBlock current,
		BranchProbability trueProbability, BranchProbability falseProbability, bool isInverted)
	{
		var result = BranchCase() { mTrueBlock = trueBlock, mFalseBlock = falseBlock, mBlock = current, mDebugLoc = mBuilder.mDebugLoc,
			mTrueProbability = trueProbability, mFalseProbability = falseProbability };
		if (let compare = condition as CmpInst)
		{
			result.mPredicate = isInverted ? compare.mPredicate.Inverse : compare.mPredicate;
			result.mLeft = compare.GetOperand(0);
			result.mRight = compare.GetOperand(1);
		}
		else
		{
			result.mPredicate = isInverted ? .INE : .IEQ;
			result.mLeft = condition;
			result.mRight = ConstantInt.True(mSource.Context);
		}
		mCases.Add(result);
	}

	/// Splits a condition with and/or into several branches.
	void FindMergedConditions(Value condition, MachineBasicBlock trueBlock, MachineBasicBlock falseBlock, MachineBasicBlock current, bool isAnd,
		BranchProbability trueProbability, BranchProbability falseProbability, bool isInverted)
	{
		// Skip over not part of the tree and remember to invert op and operands at next level.
		Value negated = null;
		if (Match(condition, m_OneUse(m_Not(m_Value(ref negated)))) && IsInBlock(negated, current.mSource))
		{
			FindMergedConditions(negated, trueBlock, falseBlock, current, isAnd, trueProbability, falseProbability, !isInverted);
			return;
		}
		let inst = condition as Instruction;
		Value a = null, b = null;
		// By De Morgan, an inverted and is an or.
		bool isInTree = false;
		if (inst != null)
		{
			if (Match(inst, m_LogicalAnd(m_Value(ref a), m_Value(ref b))))
				isInTree = isAnd != isInverted;
			else if (Match(inst, m_LogicalOr(m_Value(ref a), m_Value(ref b))))
				isInTree = isAnd == isInverted;
		}
		// If this node is not part of the or/and tree, emit it as a branch.
		if (!isInTree || !inst.HasOneUse || (inst.mParent != current.mSource) || !IsInBlock(a, current.mSource) || !IsInBlock(b, current.mSource))
		{
			EmitBranchForMergedCondition(condition, trueBlock, falseBlock, current, trueProbability, falseProbability, isInverted);
			return;
		}

		let next = mMF.CreateBlock(current.mSource);
		mMF.InsertBlock(next, current.mNext);
		let probabilities = scope List<BranchProbability>();
		// The probabilities assume that both conditions do the same share. The second branch only happens if the first one did not decide.
		if (!isAnd)
		{
			FindMergedConditions(a, trueBlock, next, current, isAnd, trueProbability / 2, trueProbability / 2 + falseProbability, isInverted);
			probabilities.Add(trueProbability / 2);
			probabilities.Add(falseProbability);
		}
		else
		{
			FindMergedConditions(a, next, falseBlock, current, isAnd, trueProbability + falseProbability / 2, falseProbability / 2, isInverted);
			probabilities.Add(trueProbability);
			probabilities.Add(falseProbability / 2);
		}
		BranchProbability.Normalize(probabilities);
		FindMergedConditions(b, trueBlock, falseBlock, next, isAnd, probabilities[0], probabilities[1], isInverted);
	}

	/// Two comparisons can do better without a branch between them.
	bool ShouldEmitAsBranches()
	{
		if (mCases.Count != 2)
			return true;
		let a = mCases[0], b = mCases[1];
		// If this is two comparisons of the same values or'd or and'd together, they will get folded into a single comparison.
		if (((a.mLeft == b.mLeft) && (a.mRight == b.mRight)) || ((a.mRight == b.mLeft) && (a.mLeft == b.mRight)))
			return false;
		// (X != null) | (Y != null) --> (X|Y) != 0
		// (X == null) & (Y == null) --> (X|Y) == 0
		if ((a.mRight == b.mRight) && (a.mPredicate == b.mPredicate) && ((a.mRight as Constant)?.IsNullValue == true))
		{
			if ((a.mPredicate == .IEQ) && (a.mTrueBlock == b.mBlock))
				return false;
			if ((a.mPredicate == .INE) && (a.mFalseBlock == b.mBlock))
				return false;
		}
		return true;
	}

	bool TranslateBr(Instruction inst)
	{
		let block = mBuilder.mBlock;
		let first = GetBlock(inst.GetSuccessor(0));
		if (inst.NumSuccessors == 1)
		{
			// If the unconditional target is the layout successor, fallthrough.
			if ((mMF.TargetMachine.mOptLevel == .None) || !block.IsLayoutSuccessor(first))
				mBuilder.BuildBr(first);
			block.AddSuccessor(first);
			return true;
		}
		let condition = inst.GetOperand(0);
		let second = GetBlock(inst.GetSuccessor(1));
		// If this is a series of conditions that are or'd or and'd together, emit this as a sequence of branches instead of setcc's
		// with and/or operations.
		let conditionInst = condition as Instruction;
		if (!mTLI.IsJumpExpensive && (conditionInst != null) && conditionInst.HasOneUse && (inst.GetMetadata((.)MDKind.Unpredictable) == null))
		{
			Value a = null, b = null, vector = null;
			let isAnd = Match(conditionInst, m_LogicalAnd(m_Value(ref a), m_Value(ref b)));
			let isOr = !isAnd && Match(conditionInst, m_LogicalOr(m_Value(ref a), m_Value(ref b)));
			if ((isAnd || isOr) && !(Match(a, m_ExtractElt(m_Value(ref vector), m_Value())) && Match(b, m_ExtractElt(m_Specific(vector), m_Value()))))
			{
				FindMergedConditions(conditionInst, first, second, block, isAnd, GetEdgeProbability(block, first), GetEdgeProbability(block, second), false);
				if (ShouldEmitAsBranches())
				{
					// Emit the branch for this block.
					EmitSwitchCase(mCases[0], block);
					mCases.RemoveAt(0);
					return true;
				}
				// Okay, we decided not to do this, remove any inserted MBB's and clear SwitchCases.
				for (int i = 1; i < mCases.Count; i++)
					mMF.EraseBlock(mCases[i].mBlock);
				mCases.Clear();
			}
		}
		EmitSwitchCase(.() { mPredicate = .IEQ, mLeft = condition, mRight = ConstantInt.True(mSource.Context), mTrueBlock = first, mFalseBlock = second,
			mBlock = block, mDebugLoc = mBuilder.mDebugLoc }, block);
		return true;
	}

	bool TranslateIndirectBr(Instruction inst)
	{
		mBuilder.BuildBrIndirect(GetRegister(inst.GetOperand(0)));
		let added = scope HashSet<BasicBlock>();
		for (int i < inst.NumSuccessors)
		{
			// It's legal for indirectbr instructions to have duplicate blocks in the destination list. We don't allow this in MIR.
			if (added.Add(inst.GetSuccessor(i)))
				mBuilder.mBlock.AddSuccessor(GetBlock(inst.GetSuccessor(i)));
		}
		return true;
	}

	// Switches

	/// Compares and branches in the block of the case, which control reaches from switchBlock.
	void EmitSwitchCase(BranchCase test, MachineBasicBlock switchBlock)
	{
		let left = GetRegister(test.mLeft);
		let oldLoc = mBuilder.mDebugLoc;
		mBuilder.mDebugLoc = test.mDebugLoc;
		defer { mBuilder.mDebugLoc = oldLoc; }
		let block = test.mBlock;
		mBuilder.SetMBB(block);
		if (test.mNeedsNoCompare)
		{
			// Branch or fall through to TrueBB.
			AddSuccessor(block, test.mTrueBlock, test.mTrueProbability);
			AddMachinePredecessor(switchBlock.mSource, test.mTrueBlock.mSource, block);
			block.NormalizeProbabilities();
			if (test.mTrueBlock != block.mNext)
				mBuilder.BuildBr(test.mTrueBlock);
			return;
		}
		let boolean = LLT.Scalar(1);
		Register condition;
		if (test.mMiddle == null)
		{
			// For conditional branch lowering, we might try to do something silly like emit an G_ICMP to compare an existing G_ICMP i1
			// result with true. If so, just re-use the existing condition vreg.
			let constant = test.mRight as ConstantInt;
			let leftType = mRegInfo.GetType(left);
			if ((leftType.Bits == 1) && (constant != null) && constant.mValue.IsOne && (test.mPredicate == .IEQ))
				condition = left;
			else
			{
				let right = GetRegister(test.mRight);
				condition = test.mPredicate.IsInt ? mBuilder.BuildICmp(test.mPredicate, boolean, left, right)[0].Reg :
					mBuilder.BuildFCmp(test.mPredicate, boolean, left, right)[0].Reg;
			}
		}
		else
		{
			let low = ((ConstantInt)test.mLeft).mValue, high = ((ConstantInt)test.mRight).mValue;
			let value = GetRegister(test.mMiddle);
			if (low.IsSignedMin)
				condition = mBuilder.BuildICmp(.ISLE, boolean, value, GetRegister(test.mRight))[0].Reg;
			else
			{
				let type = mRegInfo.GetType(value);
				let sub = mBuilder.BuildSub(type, value, left);
				let difference = mBuilder.BuildConstant(type, high - low);
				condition = mBuilder.BuildICmp(.IULE, boolean, sub, difference)[0].Reg;
			}
		}

		// Update successor info
		AddSuccessor(block, test.mTrueBlock, test.mTrueProbability);
		AddMachinePredecessor(switchBlock.mSource, test.mTrueBlock.mSource, block);
		// TrueBB and FalseBB are always different unless the incoming IR is degenerate. This only happens when running llc on weird IR.
		if (test.mTrueBlock != test.mFalseBlock)
			AddSuccessor(block, test.mFalseBlock, test.mFalseProbability);
		block.NormalizeProbabilities();
		AddMachinePredecessor(switchBlock.mSource, test.mFalseBlock.mSource, block);
		mBuilder.BuildBrCond(condition, test.mTrueBlock);
		mBuilder.BuildBr(test.mFalseBlock);
	}

	bool TranslateSwitch(Instruction inst)
	{
		let probabilities = mFuncInfo.mBPI;
		let clusters = scope List<CaseCluster>(inst.NumCases);
		for (int i < inst.NumCases)
		{
			let probability = (probabilities != null) ? probabilities.GetEdgeProbability(inst.mParent, i + 1) : BranchProbability.Get(1, (uint64)inst.NumCases + 1);
			clusters.Add(.Range(inst.GetCaseValue(i), inst.GetCaseValue(i), GetBlock(inst.GetCaseBlock(i)), probability));
		}
		let defaultBlock = GetBlock(inst.SwitchDefault);
		// Cluster adjacent cases with the same destination. We do this at all optimization levels because it's cheap to do and will make
		// codegen faster if there are many clusters.
		SwitchLowering.SortAndRangeify(clusters);
		let switchBlock = GetBlock(inst.mParent);
		// If there is only the default destination, jump there directly.
		if (clusters.IsEmpty)
		{
			switchBlock.AddSuccessor(defaultBlock);
			if (defaultBlock != switchBlock.mNext)
				mBuilder.BuildBr(defaultBlock);
			return true;
		}
		mSwitch.FindJumpTables(clusters, inst, .(), mSource.HasOptSize);
		mSwitch.FindBitTestClusters(clusters, inst);
		let value = inst.GetOperand(0);
		let work = scope List<SwitchWorkListItem>();
		work.Add(.() { mBlock = switchBlock, mFirst = 0, mLast = clusters.Count - 1, mDefaultProbability = GetEdgeProbability(switchBlock, defaultBlock) });
		while (!work.IsEmpty)
		{
			let item = work.PopBack();
			// For optimized builds, lower large range as a balanced binary tree.
			if ((item.mLast - item.mFirst + 1 > 3) && (mMF.TargetMachine.mOptLevel != .None) && !mSource.HasMinSize)
				SplitWorkItem(clusters, work, item, value, switchBlock);
			else
				LowerWorkItem(clusters, item, value, switchBlock, defaultBlock);
		}
		return true;
	}

	/// Compares with a pivot and leaves the halves for later.
	void SplitWorkItem(List<CaseCluster> clusters, List<SwitchWorkListItem> work, SwitchWorkListItem item, Value value, MachineBasicBlock switchBlock)
	{
		SwitchLowering.ComputeSplit(clusters, item, let lastLeft, let firstRight, let leftProbability, let rightProbability);
		// Use the first element on the right as pivot since we will make less-than comparisons against it.
		let pivot = clusters[firstRight].mLow;
		// New blocks will be inserted immediately after the current one.
		let place = item.mBlock.mNext;
		bool EndsAt(CaseCluster cluster, ConstantInt end) => cluster.mHigh.mValue + APInt.One(end.mValue.Width) == end.mValue;

		// We will branch to the LHS if Value < Pivot. If LHS is a single cluster, we can branch to its destination directly if it's
		// squeezed exactly in between the known lower bound and Pivot - 1.
		MachineBasicBlock left;
		let firstCluster = clusters[item.mFirst];
		if ((item.mFirst == lastLeft) && (firstCluster.mKind == .Range) && (firstCluster.mLow == item.mGreaterEqual) && EndsAt(firstCluster, pivot))
			left = firstCluster.mBlock;
		else
		{
			left = mMF.CreateBlock(item.mBlock.mSource);
			mMF.InsertBlock(left, place);
			work.Add(.() { mBlock = left, mFirst = item.mFirst, mLast = lastLeft, mGreaterEqual = item.mGreaterEqual, mLess = pivot,
				mDefaultProbability = item.mDefaultProbability / 2 });
		}
		// Similarly, we will branch to the RHS if Value >= Pivot.
		MachineBasicBlock right;
		let rightCluster = clusters[firstRight];
		if ((firstRight == item.mLast) && (rightCluster.mKind == .Range) && (item.mLess != null) && EndsAt(rightCluster, item.mLess))
			right = rightCluster.mBlock;
		else
		{
			right = mMF.CreateBlock(item.mBlock.mSource);
			mMF.InsertBlock(right, place);
			work.Add(.() { mBlock = right, mFirst = firstRight, mLast = item.mLast, mGreaterEqual = pivot, mLess = item.mLess,
				mDefaultProbability = item.mDefaultProbability / 2 });
		}
		let test = BranchCase() { mPredicate = .ISLT, mLeft = value, mRight = pivot, mTrueBlock = left, mFalseBlock = right, mBlock = item.mBlock,
			mDebugLoc = mBuilder.mDebugLoc, mTrueProbability = leftProbability, mFalseProbability = rightProbability };
		if (item.mBlock == switchBlock)
			EmitSwitchCase(test, switchBlock);
		else
			mCases.Add(test);
	}

	/// Lowers clusters with a sequence of tests.
	void LowerWorkItem(List<CaseCluster> clusters, SwitchWorkListItem item, Value value, MachineBasicBlock switchBlock, MachineBasicBlock defaultBlock)
	{
		let place = item.mBlock.mNext;
		if (mOptimizes)
		{
			// Here, we order cases by probability so the most likely case will be checked first. Clusters never overlap, so mLow decides otherwise.
			let sorted = scope List<CaseCluster>();
			for (int i = item.mFirst; i <= item.mLast; i++)
				sorted.Add(clusters[i]);
			sorted.Sort(scope (a, b) => (a.mProbability != b.mProbability) ? ((a.mProbability > b.mProbability) ? -1 : 1) :
				(a.mLow.mValue.SLt(b.mLow.mValue) ? -1 : (b.mLow.mValue.SLt(a.mLow.mValue) ? 1 : 0)));
			for (int i < sorted.Count)
				clusters[item.mFirst + i] = sorted[i];
			// Rearrange the case blocks so that the last one falls through if possible without changing the order of probabilities.
			for (int i = item.mLast - 1; i >= item.mFirst; i--)
			{
				if (clusters[i].mProbability > clusters[item.mLast].mProbability)
					break;
				if ((clusters[i].mKind == .Range) && (clusters[i].mBlock == place))
				{
					Swap!(clusters[i], clusters[item.mLast]);
					break;
				}
			}
		}

		// Compute total probability.
		let defaultProbability = item.mDefaultProbability;
		var unhandled = defaultProbability;
		for (int i = item.mFirst; i <= item.mLast; i++)
			unhandled = unhandled + clusters[i].mProbability;

		var current = item.mBlock;
		for (int i = item.mFirst; i <= item.mLast; i++)
		{
			let cluster = clusters[i];
			MachineBasicBlock fallThrough;
			bool isUnreachable = false;
			if (i == item.mLast)
			{
				// For the last cluster, fall through to the default destination.
				fallThrough = defaultBlock;
				isUnreachable = defaultBlock.mSource.FirstNonPHI.mOpcode == .Unreachable;
			}
			else
			{
				fallThrough = mMF.CreateBlock(current.mSource);
				mMF.InsertBlock(fallThrough, place);
			}
			unhandled = unhandled - cluster.mProbability;

			switch (cluster.mKind)
			{
			case .BitTests:
				let test = mSwitch.mBitTests[cluster.mIndex];
				for (let bits in test.mCases)
					mMF.InsertBlock(bits.mBlock, place);
				test.mParent = current;
				test.mDefault = fallThrough;
				test.mDefaultProbability = unhandled;
				// If the cases in bit test don't form a contiguous range, we evenly distribute the probability on the edge to Fallthrough to
				// two successors of CurMBB.
				if (!test.mIsContiguousRange)
				{
					test.mProbability = test.mProbability + defaultProbability / 2;
					test.mDefaultProbability = test.mDefaultProbability - defaultProbability / 2;
				}
				if (isUnreachable)
					test.mIsFallthroughUnreachable = true;
				// If we're in the right place, emit the bit test header right now.
				if (current == switchBlock)
				{
					EmitBitTestHeader(test, switchBlock);
					test.mIsEmitted = true;
				}
			case .JumpTable:
				let table = mSwitch.mJumpTables[cluster.mIndex];
				// The jump block hasn't been inserted yet; insert it here.
				let jumpBlock = table.mBlock;
				mMF.InsertBlock(jumpBlock, place);
				// Since the jump table block is separate from the switch block, we need to keep track of it as a machine predecessor to the
				// default block, otherwise we lose the phi edges.
				AddMachinePredecessor(switchBlock.mSource, defaultBlock.mSource, current);
				AddMachinePredecessor(switchBlock.mSource, defaultBlock.mSource, jumpBlock);
				var jumpProbability = cluster.mProbability;
				var fallthroughProbability = unhandled;
				// If the default statement is a target of the jump table, we evenly distribute the default probability to successors of CurMBB.
				// Also update the probability on the edge from JumpMBB to Fallthrough.
				for (int j < jumpBlock.mSuccessors.Count)
				{
					if (jumpBlock.mSuccessors[j] != defaultBlock)
					{
						// Also record edges from the jump table block to it's successors.
						AddMachinePredecessor(switchBlock.mSource, jumpBlock.mSuccessors[j].mSource, jumpBlock);
						continue;
					}
					jumpProbability = jumpProbability + defaultProbability / 2;
					fallthroughProbability = fallthroughProbability - defaultProbability / 2;
					if (jumpBlock.HasSuccessorProbabilities)
						jumpBlock.SetSuccessorProbability(j, defaultProbability / 2);
					jumpBlock.NormalizeProbabilities();
				}
				if (isUnreachable)
					table.mIsFallthroughUnreachable = true;
				if (!table.mIsFallthroughUnreachable)
					AddSuccessor(current, fallThrough, fallthroughProbability);
				AddSuccessor(current, jumpBlock, jumpProbability);
				current.NormalizeProbabilities();
				// The jump table header will be inserted in our current block, do the range check, and fall through to our fallthrough block.
				table.mHeaderBlock = current;
				table.mDefault = fallThrough;
				// If we're in the right place, emit the jump table header right now.
				if (current == switchBlock)
				{
					EmitJumpTableHeader(table, current);
					table.mIsEmitted = true;
				}
			case .Range:
				let isSingle = cluster.mLow == cluster.mHigh;
				// If Fallthrough is unreachable, fold away the comparison. The false probability is the sum of all unhandled cases.
				EmitSwitchCase(.() { mPredicate = isSingle ? .IEQ : .ISLE, mNeedsNoCompare = isUnreachable, mLeft = isSingle ? value : cluster.mLow,
					mRight = isSingle ? cluster.mLow : cluster.mHigh, mMiddle = isSingle ? null : value, mTrueBlock = cluster.mBlock, mFalseBlock = fallThrough,
					mBlock = current, mDebugLoc = mBuilder.mDebugLoc, mTrueProbability = cluster.mProbability, mFalseProbability = unhandled }, switchBlock);
			}
			current = fallThrough;
		}
	}

	/// Checks the range and computes the index.
	void EmitJumpTableHeader(JumpTableBlock table, MachineBasicBlock block)
	{
		let builder = scope MachineIRBuilder(block, null) { mDebugLoc = mBuilder.mDebugLoc };
		let type = TypeOf(table.mValue.mType);
		// Subtract the lowest switch case value from the value being switched on.
		let value = GetRegister(table.mValue);
		let first = builder.BuildConstant(type, table.mFirst);
		var index = builder.BuildSub(type, value, first);
		// This value may be smaller or larger than the target's pointer type, and therefore require extension or truncating.
		let indexType = LLT.Scalar(PointerType.Bits);
		index = builder.BuildZExtOrTrunc(indexType, index);
		table.mRegister = index[0].Reg;
		if (table.mIsFallthroughUnreachable)
		{
			if (table.mBlock != block.mNext)
				builder.BuildBr(table.mBlock);
			return;
		}
		// Emit the range check for the jump table, and branch to the default block for the switch statement if the value being switched on
		// exceeds the largest case in the switch.
		let last = GetRegister(ConstantInt.Get(mSource.Context, table.mLast - table.mFirst));
		let limit = builder.BuildZExtOrTrunc(indexType, last);
		let compare = builder.BuildICmp(.IUGT, LLT.Scalar(1), index, limit);
		builder.BuildBrCond(compare, table.mDefault);
		// Avoid emitting unnecessary branches to the next block.
		if (table.mBlock != block.mNext)
			builder.BuildBr(table.mBlock);
	}

	void EmitJumpTable(JumpTableBlock table)
	{
		let builder = scope MachineIRBuilder(table.mBlock, null) { mDebugLoc = mBuilder.mDebugLoc };
		let address = builder.BuildJumpTable(PointerType, table.mTable);
		builder.BuildBrJT(address[0].Reg, table.mTable, table.mRegister);
	}

	/// Checks the range and computes the number of the bit.
	void EmitBitTestHeader(BitTestBlock test, MachineBasicBlock block)
	{
		mBuilder.SetMBB(block);
		// Subtract the minimum value.
		let value = GetRegister(test.mValue);
		let type = mRegInfo.GetType(value);
		let first = mBuilder.BuildConstant(type, test.mFirst);
		let range = mBuilder.BuildSub(type, value, first);
		let pointerBits = PointerType.Bits;
		var maskType = type;
		if ((type.Bits > pointerBits) || !MathExtras.IsPowerOf2((uint64)type.Bits))
			maskType = LLT.Scalar(pointerBits);
		else
		{
			// Ensure that the type will fit the mask value.
			for (let bits in test.mCases)
			{
				if (!MathExtras.IsUIntN(type.Bits, bits.mMask))
				{
					maskType = LLT.Scalar(pointerBits);
					break;
				}
			}
		}
		test.mRegister = (type != maskType) ? mBuilder.BuildZExtOrTrunc(maskType, range)[0].Reg : range[0].Reg;
		test.mRegisterVT = MVT.Integer(maskType.Bits);
		let next = test.mCases[0].mBlock;
		if (!test.mIsFallthroughUnreachable)
			AddSuccessor(block, test.mDefault, test.mDefaultProbability);
		AddSuccessor(block, next, test.mProbability);
		block.NormalizeProbabilities();
		if (!test.mIsFallthroughUnreachable)
		{
			// Conditional branch to the default block.
			let limit = mBuilder.BuildConstant(type, test.mRange);
			let compare = mBuilder.BuildICmp(.IUGT, LLT.Scalar(1), range, limit);
			mBuilder.BuildBrCond(compare, test.mDefault);
		}
		// Avoid emitting unnecessary branches to the next block.
		if (next != block.mNext)
			mBuilder.BuildBr(next);
	}

	void EmitBitTestCase(BitTestBlock test, MachineBasicBlock next, BranchProbability probabilityToNext, BitTestBlock.Case bits)
	{
		let block = bits.mBlock;
		mBuilder.SetMBB(block);
		let type = LLT.Of(test.mRegisterVT);
		let boolean = LLT.Scalar(1);
		let mask = APInt(64, bits.mMask);
		let count = mask.PopCount();
		Register compare;
		if (count == 1)
		{
			// Testing for a single bit; just compare the shift count with what it would need to be to shift a 1 bit in that position.
			let position = mBuilder.BuildConstant(type, mask.CountTrailingZeros());
			compare = mBuilder.BuildICmp(.IEQ, boolean, test.mRegister, position)[0].Reg;
		}
		else if (test.mRange == APInt(test.mRange.Width, (uint64)count))
		{
			// There is only one zero bit in the range, test for it directly.
			let position = mBuilder.BuildConstant(type, mask.CountTrailingOnes());
			compare = mBuilder.BuildICmp(.INE, boolean, test.mRegister, position)[0].Reg;
		}
		else
		{
			// Make desired shift.
			let one = mBuilder.BuildConstant(type, 1);
			let shifted = mBuilder.BuildShl(type, one, test.mRegister);
			// Emit bit tests and jumps.
			let maskConstant = mBuilder.BuildConstant(type, (int64)bits.mMask);
			let masked = mBuilder.BuildAnd(type, shifted, maskConstant);
			let zero = mBuilder.BuildConstant(type, 0);
			compare = mBuilder.BuildICmp(.INE, boolean, masked, zero)[0].Reg;
		}
		AddSuccessor(block, bits.mTarget, bits.mProbability);
		AddSuccessor(block, next, probabilityToNext);
		// The sum need not be one, as these are relative probabilities.
		block.NormalizeProbabilities();
		// Record the fact that the IR edge from the header to the bit test target will go through our new block. Needed for PHIs to have nodes added.
		AddMachinePredecessor(test.mParent.mSource, bits.mTarget.mSource, block);
		mBuilder.BuildBrCond(compare, bits.mTarget);
		// Avoid emitting unnecessary branches to the next block.
		if (next != block.mNext)
			mBuilder.BuildBr(next);
	}

	// Calls with several successors

	bool TranslateInvoke(CallBase call)
	{
		let pad = call.UnwindDest;
		let func = call.CalledFunction;
		// FIXME: support invoking patchpoint and statepoint intrinsics.
		if ((func != null) && func.IsIntrinsic)
			return false;
		// FIXME: support Windows dllimport function calls.
		if (func?.mDLLStorage == .Import)
			return false;
		// FIXME: support whatever these are.
		if ((call.FindBundle("deopt") >= 0) || (call.FindBundle("cfguardtarget") >= 0))
			return false;
		// FIXME: support Windows exception handling.
		if (!(pad.FirstNonPHI is LandingPadInst))
			return false;

		// Emit the actual call, bracketed by EH_LABELs so that the MF knows about the region covered by the try.
		mBuilder.BuildInstr(TargetOpcode.G_INVOKE_REGION_START);
		let begin = mMF.mContext.CreateTempSymbol();
		mBuilder.BuildInstr(TargetOpcode.EH_LABEL).Add(.Symbol(begin));
		if (!(call.IsInlineAsm ? TranslateInlineAsm(call) : TranslateCallBase(call)))
			return false;
		let end = mMF.mContext.CreateTempSymbol();
		mBuilder.BuildInstr(TargetOpcode.EH_LABEL).Add(.Symbol(end));

		let block = mBuilder.mBlock;
		let normal = GetBlock(call.NormalDest), unwind = GetBlock(pad);
		let probability = (mFuncInfo.mBPI != null) ? mFuncInfo.mBPI.GetEdgeProbability(block.mSource, pad) : BranchProbability.Zero;
		// Update successor info.
		AddSuccessor(block, normal);
		unwind.mIsEHPad = true;
		AddSuccessor(block, unwind, probability);
		block.NormalizeProbabilities();
		mMF.GetLandingPad(unwind).mRanges.Add((begin, end));
		mBuilder.BuildBr(normal);
		return true;
	}

	/// The intrinsics that upstream supports with callbr are those of other targets.
	bool TranslateCallBr(CallBase call) => false;

	bool TranslateLandingPad(LandingPadInst inst)
	{
		let block = mBuilder.mBlock;
		block.mIsEHPad = true;
		// If there aren't registers to copy the values into (e.g., during SjLj exceptions), then don't bother.
		let personality = mSource.Personality;
		let pointer = mTLI.GetExceptionPointerRegister(personality);
		let selector = mTLI.GetExceptionSelectorRegister(personality);
		if (!pointer.IsValid && !selector.IsValid)
			return true;
		// If landingpad's return type is token type, there are no such values either.
		if (inst.mType.IsToken)
			return true;
		// Add a label to mark the beginning of the landing pad. Deletion of the landing pad can thus be detected.
		mBuilder.BuildInstr(TargetOpcode.EH_LABEL).Add(.Symbol(mMF.AddLandingPad(block, inst)));
		let undef = mRegInfo.CreateGeneric(TypeOf(inst.mType));
		mBuilder.BuildUndef(undef);

		// Mark exception register as live in.
		if (!pointer.IsValid)
			return false;
		block.AddLiveIn(pointer.Physical);
		let results = GetRegisters(inst);
		mBuilder.BuildCopy(results[0], pointer);
		if (!selector.IsValid)
			return false;
		block.AddLiveIn(selector.Physical);
		let wide = mRegInfo.CreateGeneric(TypeOf(inst.mType.mContained[0]));
		mBuilder.BuildCopy(wide, selector);
		mBuilder.BuildCast(results[1], wide);
		return true;
	}

	// The end of a block

	/// Emits the blocks that lowering a switch has left for later, and the check of the stack protector.
	bool FinalizeBlock(BasicBlock source, MachineBasicBlock block)
	{
		for (let test in mSwitch.mBitTests)
		{
			// Emit header first, if it wasn't already emitted.
			if (!test.mIsEmitted)
				EmitBitTestHeader(test, test.mParent);
			var unhandled = test.mProbability;
			let count = test.mCases.Count;
			for (int i < count)
			{
				let bits = test.mCases[i];
				unhandled = unhandled - bits.mProbability;
				// If all cases cover a contiguous range, it is not necessary to jump to the default block after the last bit test fails. This is
				// because the range check during bit test header creation has guaranteed that every case here doesn't go outside the range. In
				// this case, there is no need to perform the last bit test, as it will always be true. Instead, make the second-to-last bit-test
				// fall through to the target of the last bit test, and delete the last bit test.
				let skipsLast = (test.mIsContiguousRange || test.mIsFallthroughUnreachable) && (i + 2 == count);
				let next = skipsLast ? test.mCases[i + 1].mTarget : ((i + 1 == count) ? test.mDefault : test.mCases[i + 1].mBlock);
				EmitBitTestCase(test, next, unhandled, bits);
				if (skipsLast)
				{
					// We need to record the replacement phi edge here that normally happens in emitBitTestCase before we delete the case,
					// otherwise the phi edge will be lost.
					AddMachinePredecessor(test.mParent.mSource, test.mCases[count - 1].mTarget.mSource, bits.mBlock);
					// Since we're not going to use the final bit test, remove it.
					test.mCases.PopBack();
					break;
				}
			}
			// This is "default" BB. We have two jumps to it. From "header" BB and from last "case" BB, unless the latter was skipped.
			AddMachinePredecessor(test.mParent.mSource, test.mDefault.mSource, test.mParent);
			if (!test.mIsContiguousRange)
				AddMachinePredecessor(test.mParent.mSource, test.mDefault.mSource, test.mCases.Back.mBlock);
		}
		for (let table in mSwitch.mJumpTables)
		{
			// Emit header first, if it wasn't already emitted.
			if (!table.mIsEmitted)
				EmitJumpTableHeader(table, table.mHeaderBlock);
			EmitJumpTable(table);
		}
		mSwitch.Clear();
		for (let test in mCases)
			EmitSwitchCase(test, mBuilder.mBlock);
		mCases.Clear();

		// Check if we need to generate stack-protector guard checks.
		if ((mAnalyses.mStackProtector == null) || !mAnalyses.mStackProtector.ShouldEmitSDCheck(source))
			return true;
		mStackCheck.Initialize(source, block);
		// Splice the terminator of ParentMBB into SuccessMBB.
		mStackCheck.mSuccess.Splice(null, block, SelectionDAGISel.FindSplitPoint(block, mMF.mInstrInfo), null);
		// Add compare/jump on neq/jump to the parent BB.
		if (!EmitStackCheck(block))
			return false;
		// CodeGen Failure MBB if we have not codegened it yet.
		if (mStackCheck.mFailure.IsEmpty && !EmitStackCheckFailure(mStackCheck.mFailure))
			return false;
		// Clear the Per-BB State.
		mStackCheck.mParent = mStackCheck.mSuccess = null;
		return true;
	}

	/// Compares the slot with the guard at the end of the block.
	bool EmitStackCheck(MachineBasicBlock block)
	{
		mBuilder.SetInsertPt(block, null);
		// First create the loads to the guard/stack slot for the comparison.
		let memoryType = LLT.Of(mTLI.GetPointerMemTy(mLayout));
		let index = mMF.mFrame.mStackProtectorIndex;
		let slot = mBuilder.BuildFrameIndex(PointerType, index);
		let alignment = mLayout.PreferredAlign(mSource.Context.GetPointer(0));
		let stored = mBuilder.BuildLoad(memoryType, slot, .FixedStack(mMF, index), alignment, .Load | .Volatile);
		// Microsoft's variants of it are left to the other selector, as upstream does.
		if (mTLI.UseStackGuardXorFP || (mTLI.GetSSPStackGuardCheck(mSource.mModule) != null))
			return false;
		// Emit a volatile load to retrieve the stack guard value.
		let global = mTLI.GetSDagStackGuard(mSource.mModule);
		if (global == null)
			return false;
		// Upstream says for this load that it reads the slot.
		let guard = mBuilder.BuildLoad(memoryType, GetRegister(global), .FixedStack(mMF, index), alignment, .Load | .Volatile);
		// If the guard/stackslot do not equal, branch to failure MBB.
		let compare = mBuilder.BuildICmp(.INE, LLT.Scalar(1), guard, stored);
		mBuilder.BuildBrCond(compare, mStackCheck.mFailure);
		mBuilder.BuildBr(mStackCheck.mSuccess);
		return true;
	}

	/// Calls the handler, which does not return.
	bool EmitStackCheckFailure(MachineBasicBlock block)
	{
		mBuilder.SetInsertPt(block, null);
		let info = scope GCallInfo();
		info.mCallConv = mTLI.GetLibcallCallingConv(.STACKPROTECTOR_CHECK_FAIL);
		info.mCallee = .External(mMF.CreateSymbolName(mTLI.GetLibcallName(.STACKPROTECTOR_CHECK_FAIL)));
		info.mOrigRet = new CallArgInfo(Span<Register>(), mSource.Context.VoidType, 0);
		if (!mCallLowering.LowerCall(mBuilder, info))
			return false;
		// Emit a trap instruction if we are required to do so.
		let options = mMF.TargetMachine.mOptions;
		if (options.mTrapUnreachable && !options.mNoTrapAfterNoreturn)
			mBuilder.BuildInstr(TargetOpcode.G_TRAP);
		return true;
	}
}
