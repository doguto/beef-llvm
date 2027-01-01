// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.cpp (terminators)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.CodeGen;

extension SelectionDAGBuilder
{
	bool Optimizes => mDAG.mOptLevel != .None;

	MachineBasicBlock NextBlock(MachineBasicBlock block) => block.mNext;

	void AddBranch(SDLoc loc, SDValue chain, MachineBasicBlock target) => mDAG.SetRoot(mDAG.GetNode(ISD.BR, loc, MVT.Other, chain, mDAG.GetBasicBlock(target)));

	BranchProbability GetEdgeProbability(MachineBasicBlock source, MachineBasicBlock dest)
	{
		if (mFuncInfo.mBPI == null)
			return .Get(1, (uint64)Math.Max(source.mSource.Terminator.NumSuccessors, 1));
		return mFuncInfo.mBPI.GetEdgeProbability(source.mSource, dest.mSource);
	}

	public void AddSuccessorWithProb(MachineBasicBlock source, MachineBasicBlock dest, BranchProbability probability = .Unknown)
	{
		if (mFuncInfo.mBPI == null)
			source.AddSuccessorWithoutProbability(dest);
		else
			source.AddSuccessor(dest, probability.IsUnknown ? GetEdgeProbability(source, dest) : probability);
	}

	// Returns

	void VisitRet(Instruction inst)
	{
		var chain = GetControlRoot();
		let outs = scope List<OutputArg>();
		let outValues = scope List<SDValue>();
		// Calls to @llvm.experimental.deoptimize don't generate a return value.
		if (HasTerminatingDeoptimizeCall(inst.mParent))
		{
			LowerDeoptimizingReturn();
			return;
		}
		let func = MF.mSource;
		if (!mFuncInfo.mCanLowerReturn)
		{
			// The caller has passed the address of a place for the result.
			let returned = inst.GetOperand(0);
			let pointer = mDAG.GetCopyFromReg(chain, Loc, mFuncInfo.mDemoteRegister, TLI.GetPointerTy(Layout, Layout.mAllocaAddressSpace));
			let node = GetValue(returned);
			let types = scope List<EVT>(), memoryTypes = scope List<EVT>();
			let offsets = scope List<uint64>();
			CodeGenAnalysis.ComputeValueVTs(TLI, Layout, returned.mType, types, memoryTypes, offsets);
			let chains = scope List<SDValue>(types.Count);
			let baseAlign = Layout.PreferredAlign(returned.mType);
			for (int i < types.Count)
			{
				let address = mDAG.GetObjectPtrOffset(Loc, pointer, offsets[i]);
				var part = SDValue(node.mNode, node.mResNo + (.)i);
				if (memoryTypes[i] != types[i])
					part = mDAG.GetPtrExtOrTrunc(part, Loc, memoryTypes[i]);
				chains.Add(mDAG.GetStore(chain, Loc, part, address, .UnknownStack(MF), MathExtras.CommonAlignment(baseAlign, offsets[i])));
			}
			chain = mDAG.GetNode(ISD.TokenFactor, Loc, MVT.Other, chains);
		}
		else if (inst.NumOperands != 0)
		{
			let returned = inst.GetOperand(0);
			let types = CodeGenAnalysis.ComputeValueTypes(Layout, returned.mType, .. scope List<IRType>());
			if (!types.IsEmpty)
			{
				let node = GetValue(returned);
				let convention = func.mCallingConv;
				let needsBlock = TLI.FunctionArgumentNeedsConsecutiveRegisters(returned.mType, convention, false, Layout);
				let extendKind = func.HasRetAttribute(.SExt) ? ISD.SIGN_EXTEND : (func.HasRetAttribute(.ZExt) ? ISD.ZERO_EXTEND : ISD.ANY_EXTEND);
				for (int index < types.Count)
				{
					var type = TLI.GetValueType(Layout, types[index]);
					if ((extendKind != ISD.ANY_EXTEND) && type.IsInteger)
						type = TLI.GetTypeForExtReturn(type, extendKind);
					let count = TLI.GetNumRegistersForCallingConv(convention, type);
					let partVT = TLI.GetRegisterTypeForCallingConv(convention, type);
					let parts = scope List<SDValue>();
					parts.Resize(count);
					mDAG.GetCopyToParts(Loc, .(node.mNode, node.mResNo + (.)index), parts, partVT, inst, convention, extendKind);
					ArgFlags flags = default;
					flags.mIsInReg = func.HasRetAttribute(.InReg);
					if (returned.mType.IsPointer)
					{
						flags.mIsPointer = true;
						flags.mPointerAddressSpace = (.)returned.mType.AddressSpace;
					}
					flags.mIsInConsecutiveRegs = needsBlock;
					flags.mIsInConsecutiveRegsLast = needsBlock && (index == types.Count - 1);
					if (extendKind == ISD.SIGN_EXTEND)
						flags.mIsSExt = true;
					else if (extendKind == ISD.ZERO_EXTEND)
						flags.mIsZExt = true;
					else if (func.HasRetAttribute(.NoExt))
						flags.mIsNoExt = true;
					for (let part in parts)
					{
						outs.Add(.(flags, part.SimpleType, type, types[index], 0, 0));
						outValues.Add(part);
					}
				}
			}
		}
		// Push in swifterror virtual register as the last element of Outs. This makes
		// sure swifterror virtual register will be returned in the swifterror
		// physical register.
		if (mSwiftError.mArgument != null)
		{
			let pointerVT = TLI.GetPointerTy(Layout);
			var flags = ArgFlags();
			flags.mIsSwiftError = true;
			outs.Add(.(flags, pointerVT, pointerVT, mDAG.mContext.GetPointer(0), 1, 0));
			outValues.Add(mDAG.GetRegister(mSwiftError.GetUse(inst, mFuncInfo.mBlock, mSwiftError.mArgument), pointerVT));
		}
		chain = TLI.LowerReturn(chain, func.mCallingConv, func.FunctionType.mVarArg, outs, outValues, Loc, mDAG);
		Runtime.Assert(chain.IsValid && (chain.Type == MVT.Other), "LowerReturn did not return a chain");
		mDAG.SetRoot(chain);
	}

	// Branches

	static bool IsInBlock(Value value, BasicBlock block)
	{
		let inst = value as Instruction;
		return (inst == null) || (inst.mParent == block);
	}

	/// Notes a branch for a leaf of a condition with and/or.
	void EmitBranchForMergedCondition(Value condition, MachineBasicBlock trueBlock, MachineBasicBlock falseBlock, MachineBasicBlock current, MachineBasicBlock switchBlock,
		BranchProbability trueProbability, BranchProbability falseProbability, bool isInverted)
	{
		if (let compare = condition as CmpInst)
		{
			// The operands have to be available in the new block.
			if ((current == switchBlock) || (IsExportableFromCurrentBlock(compare.GetOperand(0), current.mSource) && IsExportableFromCurrentBlock(compare.GetOperand(1), current.mSource)))
			{
				let predicate = isInverted ? compare.mPredicate.Inverse : compare.mPredicate;
				CondCode code;
				if (compare.mOpcode == .ICmp)
					code = CodeGenAnalysis.GetICmpCondCode(predicate);
				else
				{
					code = CodeGenAnalysis.GetFCmpCondCode(predicate);
					if (TLI.mTM.mOptions.mNoNaNsFPMath)
						code = CodeGenAnalysis.GetFCmpCodeWithoutNaN(code);
				}
				mSwitch.mCases.Add(.(code, compare.GetOperand(0), compare.GetOperand(1), null, trueBlock, falseBlock, current, Loc, trueProbability, falseProbability));
				return;
			}
		}
		mSwitch.mCases.Add(.(isInverted ? .SETNE : .SETEQ, condition, ConstantInt.True(mDAG.mContext), null, trueBlock, falseBlock, current, Loc, trueProbability, falseProbability));
	}

	static bool CollectInstructionDeps(List<Instruction> deps, HashSet<Instruction> known, Value value, HashSet<Instruction> necessary = null, int depth = 0)
	{
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return false;
		let inst = value as Instruction;
		if (inst == null)
			return true;
		if ((necessary != null) && necessary.Contains(inst))
			return true;
		if (!known.Add(inst))
			return true;
		deps.Add(inst);
		for (int i < inst.NumOperands)
		{
			if (!CollectInstructionDeps(deps, known, inst.GetOperand(i), necessary, depth + 1))
				return false;
		}
		return true;
	}

	/// Whether the second condition is cheap enough to compute it always.
	bool ShouldKeepJumpConditionsTogether(Instruction inst, bool isAnd, Value lhs, Value rhs, TargetLowering.CondMergingParams costs)
	{
		if ((inst.NumSuccessors != 2) || (costs.mBaseCost < 0))
			return false;
		InstructionCost threshold = costs.mBaseCost;
		if (((costs.mLikelyBias != 0) || (costs.mUnlikelyBias != 0)) && (mFuncInfo.mBPI != null))
		{
			// Upstream takes the first successor for the one of a false condition.
			bool? isLikely = null;
			if (mFuncInfo.mBPI.IsEdgeHot(inst.mParent, inst.GetSuccessor(1)))
				isLikely = true;
			else if (mFuncInfo.mBPI.IsEdgeHot(inst.mParent, inst.GetSuccessor(0)))
				isLikely = false;
			if (isLikely.HasValue)
			{
				if (isAnd == isLikely.Value)
					threshold += costs.mLikelyBias;
				else
				{
					if (costs.mUnlikelyBias < 0)
						return false;
					threshold -= costs.mUnlikelyBias;
				}
			}
		}
		if (threshold <= 0)
			return false;

		let left = scope List<Instruction>(), right = scope List<Instruction>();
		let inLeft = scope HashSet<Instruction>(), inRight = scope HashSet<Instruction>();
		CollectInstructionDeps(left, inLeft, lhs);
		// A long chain is not cheap.
		if (!CollectInstructionDeps(right, inRight, rhs, inLeft))
			return false;
		if (let rhsInst = rhs as Instruction)
		{
			if (!inLeft.Contains(rhsInst) && inRight.Add(rhsInst))
				right.Add(rhsInst);
		}

		// Instructions with other uses are computed anyway.
		let condition = inst.GetOperand(0);
		for (int round < SelectionDAG.cMaxRecursionDepth)
		{
			bool isDropped = false;
			for (let candidate in right)
			{
				bool countsHere = true;
				for (let user in candidate.Users)
				{
					if (let userInst = user as Instruction)
					{
						if ((userInst != condition) && !inRight.Contains(userInst))
						{
							countsHere = false;
							break;
						}
					}
				}
				if (!countsHere)
				{
					inRight.Remove(candidate);
					@candidate.Remove();
					isDropped = true;
					break;
				}
			}
			if (!isDropped)
				break;
		}

		InstructionCost cost = 0;
		for (let candidate in right)
		{
			cost += mTTI.GetInstructionCost(candidate, .Latency);
			if (cost > threshold)
				return false;
		}
		return true;
	}

	/// Splits a condition with and/or into several branches.
	void FindMergedConditions(Value condition, MachineBasicBlock trueBlock, MachineBasicBlock falseBlock, MachineBasicBlock current, MachineBasicBlock switchBlock, bool isAnd,
		BranchProbability trueProbability, BranchProbability falseProbability, bool isInverted)
	{
		// Skip over a not that nothing else uses.
		Value negated = null;
		if (Match(condition, m_OneUse(m_Not(m_Value(ref negated)))) && IsInBlock(negated, current.mSource))
		{
			FindMergedConditions(negated, trueBlock, falseBlock, current, switchBlock, isAnd, trueProbability, falseProbability, !isInverted);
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
		if (!isInTree || !inst.HasOneUse || (inst.mParent != current.mSource) || !IsInBlock(a, current.mSource) || !IsInBlock(b, current.mSource))
		{
			EmitBranchForMergedCondition(condition, trueBlock, falseBlock, current, switchBlock, trueProbability, falseProbability, isInverted);
			return;
		}

		let next = MF.CreateBlock(current.mSource);
		MF.InsertBlock(next, current.mNext);
		// The probabilities assume that both conditions do the same share. The second branch only happens if the first one did not decide.
		if (!isAnd)
		{
			FindMergedConditions(a, trueBlock, next, current, switchBlock, isAnd, trueProbability / 2, trueProbability / 2 + falseProbability, isInverted);
			let probabilities = scope List<BranchProbability>() { trueProbability / 2, falseProbability };
			BranchProbability.Normalize(probabilities);
			FindMergedConditions(b, trueBlock, falseBlock, next, switchBlock, isAnd, probabilities[0], probabilities[1], isInverted);
		}
		else
		{
			FindMergedConditions(a, next, falseBlock, current, switchBlock, isAnd, trueProbability + falseProbability / 2, falseProbability / 2, isInverted);
			let probabilities = scope List<BranchProbability>() { trueProbability, falseProbability / 2 };
			BranchProbability.Normalize(probabilities);
			FindMergedConditions(b, trueBlock, falseBlock, next, switchBlock, isAnd, probabilities[0], probabilities[1], isInverted);
		}
	}

	/// Two comparisons can do better without a branch between them.
	static bool ShouldEmitAsBranches(List<CaseBlock> cases)
	{
		if (cases.Count != 2)
			return true;
		let a = cases[0], b = cases[1];
		// Two comparisons of the same values become one.
		if (((a.mLeft == b.mLeft) && (a.mRight == b.mRight)) || ((a.mRight == b.mLeft) && (a.mLeft == b.mRight)))
			return false;
		// (X != null) | (Y != null) becomes (X | Y) != 0, and the same with == and &.
		if ((a.mRight == b.mRight) && (a.mCondition == b.mCondition) && ((a.mRight as Constant)?.IsNullValue == true))
		{
			if ((a.mCondition == .SETEQ) && (a.mTrueBlock == b.mBlock))
				return false;
			if ((a.mCondition == .SETNE) && (a.mFalseBlock == b.mBlock))
				return false;
		}
		return true;
	}

	void VisitBr(Instruction inst)
	{
		let block = mFuncInfo.mBlock;
		let first = mFuncInfo.GetBlock(inst.GetSuccessor(0));
		if (inst.NumSuccessors == 1)
		{
			block.AddSuccessor(first);
			if ((first != NextBlock(block)) || !Optimizes)
			{
				AddBranch(Loc, GetControlRoot(), first);
				SetValue(inst, mDAG.Root);
			}
			return;
		}

		let condition = inst.GetOperand(0);
		let second = mFuncInfo.GetBlock(inst.GetSuccessor(1));
		let isUnpredictable = inst.GetMetadata((.)MDKind.Unpredictable) != null;
		// A sequence of branches is often better than and/or of comparisons.
		let conditionInst = condition as Instruction;
		if (!TLI.IsJumpExpensive && (conditionInst != null) && conditionInst.HasOneUse && !isUnpredictable)
		{
			Value a = null, b = null, vector = null;
			let isAnd = Match(conditionInst, m_LogicalAnd(m_Value(ref a), m_Value(ref b)));
			let isOr = !isAnd && Match(conditionInst, m_LogicalOr(m_Value(ref a), m_Value(ref b)));
			if ((isAnd || isOr) && !(Match(a, m_ExtractElt(m_Value(ref vector), m_Value())) && Match(b, m_ExtractElt(m_Specific(vector), m_Value()))) &&
				!ShouldKeepJumpConditionsTogether(inst, isAnd, a, b, TLI.GetJumpConditionMergingParams(isAnd, a, b)))
			{
				FindMergedConditions(conditionInst, first, second, block, block, isAnd, GetEdgeProbability(block, first), GetEdgeProbability(block, second), false);
				let cases = mSwitch.mCases;
				if (ShouldEmitAsBranches(cases))
				{
					for (int i = 1; i < cases.Count; i++)
					{
						ExportFromCurrentBlock(cases[i].mLeft);
						ExportFromCurrentBlock(cases[i].mRight);
					}
					VisitSwitchCase(cases[0], block);
					cases.RemoveAt(0);
					return;
				}
				for (int i = 1; i < cases.Count; i++)
					MF.EraseBlock(cases[i].mBlock);
				cases.Clear();
			}
		}
		VisitSwitchCase(.(.SETEQ, condition, ConstantInt.True(mDAG.mContext), null, first, second, block, Loc, .Unknown, .Unknown, isUnpredictable), block);
	}

	/// Compares and branches in the current block.
	public void VisitSwitchCase(CaseBlock original, MachineBasicBlock switchBlock)
	{
		var test = original;
		let loc = test.mLoc;
		if (test.mCondition == .SETTRUE)
		{
			// The default is unreachable.
			AddSuccessorWithProb(switchBlock, test.mTrueBlock, test.mTrueProbability);
			switchBlock.NormalizeProbabilities();
			if (test.mTrueBlock != NextBlock(switchBlock))
				AddBranch(loc, GetControlRoot(), test.mTrueBlock);
			return;
		}

		SDValue condition;
		if (test.mMiddle == null)
		{
			var lhs = GetValue(test.mLeft);
			let memoryVT = TLI.GetMemValueType(Layout, test.mLeft.mType);
			if ((test.mRight == ConstantInt.True(mDAG.mContext)) && (test.mCondition == .SETEQ))
				condition = lhs;
			else if ((test.mRight == ConstantInt.False(mDAG.mContext)) && (test.mCondition == .SETEQ))
				condition = mDAG.GetNode(ISD.XOR, loc, lhs.Type, lhs, mDAG.GetConstant(1, loc, lhs.Type));
			else
			{
				var rhs = GetValue(test.mRight);
				// Pointers may have a different size in memory. Compare that.
				if (lhs.Type != memoryVT)
				{
					lhs = mDAG.GetPtrExtOrTrunc(lhs, Loc, memoryVT);
					rhs = mDAG.GetPtrExtOrTrunc(rhs, Loc, memoryVT);
				}
				condition = mDAG.GetSetCC(loc, MVT.i1, lhs, rhs, test.mCondition);
			}
		}
		else
		{
			// Upstream looks up the left value first, which makes a node for the constant.
			GetValue(test.mLeft);
			let low = ((ConstantInt)test.mLeft).mValue, high = ((ConstantInt)test.mRight).mValue;
			let value = GetValue(test.mMiddle);
			let type = value.Type;
			if (low.IsSignedMin)
				condition = mDAG.GetSetCC(loc, MVT.i1, value, mDAG.GetConstant(high, loc, type), .SETLE);
			else
			{
				let sub = mDAG.GetNode(ISD.SUB, loc, type, value, mDAG.GetConstant(low, loc, type));
				condition = mDAG.GetSetCC(loc, MVT.i1, sub, mDAG.GetConstant(high - low, loc, type), .SETULE);
			}
		}

		AddSuccessorWithProb(switchBlock, test.mTrueBlock, test.mTrueProbability);
		// This can happen for a switch in which both blocks were the same.
		if (test.mTrueBlock != test.mFalseBlock)
			AddSuccessorWithProb(switchBlock, test.mFalseBlock, test.mFalseProbability);
		switchBlock.NormalizeProbabilities();
		// Fall through to the true block if it is next.
		if (test.mTrueBlock == NextBlock(switchBlock))
		{
			Swap!(test.mTrueBlock, test.mFalseBlock);
			condition = mDAG.GetNode(ISD.XOR, loc, condition.Type, condition, mDAG.GetConstant(1, loc, condition.Type));
		}
		let branch = mDAG.GetNode(ISD.BRCOND, loc, MVT.Other, GetControlRoot(), condition, mDAG.GetBasicBlock(test.mTrueBlock),
			SDNodeFlags.None.With(.Unpredictable, test.mIsUnpredictable));
		if (mCurInst != null)
			mNodeMap[mCurInst] = branch;
		// Even if the false block is next: optimizations of branches look for this.
		AddBranch(loc, branch, test.mFalseBlock);
	}

	public void VisitJumpTable(JumpTableBlock table)
	{
		let type = TLI.GetJumpTableRegTy(Layout);
		let index = mDAG.GetCopyFromReg(GetControlRoot(), table.mLoc, table.mRegister, type);
		mDAG.SetRoot(mDAG.GetNode(ISD.BR_JT, table.mLoc, MVT.Other, index.GetValue(1), mDAG.GetJumpTable(table.mTable, type), index));
	}

	/// Checks the range and computes the index.
	public void VisitJumpTableHeader(JumpTableBlock table, MachineBasicBlock switchBlock)
	{
		let loc = table.mLoc;
		let value = GetValue(table.mValue);
		let type = value.Type;
		let sub = mDAG.GetNode(ISD.SUB, loc, type, value, mDAG.GetConstant(table.mFirst, loc, type));
		// The jump is in another block.
		let indexVT = TLI.GetJumpTableRegTy(Layout);
		let index = mDAG.GetZExtOrTrunc(sub, loc, indexVT);
		table.mRegister = mFuncInfo.CreateReg(indexVT);
		let copy = mDAG.GetCopyToReg(GetControlRoot(), loc, table.mRegister, index);
		let next = NextBlock(switchBlock);
		if (table.mIsFallthroughUnreachable)
		{
			if (table.mBlock != next)
				AddBranch(loc, copy, table.mBlock);
			else
				mDAG.SetRoot(copy);
			return;
		}
		let compare = mDAG.GetSetCC(loc, TLI.GetSetCCResultType(Layout, sub.Type), sub, mDAG.GetConstant(table.mLast - table.mFirst, loc, type), .SETUGT);
		let branch = mDAG.GetNode(ISD.BRCOND, loc, MVT.Other, copy, compare, mDAG.GetBasicBlock(table.mDefault));
		if (table.mBlock != next)
			AddBranch(loc, branch, table.mBlock);
		else
			mDAG.SetRoot(branch);
	}

	/// Checks the range and computes the number of the bit.
	public void VisitBitTestHeader(BitTestBlock test, MachineBasicBlock switchBlock)
	{
		let loc = Loc;
		let value = GetValue(test.mValue);
		var type = value.Type;
		let range = mDAG.GetNode(ISD.SUB, loc, type, value, mDAG.GetConstant(test.mFirst, loc, type));
		// The masks need a legal type that is wide enough.
		bool usesPointerType = !TLI.IsTypeLegal(type);
		if (!usesPointerType)
		{
			for (let bits in test.mCases)
			{
				if ((type.Bits < 64) && ((bits.mMask >> type.Bits) != 0))
				{
					usesPointerType = true;
					break;
				}
			}
		}
		var bit = range;
		if (usesPointerType)
		{
			type = TLI.GetPointerTy(Layout);
			bit = mDAG.GetZExtOrTrunc(bit, loc, type);
		}
		test.mRegisterVT = type.Simple;
		test.mRegister = mFuncInfo.CreateReg(test.mRegisterVT);
		var root = mDAG.GetCopyToReg(GetControlRoot(), loc, test.mRegister, bit);
		let first = test.mCases[0].mBlock;
		if (!test.mIsFallthroughUnreachable)
			AddSuccessorWithProb(switchBlock, test.mDefault, test.mDefaultProbability);
		AddSuccessorWithProb(switchBlock, first, test.mProbability);
		switchBlock.NormalizeProbabilities();
		if (!test.mIsFallthroughUnreachable)
		{
			let compare = mDAG.GetSetCC(loc, TLI.GetSetCCResultType(Layout, range.Type), range, mDAG.GetConstant(test.mRange, loc, range.Type), .SETUGT);
			root = mDAG.GetNode(ISD.BRCOND, loc, MVT.Other, root, compare, mDAG.GetBasicBlock(test.mDefault));
		}
		if (first != NextBlock(switchBlock))
			root = mDAG.GetNode(ISD.BR, loc, MVT.Other, root, mDAG.GetBasicBlock(first));
		mDAG.SetRoot(root);
	}

	public void VisitBitTestCase(BitTestBlock test, MachineBasicBlock next, BranchProbability probabilityToNext, Register register, BitTestBlock.Case bits,
		MachineBasicBlock switchBlock)
	{
		let loc = Loc;
		let type = test.mRegisterVT;
		let bit = mDAG.GetCopyFromReg(GetControlRoot(), loc, register, type);
		let resultVT = TLI.GetSetCCResultType(Layout, type);
		let mask = APInt(64, bits.mMask);
		let count = mask.PopCount();
		SDValue compare;
		if (count == 1)
			compare = mDAG.GetSetCC(loc, resultVT, bit, mDAG.GetConstant((uint64)mask.CountTrailingZeros(), loc, type), .SETEQ);
		else if (test.mRange == APInt(test.mRange.Width, (uint64)count))
			// All bits of the range but one.
			compare = mDAG.GetSetCC(loc, resultVT, bit, mDAG.GetConstant((uint64)mask.CountTrailingOnes(), loc, type), .SETNE);
		else
		{
			let shifted = mDAG.GetNode(ISD.SHL, loc, type, mDAG.GetConstant(1, loc, type), bit);
			let masked = mDAG.GetNode(ISD.AND, loc, type, shifted, mDAG.GetConstant(bits.mMask, loc, type));
			compare = mDAG.GetSetCC(loc, resultVT, masked, mDAG.GetConstant(0, loc, type), .SETNE);
		}
		AddSuccessorWithProb(switchBlock, bits.mTarget, bits.mProbability);
		AddSuccessorWithProb(switchBlock, next, probabilityToNext);
		switchBlock.NormalizeProbabilities();
		let branch = mDAG.GetNode(ISD.BRCOND, loc, MVT.Other, GetControlRoot(), compare, mDAG.GetBasicBlock(bits.mTarget));
		if (next != NextBlock(switchBlock))
			AddBranch(loc, branch, next);
		else
			mDAG.SetRoot(branch);
	}

	// Switches

	/// Lowers clusters with a sequence of tests.
	void LowerWorkItem(List<CaseCluster> clusters, SwitchWorkListItem item, Value value, MachineBasicBlock switchBlock, MachineBasicBlock defaultBlock)
	{
		let next = NextBlock(item.mBlock);
		if ((item.mLast == item.mFirst + 1) && (item.mBlock == switchBlock))
		{
			// Two values that differ in one bit.
			let small = clusters[item.mFirst], big = clusters[item.mLast];
			if ((small.mLow == small.mHigh) && (big.mLow == big.mHigh) && (small.mBlock == big.mBlock))
			{
				let smallValue = small.mLow.mValue, bigValue = big.mLow.mValue;
				let commonBit = bigValue ^ smallValue;
				if (commonBit.IsPowerOf2)
				{
					let node = GetValue(value);
					let type = node.Type;
					let loc = Loc;
					let or = mDAG.GetNode(ISD.OR, loc, type, node, mDAG.GetConstant(commonBit, loc, type));
					let compare = mDAG.GetSetCC(loc, MVT.i1, or, mDAG.GetConstant(bigValue | smallValue, loc, type), .SETEQ);
					AddSuccessorWithProb(switchBlock, small.mBlock, small.mProbability + big.mProbability);
					AddSuccessorWithProb(switchBlock, defaultBlock, (mFuncInfo.mBPI != null) ? mFuncInfo.mBPI.GetEdgeProbability(switchBlock.mSource, 0) : .Unknown);
					let branch = mDAG.GetNode(ISD.BRCOND, loc, MVT.Other, GetControlRoot(), compare, mDAG.GetBasicBlock(small.mBlock));
					AddBranch(loc, branch, defaultBlock);
					return;
				}
			}
		}

		if (Optimizes)
		{
			// The likely ones first.
			let sorted = scope List<CaseCluster>();
			for (int i = item.mFirst; i <= item.mLast; i++)
				sorted.Add(clusters[i]);
			sorted.Sort(scope (a, b) => (a.mProbability != b.mProbability) ? ((a.mProbability > b.mProbability) ? -1 : 1) :
				(a.mLow.mValue.SLt(b.mLow.mValue) ? -1 : (b.mLow.mValue.SLt(a.mLow.mValue) ? 1 : 0)));
			for (int i < sorted.Count)
				clusters[item.mFirst + i] = sorted[i];
			// Put one of the last that can fall through to the end.
			for (int i = item.mLast - 1; i >= item.mFirst; i--)
			{
				if (clusters[i].mProbability > clusters[item.mLast].mProbability)
					break;
				if ((clusters[i].mKind == .Range) && (clusters[i].mBlock == next))
				{
					Swap!(clusters[i], clusters[item.mLast]);
					break;
				}
			}
		}

		let defaultProbability = item.mDefaultProbability;
		var unhandled = defaultProbability;
		for (int i = item.mFirst; i <= item.mLast; i++)
			unhandled = unhandled + clusters[i].mProbability;

		var current = item.mBlock;
		// New blocks go after this one.
		var place = item.mBlock;
		mixin Insert(MachineBasicBlock block)
		{
			MF.InsertBlock(block, place.mNext);
			place = block;
		}
		for (int i = item.mFirst; i <= item.mLast; i++)
		{
			let cluster = clusters[i];
			MachineBasicBlock fallThrough;
			bool isUnreachable = false;
			if (i == item.mLast)
			{
				fallThrough = defaultBlock;
				var first = defaultBlock.mSource.FirstNonPHI;
				while (first.IsDebugOrPseudoInst)
					first = first.mNext;
				isUnreachable = first.mOpcode == .Unreachable;
			}
			else
			{
				fallThrough = MF.CreateBlock(current.mSource);
				Insert!(fallThrough);
				ExportFromCurrentBlock(value);
			}
			unhandled = unhandled - cluster.mProbability;

			switch (cluster.mKind)
			{
			case .JumpTable:
				let table = mSwitch.mJumpTables[cluster.mIndex];
				Insert!(table.mBlock);
				var jumpProbability = cluster.mProbability;
				var fallthroughProbability = unhandled;
				// If the table has the default block too, half of its probability goes there.
				let index = table.mBlock.mSuccessors.IndexOf(defaultBlock);
				if (index >= 0)
				{
					jumpProbability = jumpProbability + defaultProbability / 2;
					fallthroughProbability = fallthroughProbability - defaultProbability / 2;
					if (table.mBlock.HasSuccessorProbabilities)
						table.mBlock.SetSuccessorProbability(index, defaultProbability / 2);
					table.mBlock.NormalizeProbabilities();
				}
				if (isUnreachable && !MF.mSource.HasFnAttribute("branch-target-enforcement"))
					table.mIsFallthroughUnreachable = true;
				if (!table.mIsFallthroughUnreachable)
					AddSuccessorWithProb(current, fallThrough, fallthroughProbability);
				AddSuccessorWithProb(current, table.mBlock, jumpProbability);
				current.NormalizeProbabilities();
				table.mHeaderBlock = current;
				table.mDefault = fallThrough;
				if (current == switchBlock)
				{
					VisitJumpTableHeader(table, switchBlock);
					table.mIsEmitted = true;
				}
			case .BitTests:
				let test = mSwitch.mBitTests[cluster.mIndex];
				for (let bits in test.mCases)
					Insert!(bits.mBlock);
				test.mParent = current;
				test.mDefault = fallThrough;
				test.mDefaultProbability = unhandled;
				// Values without a case can be in the range.
				if (!test.mIsContiguousRange)
				{
					test.mProbability = test.mProbability + defaultProbability / 2;
					test.mDefaultProbability = test.mDefaultProbability - defaultProbability / 2;
				}
				if (isUnreachable)
					test.mIsFallthroughUnreachable = true;
				if (current == switchBlock)
				{
					VisitBitTestHeader(test, switchBlock);
					test.mIsEmitted = true;
				}
			case .Range:
				let isSingle = cluster.mLow == cluster.mHigh;
				let test = CaseBlock(isUnreachable ? .SETTRUE : (isSingle ? .SETEQ : .SETLE), isSingle ? value : cluster.mLow, isSingle ? cluster.mLow : cluster.mHigh,
					isSingle ? null : value, cluster.mBlock, fallThrough, current, Loc, cluster.mProbability, unhandled);
				if (current == switchBlock)
					VisitSwitchCase(test, switchBlock);
				else
					mSwitch.mCases.Add(test);
			}
			current = fallThrough;
		}
	}

	/// Compares with a pivot and leaves the halves for later.
	void SplitWorkItem(List<CaseCluster> clusters, List<SwitchWorkListItem> work, SwitchWorkListItem item, Value value, MachineBasicBlock switchBlock)
	{
		SwitchLowering.ComputeSplit(clusters, item, let lastLeft, let firstRight, let leftProbability, let rightProbability);
		let pivot = clusters[firstRight].mLow;
		var place = item.mBlock;
		bool EndsAt(CaseCluster cluster, ConstantInt end) => cluster.mHigh.mValue + APInt.One(end.mValue.Width) == end.mValue;

		// One range that ends at the pivot and starts at the known bound needs no test.
		MachineBasicBlock left;
		let firstCluster = clusters[item.mFirst];
		if ((item.mFirst == lastLeft) && (firstCluster.mKind == .Range) && (firstCluster.mLow == item.mGreaterEqual) && EndsAt(firstCluster, pivot))
			left = firstCluster.mBlock;
		else
		{
			left = MF.CreateBlock(item.mBlock.mSource);
			MF.InsertBlock(left, place.mNext);
			place = left;
			work.Add(.() { mBlock = left, mFirst = item.mFirst, mLast = lastLeft, mGreaterEqual = item.mGreaterEqual, mLess = pivot,
				mDefaultProbability = item.mDefaultProbability / 2 });
			ExportFromCurrentBlock(value);
		}
		MachineBasicBlock right;
		let rightCluster = clusters[firstRight];
		if ((firstRight == item.mLast) && (rightCluster.mKind == .Range) && (item.mLess != null) && EndsAt(rightCluster, item.mLess))
			right = rightCluster.mBlock;
		else
		{
			right = MF.CreateBlock(item.mBlock.mSource);
			MF.InsertBlock(right, place.mNext);
			work.Add(.() { mBlock = right, mFirst = firstRight, mLast = item.mLast, mGreaterEqual = pivot, mLess = item.mLess,
				mDefaultProbability = item.mDefaultProbability / 2 });
			ExportFromCurrentBlock(value);
		}

		let test = CaseBlock(.SETLT, value, pivot, null, left, right, item.mBlock, Loc, leftProbability, rightProbability);
		if (item.mBlock == switchBlock)
			VisitSwitchCase(test, switchBlock);
		else
			mSwitch.mCases.Add(test);
	}

	/// The probability of a case after another one was tested.
	static BranchProbability ScaleCaseProbability(BranchProbability probability, BranchProbability peeled)
	{
		if (peeled == .One)
			return .Zero;
		let numerator = probability.Numerator;
		let denominator = peeled.Complement.Numerator;
		return .Get(numerator, Math.Max(numerator, denominator));
	}

	/// Tests a very likely case first. Returns the block for the rest.
	MachineBasicBlock PeelDominantCaseCluster(Instruction inst, List<CaseCluster> clusters, ref BranchProbability peeled)
	{
		let switchBlock = mFuncInfo.mBlock;
		if ((CodeGenTuning.sSwitchPeelThreshold > 100) || (mFuncInfo.mBPI == null) || (clusters.Count < 2) || !Optimizes || MF.mSource.HasMinSize)
			return switchBlock;
		var top = BranchProbability.Get((uint32)CodeGenTuning.sSwitchPeelThreshold, 100);
		int index = -1;
		for (int i < clusters.Count)
		{
			if (clusters[i].mProbability < top)
				continue;
			top = clusters[i].mProbability;
			index = i;
		}
		if (index < 0)
			return switchBlock;
		let rest = MF.CreateBlock(switchBlock.mSource);
		MF.InsertBlock(rest, switchBlock.mNext);
		ExportFromCurrentBlock(inst.GetOperand(0));
		LowerWorkItem(clusters, .() { mBlock = switchBlock, mFirst = index, mLast = index, mDefaultProbability = top.Complement }, inst.GetOperand(0), switchBlock, rest);
		clusters.RemoveAt(index);
		for (var cluster in ref clusters)
			cluster.mProbability = ScaleCaseProbability(cluster.mProbability, top);
		peeled = top;
		return rest;
	}

	void VisitSwitch(Instruction inst)
	{
		let value = inst.GetOperand(0);
		let clusters = scope List<CaseCluster>(inst.NumCases);
		for (int i < inst.NumCases)
		{
			let probability = (mFuncInfo.mBPI != null) ? mFuncInfo.mBPI.GetEdgeProbability(inst.mParent, i + 1) : BranchProbability.Get(1, (uint64)inst.NumCases + 1);
			clusters.Add(.Range(inst.GetCaseValue(i), inst.GetCaseValue(i), mFuncInfo.GetBlock(inst.GetCaseBlock(i)), probability));
		}
		let defaultBlock = mFuncInfo.GetBlock(inst.SwitchDefault);
		// The order does not matter at -O0, but fewer clusters make less code.
		SwitchLowering.SortAndRangeify(clusters);
		var peeled = BranchProbability.Zero;
		let rest = PeelDominantCaseCluster(inst, clusters, ref peeled);
		let switchBlock = mFuncInfo.mBlock;
		if (clusters.IsEmpty)
		{
			Runtime.Assert(rest == switchBlock, "all cases were peeled");
			switchBlock.AddSuccessor(defaultBlock);
			if (defaultBlock != NextBlock(switchBlock))
				AddBranch(Loc, GetControlRoot(), defaultBlock);
			return;
		}
		mSwitch.FindJumpTables(clusters, inst, Loc, mDAG.ShouldOptForSize);
		mSwitch.FindBitTestClusters(clusters, inst);

		let work = scope List<SwitchWorkListItem>();
		var defaultProbability = GetEdgeProbability(rest, defaultBlock);
		if (peeled != .Zero)
			defaultProbability = ScaleCaseProbability(defaultProbability, peeled);
		work.Add(.() { mBlock = rest, mFirst = 0, mLast = clusters.Count - 1, mDefaultProbability = defaultProbability });
		while (!work.IsEmpty)
		{
			let item = work.PopBack();
			if ((item.mLast - item.mFirst + 1 > 3) && Optimizes && !MF.mSource.HasMinSize)
				SplitWorkItem(clusters, work, item, value, switchBlock);
			else
				LowerWorkItem(clusters, item, value, switchBlock, defaultBlock);
		}
	}

	// Others

	void VisitIndirectBr(Instruction inst)
	{
		let block = mFuncInfo.mBlock;
		let done = scope HashSet<BasicBlock>();
		for (int i < inst.NumSuccessors)
		{
			if (done.Add(inst.GetSuccessor(i)))
				AddSuccessorWithProb(block, mFuncInfo.GetBlock(inst.GetSuccessor(i)));
		}
		block.NormalizeProbabilities();
		mDAG.SetRoot(mDAG.GetNode(ISD.BRIND, Loc, MVT.Other, GetControlRoot(), GetValue(inst.GetOperand(0))));
	}

	/// Whether an unreachable instruction becomes a trap.
	public static bool ShouldLowerToTrap(Instruction inst, TargetOptions options)
	{
		if (!options.mTrapUnreachable)
			return false;
		let call = inst.mPrev as CallBase;
		if ((call != null) && call.DoesNotReturn)
		{
			if (options.mNoTrapAfterNoreturn)
				return false;
			// This is a trap already, unless it is a call of a function.
			if (((call.IntrinsicID == .Trap) || (call.IntrinsicID == .Ubsantrap)) && (call.GetFnAttr("trap-func-name") == null))
				return false;
		}
		return !inst.Func.HasFnAttribute(.Naked);
	}

	void VisitUnreachable(Instruction inst)
	{
		if (ShouldLowerToTrap(inst, TLI.mTM.mOptions))
			mDAG.SetRoot(mDAG.GetNode(ISD.TRAP, Loc, MVT.Other, mDAG.Root));
	}

	void VisitInvoke(CallBase inst)
	{
		let block = mFuncInfo.mBlock;
		let normal = mFuncInfo.GetBlock(inst.NormalDest);
		let unwindBlock = inst.UnwindDest;
		FailForInvalidBundles(inst, "invokes", "deopt", "gc-transition", "gc-live", "funclet", "cfguardtarget", "ptrauth", "clang.arc.attachedcall", "kcfi");
		let callee = inst.Callee;
		if (callee is InlineAsm)
			VisitInlineAsm(inst, unwindBlock);
		else if ((inst.CalledFunction != null) && inst.CalledFunction.IsIntrinsic)
		{
			switch (inst.IntrinsicID)
			{
			case .Donothing, .SehTryBegin, .SehTryEnd, .SehScopeBegin, .SehScopeEnd:
				// A block referenced by EH table, so that the funclet with the destructor is not removed.
				if ((unwindBlock != null) && !(unwindBlock.FirstNonPHI is CatchSwitchInst))
					mFuncInfo.GetBlock(unwindBlock).mIsMachineBlockAddressTaken = true;
			case .ExperimentalPatchpoint, .ExperimentalPatchpointVoid: VisitPatchpoint(inst, unwindBlock);
			case .ExperimentalGcStatepoint: LowerStatepoint(inst, unwindBlock);
			default: CodeGenError.Fatal(scope $"invoke of the intrinsic '{inst.CalledFunction.Name}' in the code generator");
			}
		}
		else if (inst.GetOperandBundle("deopt") != null)
			LowerCallSiteWithDeoptBundle(inst, GetValue(callee), unwindBlock);
		else
			LowerCallTo(inst, GetValue(callee), false, unwindBlock);
		// Statepoints export their results themselves.
		if (!inst.IsStatepoint)
			CopyToExportRegsIfNeeded(inst);

		AddSuccessorWithProb(block, normal);
		AddUnwindDestinations(unwindBlock);
		block.NormalizeProbabilities();
		AddBranch(Loc, GetControlRoot(), normal);
	}

	EHPersonality Personality => EHPersonality.Classify(MF.mSource.Personality);

	/// Makes the pads that an exception goes to from here successors of the current block. Pads of catchswitch stand for their handlers and what is behind
	/// them. The block may be null.
	void AddUnwindDestinations(BasicBlock unwindBlock)
	{
		let block = mFuncInfo.mBlock;
		let bpi = mFuncInfo.mBPI;
		var probability = ((bpi != null) && (unwindBlock != null)) ? bpi.GetEdgeProbability(block.mSource, unwindBlock) : BranchProbability.Zero;
		let personality = Personality;
		void Add(BasicBlock pad, bool isScope, bool isFunclet)
		{
			let target = mFuncInfo.GetBlock(pad);
			if (isScope)
				target.mIsEHScopeEntry = true;
			if (isFunclet)
				target.mIsEHFuncletEntry = true;
			target.mIsEHPad = true;
			AddSuccessorWithProb(block, target, probability);
		}
		var next = unwindBlock;
		while (next != null)
		{
			let pad = next.FirstNonPHI;
			let catchSwitch = pad as CatchSwitchInst;
			if (catchSwitch == null)
			{
				// Stop on landingpads, which are not funclets. Stop on cleanup pads too: they are always funclet entries for all known personalities.
				let isCleanup = pad.mOpcode == .CleanupPad;
				Add(next, isCleanup, isCleanup);
				break;
			}
			// Add the catchpad handlers to the possible destinations. For MSVC++ and the CLR, catchblocks are funclets and need prologues.
			for (int i < catchSwitch.NumHandlers)
				Add((BasicBlock)catchSwitch.GetOperand(i + 1), !personality.IsAsynchronous, (personality == .MSVC_CXX) || (personality == .CoreCLR));
			let outer = catchSwitch.mHasUnwindDest ? (BasicBlock)catchSwitch.GetOperand(catchSwitch.NumOperands - 1) : null;
			if ((bpi != null) && (outer != null))
				probability *= bpi.GetEdgeProbability(next, outer);
			next = outer;
		}
	}

	void VisitCatchPad()
	{
		let personality = Personality;
		let block = mFuncInfo.mBlock;
		if (personality.IsAsynchronous)
		{
			// For SEH, EHCont Guard needs to know that this catchpad is a target.
			block.mIsEHContTarget = true;
			MF.mHasEHContTarget = true;
		}
		else
			block.mIsEHScopeEntry = true;
		// In MSVC C++ and CoreCLR, catchblocks are funclets and need prologues.
		if ((personality == .MSVC_CXX) || (personality == .CoreCLR))
			block.mIsEHFuncletEntry = true;
	}

	void VisitCatchRet(Instruction inst)
	{
		// Update machine-CFG edge.
		let block = mFuncInfo.mBlock;
		let target = mFuncInfo.GetBlock((BasicBlock)inst.GetOperand(1));
		block.AddSuccessor(target);
		if (Personality.IsAsynchronous)
		{
			// If this is not a fall-through branch or optimizations are switched off, emit the branch.
			if ((target != NextBlock(block)) || !Optimizes)
				mDAG.SetRoot(mDAG.GetNode(ISD.BR, Loc, MVT.Other, GetControlRoot(), mDAG.GetBasicBlock(target)));
			return;
		}
		// For non-SEH, EHCont Guard needs to know that this catchret is a target.
		target.mIsEHContTarget = true;
		MF.mHasEHContTarget = true;
		// Figure out the funclet membership for the catchret's successor. This will be used by the FuncletLayout pass to determine how to order the BB's. A
		// 'catchret' returns to the outer scope's color.
		let parent = ((Instruction)((Instruction)inst.GetOperand(0)).GetOperand(0)).GetOperand(0);
		let color = (parent is ConstantTokenNone) ? MF.mSource.mFirst : ((Instruction)parent).mParent;
		// Create the terminator node.
		mDAG.SetRoot(mDAG.GetNode(ISD.CATCHRET, Loc, MVT.Other, GetControlRoot(), mDAG.GetBasicBlock(target), mDAG.GetBasicBlock(mFuncInfo.GetBlock(color))));
	}

	void VisitCleanupPad()
	{
		// Don't emit any special code for the cleanuppad instruction. It just marks the start of an EH scope/funclet.
		let block = mFuncInfo.mBlock;
		block.mIsEHScopeEntry = true;
		block.mIsEHFuncletEntry = true;
		block.mIsCleanupFuncletEntry = true;
	}

	void VisitCleanupRet(Instruction inst)
	{
		// Update successor info.
		AddUnwindDestinations((inst.NumOperands > 1) ? (BasicBlock)inst.GetOperand(1) : null);
		mFuncInfo.mBlock.NormalizeProbabilities();
		// Create the terminator node.
		let pad = mFuncInfo.GetBlock(((Instruction)inst.GetOperand(0)).mParent);
		mDAG.SetRoot(mDAG.GetNode(ISD.CLEANUPRET, Loc, MVT.Other, GetControlRoot(), mDAG.GetBasicBlock(pad)));
	}

	void VisitCallBr(CallBase inst)
	{
		if (!inst.IsInlineAsm)
			CodeGenError.Fatal(scope $"callbr of the intrinsic '{inst.CalledFunction?.Name}' in the code generator");
		let block = mFuncInfo.mBlock;
		FailForInvalidBundles(inst, "callbrs", "deopt", "funclet");
		VisitInlineAsm(inst);
		CopyToExportRegsIfNeeded(inst);
		let done = scope HashSet<BasicBlock>() { inst.GetSuccessor(0) };
		let normal = mFuncInfo.GetBlock(inst.GetSuccessor(0));
		AddSuccessorWithProb(block, normal, .One);
		for (int i = 1; i < inst.NumSuccessors; i++)
		{
			let target = mFuncInfo.GetBlock(inst.GetSuccessor(i));
			target.mIsInlineAsmBrIndirectTarget = true;
			target.mIsLabelMustBeEmitted = true;
			if (done.Add(inst.GetSuccessor(i)))
				AddSuccessorWithProb(block, target, .Zero);
		}
		block.NormalizeProbabilities();
		AddBranch(Loc, GetControlRoot(), normal);
	}

	void VisitLandingPad(LandingPadInst inst)
	{
		if (inst.mType.IsToken)
			return;
		let loc = Loc;
		let types = scope List<EVT>();
		CodeGenAnalysis.ComputeValueVTs(TLI, Layout, inst.mType, types);
		let pointerVT = TLI.GetPointerTy(Layout);
		// The registers were read at the start of the block.
		let pointer = mFuncInfo.mExceptionPointer.IsValid ?
			mDAG.GetZExtOrTrunc(mDAG.GetCopyFromReg(mDAG.EntryNode, loc, mFuncInfo.mExceptionPointer, pointerVT), loc, types[0]) : mDAG.GetConstant(0, loc, pointerVT);
		let selector = mDAG.GetZExtOrTrunc(mDAG.GetCopyFromReg(mDAG.EntryNode, loc, mFuncInfo.mExceptionSelector, pointerVT), loc, types[1]);
		SetValue(inst, mDAG.GetNode(ISD.MERGE_VALUES, loc, mDAG.GetVTList((Span<EVT>)types), SDValue[?](pointer, selector)));
	}

	/// Adjusts blocks of switches that are not lowered yet after a block was split.
	public void UpdateSplitBlock(MachineBasicBlock first, MachineBasicBlock last)
	{
		for (let table in mSwitch.mJumpTables)
		{
			if (table.mHeaderBlock == first)
				table.mHeaderBlock = last;
		}
		for (let test in mSwitch.mBitTests)
		{
			if (test.mParent == first)
				test.mParent = last;
		}
	}

	void FailForInvalidBundles(CallBase inst, StringView kind, params Span<StringView> allowed)
	{
		if (inst.mBundles == null)
			return;
		for (let bundle in inst.mBundles)
		{
			bool isAllowed = false;
			for (let tag in allowed)
				isAllowed |= tag == bundle.mTag;
			if (!isAllowed)
				CodeGenError.Fatal(scope $"cannot lower {kind} with the operand bundle '{bundle.mTag}'");
		}
	}

	// Values for PHI nodes

	/// Copies what PHI nodes of successors get from this block to registers.
	void HandlePHINodesInSuccessorBlocks(BasicBlock block)
	{
		let constants = scope Dictionary<Constant, Register>();
		let handled = scope HashSet<MachineBasicBlock>();
		let types = scope List<EVT>();
		let terminator = block.Terminator;
		for (int successorIndex < terminator.NumSuccessors)
		{
			let successor = terminator.GetSuccessor(successorIndex);
			if (!(successor.mFirst is PHINode))
				continue;
			let machineBlock = mFuncInfo.GetBlock(successor);
			// A switch can go to a block several times.
			if (!handled.Add(machineBlock))
				continue;
			var phiInst = machineBlock.mFirst;
			for (let phi in successor.Phis)
			{
				if (!phi.HasUses || phi.mType.IsEmptyType)
					continue;
				let incoming = phi.GetValueFor(block);
				Register register;
				if (let constant = incoming as Constant)
				{
					if (!constants.TryGetValue(constant, out register))
					{
						register = mFuncInfo.CreateRegs(phi.mType);
						constants[constant] = register;
						int32 extend = ISD.ANY_EXTEND;
						if (let integer = constant as ConstantInt)
							extend = TLI.SignExtendConstant(integer) ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
						CopyValueToVirtualRegister(constant, register, extend);
					}
				}
				else if (!mFuncInfo.mValueMap.TryGetValue(incoming, out register))
				{
					// For example the address of an alloca.
					register = mFuncInfo.CreateRegs(phi.mType);
					CopyValueToVirtualRegister(incoming, register);
				}
				types.Clear();
				CodeGenAnalysis.ComputeValueVTs(TLI, Layout, phi.mType, types);
				for (let type in types)
				{
					for (int i < TLI.GetNumRegisters(type))
						{
							mFuncInfo.mPHINodesToUpdate.Add((phiInst, .(register.mID++)));
							phiInst = phiInst.mNext;
						}
				}
			}
		}
	}
}
