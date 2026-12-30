// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SimplifyCFG.cpp and llvm/include/llvm/Transforms/Utils/SimplifyCFGOptions.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

/// What simplifycfg may do. Most of it hides structure from other passes, so it is left to the end of a pipeline.
struct SimplifyCFGOptions
{
	/// How many instructions may be copied into predecessors to combine two branches.
	public int mBonusInstThreshold = 1;
	public bool mForwardSwitchCondToPhi;
	public bool mConvertSwitchRangeToICmp;
	public bool mConvertSwitchToArithmetic;
	public bool mConvertSwitchToLookupTable;
	/// Keep the blocks that other passes expect loops to have.
	public bool mNeedCanonicalLoop = true;
	public bool mHoistCommonInsts;
	public bool mHoistLoadsStoresWithCondFaulting;
	public bool mSinkCommonInsts;
	public bool mSimplifyCondBranch = true;
	public bool mSpeculateBlocks = true;
	public bool mSpeculateUnpredictables;

	// Limits and switches that only the command line can change.

	/// Costs up to which phi nodes become selects, for one block and for two.
	public int mPhiNodeFoldingThreshold = 2;
	public int mTwoEntryPhiNodeFoldingThreshold = 4;
	public bool mSpeculateOneExpensiveInst = true;
	public int mHoistLoadsStoresWithCondFaultingThreshold = 6;
	public bool mHoistLoadsWithCondFaulting = true;
	public bool mHoistStoresWithCondFaulting = true;
	/// Different instructions to pass in search of common ones.
	public int mHoistCommonSkipLimit = 20;
	public bool mMergeCondStores = true;
	public bool mMergeCondStoresAggressively;
	/// Instructions in a block that gets copied to thread edges through it.
	public int mMaxSmallBlockSize = 10;
	public int mMaxJumpThreadingLiveBlocks = 24;

	/// Applies an option of the command line, which overrides those of all pipelines. False if there is no such option.
	public bool ApplyFlag(StringView flag) mut
	{
		var name = flag, value = StringView();
		let equals = flag.IndexOf('=');
		if (equals != -1)
		{
			name = flag.Substring(0, equals);
			value = flag.Substring(equals + 1);
		}
		int* number = null;
		bool* toggle = null;
		switch (name)
		{
		case "bonus-inst-threshold": number = &mBonusInstThreshold;
		case "forward-switch-cond": toggle = &mForwardSwitchCondToPhi;
		case "switch-range-to-icmp": toggle = &mConvertSwitchRangeToICmp;
		case "switch-to-lookup": toggle = &mConvertSwitchToLookupTable;
		case "keep-loops": toggle = &mNeedCanonicalLoop;
		case "hoist-common-insts": toggle = &mHoistCommonInsts;
		case "hoist-loads-stores-with-cond-faulting": toggle = &mHoistLoadsStoresWithCondFaulting;
		case "sink-common-insts": toggle = &mSinkCommonInsts;
		case "speculate-unpredictables": toggle = &mSpeculateUnpredictables;
		case "phi-node-folding-threshold": number = &mPhiNodeFoldingThreshold;
		case "two-entry-phi-node-folding-threshold": number = &mTwoEntryPhiNodeFoldingThreshold;
		case "speculate-one-expensive-inst": toggle = &mSpeculateOneExpensiveInst;
		case "hoist-loads-stores-with-cond-faulting-threshold": number = &mHoistLoadsStoresWithCondFaultingThreshold;
		case "simplifycfg-hoist-loads-with-cond-faulting": toggle = &mHoistLoadsWithCondFaulting;
		case "simplifycfg-hoist-stores-with-cond-faulting": toggle = &mHoistStoresWithCondFaulting;
		case "simplifycfg-hoist-common-skip-limit": number = &mHoistCommonSkipLimit;
		case "simplifycfg-merge-cond-stores": toggle = &mMergeCondStores;
		case "simplifycfg-merge-cond-stores-aggressively": toggle = &mMergeCondStoresAggressively;
		case "simplifycfg-max-small-block-size": number = &mMaxSmallBlockSize;
		case "max-jump-threading-live-blocks": number = &mMaxJumpThreadingLiveBlocks;
		default: return false;
		}
		if (number != null)
		{
			if (!(int.Parse(value) case .Ok(let parsed)))
				return false;
			*number = parsed;
			return true;
		}
		switch (value)
		{
		case "", "1", "true": *toggle = true;
		case "0", "false": *toggle = false;
		default: return false;
		}
		return true;
	}
}

/// The blocks of a function that loops jump back to, without those that got erased.
class LoopHeaders : IValueHandle
{
	Context mContext;
	HashSet<BasicBlock> mBlocks = new .() ~ delete _;

	public this(IRFunction func)
	{
		mContext = func.mFirst.Context;
		let visited = scope HashSet<BasicBlock>();
		let active = scope HashSet<BasicBlock>();
		// The successors left to visit, in reverse order.
		let stack = scope List<(BasicBlock block, List<BasicBlock> successors)>();
		void Enter(BasicBlock block)
		{
			visited.Add(block);
			active.Add(block);
			let successors = block.GetSuccessors(.. new .());
			GraphUtils.Reverse(successors);
			stack.Add((block, successors));
		}
		Enter(func.mFirst);
		while (!stack.IsEmpty)
		{
			let top = stack.Back;
			if (top.successors.IsEmpty)
			{
				active.Remove(top.block);
				delete top.successors;
				stack.PopBack();
				continue;
			}
			let successor = top.successors.PopBack();
			if (!visited.Contains(successor))
				Enter(successor);
			else if (active.Contains(successor) && mBlocks.Add(successor))
				mContext.AddHandle(successor, this);
		}
	}

	public ~this()
	{
		for (let block in mBlocks)
			mContext.RemoveHandle(block, this);
	}

	public bool IsEmpty => mBlocks.IsEmpty;
	public bool Contains(BasicBlock block) => mBlocks.Contains(block);

	public void OnValueChange(Value value, Value replacement)
	{
		if (replacement != null)
			return;
		mBlocks.Remove((.)value);
		mContext.RemoveHandle(value, this);
	}
}

/// Simplifies the end of a block and how it is connected to others.
class SimplifyCFG
{
	/// A share of 1 << 31, rounded as in BranchProbability.
	struct Probability : this(uint64 mNumerator)
	{
		const uint64 cOne = 1UL << 31;

		public static Self Get(uint64 part, uint64 total)
		{
			var scaledPart = part, scaledTotal = total;
			while (scaledTotal > uint32.MaxValue)
			{
				scaledPart >>= 1;
				scaledTotal >>= 1;
			}
			return .((scaledPart * cOne + scaledTotal / 2) / scaledTotal);
		}

		public Self Complement => .(cOne - mNumerator);
		public static bool operator <(Self a, Self b) => a.mNumerator < b.mNumerator;
		public static bool operator >=(Self a, Self b) => a.mNumerator >= b.mNumerator;
	}

	const int cMaxSpeculationDepth = 10;
	const int cBranchFoldThreshold = 2;
	const int cBranchFoldVectorMultiplier = 2;

	AnalysisManager mAnalyses;
	TargetTransformInfo mTarget;
	AssumptionCache mAssumptions;
	DataLayout mLayout;
	LoopHeaders mLoopHeaders;
	SimplifyCFGOptions mOptions;
	bool mResimplify;

	public this(IRFunction func, AnalysisManager analyses, SimplifyCFGOptions options, LoopHeaders loopHeaders)
	{
		mAnalyses = analyses;
		mTarget = analyses.Get<TargetTransformInfo>(func);
		mAssumptions = analyses.Get<AssumptionCache>(func);
		mLayout = func.mFirst.mFirst.DataLayout;
		mOptions = options;
		mLoopHeaders = loopHeaders;
	}

	Probability Likely => .Get((.)mTarget.PredictableBranchThreshold, 100);

	/// The block is still there and may allow for more.
	bool Again()
	{
		mResimplify = true;
		return true;
	}

	/// The block may be gone afterwards, but no other one.
	public bool Run(BasicBlock block)
	{
		bool changed = false;
		repeat
		{
			mResimplify = false;
			changed |= SimplifyOnce(block);
		}
		while (mResimplify);
		return changed;
	}

	bool SimplifyOnce(BasicBlock block)
	{
		if ((!block.HasPredecessors && !block.IsEntry) || (block.SinglePredecessor == block))
		{
			DeleteBlock(block);
			return true;
		}
		bool changed = Local.ConstantFoldTerminator(block, true);
		changed |= Local.EliminateDuplicatePHINodes(block);
		if (RemovePredecessorPassingUndefined(block))
			return Again();
		if (BasicBlockUtils.MergeBlockIntoPredecessor(block))
			return true;
		if (mOptions.mSinkCommonInsts && (SinkCommonCodeFromPredecessors(block) || MergeCompatibleInvokes(block)))
			return true;
		if (mOptions.mSpeculateBlocks && !block.mFunc.HasFnAttribute(.OptForFuzzing))
		{
			let phi = block.mFirst as PHINode;
			if ((phi != null) && (phi.NumIncoming == 2) && FoldTwoEntryPhi(phi))
				return true;
		}
		let terminator = block.Terminator;
		switch (terminator.mOpcode)
		{
		case .Br: changed |= terminator.IsUnconditional ? SimplifyUncondBranch(terminator) : SimplifyCondBranch(terminator);
		case .Resume: changed |= SimplifyResume(terminator);
		case .CleanupRet: changed |= SimplifyCleanupReturn(terminator);
		case .Switch: changed |= SimplifySwitch(terminator);
		case .Unreachable: changed |= SimplifyUnreachable(terminator);
		case .IndirectBr: changed |= SimplifyIndirectBr(terminator);
		default:
		}
		return changed;
	}

	// Common helpers

	static bool IsIntrinsic(Instruction inst, StringView name)
	{
		let call = inst as CallBase;
		return (call != null) && (call.IntrinsicBase == name);
	}

	static APInt Plus(APInt value, int64 addend) => value + APInt(value.Width, (uint64)addend, true);

	static Value Not(FoldingBuilder builder, Value value, StringView name = "") =>
		builder.Binary(.Xor, value, Constant.AllOnesValue(value.mType), name);

	/// Combines conditions so that b does not matter when a decides alone.
	static Value LogicalOp(FoldingBuilder builder, Opcode opcode, Value a, Value b, StringView name)
	{
		// Not needed if a is poison whenever b is.
		if (ValueTracking.ImpliesPoison(b, a))
			return builder.Binary(opcode, a, b, name);
		return (opcode == .And) ? builder.Select(a, b, builder.mContext.GetNull(b.mType), name) :
			builder.Select(a, Constant.AllOnesValue(b.mType), b, name);
	}

	static void DeleteBlock(BasicBlock block)
	{
		BasicBlock[1] blocks = .(block);
		BasicBlockUtils.DeleteDeadBlocks(blocks);
	}

	static void GetUniqueSuccessors(BasicBlock block, List<BasicBlock> list)
	{
		let seen = scope HashSet<BasicBlock>();
		for (let successor in block.GetSuccessors(.. scope .()))
		{
			if (seen.Add(successor))
				list.Add(successor);
		}
	}

	/// The first instruction that does something.
	static Instruction FirstReal(BasicBlock block)
	{
		var inst = block.FirstNonPhi;
		while (inst.IsDebugOrPseudoInst)
			inst = inst.mNext;
		return inst;
	}

	/// Gives phi nodes the same values for a new predecessor as for an old one.
	static void AddPredecessor(BasicBlock successor, BasicBlock newPred, BasicBlock oldPred)
	{
		for (let phi in successor.Phis)
			phi.AddIncoming(phi.GetValueFor(oldPred), newPred);
	}

	/// Whether phi nodes get the same from both predecessors. The equivalent values may differ.
	static bool AreIncomingValuesCompatible(BasicBlock block, BasicBlock a, BasicBlock b, Value equivalentA = null, Value equivalentB = null)
	{
		bool IsEquivalent(Value value) => (value == equivalentA) || (value == equivalentB);
		for (let phi in block.Phis)
		{
			let x = phi.GetValueFor(a), y = phi.GetValueFor(b);
			if ((x != y) && !(IsEquivalent(x) && IsEquivalent(y)))
				return false;
		}
		return true;
	}

	/// Whether the successors that both terminators share cannot tell them apart. Adds those that can to failed.
	static bool CanMergeTerminators(Instruction a, Instruction b, List<BasicBlock> failed = null)
	{
		if (a == b)
			return false;
		let successors = scope HashSet<BasicBlock>();
		for (let successor in a.mParent.GetSuccessors(.. scope .()))
			successors.Add(successor);
		bool result = true;
		for (let successor in b.mParent.GetSuccessors(.. scope .()))
		{
			if (!successors.Contains(successor) || AreIncomingValuesCompatible(successor, a.mParent, b.mParent))
				continue;
			result = false;
			if (failed == null)
				break;
			if (!failed.Contains(successor))
				failed.Add(successor);
		}
		return result;
	}

	static void EraseTerminatorAndDCECond(Instruction terminator)
	{
		let hasCondition = (terminator.mOpcode == .Switch) || (terminator.mOpcode == .IndirectBr) || terminator.IsConditional;
		let condition = hasCondition ? terminator.GetOperand(0) : null;
		terminator.EraseFromParent();
		if (condition is Instruction)
			Local.RecursivelyDeleteTriviallyDeadInstructions(condition);
	}

	static void CloneDbgRecords(Instruction from, Instruction to)
	{
		if (from.mDbgRecords == null)
			return;
		for (let record in from.mDbgRecords)
			to.AddDbgRecord(record.Clone(), false);
	}

	static bool IsFollowedByDeoptOrUnreachable(BasicBlock block)
	{
		var current = block;
		let visited = scope HashSet<BasicBlock>();
		for (int depth = 0; (current != null) && (depth < 8) && visited.Add(current); depth++)
		{
			let end = current.Terminator;
			if ((end.mOpcode == .Unreachable) ||
				((end.mOpcode == .Ret) && (end.mPrev != null) && IsIntrinsic(end.mPrev, "llvm.experimental.deoptimize")))
				return true;
			current = current.UniqueSuccessor;
		}
		return false;
	}

	// Undefined values

	/// Whether the use following an instruction is undefined behaviour when the instruction yields this value.
	static bool PassingValueIsAlwaysUndefined(Value value, Instruction inst, bool pointerMayBeModified = false)
	{
		let constant = value as Constant;
		if ((constant == null) || !inst.HasUses)
			return false;
		let isNull = constant.IsNullValue, isUndef = constant is UndefValue;
		if (!isNull && !isUndef)
			return false;
		Use* found = null;
		for (let use in inst.Uses)
		{
			switch (((Instruction)use.mUser).mOpcode)
			{
			case .GetElementPtr, .Ret, .BitCast, .Load, .Store, .Call, .CallBr, .Invoke, .UDiv, .URem, .SDiv, .SRem: found = use;
			default: continue;
			}
			break;
		}
		if (found == null)
			return false;
		// It has to be in the same block and always reached.
		let user = (Instruction)found.mUser;
		if ((user.mParent != inst.mParent) || (user == inst) || user.ComesBefore(inst))
			return false;
		for (var between = inst.mNext; between != user; between = between.mNext)
		{
			if (!ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(between))
				return false;
		}

		let func = inst.Func;
		switch (user.mOpcode)
		{
		case .GetElementPtr:
			if (user.GetOperand(0) != inst)
				return false;
			// The pointer may have become a vector.
			if (user.mType.IsVector)
				return false;
			let gep = (GetElementPtrInst)user;
			let isModified = !gep.HasAllZeroIndices && (!gep.IsInBounds || IRFunction.IsNullPointerDefined(func, inst.mType.AddressSpace));
			return PassingValueIsAlwaysUndefined(value, user, pointerMayBeModified || isModified);
		case .Ret:
			if (!func.HasRetAttribute(.NoUndef))
				return false;
			return isUndef || (func.HasRetAttribute(.NonNull) && !pointerMayBeModified);
		case .Load:
			return !user.IsVolatile && !IRFunction.IsNullPointerDefined(func, inst.mType.AddressSpace);
		case .Store:
			return !user.IsVolatile && (user.GetOperand(1) == inst) && !IRFunction.IsNullPointerDefined(func, inst.mType.AddressSpace);
		case .UDiv, .URem, .SDiv, .SRem:
			return user.GetOperand(1) == inst;
		case .Call, .Invoke, .CallBr:
			let call = (CallBase)user;
			if (IsIntrinsic(call, "llvm.assume") && (call.GetOperand(0) == inst))
				return true;
			if (isNull && IRFunction.IsNullPointerDefined(func))
				return false;
			if (call.Callee == inst)
				return true;
			let index = found.OperandIndex;
			if (index >= call.mNumArgs)
				return false;
			if ((constant is ConstantPointerNull) && call.ParamHasNonNullAttr(index, false))
				return !pointerMayBeModified;
			return isUndef && (call.ParamHasAttr(index, .NoUndef) || call.ParamHasAttr(index, .Dereferenceable) ||
				call.ParamHasAttr(index, .DereferenceableOrNull));
		default:
			return false;
		}
	}

	/// Cuts an edge that would always lead to undefined behaviour.
	bool RemovePredecessorPassingUndefined(BasicBlock block)
	{
		for (let phi in block.Phis)
		{
			for (int i < phi.NumIncoming)
			{
				if (!PassingValueIsAlwaysUndefined(phi.GetIncomingValue(i), phi))
					continue;
				let pred = phi.GetIncomingBlock(i);
				let end = pred.Terminator;
				if (end.mOpcode == .Br)
				{
					let builder = scope FoldingBuilder(end);
					block.RemovePredecessor(pred, true);
					if (end.IsUnconditional)
						builder.Unreachable();
					else
					{
						// Keep what the branch says about the condition.
						let isFirst = end.GetSuccessor(0) == block;
						let condition = end.GetOperand(0);
						mAssumptions?.Register(builder.CallIntrinsic("llvm.assume", default, scope Value[](isFirst ? Not(builder, condition) : condition)));
						builder.Br(end.GetSuccessor(isFirst ? 1 : 0));
					}
					end.EraseFromParent();
					return true;
				}
				if (end.mOpcode == .Switch)
				{
					let context = block.Context;
					let unreachable = new BasicBlock(context);
					block.mFunc.Insert(unreachable, block);
					block.mFunc.mSymbols.SetName(unreachable, "unreachable");
					unreachable.Insert(new Instruction(.Unreachable, context.VoidType));
					for (int successor < end.NumSuccessors)
					{
						if (end.GetSuccessor(successor) != block)
							continue;
						block.RemovePredecessor(pred, true);
						end.SetSuccessor(successor, unreachable);
					}
					return true;
				}
			}
		}
		return false;
	}

	// Terminators that depend on a select

	/// Exchanges a terminator for a branch to one of two of its successors.
	bool SimplifyTerminatorOnSelect(Instruction old, Value condition, BasicBlock ifTrue, BasicBlock ifFalse, uint64 trueWeight, uint64 falseWeight)
	{
		let block = old.mParent;
		// The edges that have not been found yet.
		BasicBlock keep1 = ifTrue, keep2 = (ifTrue != ifFalse) ? ifFalse : null;
		for (let successor in block.GetSuccessors(.. scope .()))
		{
			if (successor == keep1)
				keep1 = null;
			else if (successor == keep2)
				keep2 = null;
			else
				successor.RemovePredecessor(block);
		}
		let builder = scope FoldingBuilder(old);
		builder.mLocation = old.DebugLoc;
		if ((keep1 == null) && (keep2 == null))
		{
			if (ifTrue == ifFalse)
				builder.Br(ifTrue);
			else
				ProfData.Set(builder.CondBr(condition, ifTrue, ifFalse), uint64[2](trueWeight, falseWeight), false, true);
		}
		else if ((keep1 != null) && ((keep2 != null) || (ifTrue == ifFalse)))
			// Neither is a successor, so this cannot be reached.
			new Instruction(.Unreachable, block.Context.VoidType).InsertBefore(old);
		else
			builder.Br((keep1 == null) ? ifTrue : ifFalse);
		EraseTerminatorAndDCECond(old);
		return true;
	}

	bool SimplifySwitchOnSelect(Instruction inst, Instruction select)
	{
		let ifTrue = select.GetOperand(1) as ConstantInt, ifFalse = select.GetOperand(2) as ConstantInt;
		if ((ifTrue == null) || (ifFalse == null))
			return false;
		// The default is the first successor.
		let trueIndex = inst.FindCaseValue(ifTrue) + 1, falseIndex = inst.FindCaseValue(ifFalse) + 1;
		let weights = scope List<uint64>();
		uint64 trueWeight = 0, falseWeight = 0;
		if (ProfData.HasBranchWeights(inst) && ProfData.Extract(inst, weights) && (weights.Count == inst.NumCases + 1))
		{
			trueWeight = (uint32)weights[trueIndex];
			falseWeight = (uint32)weights[falseIndex];
		}
		return SimplifyTerminatorOnSelect(inst, select.GetOperand(0), inst.GetSuccessor(trueIndex), inst.GetSuccessor(falseIndex), trueWeight, falseWeight);
	}

	bool SimplifyIndirectBr(Instruction inst)
	{
		let block = inst.mParent;
		let weights = scope List<uint64>();
		let hasWeights = ProfData.Extract(inst, weights);
		let targetWeights = scope Dictionary<BasicBlock, uint64>();
		if (hasWeights)
		{
			for (int i < inst.NumSuccessors)
			{
				if (targetWeights.TryAdd(inst.GetSuccessor(i), ?, let weight))
					*weight = 0;
				*weight += weights[i];
			}
		}
		bool changed = false;
		let seen = scope HashSet<BasicBlock>();
		for (int i = 1; i < inst.NumOperands;)
		{
			let dest = (BasicBlock)inst.GetOperand(i);
			if (dest.HasAddressTaken && seen.Add(dest))
			{
				i++;
				continue;
			}
			dest.RemovePredecessor(block, true);
			// The last one takes its place.
			inst.SetOperand(i, inst.GetOperand(inst.NumOperands - 1));
			inst.RemoveOperand(inst.NumOperands - 1);
			changed = true;
		}
		if (inst.NumSuccessors <= 1)
		{
			let context = block.Context;
			let jump = (inst.NumSuccessors == 0) ? new Instruction(.Unreachable, context.VoidType) :
				new Instruction(.Br, context.VoidType, inst.GetSuccessor(0));
			jump.InsertBefore(inst);
			EraseTerminatorAndDCECond(inst);
			return true;
		}
		if (hasWeights)
		{
			weights.Clear();
			for (int i < inst.NumSuccessors)
				weights.Add(targetWeights[inst.GetSuccessor(i)]);
			ProfData.SetFitted(inst, weights);
		}
		let select = inst.GetOperand(0) as Instruction;
		if (select?.mOpcode == .Select)
		{
			let ifTrue = select.GetOperand(1) as BlockAddress, ifFalse = select.GetOperand(2) as BlockAddress;
			if ((ifTrue != null) && (ifFalse != null))
			{
				uint64 trueWeight = 0, falseWeight = 0;
				if (!ProfData.Extract(select, out trueWeight, out falseWeight))
					trueWeight = falseWeight = 0;
				SimplifyTerminatorOnSelect(inst, select.GetOperand(0), ifTrue.Block, ifFalse.Block, trueWeight, falseWeight);
				return Again();
			}
		}
		return changed;
	}

	// Branches

	/// Lets invokes unwind to an equal block that also only goes on to the same successor.
	static bool MergeLandingPad(Instruction pad, Instruction branch)
	{
		let block = branch.mParent;
		let successor = block.UniqueSuccessor;
		if (successor.mFirst is PHINode)
			return false;
		for (let other in successor.GetPredecessors(.. scope .()))
		{
			if ((other == block) || !(other.mFirst is LandingPadInst) || !other.mFirst.IsIdenticalTo(pad))
				continue;
			var otherBranch = other.mFirst.mNext;
			while (otherBranch.IsDebugOrPseudoInst)
				otherBranch = otherBranch.mNext;
			if ((otherBranch.mOpcode != .Br) || !otherBranch.IsIdenticalTo(branch))
				continue;
			for (let pred in block.GetPredecessors(.. scope .()))
				pred.Terminator.ReplaceUsesOfWith(block, other);
			successor.RemovePredecessor(block, true);
			new Instruction(.Unreachable, block.Context.VoidType).InsertBefore(branch);
			branch.EraseFromParent();
			return true;
		}
		return false;
	}

	bool SimplifyUncondBranch(Instruction branch)
	{
		let block = branch.mParent;
		let successor = branch.GetSuccessor(0);
		// Removing an empty preheader or latch would give the loop back later.
		let keepsLoop = mOptions.mNeedCanonicalLoop && block.HasNPredecessorsOrMore(2) &&
			(mLoopHeaders.Contains(block) || mLoopHeaders.Contains(successor));
		let first = FirstReal(block);
		if (first.IsTerminator && !block.IsEntry && !keepsLoop && Local.TryToSimplifyUncondBranchFromEmptyBlock(block))
			return true;
		// An integer comparison may be another case of a switch in front.
		if (let compare = first as CmpInst)
		{
			if ((compare.mOpcode == .ICmp) && compare.mPredicate.IsEquality && (compare.GetOperand(1) is ConstantInt))
			{
				let next = compare.mNext;
				if (next.IsTerminator && SimplifyUncondBranchWithICmp(compare, null))
					return true;
				if ((next.mOpcode == .Select) && next.mNext.IsTerminator && SimplifyUncondBranchWithICmp(compare, next))
					return true;
			}
		}
		if (first is LandingPadInst)
		{
			var next = first.mNext;
			while (next.IsDebugOrPseudoInst)
				next = next.mNext;
			if (next.IsTerminator && MergeLandingPad(first, branch))
				return true;
		}
		if (mOptions.mSpeculateBlocks && FoldBranchToCommonDest(branch))
			return Again();
		return false;
	}

	/// The only block that all predecessors come from, if there is one.
	static BasicBlock GetCommonSource(BasicBlock block)
	{
		BasicBlock result = null;
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			let source = pred.SinglePredecessor;
			if ((source == null) || ((result != null) && (result != source)))
				return null;
			result = source;
		}
		return result;
	}

	/// Two empty successors that check the same condition and go on crosswise only test whether it differs from the first one.
	bool MergeNestedCondBranch(Instruction branch)
	{
		let block = branch.mParent;
		let first = branch.GetSuccessor(0), second = branch.GetSuccessor(1);
		Instruction GetSimpleBranch(BasicBlock successor)
		{
			let end = successor.Terminator;
			if ((successor == block) || (successor.mFirst != end) || !end.IsConditional)
				return null;
			for (int i < 2)
			{
				let dest = end.GetSuccessor(i);
				if ((dest == successor) || (dest == block) || (dest.mFirst is PHINode))
					return null;
			}
			return end;
		}
		let firstBranch = GetSimpleBranch(first), secondBranch = GetSimpleBranch(second);
		if ((firstBranch == null) || (secondBranch == null) || (firstBranch.GetOperand(0) != secondBranch.GetOperand(0)) ||
			(firstBranch.GetSuccessor(0) != secondBranch.GetSuccessor(1)) || (firstBranch.GetSuccessor(1) != secondBranch.GetSuccessor(0)))
			return false;
		let ifSame = firstBranch.GetSuccessor(0), ifDifferent = firstBranch.GetSuccessor(1);
		let builder = scope FoldingBuilder(branch);
		builder.mLocation = branch.DebugLoc;
		branch.SetOperand(0, builder.Binary(.Xor, branch.GetOperand(0), firstBranch.GetOperand(0)));
		first.RemovePredecessor(block, true);
		branch.SetSuccessor(0, ifDifferent);
		second.RemovePredecessor(block, true);
		branch.SetSuccessor(1, ifSame);

		bool hasWeights = false;
		void GetWeights(Instruction inst, out uint64 ifTrue, out uint64 ifFalse)
		{
			if (ProfData.Extract(inst, out ifTrue, out ifFalse))
				hasWeights = true;
			else
				ifTrue = ifFalse = 1;
		}
		GetWeights(branch, let trueWeight, let falseWeight);
		GetWeights(firstBranch, let firstTrue, let firstFalse);
		GetWeights(secondBranch, let secondTrue, let secondFalse);
		if (hasWeights)
			ProfData.SetFitted(branch, uint64[2](trueWeight &* firstFalse &+ falseWeight &* secondTrue, trueWeight &* firstTrue &+ falseWeight &* secondFalse), false, true);
		return true;
	}

	bool SimplifyCondBranch(Instruction branch)
	{
		let block = branch.mParent;
		if (!mOptions.mSimplifyCondBranch || block.mFunc.HasFnAttribute(.OptForFuzzing))
			return false;
		if (GetComparedValue(branch) != null)
		{
			let onlyPred = block.SinglePredecessor;
			if ((onlyPred != null) && SimplifyEqualityComparisonWithOnlyPredecessor(branch, onlyPred))
				return Again();
			// Nothing else in the block but the comparison.
			var first = block.mFirst;
			while (first.IsDebugOrPseudoInst)
				first = first.mNext;
			if (first == branch.GetOperand(0))
			{
				first = first.mNext;
				while (first.IsDebugOrPseudoInst)
					first = first.mNext;
			}
			if ((first == branch) && FoldValueComparisonIntoPredecessors(branch))
				return Again();
		}
		if (SimplifyBranchOnICmpChain(branch))
			return true;
		if (let implied = ValueTracking.IsImpliedByDomCondition(branch.GetOperand(0), branch, mLayout))
		{
			let condition = branch.GetOperand(0);
			branch.SetOperand(0, block.Context.GetBool(implied));
			if (condition is Instruction)
				Local.RecursivelyDeleteTriviallyDeadInstructions(condition);
			return Again();
		}
		if (mOptions.mSpeculateBlocks && FoldBranchToCommonDest(branch))
			return Again();

		let ifTrue = branch.GetSuccessor(0), ifFalse = branch.GetSuccessor(1);
		if (ifTrue.SinglePredecessor != null)
		{
			if (ifFalse.SinglePredecessor != null)
			{
				if (HoistCommonCodeFromSuccessors(branch, !mOptions.mHoistCommonInsts))
					return Again();
				let accesses = scope List<Instruction>();
				if (mOptions.mHoistLoadsStoresWithCondFaulting && IsProfitableToSpeculate(branch, null) && FindConditionalLoadsStores(branch, accesses))
				{
					HoistConditionalLoadsStores(branch, accesses, null, null);
					return Again();
				}
			}
			else if (IsOnlySuccessor(ifTrue, ifFalse) && SpeculativelyExecuteBlock(branch, ifTrue))
				return Again();
		}
		else if ((ifFalse.SinglePredecessor != null) && IsOnlySuccessor(ifFalse, ifTrue) && SpeculativelyExecuteBlock(branch, ifFalse))
			return Again();

		if (FoldCondBranchOnKnownValue(branch))
			return Again();
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			let predBranch = pred.Terminator;
			if ((predBranch != branch) && predBranch.IsConditional && SimplifyCondBranchToCondBranch(predBranch, branch))
				return Again();
		}
		let source = GetCommonSource(block)?.Terminator;
		if (mOptions.mMergeCondStores && (source != null) && (source != branch) && source.IsConditional && MergeConditionalStores(source, branch))
			return Again();
		return MergeNestedCondBranch(branch) && Again();
	}

	static bool IsOnlySuccessor(BasicBlock block, BasicBlock successor) =>
		(block.Terminator.NumSuccessors == 1) && (block.Terminator.GetSuccessor(0) == successor);

	/// Whether the successors have nothing but loads and stores that can depend on the condition.
	bool FindConditionalLoadsStores(Instruction branch, List<Instruction> accesses)
	{
		for (int i < 2)
		{
			for (let inst in branch.GetSuccessor(i).Instructions)
			{
				if (inst.IsTerminator)
				{
					if (inst.NumSuccessors > 1)
						return false;
					continue;
				}
				if (!IsSafeCheapLoadStore(inst) || (accesses.Count == mOptions.mHoistLoadsStoresWithCondFaultingThreshold))
					return false;
				accesses.Add(inst);
			}
		}
		return !accesses.IsEmpty;
	}
}
