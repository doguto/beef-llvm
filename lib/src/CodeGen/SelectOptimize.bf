// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectOptimize.cpp
//
// This pass converts selects to conditional jumps when profitable. Its remarks are not ported.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.CodeGen;

class SelectOptimize
{
	public static readonly StringView[?] cOptions = .("cold-operand-threshold", "cold-operand-max-cost-multiplier",
		"select-opti-loop-gradient-gain-threshold", "select-opti-loop-cycle-gain-threshold", "select-opti-loop-relative-gain-threshold",
		"mispredict-default-rate", "disable-loop-level-heuristics");

	/// Whether the pass is part of code generation. As upstream, only with the option -disable-select-optimize=false.
	public static bool IsEnabled(AnalysisManager analyses) => analyses.GetOption("disable-select-optimize", 1) == 0;

	struct CostInfo
	{
		/// Predicated cost (with selects as conditional moves).
		public ScaledNumber mPredicated = .Zero;
		/// Non-predicated cost (with selects converted to branches).
		public ScaledNumber mBranches = .Zero;
	}

	/// An abstraction over select instructions and other operations that can act like selects. For example Or(Zext(icmp), X) can be
	/// treated like select(icmp, X|1, X).
	struct SelectLike
	{
		public Instruction mInst;
		/// Whether this select is inverted, "not(cond), FalseVal, TrueVal", as opposed to the original condition.
		public bool mInverted;
		/// The index of the operand that depends on condition. Only for select-like instruction such as Or/Add.
		public int mConditionIndex;

		public this(Instruction inst, bool inverted, int conditionIndex)
		{
			mInst = inst;
			mInverted = inverted;
			mConditionIndex = conditionIndex;
		}

		public bool IsSelect => mInst.mOpcode == .Select;

		/// The value for a value of the condition. Null where that is the result of the instruction, as for the true value of
		/// or(zext(c), x), which would be or(x, 1).
		public Value GetValue(bool isTrue)
		{
			let first = isTrue != mInverted;
			if (IsSelect)
				return mInst.GetOperand(first ? 1 : 2);
			// We are on the branch where the condition is zero, which means BinOp does not perform any computation, and we can simply
			// return the operand that is not related to the condition
			return first ? null : mInst.GetOperand(1 - mConditionIndex);
		}
	}

	/// Select groups consist of consecutive select-like instructions with the same condition. Between select-likes could be any
	/// number of auxiliary instructions related to the condition like not, zext, ashr/lshr
	class SelectGroup
	{
		public Value mCondition;
		public List<SelectLike> mSelects = new .() ~ delete _;
	}

	/// Something that can be considered as select instruction. Auxiliary instruction are instructions that depends on a condition and
	/// have zero or some constant value on True/False branch, such as:
	/// * ZExt(1bit)
	/// * SExt(1bit)
	/// * Not(1bit)
	/// * A(L)Shr(Val), ValBitSize - 1, where there is a condition like `Val <= 0` earlier in the BB. For conditions that check the
	/// sign of the Val compiler may generate shifts instead of ZExt/SExt.
	struct SelectLikeInfo : this(Value mCondition, bool mIsAuxiliary, bool mIsInverted, int mConditionIndex = 0);

	IRFunction mFunc;
	AnalysisManager mAnalyses;
	TargetLowering mTLI;
	TargetTransformInfo mTTI;
	LoopInfo mLI;
	BlockFrequencyInfo mBFI;
	ProfileSummaryInfo mPSI ~ delete _;
	List<SelectGroup> mGroups = new .() ~ DeleteContainerAndItems!(_);

	public this(IRFunction func, TargetLowering lowering, AnalysisManager analyses)
	{
		mFunc = func;
		mTLI = lowering;
		mAnalyses = analyses;
		mTTI = analyses.Get<TargetTransformInfo>(func);
		mLI = analyses.Get<LoopInfo>(func);
		mBFI = analyses.Get<BlockFrequencyInfo>(func);
		mPSI = new .(func.mModule);
	}

	/// Converts select instructions of a function to conditional jumps when deemed profitable. Returns true if at least one select was
	/// converted.
	public bool Run()
	{
		// If none of the select types are supported then skip this pass. This is an optimization pass. Legality issues will be handled
		// by instruction selection.
		if (!mTLI.IsSelectSupported(.ScalarValSelect) && !mTLI.IsSelectSupported(.ScalarCondVectorVal) && !mTLI.IsSelectSupported(.VectorMaskSelect))
			return false;
		// When optimizing for size, selects are preferable over branches.
		if (mPSI.ShouldOptimizeForSize(mFunc, mBFI))
			return false;

		// Determine for which select groups it is profitable converting to branches.
		let profitable = scope List<SelectGroup>();
		CheckOutsideInnerLoops(profitable);
		CheckInnerLoops(profitable);
		// Convert to branches the select groups that were deemed profitable-to-convert.
		for (let group in profitable)
			Convert(group, profitable);
		return !profitable.IsEmpty;
	}

	/// Base heuristics apply only to non-loops and outer loops.
	void CheckOutsideInnerLoops(List<SelectGroup> profitable)
	{
		let groups = scope List<SelectGroup>();
		for (let block in mFunc.Blocks)
		{
			let loop = mLI.GetLoop(block);
			if ((loop == null) || !loop.mSubLoops.IsEmpty)
				CollectGroups(block, groups);
		}
		for (let group in groups)
		{
			if (IsBranchProfitable(group))
				profitable.Add(group);
		}
	}

	/// Separate heuristics for inner-most loops.
	void CheckInnerLoops(List<SelectGroup> profitable)
	{
		let loops = scope List<Loop>(mLI.mTopLevel.GetEnumerator());
		// Need to check size on each iteration as we accumulate child loops.
		for (int i = 0; i < loops.Count; i++)
		{
			for (let inner in loops[i].mSubLoops)
				loops.Add((Loop)inner);
		}
		for (let loop in loops)
		{
			if (!loop.mSubLoops.IsEmpty)
				continue;
			let groups = scope List<SelectGroup>();
			for (let block in loop.mBlocks)
				CollectGroups(block, groups);
			CheckInnerLoop(loop, groups, profitable);
		}
	}

	/// Returns optimised value on one branch. For a select that would be either True or False value. For binary operators, where the
	/// condition may be skipped, the operation will use a non-conditional operand. For example, for `or(V,zext(cond))` this function
	/// would return V. However, if the conditional operand on the branch matters, we create a clone of instruction at the end of that
	/// branch and replace the condition operand with a constant.
	///
	/// known contains previously optimised select-like instructions. If the current value uses one of the optimised values, we can
	/// optimise it further by replacing it with the corresponding value on the given branch
	static Value GetValueOnBranch(SelectLike select, bool isTrue, Dictionary<Instruction, (Value ifTrue, Value ifFalse)> known, BasicBlock block)
	{
		Value Translate(Value value)
		{
			if (let inst = value as Instruction)
			{
				if (known.TryGetValue(inst, let pair))
					return isTrue ? pair.ifTrue : pair.ifFalse;
			}
			return value;
		}
		let value = select.GetValue(isTrue);
		if (value != null)
			return Translate(value);

		let copy = select.mInst.Clone();
		let index = select.mConditionIndex;
		let auxiliary = (Instruction)copy.GetOperand(index);
		let isOne = (auxiliary.mOpcode == .ZExt) || (auxiliary.mOpcode == .LShr);
		copy.SetOperand(index, isOne ? copy.Context.GetInt(copy.mType, 1) : copy.Context.GetAllOnes(copy.mType));
		copy.SetOperand(1 - index, Translate(copy.GetOperand(1 - index)));
		// The branch out of the block is there unless it is the first one, where nothing is computed.
		copy.InsertBefore(block.mLast);
		return copy;
	}

	/// Takes one after another from the ends of all lists. This interleaving scheduling allows for more ILP (with a natural downside
	/// of increasing a bit register pressure) compared to a simple ordering of one whole chain after another. One would expect that
	/// this ordering would not matter since the scheduling in the backend of the compiler would take care of it, but apparently the
	/// scheduler fails to deliver optimal ILP with a naive ordering here.
	static void Interleave(List<List<Instruction>> slices, List<Instruction> result)
	{
		bool found;
		repeat
		{
			found = false;
			for (let slice in slices)
			{
				if (slice.IsEmpty)
					continue;
				result.Add(slice.PopBack());
				found = true;
			}
		}
		while (found);
	}

	/// The code transformation here is a modified version of the sinking transformation in CodeGenPrepare::optimizeSelectInst with a
	/// more aggressive strategy of which instructions to sink.
	///
	/// Transform a sequence like this:
	///    start:
	///       %cmp = cmp uge i32 %a, %b
	///       %sel = select i1 %cmp, i32 %c, i32 %d
	///
	/// Into:
	///    start:
	///       %cmp = cmp uge i32 %a, %b
	///       %cmp.frozen = freeze %cmp
	///       br i1 %cmp.frozen, label %select.true, label %select.false
	///    select.true:
	///       br label %select.end
	///    select.false:
	///       br label %select.end
	///    select.end:
	///       %sel = phi i32 [ %c, %select.true ], [ %d, %select.false ]
	///
	/// %cmp should be frozen, otherwise it may introduce undefined behavior. In addition, we may sink instructions that produce %c or
	/// %d into the destination(s) of the new branch. If the true or false blocks do not contain a sunken instruction, that block and
	/// its branch may be optimized away. In that case, one side of the first branch will point directly to select.end, and the
	/// corresponding PHI predecessor block will be the start block.
	void Convert(SelectGroup group, List<SelectGroup> all)
	{
		// Find all the instructions that can be soundly sunk to the true/false blocks. These are instructions that are computed solely
		// for producing the operands of the select instructions in the group and can be sunk without breaking the semantics of the LLVM
		// IR (e.g., cannot sink instructions with side effects).
		let trueSlices = scope List<List<Instruction>>();
		let falseSlices = scope List<List<Instruction>>();
		defer { ClearAndDeleteItems!(trueSlices); ClearAndDeleteItems!(falseSlices); }
		for (let select in group.mSelects)
		{
			if (!select.IsSelect)
				continue;
			// For each select, compute the sinkable dependence chains of the true and false operands.
			if (let inst = select.GetValue(true) as Instruction)
				trueSlices.Add(GetExclusiveSlice(inst, select.mInst, true, .. new .()));
			if (let inst = select.GetValue(false) as Instruction)
				falseSlices.Add(GetExclusiveSlice(inst, select.mInst, true, .. new .()));
		}
		let trueInsts = Interleave(trueSlices, .. scope .());
		let falseInsts = Interleave(falseSlices, .. scope .());

		// We split the block containing the select(s) into two blocks.
		let first = group.mSelects.Front.mInst, last = group.mSelects.Back.mInst;
		let startBlock = first.mParent;
		let endBlock = BasicBlockUtils.SplitBasicBlock(last.mNext, "select.end", true);
		mBFI[endBlock] = mBFI[startBlock];
		// Delete the unconditional branch that was just created by the split.
		startBlock.mLast.EraseFromParent();

		// Move any debug/pseudo and auxiliary instructions that were in-between the select group to the newly-created end block.
		let toSink = scope List<Instruction>();
		int next = 0;
		for (var inst = first; inst != last; inst = inst.mNext)
		{
			if (inst == group.mSelects[next].mInst)
				next++;
			else
				toSink.Add(inst);
		}
		let sinkPoint = endBlock.FirstInsertionPt;
		for (let inst in toSink)
			inst.MoveBefore(sinkPoint.mInst, true, true);
		// The same for all the variable assignments that happen "in the middle" of the select group.
		for (var inst = first; inst != last;)
		{
			inst = inst.mNext;
			if (inst.mDbgRecords == null)
				continue;
			let place = endBlock.FirstInsertionPt.mInst;
			while (!inst.mDbgRecords.IsEmpty)
			{
				let record = inst.mDbgRecords.PopFront();
				record.Untrack();
				place.AddDbgRecord(record, true);
			}
		}

		// These are the new basic blocks for the conditional branch. At least one will become an actual new basic block.
		let context = startBlock.Context;
		BasicBlock AddBlock(StringView name, MDNode location)
		{
			let block = new BasicBlock(context);
			mFunc.Insert(block, endBlock);
			block.SetName(name);
			let branch = new Instruction(.Br, context.VoidType, endBlock);
			block.Insert(branch);
			branch.DebugLoc = location;
			return block;
		}
		bool ComputesOn(bool isTrue)
		{
			for (let select in group.mSelects)
			{
				if (select.GetValue(isTrue) == null)
					return true;
			}
			return false;
		}
		BasicBlock trueBlock = null, falseBlock = null;
		if (!trueInsts.IsEmpty || ComputesOn(true))
		{
			trueBlock = AddBlock("select.true.sink", last.DebugLoc);
			for (let inst in trueInsts)
				inst.MoveBefore(trueBlock.mLast);
		}
		if (!falseInsts.IsEmpty || ComputesOn(false))
		{
			falseBlock = AddBlock("select.false.sink", last.DebugLoc);
			for (let inst in falseInsts)
				inst.MoveBefore(falseBlock.mLast);
		}
		// If there was nothing to sink, then arbitrarily choose the 'false' side for a new input value to the PHI.
		if ((trueBlock == null) && (falseBlock == null))
			falseBlock = AddBlock("select.false", first.DebugLoc);

		// Insert the real conditional branch based on the original condition. If we did not create a new block for one of the 'true' or
		// 'false' paths of the condition, it means that side of the branch goes to the end block directly and the path originates from
		// the start block from the point of view of the new PHI.
		let ifTrue = trueBlock ?? endBlock, ifFalse = falseBlock ?? endBlock;
		trueBlock = trueBlock ?? startBlock;
		falseBlock = falseBlock ?? startBlock;
		let builder = scope FoldingBuilder(first);
		let condition = builder.CreateFreeze(group.mCondition, scope $"{group.mCondition.Name}.frozen");

		let known = scope Dictionary<Instruction, (Value ifTrue, Value ifFalse)>();
		let place = endBlock.mFirst;
		for (let select in group.mSelects)
		{
			let inst = select.mInst;
			// The select itself is replaced with a PHI Node.
			let phi = PHINode.Create(inst.mType);
			endBlock.Insert(phi, place, true);
			phi.TakeName(inst);
			// Current instruction might be a condition of some other group, so we need to replace it there to avoid dangling pointer
			if (phi.mType.IsIntegerOf(1))
			{
				for (let other in all)
				{
					if (other.mCondition == inst)
						other.mCondition = phi;
				}
			}
			inst.ReplaceAllUsesWith(phi);
			let trueValue = GetValueOnBranch(select, true, known, trueBlock);
			let falseValue = GetValueOnBranch(select, false, known, falseBlock);
			known[phi] = (trueValue, falseValue);
			phi.AddIncoming(trueValue, trueBlock);
			phi.AddIncoming(falseValue, falseBlock);
			phi.DebugLoc = inst.DebugLoc;
		}
		let branch = new Instruction(.Br, context.VoidType, condition, ifTrue, ifFalse);
		branch.InsertBefore(first);
		branch.DebugLoc = first.DebugLoc;
		branch.CopyMetadata(first, .Prof, .Unpredictable, .MakeImplicit, .Dbg);

		// Remove the old select instructions, now that they are not longer used.
		for (let select in group.mSelects)
			select.mInst.EraseFromParent();
	}

	/// Checks if an instruction is like a select or might be part of an expression like one. Keeps comparisons to help identify
	/// AShr/LShr variants of auxiliary instructions.
	static SelectLikeInfo? Classify(Instruction inst, Dictionary<Value, SelectLikeInfo> infos, SetVector<CmpInst> comparisons)
	{
		SelectLikeInfo? Note(SelectLikeInfo info)
		{
			infos.TryAdd(inst, info);
			return infos[inst];
		}

		if (let compare = inst as CmpInst)
		{
			comparisons.Add(compare);
			return null;
		}
		Value condition = null;
		if (inst.HasOneUse && ((inst.mOpcode == .ZExt) || (inst.mOpcode == .SExt)) && inst.GetOperand(0).mType.IsIntegerOf(1))
		{
			condition = inst.GetOperand(0);
			bool isInverted = Match(condition, m_Not(m_Value(ref condition)));
			return Note(.(condition, true, isInverted));
		}
		if (Match(inst, m_Not(m_Value(ref condition))))
			return Note(.(condition, true, true));
		// Select instruction are what we are usually looking for.
		if (inst.mOpcode == .Select)
		{
			condition = inst.GetOperand(0);
			bool isInverted = Match(condition, m_Not(m_Value(ref condition)));
			return Note(.(condition, false, isInverted));
		}

		/// Whether all but the sign is shifted out.
		bool LeavesSign(Instruction shift)
		{
			if ((shift.mOpcode != .LShr) && (shift.mOpcode != .AShr))
				return false;
			let amount = shift.GetOperand(1) as ConstantInt;
			return (amount != null) && shift.mType.IsInteger && (amount.mValue.LimitedValue() == (uint64)(shift.mType.BitWidth - 1));
		}
		if (LeavesSign(inst))
		{
			for (let compare in comparisons)
			{
				if (inst.GetOperand(0) != compare.GetOperand(0))
					continue;
				let limit = compare.GetOperand(1);
				let isZero = Match(limit, m_Zero()), isMinusOne = (limit is ConstantInt) && ((ConstantInt)limit).mValue.IsAllOnes;
				let predicate = compare.mPredicate;
				if (((predicate == .ISGT) && isMinusOne) || ((predicate == .ISGE) && isZero) || ((predicate == .ISLT) && isZero) || ((predicate == .ISLE) && isMinusOne))
					return Note(.(compare, true, (predicate == .ISGT) || (predicate == .ISGE)));
			}
			return null;
		}

		// An BinOp(Aux(X), Y) can also be treated like a select, with condition X and values Y|1 and Y. `Aux` can be either
		// `ZExt(1bit)`, `SExt(1bit)` or `XShr(Val), ValBitSize - 1` `BinOp` can be Add, Sub, Or
		if (((inst.mOpcode != .Add) && (inst.mOpcode != .Sub) && (inst.mOpcode != .Or)) || ((inst.mOpcode == .Or) && inst.mType.IsIntegerOf(1)))
			return null;
		// Iterate through operands and find dependant on recognised sign extending auxiliary select-like instructions. The operand index
		// does not matter for Add and Or. However, for Sub, we can only safely transform when the operand is second.
		// Only the last operand that is extended or shifted is looked at.
		Instruction extend = null, shift = null;
		for (int i < 2)
		{
			let operand = inst.GetOperand(i) as Instruction;
			if ((operand == null) || !operand.HasOneUse)
				continue;
			if ((operand.mOpcode == .ZExt) || (operand.mOpcode == .SExt))
				extend = operand;
			else if (((operand.mOpcode == .LShr) || (operand.mOpcode == .AShr)) && (operand.GetOperand(1) is ConstantInt))
				shift = operand;
		}
		if (((extend == null) || !extend.GetOperand(0).mType.IsIntegerOf(1)) && ((shift == null) || !LeavesSign(shift)))
			return null;
		for (int i = (inst.mOpcode == .Sub) ? 1 : 0; i < 2; i++)
		{
			if (infos.TryGetValue(inst.GetOperand(i), let info) && info.mIsAuxiliary)
				return Note(.(info.mCondition, false, info.mIsInverted, i));
		}
		return null;
	}

	/// Splits selects of a given basic block into select groups.
	void CollectGroups(BasicBlock block, List<SelectGroup> groups)
	{
		let infos = scope Dictionary<Value, SelectLikeInfo>();
		let comparisons = scope SetVector<CmpInst>();
		SelectLikeInfo? info = null;
		bool isProcessed = false;
		for (var next = block.mFirst; next != null;)
		{
			let inst = next;
			next = next.mNext;
			if (inst.IsDebugOrPseudoInst)
				continue;
			if (!isProcessed)
				info = Classify(inst, infos, comparisons);
			isProcessed = false;
			if ((info == null) || info.Value.mIsAuxiliary || !mTTI.ShouldTreatInstructionLikeSelect(inst))
				continue;
			let condition = info.Value.mCondition;
			// Vector conditions are not supported. If the select type is not supported, no point optimizing it. Instruction selection will
			// take care of it.
			if (!condition.mType.IsIntegerOf(1) || !mTLI.IsSelectSupported(inst.mType.IsVector ? .ScalarCondVectorVal : .ScalarValSelect))
				continue;
			let group = new SelectGroup();
			mGroups.Add(group);
			groups.Add(group);
			group.mCondition = condition;
			group.mSelects.Add(.(inst, info.Value.mIsInverted, info.Value.mConditionIndex));
			for (; next != null; next = next.mNext)
			{
				// Debug/pseudo instructions should be skipped and not prevent the formation of a select group.
				if (next.IsDebugOrPseudoInst)
					continue;
				info = Classify(next, infos, comparisons);
				// Auxiliary with same condition
				if ((info == null) || (info.Value.mCondition != condition))
				{
					isProcessed = true;
					break;
				}
				if (!info.Value.mIsAuxiliary)
					group.mSelects.Add(.(next, info.Value.mIsInverted, info.Value.mConditionIndex));
			}
		}
	}

	/// For each select group in an inner-most loop, a branch is more preferable than a select/conditional-move if:
	/// i) conversion to branches for all the select groups of the loop satisfies loop-level heuristics including reducing the loop's
	///    critical path by some threshold (see IsLoopProfitable); and
	/// ii) the total cost of the select group is cheaper with a branch compared to its predicated version. The cost is in terms of
	///     latency and the cost of a select group is the cost of its most expensive select instruction (assuming infinite resources
	///     and thus fully leveraging available ILP).
	void CheckInnerLoop(Loop loop, List<SelectGroup> groups, List<SelectGroup> profitable)
	{
		// The costs cannot matter then.
		if (groups.IsEmpty)
			return;
		let costs = scope Dictionary<Instruction, CostInfo>();
		CostInfo[2] loopCosts = .(.(), .());
		if (!ComputeLoopCosts(loop, groups, costs, ref loopCosts) || !IsLoopProfitable(loopCosts))
			return;
		for (let group in groups)
		{
			// Assuming infinite resources, the cost of a group of instructions is the cost of the most expensive instruction of the group.
			var cost = CostInfo();
			for (let select in group.mSelects)
				cost = Max(cost, costs[select.mInst]);
			if (cost.mBranches < cost.mPredicated)
				profitable.Add(group);
		}
	}

	static CostInfo Max(CostInfo a, CostInfo b)
	{
		var result = a;
		if (a.mPredicated < b.mPredicated)
			result.mPredicated = b.mPredicated;
		if (a.mBranches < b.mBranches)
			result.mBranches = b.mBranches;
		return result;
	}

	/// Determines if a select group should be converted to a branch (base heuristics).
	bool IsBranchProfitable(SelectGroup group)
	{
		let select = group.mSelects.Front;
		let block = select.mInst.mParent;
		// Skip cold basic blocks. Better to optimize for size for cold blocks.
		if (mPSI.IsColdCount(mBFI.GetProfileCount(block)))
			return false;
		// If unpredictable, branch form is less profitable.
		if (select.mInst.GetMetadata((.)MDKind.Unpredictable) != null)
			return false;
		// If highly predictable, branch form is more profitable, unless a predictable select is inexpensive in the target architecture.
		if (IsHighlyPredictable(select) && mTLI.IsPredictableSelectExpensive)
			return true;
		// Look for expensive instructions in the cold operand's (if any) dependence slice of any of the selects in the group.
		if (HasExpensiveColdOperand(group))
			return true;
		// If latch has a select group with several elements, it is usually profitable to convert it to branches. We let CheckInnerLoops
		// decide if conversion is profitable for innermost loops.
		let loop = mLI.GetLoop(block);
		return (loop != null) && !loop.mSubLoops.IsEmpty && (loop.Latch == block) && (group.mSelects.Count >= 3);
	}

	static bool ExtractWeights(SelectLike select, out uint64 ifTrue, out uint64 ifFalse)
	{
		ifTrue = ifFalse = 0;
		return select.IsSelect && ProfData.Extract(select.mInst, out ifTrue, out ifFalse);
	}

	/// Returns true if there are expensive instructions in the cold value operand's (if any) dependence slice of any of the selects of
	/// the given group.
	bool HasExpensiveColdOperand(SelectGroup group)
	{
		if (!ExtractWeights(group.mSelects.Front, let trueWeight, let falseWeight))
			return false;
		// Is there a path with frequency below the threshold?
		let total = trueWeight + falseWeight;
		if (total * (uint64)mAnalyses.GetOption("cold-operand-threshold", 20) <= 100 * Math.Min(trueWeight, falseWeight))
			return false;
		// Check if the cold path's dependence slice is expensive for any of the selects of the group.
		let isTrueCold = trueWeight < falseWeight;
		let hotWeight = isTrueCold ? falseWeight : trueWeight;
		for (let select in group.mSelects)
		{
			let cold = select.GetValue(isTrueCold) as Instruction;
			if (cold == null)
				continue;
			InstructionCost cost = 0;
			for (let inst in GetExclusiveSlice(cold, select.mInst, false, .. scope .()))
				cost += mTTI.GetInstructionCost(inst, .Latency);
			// The colder the cold value operand of the select is the more expensive the cmov becomes for computing the cold value operand
			// every time. Thus, the colder the cold operand is the more its cost counts. Get nearest integer cost adjusted for coldness.
			if (!cost.IsValid || ((cost.mValue * (int)hotWeight + (int)total / 2) / (int)total >=
				mAnalyses.GetOption("cold-operand-max-cost-multiplier", 1) * TargetTransformInfo.cExpensive))
				return true;
		}
		return false;
	}

	/// Check if it is safe to move a load next to the select. Conservatively assume it is safe only if there is no instruction modifying
	/// memory in-between the load and the select instruction.
	static bool IsSafeToSinkLoad(Instruction load, Instruction select)
	{
		// Assume loads from different basic blocks are unsafe to move.
		if (load.mParent != select.mParent)
			return false;
		for (var inst = load; inst != select; inst = inst.mNext)
		{
			if (inst.MayWriteMemory)
				return false;
		}
		return true;
	}

	/// For a given source instruction, collect its backwards dependence slice consisting of instructions exclusively computed for the
	/// purpose of producing the operands of the source instruction. As an approximation (sufficiently-accurate in practice), we
	/// populate this set with the instructions of the backwards dependence slice that only have one-use and form an one-use chain that
	/// leads to the source instruction.
	void GetExclusiveSlice(Instruction source, Instruction select, bool isForSinking, List<Instruction> slice)
	{
		let visited = scope HashSet<Instruction>();
		let work = scope List<Instruction>();
		work.Add(source);
		for (int i = 0; i < work.Count; i++)
		{
			let inst = work[i];
			// Avoid cycles.
			if (!visited.Add(inst) || !inst.HasOneUse)
				continue;
			// Cannot soundly sink instructions with side-effects. Terminator or phi instructions cannot be sunk. Avoid sinking other select
			// instructions (should be handled separetely).
			if (isForSinking && (inst.IsTerminator || inst.MayHaveSideEffects || (inst.mOpcode == .Select) || (inst.mOpcode == .PHI)))
				continue;
			// Avoid sinking loads in order not to skip state-modifying instructions, that may alias with the loaded address. Only allow
			// sinking of loads within the same basic block that are conservatively proven to be safe.
			if (isForSinking && inst.MayReadMemory && !IsSafeToSinkLoad(inst, select))
				continue;
			// Avoid considering instructions with less frequency than the source instruction (i.e., avoid colder code regions of the
			// dependence slice).
			if (mBFI[inst.mParent] < mBFI[source.mParent])
				continue;
			// Eligible one-use instruction added to the dependence slice.
			slice.Add(inst);
			// Explore all the operands of the current instruction to expand the slice.
			for (int j < inst.NumOperands)
			{
				if (let operand = inst.GetOperand(j) as Instruction)
					work.Add(operand);
			}
		}
	}

	/// Returns true if the condition of the select is highly predictable.
	bool IsHighlyPredictable(SelectLike select)
	{
		if (!ExtractWeights(select, let trueWeight, let falseWeight) || (trueWeight + falseWeight == 0))
			return false;
		return BranchProbability.Get(Math.Max(trueWeight, falseWeight), trueWeight + falseWeight) > BranchProbability.Get((.)mTTI.PredictableBranchThreshold, 100);
	}

	ScaledNumber GetThreshold(StringView name, int defaultValue) => .((uint64)mAnalyses.GetOption(name, defaultValue), 0);

	/// Loop-level checks to determine if a non-predicated version (with branches) of the given loop is more profitable than its
	/// predicated version. There is a cost for each of two iterations.
	bool IsLoopProfitable(CostInfo[2] costs)
	{
		if (mAnalyses.HasFlag("disable-loop-level-heuristics") || (mAnalyses.GetOption("disable-loop-level-heuristics", 0) != 0))
			return true;
		// The loop's critical path has to become shorter.
		if ((costs[0].mBranches > costs[0].mPredicated) || (costs[1].mBranches >= costs[1].mPredicated))
			return false;
		let gain0 = costs[0].mPredicated - costs[0].mBranches, gain1 = costs[1].mPredicated - costs[1].mBranches;

		// Profitably converting to branches need to reduce the loop's critical path by at least some threshold (absolute gain of some
		// cycles and relative gain of 12.5%).
		if ((gain1 < GetThreshold("select-opti-loop-cycle-gain-threshold", 4)) ||
			(gain1 * GetThreshold("select-opti-loop-relative-gain-threshold", 8) < costs[1].mPredicated))
			return false;

		// If the loop's critical path involves loop-carried dependences, the gradient of the gain needs to be at least 25%. This check
		// ensures that the latency reduction for the loop's critical path keeps decreasing with sufficient rate beyond the two analyzed
		// loop iterations.
		if (gain1 > gain0)
		{
			let gradient = ScaledNumber(100, 0) * (gain1 - gain0) / (costs[1].mPredicated - costs[0].mPredicated);
			return gradient >= GetThreshold("select-opti-loop-gradient-gain-threshold", 25);
		}
		// If the gain decreases it is not profitable to convert.
		return !(gain1 < gain0);
	}

	/// Computes instruction and loop-critical-path costs for both the predicated and non-predicated version of the given loop. Returns
	/// false if unable to compute these costs due to invalid cost of loop instruction(s).
	bool ComputeLoopCosts(Loop loop, List<SelectGroup> groups, Dictionary<Instruction, CostInfo> costs, ref CostInfo[2] loopCosts)
	{
		let selects = scope Dictionary<Instruction, (SelectLike select, SelectGroup group)>();
		for (let group in groups)
		{
			for (let select in group.mSelects)
				selects.TryAdd(select.mInst, (select, group));
		}
		ScaledNumber BranchCostOf(Value value)
		{
			if (let inst = value as Instruction)
			{
				if (costs.TryGetValue(inst, let cost))
					return cost.mBranches;
			}
			return .Zero;
		}
		/// The cost of what is computed on one of the branches.
		ScaledNumber OperandCost(SelectLike select, bool isTrue)
		{
			let value = select.GetValue(isTrue);
			if (value != null)
				return BranchCostOf(value);
			// The actual computation is happening on this branch. In that case the cost is equal to the cost of computation + cost of
			// non-dependant on condition operand
			let cost = mTTI.GetArithmeticInstrCost(select.mInst.mOpcode, select.mInst.mType, .Latency, default, OperandValueInfo(.UniformConstant, .PowerOf2));
			return ScaledNumber((uint64)cost.mValue, 0) + BranchCostOf(select.mInst.GetOperand(1 - select.mConditionIndex));
		}

		// Compute instruction and loop-critical-path costs across two iterations for both predicated and non-predicated version.
		for (int iteration < 2)
		{
			for (let block in loop.mBlocks)
			{
				for (let inst in block.Instructions)
				{
					if (inst.IsDebugOrPseudoInst)
						continue;
					// Assume infinite resources that allow to fully exploit the available instruction-level parallelism.
					// InstCost = InstLatency + max(Op1Cost, Op2Cost, … OpNCost)
					var cost = CostInfo();
					for (int i < inst.NumOperands)
					{
						if (let operand = inst.GetOperand(i) as Instruction)
						{
							if (costs.TryGetValue(operand, let known))
								cost = Max(cost, known);
						}
					}
					let latency = mTTI.GetInstructionCost(inst, .Latency);
					if (!latency.IsValid)
						return false;
					cost.mPredicated = cost.mPredicated + .((uint64)latency.mValue, 0);
					cost.mBranches = cost.mBranches + .((uint64)latency.mValue, 0);

					// For a select that can be converted to branch, compute its cost as a branch (non-predicated cost).
					//
					// BranchCost = PredictedPathCost + MispredictCost
					// PredictedPathCost = TrueOpCost * TrueProb + FalseOpCost * FalseProb
					// MispredictCost = max(MispredictPenalty, CondCost) * MispredictRate
					if (selects.TryGetValue(inst, let entry))
					{
						let select = entry.select;
						cost.mBranches = GetPredictedPathCost(OperandCost(select, true), OperandCost(select, false), select) +
							GetMispredictionCost(select, BranchCostOf(entry.group.mCondition));
					}
					costs[inst] = cost;
					loopCosts[iteration] = Max(loopCosts[iteration], cost);
				}
			}
		}
		return true;
	}

	/// Returns the misprediction cost of a given select when converted to branch.
	ScaledNumber GetMispredictionCost(SelectLike select, ScaledNumber conditionCost)
	{
		// Account for the default misprediction rate when using a branch (conservatively set to 25% by default). If the select condition
		// is obviously predictable, then the misprediction rate is zero.
		let rate = IsHighlyPredictable(select) ? ScaledNumber.Zero : GetThreshold("mispredict-default-rate", 25);
		// CondCost is included to account for cases where the computation of the condition is part of a long dependence chain
		// (potentially loop-carried) that would delay detection of a misprediction and increase its cost.
		let penalty = ScaledNumber((uint64)mTTI.ScheduledMispredictPenalty, 0);
		return ((penalty < conditionCost) ? conditionCost : penalty) * rate / .(100, 0);
	}

	/// Returns the cost of a branch when the prediction is correct: TrueCost * TrueProbability + FalseCost * FalseProbability.
	static ScaledNumber GetPredictedPathCost(ScaledNumber trueCost, ScaledNumber falseCost, SelectLike select)
	{
		if (ExtractWeights(select, let trueWeight, let falseWeight) && (trueWeight + falseWeight != 0))
			return (trueCost * .(trueWeight, 0) + falseCost * .(falseWeight, 0)) / .(trueWeight + falseWeight, 0);
		// Without branch weight metadata, we assume 75% for the one path and 25% for the other, and pick the result with the biggest cost.
		let first = trueCost * .(3, 0) + falseCost, second = falseCost * .(3, 0) + trueCost;
		return ((first < second) ? second : first) / .(4, 0);
	}
}
