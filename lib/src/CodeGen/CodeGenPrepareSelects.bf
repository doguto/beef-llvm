// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts for selects, shifts, shuffles, switches, stores and indirect branches in llvm/lib/CodeGen/CodeGenPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.CodeGen;

extension CodeGenPrepare
{
	/// Check if V (an operand of a select instruction) is an expensive instruction
	/// that is only used once.
	static bool SinkSelectOperand(TargetTransformInfo tti, Value v)
	{
		let i = v as Instruction;
		// If it's safe to speculatively execute, then it should not have side
		// effects; therefore, it's safe to sink and possibly *not* execute.
		return (i != null) && i.HasOneUse && ValueTracking.IsSafeToSpeculativelyExecute(i) && tti.IsExpensiveToSpeculativelyExecute(i);
	}

	/// Returns true if a SelectInst should be turned into an explicit branch.
	static bool IsFormingBranchFromSelectProfitable(TargetTransformInfo tti, TargetLowering tli, Instruction si)
	{
		// If even a predictable select is cheap, then a branch can't be cheaper.
		if (!tli.IsPredictableSelectExpensive)
			return false;
		// FIXME: This should use the same heuristics as IfConversion to determine
		// whether a select is better represented as a branch.
		// If metadata tells us that the select condition is obviously predictable,
		// then we want to replace the select with a branch.
		if (ProfData.Extract(si, let trueWeight, let falseWeight))
		{
			let max = Math.Max(trueWeight, falseWeight);
			uint64 sum = trueWeight + falseWeight;
			if (sum != 0)
			{
				let probability = BranchProbability.Get(max, sum);
				if (probability.Numerator > BranchProbability.Get((.)tti.PredictableBranchThreshold, 100).Numerator)
					return true;
			}
		}
		let cmp = si.GetOperand(0) as CmpInst;
		// If a branch is predictable, an out-of-order CPU can avoid blocking on its
		// comparison condition. If the compare has more than one use, there's
		// probably another cmov or setcc around, so it's not worth emitting a branch.
		if ((cmp == null) || !cmp.HasOneUse)
			return false;
		// If either operand of the select is expensive and only needed on one side
		// of the select, we should form a branch.
		if (SinkSelectOperand(tti, si.GetOperand(1)) || SinkSelectOperand(tti, si.GetOperand(2)))
			return true;
		return false;
	}

	/// If \p isTrue is true, return the true value of \p SI, otherwise return
	/// false value of \p SI. If the true/false value of \p SI is defined by any
	/// select instructions in \p Selects, look through the defining select
	/// instruction until the true/false value is not defined in \p Selects.
	static Value GetTrueOrFalseValue(Instruction si, bool isTrue, HashSet<Instruction> selects)
	{
		Value v = null;
		for (var defSI = si; (defSI != null) && selects.Contains(defSI); defSI = AsSelectInst(v))
			v = isTrue ? defSI.GetOperand(1) : defSI.GetOperand(2);
		return v;
	}

	bool OptimizeShiftInst(Instruction shift)
	{
		// If this is (1) a vector shift, (2) shifts by scalars are cheaper than
		// general vector shifts, and (3) the shift amount is a select-of-splatted
		// values, hoist the shifts before the select:
		//   shift Op0, (select Cond, TVal, FVal) -->
		//   select Cond, (shift Op0, TVal), (shift Op0, FVal)
		// This is inverting a generic IR transform when we know that the cost of a
		// general vector shift is more than the cost of 2 shift-by-scalars.
		// We can't do this effectively in SDAG because we may not be able to
		// determine if the select operands are splats from within a basic block.
		let ty = shift.mType;
		if (!ty.IsVector || !mTTI.IsVectorShiftByScalarCheap(ty))
			return false;
		Value cond = null;
		Value tVal = null;
		Value fVal = null;
		if (!Match(shift.GetOperand(1), m_OneUse(m_Select(m_Value(ref cond), m_Value(ref tVal), m_Value(ref fVal)))))
			return false;
		if (!VectorUtils.IsSplatValue(tVal) || !VectorUtils.IsSplatValue(fVal))
			return false;
		let builder = scope FoldingBuilder(shift);
		let opcode = shift.mOpcode;
		let newTVal = builder.Binary(opcode, shift.GetOperand(0), tVal);
		let newFVal = builder.Binary(opcode, shift.GetOperand(0), fVal);
		let newSel = builder.Select(cond, newTVal, newFVal);
		ReplaceAllUses(shift, newSel);
		shift.EraseFromParent();
		return true;
	}

	bool OptimizeFunnelShift(CallBase fsh)
	{
		let opcode = fsh.IntrinsicID;
		// If this is (1) a vector funnel shift, (2) shifts by scalars are cheaper
		// than general vector shifts, and (3) the shift amount is select-of-splatted
		// values, hoist the funnel shifts before the select:
		//   fsh Op0, Op1, (select Cond, TVal, FVal) -->
		//   select Cond, (fsh Op0, Op1, TVal), (fsh Op0, Op1, FVal)
		// This is inverting a generic IR transform when we know that the cost of a
		// general vector shift is more than the cost of 2 shift-by-scalars.
		// We can't do this effectively in SDAG because we may not be able to
		// determine if the select operands are splats from within a basic block.
		let ty = fsh.mType;
		if (!ty.IsVector || !mTTI.IsVectorShiftByScalarCheap(ty))
			return false;
		Value cond = null;
		Value tVal = null;
		Value fVal = null;
		if (!Match(fsh.GetOperand(2), m_OneUse(m_Select(m_Value(ref cond), m_Value(ref tVal), m_Value(ref fVal)))))
			return false;
		if (!VectorUtils.IsSplatValue(tVal) || !VectorUtils.IsSplatValue(fVal))
			return false;
		let builder = scope FoldingBuilder(fsh);
		let x = fsh.GetOperand(0);
		let y = fsh.GetOperand(1);
		let newTVal = builder.CreateIntrinsic(opcode, scope IRType[](ty), scope Value[](x, y, tVal));
		let newFVal = builder.CreateIntrinsic(opcode, scope IRType[](ty), scope Value[](x, y, fVal));
		let newSel = builder.Select(cond, newTVal, newFVal);
		ReplaceAllUses(fsh, newSel);
		fsh.EraseFromParent();
		return true;
	}

	/// Splits a block in front of an instruction, records included, and lets a condition decide between new blocks on the way. There is
	/// no block for the side that has nothing to do; if that holds for both, only the block for true is missing.
	BasicBlock SplitSelects(Value condition, Instruction before, bool noTrue, bool noFalse, out BasicBlock trueBlock, out BasicBlock falseBlock)
	{
		let head = before.mParent;
		let location = before.DebugLoc;
		let tail = BasicBlockUtils.SplitBasicBlock(before, "", true);
		let loop = mLI.GetLoop(head);
		BasicBlock Add()
		{
			let block = new BasicBlock(head.Context);
			head.mFunc.Insert(block, tail);
			let branch = new Instruction(.Br, head.Context.VoidType, tail);
			block.Insert(branch);
			branch.DebugLoc = location;
			if (loop != null)
				mLI.AddBlock(block, loop);
			return block;
		}
		trueBlock = noTrue ? null : Add();
		falseBlock = (noFalse && !noTrue) ? null : Add();
		let old = head.mLast;
		let branch = new Instruction(.Br, head.Context.VoidType, condition, trueBlock ?? tail, falseBlock ?? tail);
		branch.InsertBefore(old);
		branch.DebugLoc = old.DebugLoc;
		old.EraseFromParent();
		if (loop != null)
			mLI.AddBlock(tail, loop);
		return tail;
	}

	/// If we have a SelectInst that will likely profit from branch prediction,
	/// turn it into a branch.
	bool OptimizeSelectInst(Instruction si)
	{
		if (mAreSelectsDone || CodeGenTuning.sDisablePrepareSelects)
			return false;
		// Find all consecutive select instructions that share the same condition.
		let asi = scope List<Instruction>();
		asi.Add(si);
		for (var it = si.mNext; it != null; it = it.mNext)
		{
			let i = AsSelectInst(it);
			if ((i != null) && (si.GetOperand(0) == i.GetOperand(0)))
				asi.Add(i);
			else
				break;
		}
		let lastSI = asi.Back;
		// Increment the current iterator to skip all the rest of select instructions
		// because they will be either "not lowered" or "all lowered" to branch.
		mCurInstIterator = lastSI.mNext;
		// Examine debug-info attached to the consecutive select instructions. They
		// won't be individually optimised by optimizeInst, so we need to perform
		// DbgVariableRecord maintenence here instead.
		for (int i = 1; i < asi.Count; i++)
			FixupDbgVariableRecordsOnInst(asi[i]);
		let vectorCond = !si.GetOperand(0).mType.IsIntegerOf(1);
		// Can we convert the 'select' to CF ?
		if (vectorCond || (si.GetMetadata((.)MDKind.Unpredictable) != null))
			return false;
		let selectKind = si.mType.IsVector ? SelectSupportKind.ScalarCondVectorVal : SelectSupportKind.ScalarValSelect;
		if (mTLI.IsSelectSupported(selectKind) && (!IsFormingBranchFromSelectProfitable(mTTI, mTLI, si) || mPSI.ShouldOptimizeForSize(si.mParent, mBFI)))
			return false;
		// The DominatorTree needs to be rebuilt by any consumers after this
		// transformation. We simply reset here rather than setting the ModifiedDT
		// flag to avoid restarting the function walk in runOnFunction for each
		// select optimized.
		ResetDT();
		// Transform a sequence like this:
		//    start:
		//       %cmp = cmp uge i32 %a, %b
		//       %sel = select i1 %cmp, i32 %c, i32 %d
		// Into:
		//    start:
		//       %cmp = cmp uge i32 %a, %b
		//       %cmp.frozen = freeze %cmp
		//       br i1 %cmp.frozen, label %select.true, label %select.false
		//    select.true:
		//       br label %select.end
		//    select.false:
		//       br label %select.end
		//    select.end:
		//       %sel = phi i32 [ %c, %select.true ], [ %d, %select.false ]
		// %cmp should be frozen, otherwise it may introduce undefined behavior.
		// In addition, we may sink instructions that produce %c or %d from
		// the entry block into the destination(s) of the new branch.
		// If the true or false blocks do not contain a sunken instruction, that
		// block and its branch may be optimized away. In that case, one side of the
		// first branch will point directly to select.end, and the corresponding PHI
		// predecessor block will be the start block.
		// Collect values that go on the true side and the values that go on the false
		// side.
		let trueInstrs = scope List<Instruction>();
		let falseInstrs = scope List<Instruction>();
		for (let select in asi)
		{
			let ifTrue = select.GetOperand(1);
			if (SinkSelectOperand(mTTI, ifTrue))
				trueInstrs.Add((Instruction)ifTrue);
			let ifFalse = select.GetOperand(2);
			if (SinkSelectOperand(mTTI, ifFalse))
				falseInstrs.Add((Instruction)ifFalse);
		}
		// Split the select block, according to how many (if any) values go on each
		// side.
		let startBlock = si.mParent;
		let splitPt = lastSI.mNext;
		let ib = scope FoldingBuilder(si);
		let condFr = ib.CreateFreeze(si.GetOperand(0), scope $"{si.Name}.frozen");
		BasicBlock trueBlock = null;
		BasicBlock falseBlock = null;
		BasicBlock endBlock = null;
		endBlock = SplitSelects(condFr, splitPt, trueInstrs.IsEmpty, falseInstrs.IsEmpty, out trueBlock, out falseBlock);
		endBlock.SetName("select.end");
		if (trueBlock != null)
			trueBlock.SetName("select.true.sink");
		if (falseBlock != null)
			falseBlock.SetName((falseInstrs.Count == 0) ? "select.false" : "select.false.sink");
		if (mIsHugeFunc)
		{
			if (trueBlock != null)
				mFreshBBs.Add(trueBlock);
			if (falseBlock != null)
				mFreshBBs.Add(falseBlock);
			mFreshBBs.Add(endBlock);
		}
		mBFI[endBlock] = mBFI[startBlock];
		startBlock.Terminator.CopyMetadata(si, .Prof, .Unpredictable, .MakeImplicit, .Dbg);
		// Sink expensive instructions into the conditional blocks to avoid executing
		// them speculatively.
		for (let i in trueInstrs)
			i.MoveBefore(trueBlock.mLast);
		for (let i in falseInstrs)
			i.MoveBefore(falseBlock.mLast);
		// If we did not create a new block for one of the 'true' or 'false' paths
		// of the condition, it means that side of the branch goes to the end block
		// directly and the path originates from the start block from the point of
		// view of the new PHI.
		if (trueBlock == null)
			trueBlock = startBlock;
		else if (falseBlock == null)
			falseBlock = startBlock;
		let ins = scope HashSet<Instruction>();
		for (let select in asi)
			ins.Add(select);
		// Use reverse iterator because later select may use the value of the
		// earlier select, and we need to propagate value through earlier select
		// to get the PHI operand.
		for (int index = asi.Count - 1; index >= 0; index--)
		{
			let select = asi[index];
			// The select itself is replaced with a PHI Node.
			let pn = PHINode.Create(select.mType);
			endBlock.Insert(pn, endBlock.mFirst, true);
			pn.TakeName(select);
			pn.AddIncoming(GetTrueOrFalseValue(select, true, ins), trueBlock);
			pn.AddIncoming(GetTrueOrFalseValue(select, false, ins), falseBlock);
			pn.DebugLoc = select.DebugLoc;
			ReplaceAllUses(select, pn);
			ins.Remove(select);
			select.EraseFromParent();
		}
		// Instruct OptimizeBlock to skip to the next block.
		mCurInstIterator = null;
		return true;
	}

	/// Some targets only accept certain types for splat inputs.
	bool OptimizeShuffleVectorInst(ShuffleVectorInst shuffle)
	{
		if (mTLI.ShouldConvertSplatType(shuffle) != null)
			CodeGenError.Fatal("splats that need another type");
		return false;
	}

	bool TryToSinkFreeOperands(Instruction i)
	{
		// If the operands of I can be folded into a target instruction together with
		// I, duplicate and sink them.
		let opsToSink = scope List<Use*>();
		if (!mTTI.IsProfitableToSinkOperands(i, opsToSink))
			return false;
		// OpsToSink can contain multiple uses in a use chain (e.g.
		// (%u1 with %u1 = shufflevector), (%u2 with %u2 = zext %u1)). The dominating
		// uses must come first, so we process the ops in reverse order so as to not
		// create invalid IR.
		let targetBB = i.mParent;
		var changed = false;
		let toReplace = scope List<Use*>();
		var insertPoint = i;
		let instOrdering = scope Dictionary<Instruction, uint64>();
		uint64 instNumber = 0;
		for (let inst in targetBB.Instructions)
			instOrdering[inst] = instNumber++;
		for (int index = opsToSink.Count - 1; index >= 0; index--)
		{
			let u = opsToSink[index];
			let ui = (Instruction)u.mValue;
			if ((ui is PHINode) || ui.MayHaveSideEffects || ui.MayReadMemory)
				continue;
			if (ui.mParent == targetBB)
			{
				if (instOrdering[ui] < instOrdering[insertPoint])
					insertPoint = ui;
				continue;
			}
			toReplace.Add(u);
		}
		let maybeDead = scope SetVector<Instruction>();
		let newInstructions = scope Dictionary<Instruction, Instruction>();
		for (let u in toReplace)
		{
			let ui = (Instruction)u.mValue;
			let ni = ui.Clone();
			if (mIsHugeFunc)
			{
				// Now we clone an instruction, its operands' defs may sink to this BB
				// now. So we put the operands defs' BBs into FreshBBs to do optimization.
				for (let op in ni.Operands)
				{
					if (let opDef = op as Instruction)
						mFreshBBs.Add(opDef.mParent);
				}
			}
			newInstructions[ui] = ni;
			maybeDead.Add(ui);
			ni.InsertBefore(insertPoint);
			insertPoint = ni;
			mInsertedInsts.Add(ni);
			// Update the use for the new instruction, making sure that we update the
			// sunk instruction uses, if it is part of a chain that has already been
			// sunk.
			let oldI = (Instruction)u.mUser;
			if (newInstructions.TryGetValue(oldI, let copy))
				copy.SetOperand(u.OperandIndex, ni);
			else
				u.Set(ni);
			changed = true;
		}
		// Remove instructions that are dead after sinking.
		for (let dead in maybeDead)
		{
			if (!dead.HasUses)
				dead.EraseFromParent();
		}
		return changed;
	}

	bool OptimizeSwitchType(Instruction si)
	{
		let cond = si.GetOperand(0);
		let oldType = cond.mType;
		let context = cond.Context;
		let oldVT = mTLI.GetValueType(mDL, oldType);
		let regType = mTLI.GetPreferredSwitchConditionType(oldVT);
		int regWidth = regType.Bits;
		if (regWidth <= oldType.BitWidth)
			return false;
		// If the register width is greater than the type width, expand the condition
		// of the switch instruction and each case constant to the width of the
		// register. By widening the type of the switch condition, subsequent
		// comparisons (for case comparisons) will not need to be extended to the
		// preferred register width, so we will potentially eliminate N-1 extends,
		// where N is the number of cases in the switch.
		let newType = context.GetInt(regWidth);
		// Extend the switch condition and case constants using the target preferred
		// extend unless the switch condition is a function argument with an extend
		// attribute. In that case, we can avoid an unnecessary mask/extension by
		// matching the argument extension instead.
		Opcode extType = .ZExt;
		// Some targets prefer SExt over ZExt.
		if (mTLI.IsSExtCheaperThanZExt(oldVT, regType))
			extType = .SExt;
		if (let arg = cond as Argument)
		{
			if (arg.HasAttribute(.SExt))
				extType = .SExt;
			if (arg.HasAttribute(.ZExt))
				extType = .ZExt;
		}
		let extInst = new Instruction(extType, newType, cond);
		extInst.InsertBefore(si);
		extInst.DebugLoc = si.DebugLoc;
		si.SetOperand(0, extInst);
		for (int i < si.NumCases)
		{
			let narrowConst = si.GetCaseValue(i).mValue;
			let wideConst = (extType == .ZExt) ? narrowConst.ZExt(regWidth) : narrowConst.SExt(regWidth);
			si.SetCaseValue(i, (ConstantInt)ConstantInt.Get(newType, wideConst));
		}
		return true;
	}

	/// Whether a block is the target of just one case and not the default.
	static bool HasOneCaseFor(Instruction si, BasicBlock block)
	{
		if (si.SwitchDefault == block)
			return false;
		int count = 0;
		for (int i < si.NumCases)
			count += (si.GetCaseBlock(i) == block) ? 1 : 0;
		return count == 1;
	}

	bool OptimizeSwitchPhiConstants(Instruction si)
	{
		// The SCCP optimization tends to produce code like this:
		//   switch(x) { case 42: phi(42, ...) }
		// Materializing the constant for the phi-argument needs instructions; So we
		// change the code to:
		//   switch(x) { case 42: phi(x, ...) }
		let condition = si.GetOperand(0);
		// Avoid endless loop in degenerate case.
		if (condition is ConstantInt)
			return false;
		var changed = false;
		let switchBB = si.mParent;
		let conditionType = condition.mType;
		for (int caseIndex < si.NumCases)
		{
			let caseValue = si.GetCaseValue(caseIndex);
			let caseBB = si.GetCaseBlock(caseIndex);
			// Set to true if we previously checked that `CaseBB` is only reached by
			// a single case from this switch.
			var checkedForSinglePred = false;
			for (let phi in caseBB.Phis)
			{
				let phiType = phi.mType;
				// If ZExt is free then we can also catch patterns like this:
				//   switch((i32)x) { case 42: phi((i64)42, ...); }
				// and replace `(i64)42` with `zext i32 %x to i64`.
				let tryZExt = phiType.IsInteger && (phiType.BitWidth > conditionType.BitWidth) && mTLI.IsZExtFree(conditionType, phiType);
				if ((phiType == conditionType) || tryZExt)
				{
					// Set to true to skip this case because of multiple preds.
					var skipCase = false;
					Value replacement = null;
					for (int i < phi.NumIncoming)
					{
						let phiValue = phi.GetIncomingValue(i);
						if (phiValue != caseValue)
						{
							if (!tryZExt)
								continue;
							let phiValueInt = phiValue as ConstantInt;
							if ((phiValueInt == null) || (phiValueInt.mValue != caseValue.mValue.ZExt(phiType.BitWidth)))
								continue;
						}
						if (phi.GetIncomingBlock(i) != switchBB)
							continue;
						// We cannot optimize if there are multiple case labels jumping to
						// this block.  This check may get expensive when there are many
						// case labels so we test for it last.
						if (!checkedForSinglePred)
						{
							checkedForSinglePred = true;
							if (!HasOneCaseFor(si, caseBB))
							{
								skipCase = true;
								break;
							}
						}
						if (replacement == null)
						{
							if (phiValue == caseValue)
								replacement = condition;
							else
							{
								let builder = scope FoldingBuilder(si);
								replacement = builder.Cast(.ZExt, condition, phiType);
							}
						}
						phi.SetIncomingValue(i, replacement);
						changed = true;
					}
					if (skipCase)
						break;
				}
			}
		}
		return changed;
	}

	bool OptimizeSwitchInst(Instruction si)
	{
		var changed = OptimizeSwitchType(si);
		changed |= OptimizeSwitchPhiConstants(si);
		return changed;
	}

	/// For the instruction sequence of store below, F and I values
	/// are bundled together as an i64 value before being stored into memory.
	/// Sometimes it is more efficient to generate separate stores for F and I,
	/// which can remove the bitwise instructions or sink them to colder places.
	///   (store (or (zext (bitcast F to i32) to i64),
	///              (shl (zext I to i64), 32)), addr)  -->
	///   (store F, addr) and (store I, addr+4)
	/// Similarly, splitting for other merged store can also be beneficial, like:
	/// For pair of {i32, i32}, i64 store --> two i32 stores.
	/// For pair of {i32, i16}, i64 store --> two i32 stores.
	/// For pair of {i16, i16}, i32 store --> two i16 stores.
	/// For pair of {i16, i8},  i32 store --> two i16 stores.
	/// For pair of {i8, i8},   i16 store --> two i8 stores.
	/// We allow each target to determine specifically which kind of splitting is
	/// supported.
	/// The store patterns are commonly seen from the simple code snippet below
	/// if only std::make_pair(...) is sroa transformed before inlined into hoo.
	///   void goo(const std::pair<int, float> &);
	///   hoo() {
	///     ...
	///     goo(std::make_pair(tmp, ftmp));
	///     ...
	///   }
	/// Although we already have similar splitting in DAG Combine, we duplicate
	/// it in CodeGenPrepare to catch the case in which pattern is across
	/// multiple BBs. The logic in DAG Combine is kept to catch case generated
	/// during code expansion.
	bool SplitMergedValStore(MemoryInst si)
	{
		// Handle simple but common cases only.
		let storeType = si.GetOperand(0).mType;
		// The code below assumes shifting a value by <number of bits>,
		// whereas scalable vectors would have to be shifted by
		// <2log(vscale) + number of bits> in order to store the
		// low/high parts. Bailing out for now.
		if (storeType.IsScalable)
			return false;
		if (!mDL.TypeSizeEqualsStoreSize(storeType) || (mDL.TypeSizeInBits(storeType) == 0))
			return false;
		int halfValBitSize = (int)mDL.SizeInBits(storeType) / 2;
		let splitStoreType = si.Context.GetInt(halfValBitSize);
		if (!mDL.TypeSizeEqualsStoreSize(splitStoreType))
			return false;
		// Don't split the store if it is volatile.
		if (si.IsVolatile)
			return false;
		// Match the following patterns:
		// (store (or (zext LValue to i64),
		//            (shl (zext HValue to i64), 32)), HalfValBitSize)
		//  or
		// (store (or (shl (zext HValue to i64), 32)), HalfValBitSize)
		//            (zext LValue to i64),
		// Expect both operands of OR and the first operand of SHL have only
		// one use.
		Value lValue = null;
		Value hValue = null;
		if (!Match(si.GetOperand(0), m_c_Or(m_OneUse(m_ZExt(m_Value(ref lValue))), m_OneUse(m_Shl(m_OneUse(m_ZExt(m_Value(ref hValue))),
			m_SpecificInt((uint64)halfValBitSize))))))
			return false;
		// Check LValue and HValue are int with size less or equal than 32.
		if (!(lValue.mType.IsInteger) || ((int)mDL.SizeInBits(lValue.mType) > halfValBitSize) || !(hValue.mType.IsInteger) ||
			((int)mDL.SizeInBits(hValue.mType) > halfValBitSize))
			return false;
		// If LValue/HValue is a bitcast instruction, use the EVT before bitcast
		// as the input of target query.
		let lbc = AsBitCastInst(lValue);
		let hbc = AsBitCastInst(hValue);
		let lowTy = (lbc != null) ? EVT.Of(lbc.GetOperand(0).mType) : EVT.Of(lValue.mType);
		let highTy = (hbc != null) ? EVT.Of(hbc.GetOperand(0).mType) : EVT.Of(hValue.mType);
		if (!CodeGenTuning.sForceSplitStore && !mTLI.IsMultiStoresCheaperThanBitsMerge(lowTy, highTy))
			return false;
		// Start to split store.
		let builder = scope FoldingBuilder(si);
		// If LValue/HValue is a bitcast in another BB, create a new one in current
		// BB so it may be merged with the splitted stores by dag combiner.
		if ((lbc != null) && (lbc.mParent != si.mParent))
			lValue = builder.Cast(.BitCast, lbc.GetOperand(0), lbc.mType);
		if ((hbc != null) && (hbc.mParent != si.mParent))
			hValue = builder.Cast(.BitCast, hbc.GetOperand(0), hbc.mType);
		let isLE = !mDL.mBigEndian;
		void CreateSplitStore(Value v, bool upper)
		{
			var v;
			v = builder.CreateZExtOrBitCast(v, splitStoreType);
			var addr = si.Pointer;
			var alignment = si.mAlign;
			let isOffsetStore = (isLE && upper) || (!isLE && !upper);
			if (isOffsetStore)
			{
				addr = builder.GEP(splitStoreType, addr, scope Value[](ConstantInt.Get(si.Context.Int32Type, 1)));
				// When splitting the store in half, naturally one half will retain the
				// alignment of the original wider store, regardless of whether it was
				// over-aligned or not, while the other will require adjustment.
				alignment = MathExtras.CommonAlignment(alignment, (uint64)(halfValBitSize / 8));
			}
			builder.Store(v, addr, alignment);
		}
		CreateSplitStore(lValue, false);
		CreateSplitStore(hValue, true);
		// Delete the old store.
		si.EraseFromParent();
		return true;
	}

	/// Return true if the GEP has two operands, the first operand is of a sequential
	/// type, and the second operand is a constant.
	static bool GEPSequentialConstIndexed(GetElementPtrInst gep)
	{
		return (gep.NumOperands == 2) && (gep.GetOperand(1) is ConstantInt);
	}

	/// Try unmerging GEPs to reduce liveness interference (register pressure) across
	/// IndirectBr edges. Since IndirectBr edges tend to touch on many blocks,
	/// reducing liveness interference across those edges benefits global register
	/// allocation. Currently handles only certain cases.
	/// For example, unmerge %GEPI and %UGEPI as below.
	/// ---------- BEFORE ----------
	/// SrcBlock:
	///   ...
	///   %GEPIOp = ...
	///   ...
	///   %GEPI = gep %GEPIOp, Idx
	///   ...
	///   indirectbr ... [ label %DstB0, label %DstB1, ... label %DstBi ... ]
	///   (* %GEPI is alive on the indirectbr edges due to other uses ahead)
	///   (* %GEPIOp is alive on the indirectbr edges only because of it's used by
	///   %UGEPI)
	/// DstB0: ... (there may be a gep similar to %UGEPI to be unmerged)
	/// DstB1: ... (there may be a gep similar to %UGEPI to be unmerged)
	/// ...
	/// DstBi:
	///   ...
	///   %UGEPI = gep %GEPIOp, UIdx
	/// ...
	/// ---------- AFTER ----------
	/// SrcBlock:
	///   ... (same as above)
	///    (* %GEPI is still alive on the indirectbr edges)
	///    (* %GEPIOp is no longer alive on the indirectbr edges as a result of the
	///    unmerging)
	/// ...
	/// DstBi:
	///   ...
	///   %UGEPI = gep %GEPI, (UIdx-Idx)
	///   ...
	/// The register pressure on the IndirectBr edges is reduced because %GEPIOp is
	/// no longer alive on them.
	/// We try to unmerge GEPs here in CodGenPrepare, as opposed to limiting merging
	/// of GEPs in the first place in InstCombiner::visitGetElementPtrInst() so as
	/// not to disable further simplications and optimizations as a result of GEP
	/// merging.
	/// Note this unmerging may increase the length of the data flow critical path
	/// (the path from %GEPIOp to %UGEPI would go through %GEPI), which is a tradeoff
	/// between the register pressure and the length of data-flow critical
	/// path. Restricting this to the uncommon IndirectBr case would minimize the
	/// impact of potentially longer critical path, if any, and the impact on compile
	/// time.
	static bool TryUnmergingGEPsAcrossIndirectBr(GetElementPtrInst gepi, TargetTransformInfo tti)
	{
		let srcBlock = gepi.mParent;
		// Check that SrcBlock ends with an IndirectBr. If not, give up. The common
		// (non-IndirectBr) cases exit early here.
		if (!IsIndirectBrInst(srcBlock.Terminator))
			return false;
		// Check that GEPI is a simple gep with a single constant index.
		if (!GEPSequentialConstIndexed(gepi))
			return false;
		let gepiIdx = (ConstantInt)gepi.GetOperand(1);
		// Check that GEPI is a cheap one.
		if (tti.GetIntImmCost(gepiIdx.mValue, gepiIdx.mType, .SizeAndLatency) > TargetTransformInfo.cBasic)
			return false;
		let gepiOp = gepi.GetOperand(0);
		// Check that GEPIOp is an instruction that's also defined in SrcBlock.
		if (!(gepiOp is Instruction))
			return false;
		let gepiOpI = (Instruction)gepiOp;
		if (gepiOpI.mParent != srcBlock)
			return false;
		// Check that GEP is used outside the block, meaning it's alive on the
		// IndirectBr edge(s).
		bool isUsedOutside = false;
		for (let user in gepi.Users)
		{
			if (let inst = user as Instruction)
				isUsedOutside |= inst.mParent != srcBlock;
		}
		if (!isUsedOutside)
			return false;
		// The second elements of the GEP chains to be unmerged.
		let ugepis = scope List<GetElementPtrInst>();
		// Check each user of GEPIOp to check if unmerging would make GEPIOp not alive
		// on IndirectBr edges.
		for (let usr in gepiOp.Users)
		{
			if (usr == gepi)
				continue;
			// Check if Usr is an Instruction. If not, give up.
			if (!(usr is Instruction))
				return false;
			let ui = (Instruction)usr;
			// Check if Usr in the same block as GEPIOp, which is fine, skip.
			if (ui.mParent == srcBlock)
				continue;
			// Check if Usr is a GEP. If not, give up.
			if (!(usr is GetElementPtrInst))
				return false;
			let ugepi = (GetElementPtrInst)usr;
			// Check if UGEPI is a simple gep with a single constant index and GEPIOp is
			// the pointer operand to it. If so, record it in the vector. If not, give
			// up.
			if (!GEPSequentialConstIndexed(ugepi))
				return false;
			if (ugepi.GetOperand(0) != gepiOp)
				return false;
			if (ugepi.mSourceType != gepi.mSourceType)
				return false;
			if (gepiIdx.mType != ((ConstantInt)ugepi.GetOperand(1)).mType)
				return false;
			let ugepiIdx = (ConstantInt)ugepi.GetOperand(1);
			if (tti.GetIntImmCost(ugepiIdx.mValue, ugepiIdx.mType, .SizeAndLatency) > TargetTransformInfo.cBasic)
				return false;
			ugepis.Add(ugepi);
		}
		if (ugepis.Count == 0)
			return false;
		// Check the materializing cost of (Uidx-Idx).
		for (let ugepi in ugepis)
		{
			let ugepiIdx = (ConstantInt)ugepi.GetOperand(1);
			let newIdx = ugepiIdx.mValue - gepiIdx.mValue;
			let immCost = tti.GetIntImmCost(newIdx, gepiIdx.mType, .SizeAndLatency);
			if (immCost > TargetTransformInfo.cBasic)
				return false;
		}
		// Now unmerge between GEPI and UGEPIs.
		for (let ugepi in ugepis)
		{
			ugepi.SetOperand(0, gepi);
			let ugepiIdx = (ConstantInt)ugepi.GetOperand(1);
			let newUGEPIIdx = ConstantInt.Get(gepiIdx.mType, ugepiIdx.mValue - gepiIdx.mValue);
			ugepi.SetOperand(1, newUGEPIIdx);
			// If GEPI is not inbounds but UGEPI is inbounds, change UGEPI to not
			// inbounds to avoid UB.
			if (!gepi.IsInBounds)
				ugepi.SetIsInBounds(false);
		}
		// After unmerging, verify that GEPIOp is actually only used in SrcBlock (not
		// alive on IndirectBr edges).
		return true;
	}
}
