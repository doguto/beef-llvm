// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombinePHI.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.Analysis.ValueTracking;
using static BeefLLVM.Analysis.VectorUtils;
using static BeefLLVM.IR.Algorithms;
using static BeefLLVM.IR.GepTypes;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.InstCombine;

extension InstCombiner
{
	/// Maximum number phis to handle in intptr/ptrint folding
	const int cMaxNumPhis = 512;

	/// Return true if we know that it is safe to sink the load out of the block
	/// that defines it. This means that it must be obvious the value of the load is
	/// not changed from the point of the load to the end of the block it is in.
	///
	/// Finally, it is safe, but not profitable, to sink a load targeting a
	/// non-address-taken alloca.  Doing so will cause us to not promote the alloca
	/// to a register.
	static bool IsSafeAndProfitableToSinkLoad(MemoryInst l)
	{
		for (var bbi = l.mNext; bbi != null; bbi = bbi.mNext)
		{
			if (bbi.MayWriteMemory)
			{
				// Calls that only access inaccessible memory do not block sinking the
				// load.
				if (let cb = bbi as CallBase)
				{
					if (cb.OnlyAccessesInaccessibleMemory)
						continue;
				}
				return false;
			}
		}

		// Check for non-address taken alloca.  If not address-taken already, it isn't
		// profitable to do this xform.
		if (let ai = l.GetOperand(0) as AllocaInst)
		{
			bool isAddressTaken = false;
			for (let u in ai.Users)
			{
				if (IsLoadInst(u))
					continue;
				if (let si = AsStoreInst(u))
				{
					// If storing TO the alloca, then the address isn't taken.
					if (si.GetOperand(1) == ai)
						continue;
				}
				isAddressTaken = true;
				break;
			}

			if (!isAddressTaken && ai.IsStatic)
				return false;
		}

		// If this load is a load from a GEP with a constant offset from an alloca,
		// then we don't want to sink it.  In its present form, it will be
		// load [constant stack offset].  Sinking it will cause us to have to
		// materialize the stack addresses in each predecessor in a register only to
		// do a shared load from register in the successor.
		if (let gep = l.GetOperand(0) as GetElementPtrInst)
		{
			if (let ai = gep.GetOperand(0) as AllocaInst)
			{
				if (ai.IsStatic && gep.HasAllConstantIndices)
					return false;
			}
		}

		return true;
	}

	/// Return true if this phi node is always equal to NonPhiInVal.
	/// This happens with mutually cyclic phi nodes like:
	///   z = some value; x = phi (y, z); y = phi (x, z)
	static bool PHIsEqualValue(PHINode pn, ref Value nonPhiInVal, HashSet<PHINode> valueEqualPHIs)
	{
		// See if we already saw this PHI node.
		if (!valueEqualPHIs.Add(pn))
			return true;

		// Don't scan crazily complex things.
		if (valueEqualPHIs.Count >= 16)
			return false;

		// Scan the operands to see if they are either phi nodes or are equal to
		// the value.
		for (let op in pn.IncomingValues)
		{
			if (let opPN = op as PHINode)
			{
				if (!PHIsEqualValue(opPN, ref nonPhiInVal, valueEqualPHIs))
				{
					if (nonPhiInVal != null)
						return false;
					nonPhiInVal = opPN;
				}
			}
			else if (op != nonPhiInVal)
				return false;
		}

		return true;
	}

	/// Return an existing non-zero constant if this phi node has one, otherwise
	/// return constant 1.
	static Constant GetAnyNonZeroConstInt(PHINode pn)
	{
		for (let v in pn.IncomingValues)
		{
			if (let constVA = v as ConstantInt)
			{
				if (!constVA.mValue.IsZero)
					return constVA;
			}
		}
		return ConstantInt.Get(pn.mType, 1);
	}

	struct PHIUsageRecord
	{
		/// The ID # of the PHI (something determinstic to sort on)
		public int mPHIId;
		/// The amount shifted.
		public int mShift;
		/// The trunc instruction.
		public Instruction mInst;

		public this(int phiId, int shift, Instruction user)
		{
			mPHIId = phiId;
			mShift = shift;
			mInst = user;
		}

		public static int Compare(PHIUsageRecord a, PHIUsageRecord b)
		{
			if (a.mPHIId != b.mPHIId)
				return a.mPHIId <=> b.mPHIId;
			if (a.mShift != b.mShift)
				return a.mShift <=> b.mShift;
			return a.mInst.mType.PrimitiveSizeInBits <=> b.mInst.mType.PrimitiveSizeInBits;
		}
	}

	struct LoweredPHIRecord : IHashable
	{
		/// The PHI that was lowered.
		PHINode mPN;
		/// The amount shifted.
		int mShift;
		/// The width extracted.
		int mWidth;

		public this(PHINode phi, int shift, IRType type)
		{
			mPN = phi;
			mShift = shift;
			mWidth = type.PrimitiveSizeInBits;
		}

		public int GetHashCode() => ((int)Internal.UnsafeCastToPtr(mPN) ^ (mShift >> 3)) ^ (mWidth >> 3);
		public static bool operator==(Self a, Self b) => (a.mPN == b.mPN) && (a.mShift == b.mShift) && (a.mWidth == b.mWidth);
	}

	static Value SimplifyUsingControlFlow(InstCombiner self, PHINode pn, DominatorTree dt)
	{
		// Simplify the following patterns:
		//       if (cond)
		//       /       \
		//      ...      ...
		//       \       /
		//    phi [true] [false]
		// and
		//        switch (cond)
		// case v1: /       \ case v2:
		//         ...      ...
		//          \       /
		//       phi [v1] [v2]
		// Make sure all inputs are constants.
		if (!AllOf(pn.IncomingValues, scope (value) => value is ConstantInt))
			return null;

		let bb = pn.mParent;
		// Do not bother with unreachable instructions.
		if (!dt.IsReachable(bb))
			return null;

		// Determine which value the condition of the idom has for which successor.
		let context = pn.Context;
		let iDom = dt.GetNode(bb).mIDom.mBlock;
		Value cond = null;
		let succForValue = scope Dictionary<ConstantInt, BasicBlock>();
		let succCount = scope Dictionary<BasicBlock, int>();
		void CountSucc(BasicBlock succ)
		{
			if (!succCount.TryAdd(succ, 1))
				succCount[succ]++;
		}
		void AddSucc(ConstantInt c, BasicBlock succ)
		{
			succForValue[c] = succ;
			CountSucc(succ);
		}
		if (let bi = AsBranchInst(iDom.Terminator))
		{
			if (bi.IsUnconditional)
				return null;

			cond = bi.GetOperand(0);
			AddSucc(ConstantInt.True(context), bi.GetSuccessor(0));
			AddSucc(ConstantInt.False(context), bi.GetSuccessor(1));
		}
		else if (let si = AsSwitchInst(iDom.Terminator))
		{
			cond = si.GetOperand(0);
			CountSucc(si.SwitchDefault);
			for (int i < si.NumCases)
				AddSucc(si.GetCaseValue(i), si.GetCaseBlock(i));
		}
		else
			return null;

		if (cond.mType != pn.mType)
			return null;

		// Check that edges outgoing from the idom's terminators dominate respective
		// inputs of the Phi.
		bool? invert = null;
		for (int incoming < pn.NumIncoming)
		{
			let input = (ConstantInt)pn.GetIncomingValue(incoming);
			let pred = pn.GetIncomingBlock(incoming);
			bool IsCorrectInput(ConstantInt input)
			{
				// The input needs to be dominated by the corresponding edge of the idom.
				// This edge cannot be a multi-edge, as that would imply that multiple
				// different condition values follow the same edge.
				return succForValue.TryGetValue(input, let succ) && (succCount[succ] == 1) &&
					dt.Dominates(BasicBlockEdge(iDom, succ), BasicBlockEdge(pred, bb));
			}

			// Depending on the constant, the condition may need to be inverted.
			bool needsInvert = false;
			if (IsCorrectInput(input))
				needsInvert = false;
			else if (IsCorrectInput((ConstantInt)ConstantExpr.Not(input)))
				needsInvert = true;
			else
				return null;

			// Make sure the inversion requirement is always the same.
			if (invert.HasValue && (invert.Value != needsInvert))
				return null;

			invert = needsInvert;
		}

		if (!invert.Value)
			return cond;

		// This Phi is actually opposite to branching condition of IDom. We invert
		// the condition that will potentially open up some opportunities for
		// sinking.
		let insertPt = bb.FirstInsertionPt;
		if (insertPt.mInst != null)
		{
			self.mBuilder.SetInsertPoint(bb, insertPt);
			return self.mBuilder.CreateNot(cond);
		}

		return null;
	}

	// Fold  iv = phi(start, iv.next = iv2.next op start)
	// where iv2 = phi(iv2.start, iv2.next = iv2 + iv2.step)
	// and   iv2.start op start = start
	// to    iv = iv2 op start
	static Value FoldDependentIVs(PHINode pn, FoldingBuilder builder)
	{
		let bb = pn.mParent;
		if (pn.NumIncoming != 2)
			return null;

		Value start = null;
		Instruction ivNext = null;
		Instruction iv2Next = null;
		bool MatchOuterIV(Value v1, Value v2)
		{
			if (Match(v2, m_c_BinOp(m_Specific(v1), m_BinOp(ref iv2Next))) || Match(v2, m_GEP(m_Specific(v1), m_BinOp(ref iv2Next))))
			{
				start = v1;
				ivNext = (Instruction)v2;
				return true;
			}
			return false;
		}

		if (!MatchOuterIV(pn.GetIncomingValue(0), pn.GetIncomingValue(1)) && !MatchOuterIV(pn.GetIncomingValue(1), pn.GetIncomingValue(0)))
			return null;

		PHINode iv2 = null;
		Value iv2Start = null;
		Value iv2Step = null;
		if (!MatchSimpleRecurrence(iv2Next, ref iv2, ref iv2Start, ref iv2Step) || (iv2.mParent != bb))
			return null;

		let bo = AsBinaryOperator(ivNext);
		let identity = (bo != null) ? ConstantExpr.BinOpIdentity(bo.mOpcode, iv2Start.mType) : Constant.NullValue(iv2Start.mType);
		if (iv2Start != identity)
			return null;

		builder.SetInsertPoint(bb, bb.FirstInsertionPt);
		if (bo == null)
		{
			let gep = (User)ivNext;
			return builder.CreateGEP(gep.GEPSourceType, start, scope Value[](iv2), "", ((User)ivNext).GEPFlags);
		}

		let res = builder.CreateBinOp(bo.mOpcode, iv2, start);
		((Instruction)res).CopyIRFlags(bo);
		return res;
	}

	/// The PHI arguments will be folded into a single operation with a PHI node
	/// as input. The debug location of the single operation will be the merged
	/// locations of the original PHI node arguments.
	public void PHIArgMergedDebugLoc(Instruction inst, PHINode pn)
	{
		let firstInst = (Instruction)pn.GetIncomingValue(0);
		inst.DebugLoc = firstInst.DebugLoc;
		// We do not expect a CallInst here, otherwise, N-way merging of DebugLoc
		// will be inefficient.

		for (let v in DropBegin(pn.IncomingValues))
		{
			let inst2 = (Instruction)v;
			inst.ApplyMergedLocation(inst.DebugLoc, inst2.DebugLoc);
		}
	}

	/// If the phi is within a phi web, which is formed by the def-use chain
	/// of phis and all the phis in the web are only used in the other phis.
	/// In this case, these phis are dead and we will remove all of them.
	public bool FoldDeadPhiWeb(PHINode pn)
	{
		let stack = scope List<PHINode>();
		let visited = scope HashSet<PHINode>();
		stack.Add(pn);
		visited.Add(pn);
		while (!stack.IsEmpty)
		{
			let phi = stack.PopBack();
			for (let use in phi.Users)
			{
				if (let phiUse = use as PHINode)
				{
					if (!visited.Add(phiUse))
						continue;
					// Early stop if the set of PHIs is large
					if (visited.Count >= 16)
						return false;
					stack.Add(phiUse);
				}
				else
					return false;
			}
		}
		for (let phi in visited)
			ReplaceInstUsesWith(phi, PoisonValue.Get(phi.mType));
		for (let phi in visited)
			EraseInstFromFunction(phi);
		return true;
	}

	// Replace Integer typed PHI PN if the PHI's value is used as a pointer value.
	// If there is an existing pointer typed PHI that produces the same value as PN,
	// replace PN and the IntToPtr operation with it. Otherwise, synthesize a new
	// PHI node:
	//
	// Case-1:
	// bb1:
	//     int_init = PtrToInt(ptr_init)
	//     br label %bb2
	// bb2:
	//    int_val = PHI([int_init, %bb1], [int_val_inc, %bb2]
	//    ptr_val = PHI([ptr_init, %bb1], [ptr_val_inc, %bb2]
	//    ptr_val2 = IntToPtr(int_val)
	//    ...
	//    use(ptr_val2)
	//    ptr_val_inc = ...
	//    inc_val_inc = PtrToInt(ptr_val_inc)
	//
	// ==>
	// bb1:
	//     br label %bb2
	// bb2:
	//    ptr_val = PHI([ptr_init, %bb1], [ptr_val_inc, %bb2]
	//    ...
	//    use(ptr_val)
	//    ptr_val_inc = ...
	//
	// Case-2:
	// bb1:
	//    int_ptr = BitCast(ptr_ptr)
	//    int_init = Load(int_ptr)
	//    br label %bb2
	// bb2:
	//    int_val = PHI([int_init, %bb1], [int_val_inc, %bb2]
	//    ptr_val2 = IntToPtr(int_val)
	//    ...
	//    use(ptr_val2)
	//    ptr_val_inc = ...
	//    inc_val_inc = PtrToInt(ptr_val_inc)
	// ==>
	// bb1:
	//    ptr_init = Load(ptr_ptr)
	//    br label %bb2
	// bb2:
	//    ptr_val = PHI([ptr_init, %bb1], [ptr_val_inc, %bb2]
	//    ...
	//    use(ptr_val)
	//    ptr_val_inc = ...
	//    ...
	//
	public bool FoldIntegerTypedPHI(PHINode pn)
	{
		if (!pn.mType.IsInteger)
			return false;
		if (!pn.HasOneUse)
			return false;

		let intToPtr = AsIntToPtrInst(pn.UserBack);
		if (intToPtr == null)
			return false;

		// Check if the pointer is actually used as pointer:
		bool HasPointerUse(Instruction iip)
		{
			for (let u in iip.Users)
			{
				Value ptr = null;
				if (let loadI = AsLoadInst(u))
					ptr = loadI.Pointer;
				else if (let si = AsStoreInst(u))
					ptr = si.Pointer;
				else if (let gi = u as GetElementPtrInst)
					ptr = gi.GetOperand(0);

				if ((ptr != null) && (ptr == iip))
					return true;
			}
			return false;
		}

		if (!HasPointerUse(intToPtr))
			return false;

		if (mLayout.PointerBits(intToPtr.mType.AddressSpace) != mLayout.TypeSizeInBits(intToPtr.GetOperand(0).mType))
			return false;

		let availablePtrVals = scope List<Value>();
		for (int incoming < pn.NumIncoming)
		{
			let bb = pn.GetIncomingBlock(incoming);
			var arg = pn.GetIncomingValue(incoming);

			// Arg could be a constant, constant expr, etc., which we don't cover here.
			if ((!(arg is Instruction)) && (!(arg is Argument)))
				return false;

			// First look backward:
			if (let pi = AsPtrToIntInst(arg))
			{
				availablePtrVals.Add(pi.GetOperand(0));
				continue;
			}

			// Next look forward:
			Value argIntToPtr = null;
			for (let u in arg.Users)
			{
				if (IsIntToPtrInst(u) && (u.mType == intToPtr.mType) && (mTree.Dominates((Instruction)u, bb) || (((Instruction)u).mParent == bb)))
				{
					argIntToPtr = u;
					break;
				}
			}

			if (argIntToPtr != null)
			{
				availablePtrVals.Add(argIntToPtr);
				continue;
			}

			// If Arg is defined by a PHI, allow it. This will also create
			// more opportunities iteratively.
			if (arg is PHINode)
			{
				availablePtrVals.Add(arg);
				continue;
			}

			// For a single use integer load:
			var loadI = AsLoadInst(arg);
			if (loadI == null)
				return false;

			if (!loadI.HasOneUse)
				return false;

			// Push the integer typed Load instruction into the available
			// value set, and fix it up later when the pointer typed PHI
			// is synthesized.
			availablePtrVals.Add(loadI);
		}

		// Now search for a matching PHI
		let bb = pn.mParent;
		PHINode matchingPtrPHI = null;
		int numPhis = 0;
		for (var ptrPHI in bb.Phis)
		{
			// FIXME: consider handling this in AggressiveInstCombine
			if (numPhis++ > cMaxNumPhis)
				return false;
			if ((ptrPHI == pn) || (ptrPHI.mType != intToPtr.mType))
				continue;
			bool differs = false;
			for (int i < pn.NumIncoming)
				differs |= ptrPHI.GetValueFor(pn.GetIncomingBlock(i)) != availablePtrVals[i];
			if (differs)
				continue;
			matchingPtrPHI = ptrPHI;
			break;
		}

		if (matchingPtrPHI != null)
		{
			// Explicitly replace the inttoptr (rather than inserting a ptrtoint) here,
			// to make sure another transform can't undo it in the meantime.
			ReplaceInstUsesWith(intToPtr, matchingPtrPHI);
			EraseInstFromFunction(intToPtr);
			EraseInstFromFunction(pn);
			return true;
		}

		// If it requires a conversion for every PHI operand, do not do it.
		if (AllOf(availablePtrVals, scope (v) => (v.mType != intToPtr.mType) || IsIntToPtrInst(v)))
			return false;

		// If any of the operand that requires casting is a terminator
		// instruction, do not do it. Similarly, do not do the transform if the value
		// is PHI in a block with no insertion point, for example, a catchswitch
		// block, since we will not be able to insert a cast after the PHI.
		if (AnyOf(availablePtrVals, scope [&] (v) =>
			{
				if (v.mType == intToPtr.mType)
					return false;
				let inst = v as Instruction;
				if (inst == null)
					return false;
				if (inst.IsTerminator)
					return true;
				let bb = inst.mParent;
				if ((inst is PHINode) && !bb.HasInsertionPt)
					return true;
				return false;
			}))
			return false;

		let newPtrPHI = PHINode.Create(intToPtr.mType, scope $"{pn.Name}.ptr");

		InsertNewInstBefore(newPtrPHI, pn);
		let casts = scope Dictionary<Value, Instruction>();
		for (int incoming < pn.NumIncoming)
		{
			let incomingBB = pn.GetIncomingBlock(incoming);
			let incomingVal = availablePtrVals[incoming];

			if (incomingVal.mType == intToPtr.mType)
			{
				newPtrPHI.AddIncoming(incomingVal, incomingBB);
				continue;
			}
			// Need to insert a BitCast.
			// For an integer Load instruction with a single use, the load + IntToPtr
			// cast will be simplified into a pointer load:
			// %v = load i64, i64* %a.ip, align 8
			// %v.cast = inttoptr i64 %v to float **
			// ==>
			// %v.ptrp = bitcast i64 * %a.ip to float **
			// %v.cast = load float *, float ** %v.ptrp, align 8
			if (!casts.TryGetValue(incomingVal, var ci))
			{
				ci = Instruction.CreateBitOrPointerCast(incomingVal, intToPtr.mType, scope $"{incomingVal.Name}.ptr");
				if (let incomingI = incomingVal as Instruction)
				{
					var insertPos = InsertPt(incomingI.mNext);
					let bb = incomingI.mParent;
					if (incomingI is PHINode)
						insertPos = bb.FirstInsertionPt;
					InsertNewInstBefore(ci, insertPos);
				}
				else
				{
					let insertBB = incomingBB.mFunc.mFirst;
					InsertNewInstBefore(ci, insertBB.FirstInsertionPt);
				}
				casts[incomingVal] = ci;
			}
			newPtrPHI.AddIncoming(ci, incomingBB);
		}

		// Explicitly replace the inttoptr (rather than inserting a ptrtoint) here,
		// to make sure another transform can't undo it in the meantime.
		ReplaceInstUsesWith(intToPtr, newPtrPHI);
		EraseInstFromFunction(intToPtr);
		EraseInstFromFunction(pn);
		return true;
	}

	// Remove RoundTrip IntToPtr/PtrToInt Cast on PHI-Operand and
	// fold Phi-operand to bitcast.
	public Instruction FoldPHIArgIntToPtrToPHI(PHINode pn)
	{
		// convert ptr2int ( phi[ int2ptr(ptr2int(x))] ) --> ptr2int ( phi [ x ] )
		// Make sure all uses of phi are ptr2int.
		if (!AllOf(pn.Users, scope (value) => IsPtrToIntInst(value)))
			return null;

		// Iterating over all operands to check presence of target pointers for
		// optimization.
		bool operandWithRoundTripCast = false;
		for (int opNum = 0; opNum != pn.NumIncoming; opNum++)
		{
			if (let newOp = SimplifyIntToPtrRoundTripCast(pn.GetIncomingValue(opNum)))
			{
				ReplaceOperand(pn, opNum * 2, newOp);
				operandWithRoundTripCast = true;
			}
		}
		if (!operandWithRoundTripCast)
			return null;
		return pn;
	}

	/// If we have something like phi [insertvalue(a,b,0), insertvalue(c,d,0)],
	/// turn this into a phi[a,c] and phi[b,d] and a single insertvalue.
	public Instruction FoldPHIArgInsertValueInstructionIntoPHI(PHINode pn)
	{
		let firstIVI = (ValueIndexInst)pn.GetIncomingValue(0);

		// Scan to see if all operands are `insertvalue`'s with the same indices,
		// and all have a single use.
		for (let v in DropBegin(pn.IncomingValues))
		{
			let inst = AsInsertValueInst(v);
			if ((inst == null) || !inst.HasOneUser || !Equal((Span<uint32>)inst.mIndices, firstIVI.mIndices))
				return null;
		}

		// For each operand of an `insertvalue`
		PHINode[2] newOperands = default;
		for (int opIdx < 2)
		{
			// Create a new PHI node to receive the values the operand has in each
			// incoming basic block.
			let newOperand = PHINode.Create(firstIVI.GetOperand(opIdx).mType, scope $"{firstIVI.GetOperand(opIdx).Name}.pn");
			// And populate each operand's PHI with said values.
			for (int incoming < pn.NumIncoming)
				newOperand.AddIncoming(((ValueIndexInst)pn.GetIncomingValue(incoming)).GetOperand(opIdx), pn.GetIncomingBlock(incoming));
			InsertNewInstBefore(newOperand, pn);
			newOperands[opIdx] = newOperand;
		}

		// And finally, create `insertvalue` over the newly-formed PHI nodes.
		let newIVI = ValueIndexInst.CreateInsert(newOperands[0], newOperands[1], firstIVI.mIndices, pn.Name);

		PHIArgMergedDebugLoc(newIVI, pn);
		return newIVI;
	}

	/// If we have something like phi [extractvalue(a,0), extractvalue(b,0)],
	/// turn this into a phi[a,b] and a single extractvalue.
	public Instruction FoldPHIArgExtractValueInstructionIntoPHI(PHINode pn)
	{
		let firstEVI = (ValueIndexInst)pn.GetIncomingValue(0);

		// Scan to see if all operands are `extractvalue`'s with the same indices,
		// and all have a single use.
		for (let v in DropBegin(pn.IncomingValues))
		{
			let inst = AsExtractValueInst(v);
			if ((inst == null) || !inst.HasOneUser || !Equal((Span<uint32>)inst.mIndices, firstEVI.mIndices) ||
				(inst.GetOperand(0).mType != firstEVI.GetOperand(0).mType))
				return null;
		}

		// Create a new PHI node to receive the values the aggregate operand has
		// in each incoming basic block.
		let newAggregateOperand = PHINode.Create(firstEVI.GetOperand(0).mType, scope $"{firstEVI.GetOperand(0).Name}.pn");
		// And populate the PHI with said values.
		for (int incoming < pn.NumIncoming)
			newAggregateOperand.AddIncoming(((ValueIndexInst)pn.GetIncomingValue(incoming)).GetOperand(0), pn.GetIncomingBlock(incoming));
		InsertNewInstBefore(newAggregateOperand, pn);

		// And finally, create `extractvalue` over the newly-formed PHI nodes.
		let newEVI = ValueIndexInst.CreateExtract(newAggregateOperand, firstEVI.mIndices, pn.Name);

		PHIArgMergedDebugLoc(newEVI, pn);
		return newEVI;
	}

	/// If we have something like phi [add (a,b), add(a,c)] and if a/b/c and the
	/// adds all have a single user, turn this into a phi and a single binop.
	public Instruction FoldPHIArgBinOpIntoPHI(PHINode pn)
	{
		let firstInst = (Instruction)pn.GetIncomingValue(0);
		Opcode opc = firstInst.mOpcode;
		var lhsVal = firstInst.GetOperand(0);
		var rhsVal = firstInst.GetOperand(1);

		let lhsType = lhsVal.mType;
		let rhsType = rhsVal.mType;

		// Scan to see if all operands are the same opcode, and all have one user.
		for (let v in DropBegin(pn.IncomingValues))
		{
			let inst = v as Instruction;
			if ((inst == null) || (inst.mOpcode != opc) || !inst.HasOneUser || (inst.GetOperand(0).mType != lhsType) ||
				(inst.GetOperand(1).mType != rhsType))
			{
				// Verify type of the LHS matches so we don't fold cmp's of different
				// types.
				return null;
			}

			// If they are CmpInst instructions, check their predicates
			if (let ci = inst as CmpInst)
			{
				if (ci.mPredicate != ((CmpInst)firstInst).mPredicate)
					return null;
			}

			// Keep track of which operand needs a phi node.
			if (inst.GetOperand(0) != lhsVal)
				lhsVal = null;
			if (inst.GetOperand(1) != rhsVal)
				rhsVal = null;
		}

		// If both LHS and RHS would need a PHI, don't do this transformation,
		// because it would increase the number of PHIs entering the block,
		// which leads to higher register pressure. This is especially
		// bad when the PHIs are in the header of a loop.
		if ((lhsVal == null) && (rhsVal == null))
			return null;

		// Otherwise, this is safe to transform!
		let inLHS = firstInst.GetOperand(0);
		let inRHS = firstInst.GetOperand(1);
		PHINode newLHS = null;
		PHINode newRHS = null;
		if (lhsVal == null)
		{
			newLHS = PHINode.Create(lhsType, scope $"{firstInst.GetOperand(0).Name}.pn");
			newLHS.AddIncoming(inLHS, pn.GetIncomingBlock(0));
			InsertNewInstBefore(newLHS, pn);
			lhsVal = newLHS;
		}

		if (rhsVal == null)
		{
			newRHS = PHINode.Create(rhsType, scope $"{firstInst.GetOperand(1).Name}.pn");
			newRHS.AddIncoming(inRHS, pn.GetIncomingBlock(0));
			InsertNewInstBefore(newRHS, pn);
			rhsVal = newRHS;
		}

		// Add all operands to the new PHIs.
		if ((newLHS != null) || (newRHS != null))
		{
			for (int incoming = 1; incoming < pn.NumIncoming; incoming++)
			{
				let inBB = pn.GetIncomingBlock(incoming);
				let inVal = pn.GetIncomingValue(incoming);
				let inInst = (Instruction)inVal;
				if (newLHS != null)
				{
					let newInLHS = inInst.GetOperand(0);
					newLHS.AddIncoming(newInLHS, inBB);
				}
				if (newRHS != null)
				{
					let newInRHS = inInst.GetOperand(1);
					newRHS.AddIncoming(newInRHS, inBB);
				}
			}
		}

		if (let ciOp = firstInst as CmpInst)
		{
			let newCI = CmpInst.Create(ciOp.mPredicate, lhsVal, rhsVal);
			PHIArgMergedDebugLoc(newCI, pn);
			return newCI;
		}

		let binOp = firstInst;
		let newBinOp = Instruction.CreateBinary(binOp.mOpcode, lhsVal, rhsVal);

		newBinOp.CopyIRFlags(pn.GetIncomingValue(0));

		for (let v in DropBegin(pn.IncomingValues))
			newBinOp.AndIRFlags(v);

		PHIArgMergedDebugLoc(newBinOp, pn);
		return newBinOp;
	}

	public Instruction FoldPHIArgGEPIntoPHI(PHINode pn)
	{
		let firstInst = (GetElementPtrInst)pn.GetIncomingValue(0);

		let fixedOperands = scope List<Value>()..AppendRange(firstInst.Operands);
		// This is true if all GEP bases are allocas and if all indices into them are
		// constants.
		bool allBasePointersAreAllocas = true;

		// We don't want to replace this phi if the replacement would require
		// more than one phi, which leads to higher register pressure. This is
		// especially bad when the PHIs are in the header of a loop.
		bool neededPhi = false;

		// Remember flags of the first phi-operand getelementptr.
		var nw = firstInst.GEPFlags;

		// Scan to see if all operands are the same opcode, and all have one user.
		for (let v in DropBegin(pn.IncomingValues))
		{
			let gep = v as GetElementPtrInst;
			if ((gep == null) || !gep.HasOneUser || (gep.GEPSourceType != firstInst.GEPSourceType) || (gep.NumOperands != firstInst.NumOperands))
				return null;

			nw &= gep.GEPFlags;

			// Keep track of whether or not all GEPs are of alloca pointers.
			if (allBasePointersAreAllocas && ((!(gep.GetOperand(0) is AllocaInst)) || !gep.HasAllConstantIndices))
				allBasePointersAreAllocas = false;

			// Compare the operand lists.
			for (int op = 0, int end = firstInst.NumOperands; op != end; op++)
			{
				if (firstInst.GetOperand(op) == gep.GetOperand(op))
					continue;

				// Don't merge two GEPs when two operands differ (introducing phi nodes)
				// if one of the PHIs has a constant for the index.  The index may be
				// substantially cheaper to compute for the constants, so making it a
				// variable index could pessimize the path.  This also handles the case
				// for struct indices, which must always be constant.
				if ((firstInst.GetOperand(op) is Constant) || (gep.GetOperand(op) is Constant))
					return null;

				if (firstInst.GetOperand(op).mType != gep.GetOperand(op).mType)
					return null;

				// If we already needed a PHI for an earlier operand, and another operand
				// also requires a PHI, we'd be introducing more PHIs than we're
				// eliminating, which increases register pressure on entry to the PHI's
				// block.
				if (neededPhi)
					return null;

				fixedOperands[op] = null;
				// Needs a PHI.
				neededPhi = true;
			}
		}

		// If all of the base pointers of the PHI'd GEPs are from allocas, don't
		// bother doing this transformation.  At best, this will just save a bit of
		// offset calculation, but all the predecessors will have to materialize the
		// stack address into a register anyway.  We'd actually rather *clone* the
		// load up into the predecessors so that we have a load of a gep of an alloca,
		// which can usually all be folded into the load.
		if (allBasePointersAreAllocas)
			return null;

		// Otherwise, this is safe to transform.  Insert PHI nodes for each operand
		// that is variable.
		let operandPhis = scope List<PHINode>()..AddRepeated(fixedOperands.Count, default);

		bool hasAnyPHIs = false;
		for (int i = 0, int end = fixedOperands.Count; i != end; i++)
		{
			if (fixedOperands[i] != null)
				continue;
			// operand doesn't need a phi.
			let firstOp = firstInst.GetOperand(i);
			let newPN = PHINode.Create(firstOp.mType, scope $"{firstOp.Name}.pn");
			InsertNewInstBefore(newPN, pn);

			newPN.AddIncoming(firstOp, pn.GetIncomingBlock(0));
			operandPhis[i] = newPN;
			fixedOperands[i] = newPN;
			hasAnyPHIs = true;
		}

		// Add all operands to the new PHIs.
		if (hasAnyPHIs)
		{
			for (int incoming = 1; incoming < pn.NumIncoming; incoming++)
			{
				let inBB = pn.GetIncomingBlock(incoming);
				let inVal = pn.GetIncomingValue(incoming);
				let inGEP = (GetElementPtrInst)inVal;

				for (int op = 0, int end = operandPhis.Count; op != end; op++)
				{
					if (let opPhi = operandPhis[op])
						opPhi.AddIncoming(inGEP.GetOperand(op), inBB);
				}
			}
		}

		let baseValue = fixedOperands[0];
		let newGEP = GetElementPtrInst.Create(firstInst.GEPSourceType, baseValue, DropBegin(fixedOperands), nw);
		PHIArgMergedDebugLoc(newGEP, pn);
		return newGEP;
	}

	public Instruction FoldPHIArgLoadIntoPHI(PHINode pn)
	{
		let firstLI = (MemoryInst)pn.GetIncomingValue(0);

		if (!Local.CanReplaceOperandWithVariable(firstLI, 0))
			return null;

		// FIXME: This is overconservative; this transform is allowed in some cases
		// for atomic operations.
		if (firstLI.IsAtomic)
			return null;

		// When processing loads, we need to propagate two bits of information to the
		// sunk load: whether it is volatile, and what its alignment is.
		bool isVolatile = firstLI.IsVolatile;
		var loadAlignment = firstLI.mAlign;
		int loadAddrSpace = firstLI.Pointer.mType.AddressSpace;

		// We can't sink the load if the loaded value could be modified between the
		// load and the PHI.
		if ((firstLI.mParent != pn.GetIncomingBlock(0)) || !IsSafeAndProfitableToSinkLoad(firstLI))
			return null;

		// If the PHI is of volatile loads and the load block has multiple
		// successors, sinking it would remove a load of the volatile value from
		// the path through the other successor.
		if (isVolatile && (firstLI.mParent.Terminator.NumSuccessors != 1))
			return null;

		for (int incoming = 1; incoming < pn.NumIncoming; incoming++)
		{
			let inBB = pn.GetIncomingBlock(incoming);
			let inVal = pn.GetIncomingValue(incoming);
			let li = AsLoadInst(inVal);
			if ((li == null) || !li.HasOneUser || li.IsAtomic)
				return null;

			// Make sure all arguments are the same type of operation.
			if ((li.IsVolatile != isVolatile) || (li.Pointer.mType.AddressSpace != loadAddrSpace))
				return null;

			if (!Local.CanReplaceOperandWithVariable(li, 0))
				return null;

			// We can't sink the load if the loaded value could be modified between
			// the load and the PHI.
			if ((li.mParent != inBB) || !IsSafeAndProfitableToSinkLoad(li))
				return null;

			loadAlignment = Math.Min(loadAlignment, li.mAlign);

			// If the PHI is of volatile loads and the load block has multiple
			// successors, sinking it would remove a load of the volatile value from
			// the path through the other successor.
			if (isVolatile && (li.mParent.Terminator.NumSuccessors != 1))
				return null;
		}

		// Okay, they are all the same operation.  Create a new PHI node of the
		// correct type, and PHI together all of the LHS's of the instructions.
		let newPN = PHINode.Create(firstLI.GetOperand(0).mType, scope $"{pn.Name}.in");

		var inVal = firstLI.GetOperand(0);
		newPN.AddIncoming(inVal, pn.GetIncomingBlock(0));
		let newLI = MemoryInst.CreateLoad(firstLI.mType, newPN, "", isVolatile, loadAlignment);
		newLI.CopyMetadata(firstLI);

		// Add all operands to the new PHI and combine TBAA metadata.
		for (int incoming = 1; incoming < pn.NumIncoming; incoming++)
		{
			let bb = pn.GetIncomingBlock(incoming);
			let v = pn.GetIncomingValue(incoming);
			let li = (MemoryInst)v;
			Local.CombineMetadataForCSE(newLI, li, true);
			let newInVal = li.GetOperand(0);
			if (newInVal != inVal)
				inVal = null;
			newPN.AddIncoming(newInVal, bb);
		}

		if (inVal != null)
		{
			// The new PHI unions all of the same values together.  This is really
			// common, so we handle it intelligently here for compile-time speed.
			newLI.SetOperand(0, inVal);
			newPN.EraseFromParent();
		}
		else
			InsertNewInstBefore(newPN, pn);

		// If this was a volatile load that we are merging, make sure to loop through
		// and mark all the input loads as non-volatile.  If we don't do this, we will
		// insert a new volatile load and the old ones will not be deletable.
		if (isVolatile)
		{
			for (let incValue in pn.IncomingValues)
				((MemoryInst)incValue).SetVolatile(false);
		}

		PHIArgMergedDebugLoc(newLI, pn);
		return newLI;
	}

	/// TODO: This function could handle other cast types, but then it might
	/// require special-casing a cast from the 'i1' type. See the comment in
	/// FoldPHIArgOpIntoPHI() about pessimizing illegal integer types.
	public Instruction FoldPHIArgZextsIntoPHI(PHINode phi)
	{
		// We cannot create a new instruction after the PHI if the terminator is an
		// EHPad because there is no valid insertion point.
		if (let ti = phi.mParent.Terminator)
		{
			if (ti.IsEHPad)
				return null;
		}

		// Early exit for the common case of a phi with two operands. These are
		// handled elsewhere. See the comment below where we check the count of zexts
		// and constants for more details.
		int numIncomingValues = phi.NumIncoming;
		if (numIncomingValues < 3)
			return null;

		// Find the narrower type specified by the first zext.
		IRType narrowType = null;
		for (let v in phi.IncomingValues)
		{
			if (let zext = AsZExtInst(v))
			{
				narrowType = zext.GetOperand(0).mType;
				break;
			}
		}
		if (narrowType == null)
			return null;

		// Walk the phi operands checking that we only have zexts or constants that
		// we can shrink for free. Store the new operands for the new phi.
		let newIncoming = scope List<Value>();
		int numZexts = 0;
		int numConsts = 0;
		for (let v in phi.IncomingValues)
		{
			if (let zext = AsZExtInst(v))
			{
				// All zexts must be identical and have one user.
				if ((zext.GetOperand(0).mType != narrowType) || !zext.HasOneUser)
					return null;
				newIncoming.Add(zext.GetOperand(0));
				numZexts++;
			}
			else if (let c = v as Constant)
			{
				// Make sure that constants can fit in the new type.
				let trunc = ConstantFolding.GetLosslessUnsignedTrunc(c, narrowType, mLayout);
				if (trunc == null)
					return null;
				newIncoming.Add(trunc);
				numConsts++;
			}
			else
			{
				// If it's not a cast or a constant, bail out.
				return null;
			}
		}

		// The more common cases of a phi with no constant operands or just one
		// variable operand are handled by FoldPHIArgOpIntoPHI() and foldOpIntoPhi()
		// respectively. foldOpIntoPhi() wants to do the opposite transform that is
		// performed here. It tries to replicate a cast in the phi operand's basic
		// block to expose other folding opportunities. Thus, InstCombine will
		// infinite loop without this check.
		if ((numConsts == 0) || (numZexts < 2))
			return null;

		// All incoming values are zexts or constants that are safe to truncate.
		// Create a new phi node of the narrow type, phi together all of the new
		// operands, and zext the result back to the original type.
		let newPhi = PHINode.Create(narrowType, scope $"{phi.Name}.shrunk");
		for (int i = 0; i != numIncomingValues; i++)
			newPhi.AddIncoming(newIncoming[i], phi.GetIncomingBlock(i));

		InsertNewInstBefore(newPhi, phi);
		let ci = Instruction.CreateZExtOrBitCast(newPhi, phi.mType);

		// We use a dropped location here because the new ZExt is necessarily a merge
		// of ZExtInsts and at least one constant from incoming branches; the presence
		// of the constant means we have no viable DebugLoc from that branch, and
		// therefore we must use a dropped location.
		ci.DebugLoc = null;
		return ci;
	}

	/// If all operands to a PHI node are the same "unary" operator and they all are
	/// only used by the PHI, PHI together their inputs, and do the operation once,
	/// to the result of the PHI.
	public Instruction FoldPHIArgOpIntoPHI(PHINode pn)
	{
		// We cannot create a new instruction after the PHI if the terminator is an
		// EHPad because there is no valid insertion point.
		if (let ti = pn.mParent.Terminator)
		{
			if (ti.IsEHPad)
				return null;
		}

		let firstInst = (Instruction)pn.GetIncomingValue(0);

		if (firstInst is GetElementPtrInst)
			return FoldPHIArgGEPIntoPHI(pn);
		if (IsLoadInst(firstInst))
			return FoldPHIArgLoadIntoPHI(pn);
		if (IsInsertValueInst(firstInst))
			return FoldPHIArgInsertValueInstructionIntoPHI(pn);
		if (IsExtractValueInst(firstInst))
			return FoldPHIArgExtractValueInstructionIntoPHI(pn);

		// Scan the instruction, looking for input operations that can be folded away.
		// If all input operands to the phi are the same instruction (e.g. a cast from
		// the same type or "+42") we can pull the operation through the PHI, reducing
		// code size and simplifying code.
		Constant constantOp = null;
		IRType castSrcTy = null;

		if (IsCastInst(firstInst))
		{
			castSrcTy = firstInst.GetOperand(0).mType;

			// Be careful about transforming integer PHIs.  We don't want to pessimize
			// the code by turning an i32 into an i1293.
			if (pn.mType.IsInteger && castSrcTy.IsInteger)
			{
				if (!ShouldChangeType(pn.mType, castSrcTy))
					return null;
			}
		}
		else if (IsBinaryOperator(firstInst) || (firstInst is CmpInst))
		{
			// Can fold binop, compare or shift here if the RHS is a constant,
			// otherwise call FoldPHIArgBinOpIntoPHI.
			constantOp = firstInst.GetOperand(1) as Constant;
			if (constantOp == null)
				return FoldPHIArgBinOpIntoPHI(pn);
		}
		else
		{
			return null;
			// Cannot fold this operation.
		}

		// Check to see if all arguments are the same operation.
		for (let v in DropBegin(pn.IncomingValues))
		{
			let inst = v as Instruction;
			if ((inst == null) || !inst.HasOneUser || !inst.IsSameOperationAs(firstInst))
				return null;
			if (castSrcTy != null)
			{
				if (inst.GetOperand(0).mType != castSrcTy)
					return null;
				// Cast operation must match.
			}
			else if (inst.GetOperand(1) != constantOp)
				return null;
		}

		// Okay, they are all the same operation.  Create a new PHI node of the
		// correct type, and PHI together all of the LHS's of the instructions.
		let newPN = PHINode.Create(firstInst.GetOperand(0).mType, scope $"{pn.Name}.in");

		var inVal = firstInst.GetOperand(0);
		newPN.AddIncoming(inVal, pn.GetIncomingBlock(0));

		// Add all operands to the new PHI.
		for (int incoming = 1; incoming < pn.NumIncoming; incoming++)
		{
			let bb = pn.GetIncomingBlock(incoming);
			let v = pn.GetIncomingValue(incoming);
			let newInVal = ((Instruction)v).GetOperand(0);
			if (newInVal != inVal)
				inVal = null;
			newPN.AddIncoming(newInVal, bb);
		}

		Value phiVal = null;
		if (inVal != null)
		{
			// The new PHI unions all of the same values together.  This is really
			// common, so we handle it intelligently here for compile-time speed.
			phiVal = inVal;
			newPN.EraseFromParent();
		}
		else
		{
			InsertNewInstBefore(newPN, pn);
			phiVal = newPN;
		}

		// Insert and return the new operation.
		if (let firstCI = AsCastInst(firstInst))
		{
			let newCI = Instruction.CreateCast(firstCI.mOpcode, phiVal, pn.mType);
			PHIArgMergedDebugLoc(newCI, pn);
			return newCI;
		}

		if (var binOp = AsBinaryOperator(firstInst))
		{
			binOp = Instruction.CreateBinary(binOp.mOpcode, phiVal, constantOp);
			binOp.CopyIRFlags(pn.GetIncomingValue(0));

			for (let v in DropBegin(pn.IncomingValues))
				binOp.AndIRFlags(v);

			PHIArgMergedDebugLoc(binOp, pn);
			return binOp;
		}

		let ciOp = (CmpInst)firstInst;
		let newCI = CmpInst.Create(ciOp.mPredicate, phiVal, constantOp);
		PHIArgMergedDebugLoc(newCI, pn);
		return newCI;
	}

	/// This is an integer PHI and we know that it has an illegal type: see if it is
	/// only used by trunc or trunc(lshr) operations. If so, we split the PHI into
	/// the various pieces being extracted. This sort of thing is introduced when
	/// SROA promotes an aggregate to large integer values.
	///
	/// TODO: The user of the trunc may be an bitcast to float/double/vector or an
	/// inttoptr.  We should produce new PHIs in the right type.
	///
	public Instruction SliceUpIllegalIntegerPHI(PHINode firstPhi)
	{
		// PHIUsers - Keep track of all of the truncated values extracted from a set
		// of PHIs, along with their offset.  These are the things we want to rewrite.
		let phiUsers = scope List<PHIUsageRecord>();

		// PHIs are often mutually cyclic, so we keep track of a whole set of PHI
		// nodes which are extracted from. PHIsToSlice is a set we use to avoid
		// revisiting PHIs, PHIsInspected is a ordered list of PHIs that we need to
		// check the uses of (to ensure they are all extracts).
		let phisToSlice = scope List<PHINode>();
		let phisInspected = scope HashSet<PHINode>();

		phisToSlice.Add(firstPhi);
		phisInspected.Add(firstPhi);

		for (int phiId = 0; phiId != phisToSlice.Count; phiId++)
		{
			let pn = phisToSlice[phiId];

			// Scan the input list of the PHI.  If any input is an invoke, and if the
			// input is defined in the predecessor, then we won't be split the critical
			// edge which is required to insert a truncate.  Because of this, we have to
			// bail out.
			for (int incoming < pn.NumIncoming)
			{
				let bb = pn.GetIncomingBlock(incoming);
				let v = pn.GetIncomingValue(incoming);
				let ii = AsInvokeInst(v);
				if (ii == null)
					continue;
				if (ii.mParent != bb)
					continue;

				// If we have a phi, and if it's directly in the predecessor, then we have
				// a critical edge where we need to put the truncate.  Since we can't
				// split the edge in instcombine, we have to bail out.
				return null;
			}

			// If the incoming value is a PHI node before a catchswitch, we cannot
			// extract the value within that BB because we cannot insert any non-PHI
			// instructions in the BB.
			for (let pred in pn.IncomingBlocks)
			{
				if (!pred.HasInsertionPt)
					return null;
			}

			for (let u in pn.Users)
			{
				let userI = (Instruction)u;

				// If the user is a PHI, inspect its uses recursively.
				if (let userPN = userI as PHINode)
				{
					if (phisInspected.Add(userPN))
						phisToSlice.Add(userPN);
					continue;
				}

				// Truncates are always ok.
				if (IsTruncInst(userI))
				{
					phiUsers.Add(PHIUsageRecord(phiId, 0, userI));
					continue;
				}

				// Otherwise it must be a lshr which can only be used by one trunc.
				if ((userI.mOpcode != .LShr) || !userI.HasOneUse || !IsTruncInst(userI.UserBack) || (!(userI.GetOperand(1) is ConstantInt)))
					return null;

				// Bail on out of range shifts.
				int sizeInBits = userI.mType.ScalarSizeInBits;
				if (((ConstantInt)userI.GetOperand(1)).mValue.UGe((uint64)sizeInBits))
					return null;

				int shift = (int)((ConstantInt)userI.GetOperand(1)).ZExtValue;
				phiUsers.Add(PHIUsageRecord(phiId, shift, userI.UserBack));
			}
		}

		// If we have no users, they must be all self uses, just nuke the PHI.
		if (phiUsers.IsEmpty)
			return ReplaceInstUsesWith(firstPhi, PoisonValue.Get(firstPhi.mType));

		// If this phi node is transformable, create new PHIs for all the pieces
		// extracted out of it.  First, sort the users by their offset and size.
		phiUsers.Sort(scope (a, b) => PHIUsageRecord.Compare(a, b));

		// PredValues - This is a temporary used when rewriting PHI nodes.  It is
		// hoisted out here to avoid construction/destruction thrashing.
		let predValues = scope Dictionary<BasicBlock, Value>();

		// ExtractedVals - Each new PHI we introduce is saved here so we don't
		// introduce redundant PHIs.
		let extractedVals = scope Dictionary<LoweredPHIRecord, PHINode>();

		for (int userI = 0, int userE = phiUsers.Count; userI != userE; userI++)
		{
			int phiId = phiUsers[userI].mPHIId;
			let pn = phisToSlice[phiId];
			int offset = phiUsers[userI].mShift;
			let ty = phiUsers[userI].mInst.mType;

			PHINode eltPHI = null;

			// If we've already lowered a user like this, reuse the previously lowered
			// value.
			if (!extractedVals.TryGetValue(LoweredPHIRecord(pn, offset, ty), out eltPHI))
			{
				// Otherwise, Create the new PHI node for this user.
				eltPHI = PHINode.Create(ty, scope $"{pn.Name}.off{offset}");
				InsertNamed(eltPHI, pn.mParent, pn);

				for (int incoming < pn.NumIncoming)
				{
					let pred = pn.GetIncomingBlock(incoming);
					let inVal = pn.GetIncomingValue(incoming);

					// If we already have a value for this predecessor, reuse it.
					if (predValues.TryGetValue(pred, let predVal))
					{
						eltPHI.AddIncoming(predVal, pred);
						continue;
					}

					// Handle the PHI self-reuse case.
					if (inVal == pn)
					{
						predValues[pred] = eltPHI;
						eltPHI.AddIncoming(eltPHI, pred);
						continue;
					}

					if (let inPHI = pn as PHINode)
					{
						// If the incoming value was a PHI, and if it was one of the PHIs we
						// already rewrote it, just use the lowered value.
						if (extractedVals.TryGetValue(LoweredPHIRecord(inPHI, offset, ty), let res))
						{
							predValues[pred] = res;
							eltPHI.AddIncoming(res, pred);
							continue;
						}
					}

					// Otherwise, do an extract in the predecessor.
					mBuilder.SetInsertPoint(pred.Terminator);
					var res = inVal;
					if (offset != 0)
						res = mBuilder.CreateLShr(res, ConstantInt.Get(inVal.mType, (uint64)offset), "extract");
					res = mBuilder.CreateTrunc(res, ty, "extract.t");
					predValues[pred] = res;
					eltPHI.AddIncoming(res, pred);

					// If the incoming value was a PHI, and if it was one of the PHIs we are
					// rewriting, we will ultimately delete the code we inserted.  This
					// means we need to revisit that PHI to make sure we extract out the
					// needed piece.
					if (let oldInVal = inVal as PHINode)
					{
						if (phisInspected.Contains(oldInVal))
						{
							int refPHIId = phisToSlice.IndexOf(oldInVal);
							phiUsers.Add(PHIUsageRecord(refPHIId, offset, (Instruction)res));
							++userE;
						}
					}
				}
				predValues.Clear();

				extractedVals[LoweredPHIRecord(pn, offset, ty)] = eltPHI;
			}

			// Replace the use of this piece with the PHI node.
			ReplaceInstUsesWith(phiUsers[userI].mInst, eltPHI);
		}

		// Replace all the remaining uses of the PHI nodes (self uses and the lshrs)
		// with poison.
		let poison = PoisonValue.Get(firstPhi.mType);
		for (let phi in DropBegin(phisToSlice))
			ReplaceInstUsesWith(phi, poison);
		return ReplaceInstUsesWith(firstPhi, poison);
	}

	// PHINode simplification
	//
	public Instruction VisitPHINode(PHINode pn)
	{
		var pn;
		if (let v = InstructionSimplify.Simplify(pn, mSQ.GetWithInstruction(pn)))
			return ReplaceInstUsesWith(pn, v);

		if (let result = FoldPHIArgZextsIntoPHI(pn))
			return result;

		if (let result = FoldPHIArgIntToPtrToPHI(pn))
			return result;

		// If all PHI operands are the same operation, pull them through the PHI,
		// reducing code size.
		let inst0 = pn.GetIncomingValue(0) as Instruction;
		let inst1 = pn.GetIncomingValue(1) as Instruction;
		if ((inst0 != null) && (inst1 != null) && (inst0.mOpcode == inst1.mOpcode) && inst0.HasOneUser)
		{
			if (let result = FoldPHIArgOpIntoPHI(pn))
				return result;
		}

		// If the incoming values are pointer casts of the same original value,
		// replace the phi with a single cast iff we can insert a non-PHI instruction.
		if (pn.mType.IsPointer && pn.mParent.HasInsertionPt)
		{
			let iv0 = pn.GetIncomingValue(0);
			let iv0Stripped = iv0.StripPointerCasts();
			// Set to keep track of values known to be equal to IV0Stripped after
			// stripping pointer casts.
			let checkedIVs = scope HashSet<Value>();
			checkedIVs.Add(iv0);
			if ((iv0 != iv0Stripped) && AllOf(pn.IncomingValues, scope (iv) => !checkedIVs.Add(iv) || (iv0Stripped == iv.StripPointerCasts())))
				return Instruction.CreatePointerCast(iv0Stripped, pn.mType);
		}

		if (FoldDeadPhiWeb(pn))
			return null;

		// Optimization when the phi only has one use
		if (pn.HasOneUse)
		{
			if (FoldIntegerTypedPHI(pn))
				return null;

			// If this phi has a single use, and if that use just computes a value for
			// the next iteration of a loop, delete the phi.  This occurs with unused
			// induction variables, e.g. "for (int j = 0; ; ++j);".  Detecting this
			// common case here is good because the only other things that catch this
			// are induction variable analysis (sometimes) and ADCE, which is only run
			// late.
			let phiUser = (Instruction)pn.UserBack;
			if (phiUser.HasOneUse && (IsBinaryOperator(phiUser) || IsUnaryOperator(phiUser) || (phiUser is GetElementPtrInst)) &&
				(phiUser.UserBack == pn))
				return ReplaceInstUsesWith(pn, PoisonValue.Get(pn.mType));
		}

		// When a PHI is used only to be compared with zero, it is safe to replace
		// an incoming value proved as known nonzero with any non-zero constant.
		// For example, in the code below, the incoming value %v can be replaced
		// with any non-zero constant based on the fact that the PHI is only used to
		// be compared with zero and %v is a known non-zero value:
		// %v = select %cond, 1, 2
		// %p = phi [%v, BB] ...
		//      icmp eq, %p, 0
		// FIXME: To be simple, handle only integer type for now.
		// This handles a small number of uses to keep the complexity down, and an
		// icmp(or(phi)) can equally be replaced with any non-zero constant as the
		// "or" will only add bits.
		if (!pn.HasNUsesOrMore(3))
		{
			let dropPoisonFlags = scope List<Instruction>();
			bool allUsesOfPhiEndsInCmp = AllOf(pn.Users, scope [&] (u) =>
				{
					var cmpInst = AsICmpInst(u);
					if (cmpInst == null)
					{
						// This is always correct as OR only add bits and we are checking
						// against 0.
						if (u.HasOneUse && Match(u, m_c_Or(m_Specific(pn), m_Value())))
						{
							dropPoisonFlags.Add((Instruction)u);
							cmpInst = AsICmpInst(u.UserBack);
						}
					}
					if ((cmpInst == null) || !pn.mType.IsInteger || !cmpInst.mPredicate.IsEquality || !Match(cmpInst.GetOperand(1), m_Zero()))
						return false;
					return true;
				});
			// All uses of PHI results in a compare with zero.
			if (allUsesOfPhiEndsInCmp)
			{
				Constant nonZeroConst = null;
				bool madeChange = false;
				for (int i = 0, int end = pn.NumIncoming; i != end; i++)
				{
					let ctxI = pn.GetIncomingBlock(i).Terminator;
					let va = pn.GetIncomingValue(i);
					if (ValueTracking.IsKnownNonZero(va, mSQ.GetWithInstruction(ctxI)))
					{
						if (nonZeroConst == null)
							nonZeroConst = GetAnyNonZeroConstInt(pn);
						if (nonZeroConst != va)
						{
							ReplaceOperand(pn, i * 2, nonZeroConst);
							// The "disjoint" flag may no longer hold after the transform.
							for (let inst in dropPoisonFlags)
								inst.DropPoisonGeneratingFlags();
							madeChange = true;
						}
					}
				}
				if (madeChange)
					return pn;
			}
		}

		{
			// We sometimes end up with phi cycles that non-obviously end up being the
			// same value, for example:
			//   z = some value; x = phi (y, z); y = phi (x, z)
			// where the phi nodes don't necessarily need to be in the same block.  Do a
			// quick check to see if the PHI node only contains a single non-phi value, if
			// so, scan to see if the phi cycle is actually equal to that value. If the
			// phi has no non-phi values then allow the "NonPhiInVal" to be set later if
			// one of the phis itself does not have a single input.
			int inValNo = 0;
			int numIncomingVals = pn.NumIncoming;
			// Scan for the first non-phi operand.
			while ((inValNo != numIncomingVals) && (pn.GetIncomingValue(inValNo) is PHINode))
				++inValNo;

			var nonPhiInVal = (inValNo != numIncomingVals) ? pn.GetIncomingValue(inValNo) : null;

			// Scan the rest of the operands to see if there are any conflicts, if so
			// there is no need to recursively scan other phis.
			if (nonPhiInVal != null)
			{
				++inValNo;
				for (; inValNo != numIncomingVals; inValNo++)
				{
					let opVal = pn.GetIncomingValue(inValNo);
					if ((opVal != nonPhiInVal) && (!(opVal is PHINode)))
						break;
				}
			}

			// If we scanned over all operands, then we have one unique value plus
			// phi values.  Scan PHI nodes to see if they all merge in each other or
			// the value.
			if (inValNo == numIncomingVals)
			{
				let valueEqualPHIs = scope HashSet<PHINode>();
				if (PHIsEqualValue(pn, ref nonPhiInVal, valueEqualPHIs))
					return ReplaceInstUsesWith(pn, nonPhiInVal);
			}
		}

		// If there are multiple PHIs, sort their operands so that they all list
		// the blocks in the same order. This will help identical PHIs be eliminated
		// by other passes. Other passes shouldn't depend on this for correctness
		// however.
		if (mPredOrder.TryGetValue(pn.mParent, let preds))
		{
			for (int i = 0, int end = pn.NumIncoming; i != end; i++)
			{
				let bba = pn.GetIncomingBlock(i);
				let bbb = preds[i];
				if (bba != bbb)
				{
					let va = pn.GetIncomingValue(i);
					int j = pn.GetBlockIndex(bbb);
					let vb = pn.GetIncomingValue(j);
					pn.SetIncomingBlock(i, bbb);
					pn.SetIncomingValue(i, vb);
					pn.SetIncomingBlock(j, bba);
					pn.SetIncomingValue(j, va);
					// NOTE: Instcombine normally would want us to "return &PN" if we
					// modified any of the operands of an instruction.  However, since we
					// aren't adding or removing uses (just rearranging them) we don't do
					// this in this case.
				}
			}
		}
		else
		{
			// Remember the block order of the first encountered phi node.
			mPredOrder[pn.mParent] = new .()..AppendRange(pn.IncomingBlocks);
		}

		// Is there an identical PHI node in this basic block?
		for (var identicalPN in pn.mParent.Phis)
		{
			// Ignore the PHI node itself.
			if (identicalPN == pn)
				continue;
			// Note that even though we've just canonicalized this PHI, due to the
			// worklist visitation order, there are no guarantess that *every* PHI
			// has been canonicalized, so we can't just compare operands ranges.
			if (!pn.IsIdenticalToWhenDefined(identicalPN))
				continue;
			// Just use that PHI instead then.
			return ReplaceInstUsesWith(pn, identicalPN);
		}

		// If this is an integer PHI and we know that it has an illegal type, see if
		// it is only used by trunc or trunc(lshr) operations.  If so, we split the
		// PHI into the various pieces being extracted.  This sort of thing is
		// introduced when SROA promotes an aggregate to a single large integer type.
		if (pn.mType.IsInteger && !mLayout.IsLegalInteger(pn.mType.PrimitiveSizeInBits))
		{
			if (let res = SliceUpIllegalIntegerPHI(pn))
				return res;
		}

		// Ultimately, try to replace this Phi with a dominating condition.
		if (let v = SimplifyUsingControlFlow(this, pn, mTree))
			return ReplaceInstUsesWith(pn, v);

		if (let res = FoldDependentIVs(pn, mBuilder))
			return ReplaceInstUsesWith(pn, res);

		return null;
	}
}
