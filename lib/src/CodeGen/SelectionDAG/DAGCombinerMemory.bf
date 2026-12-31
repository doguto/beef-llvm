// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.CodeGen;

extension DAGCombiner
{
	bool GetCombineLoadStoreParts(SDNode n, MemIndexedMode inc, MemIndexedMode dec, ref bool isLoad, ref bool isMasked, ref SDValue ptr, TargetLowering tli)
	{
		if (let ld = n as LoadSDNode)
		{
			if (ld.IsIndexed)
				return false;
			let type = ld.mMemoryVT;
			if (!tli.IsIndexedLoadLegal(inc, type) && !tli.IsIndexedLoadLegal(dec, type))
				return false;
			ptr = ld.BasePtr;
		}
		else if (let st = n as StoreSDNode)
		{
			if (st.IsIndexed)
				return false;
			let type = st.mMemoryVT;
			if (!tli.IsIndexedStoreLegal(inc, type) && !tli.IsIndexedStoreLegal(dec, type))
				return false;
			ptr = st.BasePtr;
			isLoad = false;
		}
		else if (let ld = n as MaskedLoadSDNode)
		{
			if (ld.IsIndexed)
				return false;
			let type = ld.mMemoryVT;
			if (!tli.IsIndexedMaskedLoadLegal(inc, type) && !tli.IsIndexedMaskedLoadLegal(dec, type))
				return false;
			ptr = ld.BasePtr;
			isMasked = true;
		}
		else if (let st = n as MaskedStoreSDNode)
		{
			if (st.IsIndexed)
				return false;
			let type = st.mMemoryVT;
			if (!tli.IsIndexedMaskedStoreLegal(inc, type) && !tli.IsIndexedMaskedStoreLegal(dec, type))
				return false;
			ptr = st.BasePtr;
			isLoad = false;
			isMasked = true;
		}
		else
			return false;
		return true;
	}

	/// Try turning a load/store into a pre-indexed load/store when the base
	/// pointer is an add or subtract and it has other uses besides the load/store.
	/// After the transformation, the new indexed load/store has effectively folded
	/// the add/subtract in and all of its other uses are redirected to the
	/// new load/store.
	bool CombineToPreIndexedLoadStore(SDNode n)
	{
		if (mLevel < CombineLevel.AfterLegalizeDAG)
			return false;
		var isLoad = true;
		var isMasked = false;
		SDValue ptr = default;
		if (!GetCombineLoadStoreParts(n, MemIndexedMode.PreInc, MemIndexedMode.PreDec, ref isLoad, ref isMasked, ref ptr, mTLI))
			return false;
		// If the pointer is not an add/sub, or if it doesn't have multiple uses, bail
		// out.  There is no reason to make this a preinc/predec.
		if (((ptr.Opcode != ISD.ADD) && (ptr.Opcode != ISD.SUB)) || ptr.mNode.HasOneUse)
			return false;
		// Ask the target to do addressing mode selection.
		SDValue basePtr = default;
		SDValue offset = default;
		var am = MemIndexedMode.Unindexed;
		if (!mTLI.GetPreIndexedAddressParts(n, ref basePtr, ref offset, ref am, mDAG))
			return false;
		// Backends without true r+i pre-indexed forms may need to pass a
		// constant base with a variable offset so that constant coercion
		// will work with the patterns in canonical form.
		var swapped = false;
		if (basePtr.mNode is ConstantSDNode)
		{
			Swap!(basePtr, offset);
			swapped = true;
		}
		// Don't create a indexed load / store with zero offset.
		if (SDPattern.IsNullConstant(offset))
			return false;
		// Try turning it into a pre-indexed load / store except when:
		// 1) The new base ptr is a frame index.
		// 2) If N is a store and the new base ptr is either the same as or is a
		//    predecessor of the value being stored.
		// 3) Another use of old base ptr is a predecessor of N. If ptr is folded
		//    that would create a cycle.
		// 4) All uses are load / store ops that use it as old base ptr.
		// Check #1.  Preinc'ing a frame index would require copying the stack pointer
		// (plus the implicit offset) to a register to preinc anyway.
		if ((basePtr.mNode is FrameIndexSDNode) || (basePtr.mNode is RegisterSDNode))
			return false;
		// Check #2.
		if (!isLoad)
		{
			let val = isMasked ? ((MaskedStoreSDNode)n).Val : ((StoreSDNode)n).Val;
			// Would require a copy.
			if (val == basePtr)
				return false;
			// Would create a cycle.
			if ((val == ptr) || ptr.mNode.IsPredecessorOf(val.mNode))
				return false;
		}
		// Caches for hasPredecessorHelper.
		let visited = scope HashSet<SDNode>();
		let worklist = scope List<SDNode>();
		worklist.Add(n);
		// If the offset is a constant, there may be other adds of constants that
		// can be folded with this one. We should do this to avoid having to keep
		// a copy of the original base pointer.
		let otherUses = scope List<SDNode>();
		let maxSteps = SelectionDAG.cHasPredecessorMaxSteps;
		if (offset.mNode is ConstantSDNode)
		{
			for (let use in basePtr.mNode.Uses)
			{
				// Skip the use that is Ptr and uses of other results from BasePtr's
				// node (important for nodes that return multiple results).
				if ((use.mUser == ptr.mNode) || (use.mValue != basePtr))
					continue;
				if (SDNode.HasPredecessorHelper(use.mUser, visited, worklist, maxSteps))
					continue;
				if ((use.mUser.mOpcode != ISD.ADD) && (use.mUser.mOpcode != ISD.SUB))
				{
					otherUses.Clear();
					break;
				}
				let op1 = use.mUser[(use.OperandNo + 1) & 1];
				if (!(op1.mNode is ConstantSDNode))
				{
					otherUses.Clear();
					break;
				}
				// FIXME: In some cases, we can be smarter about this.
				if (op1.Type != offset.Type)
				{
					otherUses.Clear();
					break;
				}
				otherUses.Add(use.mUser);
			}
		}
		if (swapped)
			Swap!(basePtr, offset);
		// Now check for #3 and #4.
		var realUse = false;
		for (let user in ptr.mNode.Users)
		{
			if (user == n)
				continue;
			if (SDNode.HasPredecessorHelper(user, visited, worklist, maxSteps))
				return false;
			// If Ptr may be folded in addressing mode of other use, then it's
			// not profitable to do this transformation.
			if (!CanFoldInAddressingMode(ptr.mNode, user, mDAG, mTLI))
				realUse = true;
		}
		if (!realUse)
			return false;
		SDValue result = default;
		if (!isMasked)
		{
			if (isLoad)
				result = mDAG.GetIndexedLoad(SDValue(n, 0), n, basePtr, offset, am);
			else
				result = mDAG.GetIndexedStore(SDValue(n, 0), n, basePtr, offset, am);
		}
		else
		{
			if (isLoad)
				result = mDAG.GetIndexedMaskedLoad(SDValue(n, 0), n, basePtr, offset, am);
			else
				result = mDAG.GetIndexedMaskedStore(SDValue(n, 0), n, basePtr, offset, am);
		}
		let deadNodes = scope WorklistRemover(this);
		if (isLoad)
		{
			mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 0), result.GetValue(0));
			mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 1), result.GetValue(2));
		}
		else
			mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 0), result.GetValue(1));
		// Finally, since the node is now dead, remove it from the graph.
		DeleteAndRecombine(n);
		if (swapped)
			Swap!(basePtr, offset);
		// Replace other uses of BasePtr that can be updated to use Ptr
		for (let otherUse in otherUses)
		{
			int offsetIdx = 1;
			if (otherUse[offsetIdx].mNode == basePtr.mNode)
				offsetIdx = 0;
			// We need to replace ptr0 in the following expression:
			//   x0 * offset0 + y0 * ptr0 = t0
			// knowing that
			//   x1 * offset1 + y1 * ptr0 = t1 (the indexed load/store)
			// where x0, x1, y0 and y1 in {-1, 1} are given by the types of the
			// indexed load/store and the expression that needs to be re-written.
			// Therefore, we have:
			//   t0 = (x0 * offset0 - x1 * y0 * y1 *offset1) + (y0 * y1) * t1
			let cn = (ConstantSDNode)otherUse[offsetIdx].mNode;
			let offset0 = cn.APIntValue;
			let offset1 = offset.mNode.AsAPIntValue;
			int32 x0 = ((otherUse.mOpcode == ISD.SUB) && (offsetIdx == 1)) ? -1 : 1;
			int32 y0 = ((otherUse.mOpcode == ISD.SUB) && (offsetIdx == 0)) ? -1 : 1;
			int x1 = ((am == MemIndexedMode.PreDec) && !swapped) ? -1 : 1;
			int y1 = ((am == MemIndexedMode.PreDec) && swapped) ? -1 : 1;
			int32 opcode = ((y0 * y1) < 0) ? ISD.SUB : ISD.ADD;
			var cnv = offset0;
			if (x0 < 0)
				cnv = -cnv;
			if (((x1 * y0) * y1) < 0)
				cnv = cnv + offset1;
			else
				cnv = cnv - offset1;
			SDLoc loc = otherUse;
			// We can now generate the new expression.
			let newOp1 = mDAG.GetConstant(cnv, loc, cn.GetType(0));
			let newOp2 = result.GetValue(isLoad ? 1 : 0);
			let newUse = mDAG.GetNode(opcode, loc, otherUse.GetType(0), newOp1, newOp2);
			mDAG.ReplaceAllUsesOfValueWith(SDValue(otherUse, 0), newUse);
			DeleteAndRecombine(otherUse);
		}
		// Replace the uses of Ptr with uses of the updated base value.
		mDAG.ReplaceAllUsesOfValueWith(ptr, result.GetValue(isLoad ? 1 : 0));
		DeleteAndRecombine(ptr.mNode);
		AddToWorklist(result.mNode);
		return true;
	}

	bool ShouldCombineToPostInc(SDNode n, SDValue ptr, SDNode ptrUse, ref SDValue basePtr, ref SDValue offset, ref MemIndexedMode am, SelectionDAG dag,
		TargetLowering tli)
	{
		if ((ptrUse == n) || ((ptrUse.mOpcode != ISD.ADD) && (ptrUse.mOpcode != ISD.SUB)))
			return false;
		if (!tli.GetPostIndexedAddressParts(n, ptrUse, ref basePtr, ref offset, ref am, dag))
			return false;
		// Don't create a indexed load / store with zero offset.
		if (SDPattern.IsNullConstant(offset))
			return false;
		if ((basePtr.mNode is FrameIndexSDNode) || (basePtr.mNode is RegisterSDNode))
			return false;
		let visited = scope HashSet<SDNode>();
		let maxSteps = SelectionDAG.cHasPredecessorMaxSteps;
		for (let user in basePtr.mNode.Users)
		{
			if (user == ptr.mNode)
				continue;
			// No if there's a later user which could perform the index instead.
			if (user is MemSDNode)
			{
				var isLoad = true;
				var isMasked = false;
				SDValue otherPtr = default;
				if (GetCombineLoadStoreParts(user, MemIndexedMode.PostInc, MemIndexedMode.PostDec, ref isLoad, ref isMasked, ref otherPtr, tli))
				{
					let worklist = scope List<SDNode>();
					worklist.Add(user);
					if (SDNode.HasPredecessorHelper(n, visited, worklist, maxSteps))
						return false;
				}
			}
			// If all the uses are load / store addresses, then don't do the
			// transformation.
			if ((user.mOpcode == ISD.ADD) || (user.mOpcode == ISD.SUB))
			{
				for (let userUser in user.Users)
				{
					if (CanFoldInAddressingMode(user, userUser, dag, tli))
						return false;
				}
			}
		}
		return true;
	}

	SDNode GetPostIndexedLoadStoreOp(SDNode n, ref bool isLoad, ref bool isMasked, ref SDValue ptr, ref SDValue basePtr, ref SDValue offset,
		ref MemIndexedMode am, SelectionDAG dag, TargetLowering tli)
	{
		if (!GetCombineLoadStoreParts(n, MemIndexedMode.PostInc, MemIndexedMode.PostDec, ref isLoad, ref isMasked, ref ptr, tli) ||
			ptr.mNode.HasOneUse)
			return null;
		// Try turning it into a post-indexed load / store except when
		// 1) All uses are load / store ops that use it as base ptr (and
		//    it may be folded as addressing mmode).
		// 2) Op must be independent of N, i.e. Op is neither a predecessor
		//    nor a successor of N. Otherwise, if Op is folded that would
		//    create a cycle.
		let maxSteps = SelectionDAG.cHasPredecessorMaxSteps;
		for (let u in ptr.mNode.Uses)
		{
			if (u.ResNo != ptr.mResNo)
				continue;
			// Check for #1.
			let op = u.mUser;
			if (!ShouldCombineToPostInc(n, ptr, op, ref basePtr, ref offset, ref am, dag, tli))
				continue;
			// Check for #2.
			let visited = scope HashSet<SDNode>();
			let worklist = scope List<SDNode>();
			// Ptr is predecessor to both N and Op.
			visited.Add(ptr.mNode);
			worklist.Add(n);
			worklist.Add(op);
			if (!SDNode.HasPredecessorHelper(n, visited, worklist, maxSteps) && !SDNode.HasPredecessorHelper(op, visited, worklist, maxSteps))
				return op;
		}
		return null;
	}

	/// Try to combine a load/store with a add/sub of the base pointer node into a
	/// post-indexed load/store. The transformation folded the add/subtract into the
	/// new indexed load/store effectively and all of its uses are redirected to the
	/// new load/store.
	bool CombineToPostIndexedLoadStore(SDNode n)
	{
		if (mLevel < CombineLevel.AfterLegalizeDAG)
			return false;
		var isLoad = true;
		var isMasked = false;
		SDValue ptr = default;
		SDValue basePtr = default;
		SDValue offset = default;
		var am = MemIndexedMode.Unindexed;
		let op = GetPostIndexedLoadStoreOp(n, ref isLoad, ref isMasked, ref ptr, ref basePtr, ref offset, ref am, mDAG, mTLI);
		if (op == null)
			return false;
		SDValue result = default;
		if (!isMasked)
			result = isLoad ? mDAG.GetIndexedLoad(SDValue(n, 0), n, basePtr, offset, am) : mDAG.GetIndexedStore(SDValue(n, 0), n, basePtr, offset, am);
		else
			result = isLoad ? mDAG.GetIndexedMaskedLoad(SDValue(n, 0), n, basePtr, offset, am) : mDAG.GetIndexedMaskedStore(SDValue(n, 0), n, basePtr, offset, am);
		let deadNodes = scope WorklistRemover(this);
		if (isLoad)
		{
			mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 0), result.GetValue(0));
			mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 1), result.GetValue(2));
		}
		else
			mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 0), result.GetValue(1));
		// Finally, since the node is now dead, remove it from the graph.
		DeleteAndRecombine(n);
		// Replace the uses of Use with uses of the updated base value.
		mDAG.ReplaceAllUsesOfValueWith(SDValue(op, 0), result.GetValue(isLoad ? 1 : 0));
		DeleteAndRecombine(op);
		return true;
	}

	/// Return the base-pointer arithmetic from an indexed \p LD.
	SDValue SplitIndexingFromLoad(LoadSDNode ld)
	{
		let am = ld.AddressingMode;
		let bp = ld[1];
		var inc = ld[2];
		// Some backends use TargetConstants for load offsets, but don't expect
		// TargetConstants in general ADD nodes. We can convert these constants into
		// regular Constants (if the constant is not opaque).
		if (inc.Opcode == ISD.TargetConstant)
		{
			let constInc = (ConstantSDNode)inc.mNode;
			inc = mDAG.GetConstant(constInc.APIntValue, inc, constInc.GetType(0));
		}
		int32 opc = ((am == MemIndexedMode.PreInc) || (am == MemIndexedMode.PostInc)) ? ISD.ADD : ISD.SUB;
		return mDAG.GetNode(opc, ld, bp.SimpleType, bp, inc);
	}

	int NumVectorEltsOrZero(EVT t) => t.IsVector ? t.Count : 0;

	bool GetTruncatedStoreValue(StoreSDNode st, ref SDValue val)
	{
		let stType = val.Type;
		let stMemType = st.mMemoryVT;
		if (stType == stMemType)
			return true;
		if (IsTypeLegal(stMemType))
			return false;
		// fail.
		if (stType.IsFloatingPoint && stMemType.IsFloatingPoint && mTLI.IsOperationLegal(ISD.FTRUNC, stMemType))
		{
			val = mDAG.GetNode(ISD.FTRUNC, st, stMemType, val);
			return true;
		}
		if ((NumVectorEltsOrZero(stType) == NumVectorEltsOrZero(stMemType)) && stType.IsInteger && stMemType.IsInteger)
		{
			val = mDAG.GetNode(ISD.TRUNCATE, st, stMemType, val);
			return true;
		}
		if (stType.Bits == stMemType.Bits)
		{
			val = mDAG.GetBitcast(stMemType, val);
			return true;
		}
		return false;
		// fail.
	}

	bool ExtendLoadedValueToExtension(LoadSDNode ld, ref SDValue val)
	{
		let ldMemType = ld.mMemoryVT;
		let ldType = ld.GetType(0);
		if (ldType == ldMemType)
			return true;
		if (ldMemType.IsInteger && ldType.IsInteger)
		{
			switch (ld.ExtensionType)
			{
			case LoadExtType.NonExtLoad:
				val = mDAG.GetBitcast(ldType, val);
				return true;
			case LoadExtType.ExtLoad:
				val = mDAG.GetNode(ISD.ANY_EXTEND, ld, ldType, val);
				return true;
			case LoadExtType.SExtLoad:
				val = mDAG.GetNode(ISD.SIGN_EXTEND, ld, ldType, val);
				return true;
			case LoadExtType.ZExtLoad:
				val = mDAG.GetNode(ISD.ZERO_EXTEND, ld, ldType, val);
				return true;
			}
		}
		return false;
	}

	StoreSDNode GetUniqueStoreFeeding(LoadSDNode ld, ref int64 offset)
	{
		var chain = ld[0];
		// Look through CALLSEQ_START.
		if (chain.Opcode == ISD.CALLSEQ_START)
			chain = chain.mNode[0];
		StoreSDNode st = null;
		let aliases = scope List<SDValue>();
		if (chain.Opcode == ISD.TokenFactor)
		{
			// Look for unique store within the TokenFactor.
			for (let op in chain.mNode.Operands)
			{
				let store = op.mNode as StoreSDNode;
				if (store == null)
					continue;
				let basePtrLD = BaseIndexOffset.Match(ld, mDAG);
				let basePtrST = BaseIndexOffset.Match(store, mDAG);
				if (!basePtrST.EqualBaseIndex(basePtrLD, mDAG, out offset))
					continue;
				// Make sure the store is not aliased with any nodes in TokenFactor.
				GatherAllAliases(store, chain, aliases);
				if (aliases.IsEmpty || ((aliases.Count == 1) && (aliases.Front.mNode == store)))
					st = store;
				break;
			}
		}
		else
		{
			let store = chain.mNode as StoreSDNode;
			if (store != null)
			{
				let basePtrLD = BaseIndexOffset.Match(ld, mDAG);
				let basePtrST = BaseIndexOffset.Match(store, mDAG);
				if (basePtrST.EqualBaseIndex(basePtrLD, mDAG, out offset))
					st = store;
			}
		}
		return st;
	}

	SDValue ForwardStoreValueToDirectLoad(LoadSDNode ld)
	{
		if ((mOptLevel == CodeGenOptLevel.None) || !ld.IsSimple)
			return default;
		let chain = ld[0];
		int64 offset = 0;
		let st = GetUniqueStoreFeeding(ld, ref offset);
		// TODO: Relax this restriction for unordered atomics (see D66309)
		if ((st == null) || !st.IsSimple || (st.AddressSpace != ld.AddressSpace))
			return default;
		let ldType = ld.GetType(0);
		let ldMemType = ld.mMemoryVT;
		let stMemType = st.mMemoryVT;
		let stType = st.Val.Type;
		// There are two cases to consider here:
		//  1. The store is fixed width and the load is scalable. In this case we
		//     don't know at compile time if the store completely envelops the load
		//     so we abandon the optimisation.
		//  2. The store is scalable and the load is fixed width. We could
		//     potentially support a limited number of cases here, but there has been
		//     no cost-benefit analysis to prove it's worth it.
		let ldStScalable = ldMemType.IsScalableVector;
		if (ldStScalable != stMemType.IsScalableVector)
			return default;
		// If we are dealing with scalable vectors on a big endian platform the
		// calculation of offsets below becomes trickier, since we do not know at
		// compile time the absolute size of the vector. Until we've done more
		// analysis on big-endian platforms it seems better to bail out for now.
		if (ldStScalable && mDAG.mDataLayout.mBigEndian)
			return default;
		// Normalize for Endianness. After this Offset=0 will denote that the least
		// significant bit in the loaded value maps to the least significant bit in
		// the stored value). With Offset=n (for n > 0) the loaded value starts at the
		// n:th least significant byte of the stored value.
		let origOffset = offset;
		if (mDAG.mDataLayout.mBigEndian)
			offset = ((stMemType.StoreSizeInBits - ldMemType.StoreSizeInBits) / 8) - offset;
		// Check that the stored value cover all bits that are loaded.
		bool stCoversLD = false;
		let ldMemSize = ldMemType.Bits;
		let stMemSize = stMemType.Bits;
		if (ldStScalable)
			stCoversLD = (offset == 0) && (ldMemSize == stMemSize);
		else
			stCoversLD = (offset >= 0) && (((offset * 8) + ldMemSize) <= stMemSize);
		SDValue ReplaceLd(LoadSDNode ld, SDValue val, SDValue chain)
		{
			if (ld.IsIndexed)
			{
				// Cannot handle opaque target constants and we must respect the user's
				// request not to split indexes from loads.
				if (!CanSplitIdx(ld))
					return default;
				let idx = SplitIndexingFromLoad(ld);
				SDValue[?] ops = .(val, idx, chain);
				return CombineTo(ld, ops);
			}
			return CombineTo(ld, val, chain);
		}
		if (!stCoversLD)
			return default;
		// Memory as copy space (potentially masked).
		if ((offset == 0) && (ldType == stType) && (stMemType == ldMemType))
		{
			// Simple case: Direct non-truncating forwarding
			if (ldType.Bits == ldMemSize)
				return ReplaceLd(ld, st.Val, chain);
			// Can we model the truncate and extension with an and mask?
			if (stType.IsInteger && ldMemType.IsInteger && !stType.IsVector && !ldMemType.IsVector && (ld.ExtensionType != LoadExtType.SExtLoad))
			{
				// Mask to size of LDMemType
				let mask = mDAG.GetConstant(APInt.LowBitsSet(stType.Bits, stMemSize), st, stType);
				let val = mDAG.GetNode(ISD.AND, ld, ldType, st.Val, mask);
				return ReplaceLd(ld, val, chain);
			}
		}
		// Handle some cases for big-endian that would be Offset 0 and handled for
		// little-endian.
		var val = st.Val;
		if (mDAG.mDataLayout.mBigEndian && (offset > 0) && (origOffset == 0))
		{
			if (stType.IsInteger && !stType.IsVector && ldType.IsInteger && !ldType.IsVector && IsTypeLegal(stType) && mTLI.IsOperationLegal(ISD.SRL, stType))
			{
				val = mDAG.GetNode(ISD.SRL, ld, stType, val, mDAG.GetConstant((uint64)(offset * 8), ld, stType));
				offset = 0;
			}
		}
		// TODO: Deal with nonzero offset.
		if (ld.BasePtr.IsUndef || (offset != 0))
			return default;
		// Model necessary truncations / extenstions.
		// Truncate Value To Stored Memory Size.
		repeat
		{
			if (!GetTruncatedStoreValue(st, ref val))
				break;
			if (!IsTypeLegal(ldMemType))
				break;
			if (stMemType != ldMemType)
			{
				if (!stMemType.IsVector && !ldMemType.IsVector && stMemType.IsInteger && ldMemType.IsInteger)
					val = mDAG.GetNode(ISD.TRUNCATE, ld, ldMemType, val);
				else
					break;
			}
			if (!ExtendLoadedValueToExtension(ld, ref val))
				break;
			return ReplaceLd(ld, val, chain);
		}
		while (false);
		// On failure, cleanup dead nodes we may have created.
		if (val.mNode.UseEmpty)
			DeleteAndRecombine(val.mNode);
		return default;
	}

	SDValue VisitLOAD(SDNode n)
	{
		let ld = (LoadSDNode)n;
		let chain = ld.Chain;
		let ptr = ld.BasePtr;
		// If load is not volatile and there are no uses of the loaded value (and
		// the updated indexed value in case of indexed loads), change uses of the
		// chain value into uses of the chain input (i.e. delete the dead load).
		// TODO: Allow this for unordered atomics (see D66309)
		if (ld.IsSimple)
		{
			if (n.GetType(1) == MVT.Other)
			{
				// Unindexed loads.
				if (!n.HasAnyUseOfValue(0))
				{
					// It's not safe to use the two value CombineTo variant here. e.g.
					// v1, chain2 = load chain1, loc
					// v2, chain3 = load chain2, loc
					// v3         = add v2, c
					// Now we replace use of chain2 with chain1.  This makes the second load
					// isomorphic to the one we are deleting, and thus makes this load live.
					let deadNodes = scope WorklistRemover(this);
					mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 1), chain);
					AddUsersToWorklist(chain.mNode);
					if (n.UseEmpty)
						DeleteAndRecombine(n);
					return SDValue(n, 0);
					// Return N so it doesn't get rechecked!
				}
			}
			else
			{
				// Indexed loads.
				// If this load has an opaque TargetConstant offset, then we cannot split
				// the indexing into an add/sub directly (that TargetConstant may not be
				// valid for a different type of node, and we cannot convert an opaque
				// target constant into a regular constant).
				let canSplitIdx = CanSplitIdx(ld);
				if (!n.HasAnyUseOfValue(0) && (canSplitIdx || !n.HasAnyUseOfValue(1)))
				{
					let undef = mDAG.GetUndef(n.GetType(0));
					SDValue index = default;
					if (n.HasAnyUseOfValue(1) && canSplitIdx)
					{
						index = SplitIndexingFromLoad(ld);
						// Try to fold the base pointer arithmetic into subsequent loads and
						// stores.
						AddUsersToWorklist(n);
					}
					else
						index = mDAG.GetUndef(n.GetType(1));
					let deadNodes = scope WorklistRemover(this);
					mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 0), undef);
					mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 1), index);
					mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 2), chain);
					DeleteAndRecombine(n);
					return SDValue(n, 0);
					// Return N so it doesn't get rechecked!
				}
			}
		}
		// If this load is directly stored, replace the load value with the stored
		// value.
		let v = ForwardStoreValueToDirectLoad(ld);
		if (v.IsValid)
			return v;
		// Try to infer better alignment information than the load already has.
		if ((mOptLevel != CodeGenOptLevel.None) && ld.IsUnindexed && !ld.IsAtomic)
		{
			let alignment = mDAG.InferPtrAlign(ptr);
			if (alignment != 0)
			{
				if ((alignment > ld.Align) && (((uint64)ld.SrcValueOffset % alignment) == 0))
				{
					let newLoad = mDAG.GetExtLoad(ld.ExtensionType, n, ld.GetType(0), chain, ptr, ld.PointerInfo, ld.mMemoryVT, alignment, ld.mMMO.mFlags, ld.AAInfo);
					// NewLoad will always be N as we are only refining the alignment
				}
			}
		}
		if (ld.IsUnindexed)
		{
			// Walk up chain skipping non-aliasing memory nodes.
			let betterChain = FindBetterChain(ld, chain);
			// If there is a better chain.
			if (chain != betterChain)
			{
				SDValue replLoad = default;
				// Replace the chain to void dependency.
				if (ld.ExtensionType == LoadExtType.NonExtLoad)
					replLoad = mDAG.GetLoad(n.GetType(0), ld, betterChain, ptr, ld.mMMO);
				else
					replLoad = mDAG.GetExtLoad(ld.ExtensionType, ld, ld.GetType(0), betterChain, ptr, ld.mMemoryVT, ld.mMMO);
				// Create token factor to keep old chain connected.
				let token = mDAG.GetNode(ISD.TokenFactor, n, MVT.Other, chain, replLoad.GetValue(1));
				// Replace uses with load result and token factor
				return CombineTo(n, replLoad.GetValue(0), token);
			}
		}
		// Try transforming N to an indexed load.
		if (CombineToPreIndexedLoadStore(n) || CombineToPostIndexedLoadStore(n))
			return SDValue(n, 0);
		// Try to slice up N to more direct loads if the slices are mapped to
		// different register banks or pairing can take place.
		if (SliceUpLoad(n))
			return SDValue(n, 0);
		return default;
	}
}
