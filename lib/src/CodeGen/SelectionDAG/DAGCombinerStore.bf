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
	SDValue ReplaceStoreChain(StoreSDNode st, SDValue betterChain)
	{
		SDLoc sl = st;
		SDValue replStore = default;
		// Replace the chain to avoid dependency.
		if (st.IsTruncatingStore)
			replStore = mDAG.GetTruncStore(betterChain, sl, st.Val, st.BasePtr, st.mMemoryVT, st.mMMO);
		else
			replStore = mDAG.GetStore(betterChain, sl, st.Val, st.BasePtr, st.mMMO);
		// Create token to keep both nodes around.
		let token = mDAG.GetNode(ISD.TokenFactor, sl, MVT.Other, st.Chain, replStore);
		// Make sure the new and old chains are cleaned up.
		AddToWorklist(token.mNode);
		// Don't add users to work list.
		return CombineTo(st, token, false);
	}

	SDValue ReplaceStoreOfFPConstant(StoreSDNode st)
	{
		var value = st.Val;
		if (value.Opcode == ISD.TargetConstantFP)
			return default;
		if (!SDPattern.IsNormalStore(st))
			return default;
		SDLoc loc = st;
		let chain = st.Chain;
		var ptr = st.BasePtr;
		let cfp = (ConstantFPSDNode)value.mNode;
		// NOTE: If the original store is volatile, this transform must not increase
		// the number of stores.  For example, on x86-32 an f64 can be stored in one
		// processor operation but an i64 (which is not legal) requires two.  So the
		// transform should not be done in this case.
		SDValue tmp = default;
		switch (cfp.GetSimpleType(0))
		{
		case MVT.f16, MVT.bf16, MVT.f80, MVT.f128, MVT.ppcf128:
			return default;
		case MVT.f32:
			if ((IsTypeLegal(MVT.i32) && !mLegalOperations && st.IsSimple) || mTLI.IsOperationLegalOrCustom(ISD.STORE, MVT.i32))
			{
				tmp = mDAG.GetConstant((uint32)cfp.APFValue.mBits.ZExtValue, cfp, MVT.i32);
				return mDAG.GetStore(chain, loc, tmp, ptr, st.mMMO);
			}
			return default;
		case MVT.f64:
			if ((mTLI.IsTypeLegal(MVT.i64) && !mLegalOperations && st.IsSimple) || mTLI.IsOperationLegalOrCustom(ISD.STORE, MVT.i64))
			{
				tmp = mDAG.GetConstant(cfp.APFValue.mBits.ZExtValue, cfp, MVT.i64);
				return mDAG.GetStore(chain, loc, tmp, ptr, st.mMMO);
			}
			if (st.IsSimple && mTLI.IsOperationLegalOrCustom(ISD.STORE, MVT.i32) && !mTLI.IsFPImmLegal(cfp.APFValue))
			{
				// Many FP stores are not made apparent until after legalize, e.g. for
				// argument passing.  Since this is so common, custom legalize the
				// 64-bit integer store into two 32-bit stores.
				let val = cfp.APFValue.mBits.ZExtValue;
				var lo = mDAG.GetConstant(val & 0xFFFFFFFF, cfp, MVT.i32);
				var hi = mDAG.GetConstant(val >> 32, cfp, MVT.i32);
				if (mDAG.mDataLayout.mBigEndian)
					Swap!(lo, hi);
				let mmoFlags = st.mMMO.mFlags;
				let aaInfo = st.AAInfo;
				let st0 = mDAG.GetStore(chain, loc, lo, ptr, st.PointerInfo, st.BaseAlign, mmoFlags, aaInfo);
				ptr = mDAG.GetMemBasePlusOffset(ptr, 4, loc);
				let st1 = mDAG.GetStore(chain, loc, hi, ptr, st.PointerInfo.WithOffset(4), st.BaseAlign, mmoFlags, aaInfo);
				return mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, st0, st1);
			}
			return default;
		default:
			Runtime.FatalError("Unknown FP type");
		}
	}

	/// (store (insert_vector_elt (load p), x, i), p) -> (store x, p+offset)
	/// If a store of a load with an element inserted into it has no other
	/// uses in between the chain, then we can consider the vector store
	/// dead and replace it with just the single scalar element store.
	SDValue ReplaceStoreOfInsertLoad(StoreSDNode st)
	{
		SDLoc loc = st;
		let value = st.Val;
		let ptr = st.BasePtr;
		let chain = st.Chain;
		if ((value.Opcode != ISD.INSERT_VECTOR_ELT) || !value.HasOneUse)
			return default;
		let elt = value[1];
		var idx = value[2];
		// If the element isn't byte sized or is implicitly truncated then we can't
		// compute an offset.
		let eltVT = elt.Type;
		if (!eltVT.IsByteSized || (eltVT != value[0].Type.Scalar))
			return default;
		let ld = value[0].mNode as LoadSDNode;
		if ((ld == null) || (ld.BasePtr != ptr) || (st.mMemoryVT != ld.mMemoryVT) || !st.IsSimple || !SDPattern.IsNormalStore(st) ||
			(ld.AddressSpace != st.AddressSpace) || !SDPattern.ReachesChainWithoutSideEffects(chain, SDValue(ld, 1)))
			return default;
		int isFast;
		if (!mTLI.AllowsMemoryAccess(mDAG.mContext, mDAG.mDataLayout, elt.Type, st.AddressSpace, st.Align, st.mMMO.mFlags, out isFast) || (isFast == 0))
			return default;
		var pointerInfo = MachinePointerInfo.Unknown(st.AddressSpace);
		// If the offset is a known constant then try to recover the pointer
		// info
		SDValue newPtr = default;
		if (let cIdx = idx.mNode as ConstantSDNode)
		{
			int cOffset = cIdx.SExtValue * eltVT.Bits / 8;
			newPtr = mDAG.GetMemBasePlusOffset(ptr, (uint64)cOffset, loc);
			pointerInfo = st.PointerInfo.WithOffset(cOffset);
		}
		else
		{
			// The original DAG loaded the entire vector from memory, so arithmetic
			// within it must be inbounds.
			newPtr = mTLI.GetInboundsVectorElementPointer(mDAG, ptr, value.Type, idx);
		}
		return mDAG.GetStore(chain, loc, elt, newPtr, pointerInfo, st.Align, st.mMMO.mFlags);
	}

	SDValue VisitATOMICSTORE(SDNode n)
	{
		let st = (AtomicSDNode)n;
		let val = st.Val;
		let type = val.Type;
		let memVT = st.mMemoryVT;
		if (memVT.BitsLT(type))
		{
			// Is truncating store
			let truncDemandedBits = APInt.LowBitsSet(type.ScalarBits, memVT.ScalarBits);
			// See if we can simplify the operation with SimplifyDemandedBits, which
			// only works if the value has a single use.
			if (SimplifyDemandedBits(val, truncDemandedBits))
				return SDValue(n, 0);
		}
		return default;
	}

	SDValue FoldToMaskedStore(StoreSDNode store, SelectionDAG dag, SDLoc dl)
	{
		if (!store.IsSimple || !SDPattern.IsNormalStore(store))
			return default;
		let storedVal = store.Val;
		let storePtr = store.BasePtr;
		let storeOffset = store.Offset;
		let type = store.mMemoryVT;
		// Skip this combine for non-vector types and for <1 x ty> vectors, as they
		// will be scalarized later.
		if (!type.IsVector || type.IsScalableVector || (type.Count == 1))
			return default;
		let addrSpace = store.AddressSpace;
		let alignment = store.Align;
		let tli = dag.mTLI;
		if (!tli.IsOperationLegalOrCustom(ISD.MSTORE, type) || !tli.AllowsMisalignedMemoryAccesses(type, addrSpace, alignment, .None, ?))
			return default;
		SDValue mask = default;
		SDValue otherVec = default;
		SDValue loadCh = default;
		int loadPos = 0;
		if (SDMatch(storedVal, m_VSelect(m_Value(ref mask), m_Value(ref otherVec), m_Load(m_Value(ref loadCh), m_Specific(storePtr), m_Specific(storeOffset)))))
			loadPos = 2;
		else if (SDMatch(storedVal, m_VSelect(m_Value(ref mask), m_Load(m_Value(ref loadCh), m_Specific(storePtr), m_Specific(storeOffset)), m_Value(ref otherVec))))
			loadPos = 1;
		else
			return default;
		let load = (LoadSDNode)storedVal[loadPos].mNode;
		if (!load.IsSimple || !SDPattern.IsNormalLoad(load) || (load.AddressSpace != addrSpace))
			return default;
		if (!SDPattern.ReachesChainWithoutSideEffects(store.Chain, loadCh))
			return default;
		if (loadPos == 1)
			mask = dag.GetNot(dl, mask, mask.Type);
		// A masked store follows the IR convention of a vXi1 mask (one bit per
		// element). A vselect condition may instead be a wider boolean vector, e.g.
		// a vXi32/vXi64 comparison result produced on AVX512 targets without VLX.
		// When the matching vXi1 type is legal, narrow the mask to it so that targets
		// expecting a vXi1 mask lower it correctly. Targets where vXi1 is illegal
		// (e.g. AVX/AVX2) keep the wide mask and lower it as a blend/vmaskmov.
		let maskVT = mask.Type;
		if (maskVT.Scalar != MVT.i1)
		{
			let boolVT = maskVT.ChangeVectorElementType(MVT.i1);
			if (tli.IsTypeLegal(boolVT))
				mask = dag.GetNode(ISD.TRUNCATE, dl, boolVT, mask);
		}
		return dag.GetMaskedStore(store.Chain, dl, otherVec, storePtr, storeOffset, mask, type, store.mMMO, store.AddressingMode);
	}

	SDValue VisitSTORE(SDNode n)
	{
		let st = (StoreSDNode)n;
		var chain = st.Chain;
		var value = st.Val;
		let ptr = st.BasePtr;
		// If this is a store of a bit convert, store the input value if the
		// resultant store does not need a higher alignment than the original.
		if ((value.Opcode == ISD.BITCAST) && !st.IsTruncatingStore && st.IsUnindexed)
		{
			let svt = value[0].Type;
			// If the store is volatile, we only want to change the store type if the
			// resulting store is legal. Otherwise we might increase the number of
			// memory accesses. We don't care if the original type was legal or not
			// as we assume software couldn't rely on the number of accesses of an
			// illegal type.
			// TODO: May be able to relax for unordered atomics (see D66309)
			if (((!mLegalOperations && st.IsSimple) || mTLI.IsOperationLegal(ISD.STORE, svt)) && mTLI.IsStoreBitCastBeneficial(value.Type, svt, mDAG, st.mMMO))
				return mDAG.GetStore(chain, n, value[0], ptr, st.mMMO);
		}
		// Turn 'store undef, Ptr' -> nothing.
		if (value.IsUndef && st.IsUnindexed && !st.IsVolatile)
			return chain;
		// Try to infer better alignment information than the store already has.
		if ((mOptLevel != CodeGenOptLevel.None) && st.IsUnindexed && !st.IsAtomic)
		{
			let alignment = mDAG.InferPtrAlign(ptr);
			if (alignment != 0)
			{
				if ((alignment > st.Align) && (((uint64)st.SrcValueOffset % alignment) == 0))
				{
					let newStore = mDAG.GetTruncStore(chain, n, value, ptr, st.PointerInfo, st.mMemoryVT, alignment, st.mMMO.mFlags, st.AAInfo);
					// NewStore will always be N as we are only refining the alignment
				}
			}
		}
		// Try transforming a pair floating point load / store ops to integer
		// load / store ops.
		let newST = TransformFPLoadStorePair(n);
		if (newST.IsValid)
			return newST;
		// Try transforming several stores into STORE (BSWAP).
		let store = MergeTruncStores(st);
		if (store.IsValid)
			return store;
		if (st.IsUnindexed)
		{
			// Walk up chain skipping non-aliasing memory nodes, on this store and any
			// adjacent stores.
			if (FindBetterNeighborChains(st))
			{
				// replaceStoreChain uses CombineTo, which handled all of the worklist
				// manipulation. Return the original node to not do anything else.
				return SDValue(st, 0);
			}
			chain = st.Chain;
		}
		// FIXME: is there such a thing as a truncating indexed store?
		if (st.IsTruncatingStore && st.IsUnindexed && value.Type.IsInteger && (!(value.mNode is ConstantSDNode) || !(((ConstantSDNode)value.mNode).IsOpaque)))
		{
			// Convert a truncating store of a extension into a standard store.
			if (((value.Opcode == ISD.ZERO_EXTEND) || (value.Opcode == ISD.SIGN_EXTEND) || (value.Opcode == ISD.ANY_EXTEND)) && (value[0].Type == st.mMemoryVT) &&
				mTLI.IsOperationLegalOrCustom(ISD.STORE, st.mMemoryVT))
				return mDAG.GetStore(chain, n, value[0], ptr, st.mMMO);
			let truncDemandedBits = APInt.LowBitsSet(value.ScalarBits, st.mMemoryVT.ScalarBits);
			// See if we can simplify the operation with SimplifyDemandedBits, which
			// only works if the value has a single use.
			AddToWorklist(value.mNode);
			if (SimplifyDemandedBits(value, truncDemandedBits))
			{
				// Re-visit the store if anything changed and the store hasn't been merged
				// with another node (N is deleted) SimplifyDemandedBits will add Value's
				// node back to the worklist if necessary, but we also need to re-visit
				// the Store node itself.
				if (n.mOpcode != ISD.DELETED_NODE)
					AddToWorklist(n);
				return SDValue(n, 0);
			}
			// Otherwise, see if we can simplify the input to this truncstore with
			// knowledge that only the low bits are being used.  For example:
			// "truncstore (or (shl x, 8), y), i8"  -> "truncstore y, i8"
			let shorter = mTLI.SimplifyMultipleUseDemandedBits(value, truncDemandedBits, mDAG);
			if (shorter.IsValid)
				return mDAG.GetTruncStore(chain, n, shorter, ptr, st.mMemoryVT, st.mMMO);
			// If we're storing a truncated constant, see if we can simplify it.
			// TODO: Move this to targetShrinkDemandedConstant?
			if (let cst = value.mNode as ConstantSDNode)
			{
				if (!cst.IsOpaque)
				{
					let cValue = cst.APIntValue;
					let newVal = cValue & truncDemandedBits;
					if (newVal != cValue)
					{
						let shorter = mDAG.GetConstant(newVal, n, value.Type);
						return mDAG.GetTruncStore(chain, n, shorter, ptr, st.mMemoryVT, st.mMMO);
					}
				}
			}
		}
		// If this is a load followed by a store to the same location, then the store
		// is dead/noop. Peek through any truncates if canCombineTruncStore failed.
		// TODO: Add big-endian truncate support with test coverage.
		// TODO: Can relax for unordered atomics (see D66309)
		var truncVal = !mDAG.mDataLayout.mBigEndian ? SDPattern.PeekThroughTruncates(value) : value;
		if (let ld = truncVal.mNode as LoadSDNode)
		{
			if ((ld.BasePtr == ptr) && (st.mMemoryVT == ld.mMemoryVT) && st.IsUnindexed && st.IsSimple && (ld.AddressSpace == st.AddressSpace) &&
				SDPattern.ReachesChainWithoutSideEffects(chain, SDValue(ld, 1)))
			{
				// The store is dead, remove it.
				return chain;
			}
		}
		// Try scalarizing vector stores of loads where we only change one element
		let newST = ReplaceStoreOfInsertLoad(st);
		if (newST.IsValid)
			return newST;
		// TODO: Can relax for unordered atomics (see D66309)
		if (let st1 = chain.mNode as StoreSDNode)
		{
			if (st.IsUnindexed && st.IsSimple && st1.IsUnindexed && st1.IsSimple)
			{
				if ((mOptLevel != CodeGenOptLevel.None) && (st1.BasePtr == ptr) && (st1.Val == value) && (st.mMemoryVT == st1.mMemoryVT) &&
					(st.AddressSpace == st1.AddressSpace))
				{
					// If this is a store followed by a store with the same value to the
					// same location, then the store is dead/noop.
					return chain;
				}
				if ((mOptLevel != CodeGenOptLevel.None) && st1.HasOneUse && !st1.BasePtr.IsUndef && (st.AddressSpace == st1.AddressSpace))
				{
					// If we consider two stores and one smaller in size is a scalable
					// vector type and another one a bigger size store with a fixed type,
					// then we could not allow the scalable store removal because we don't
					// know its final size in the end.
					if (st.mMemoryVT.IsScalableVector || st1.mMemoryVT.IsScalableVector)
					{
						if ((st1.BasePtr == ptr) && (st1.mMemoryVT.StoreSize <= st.mMemoryVT.StoreSize))
						{
							CombineTo(st1, st1.Chain);
							return SDValue(n, 0);
						}
					}
					else
					{
						let stBase = BaseIndexOffset.Match(st, mDAG);
						let chainBase = BaseIndexOffset.Match(st1, mDAG);
						// If this is a store who's preceding store to a subset of the current
						// location and no one other node is chained to that store we can
						// effectively drop the store. Do not remove stores to undef as they
						// may be used as data sinks.
						if (stBase.Contains(mDAG, st.mMemoryVT.Bits, chainBase, st1.mMemoryVT.Bits, ?))
						{
							CombineTo(st1, st1.Chain);
							return SDValue(n, 0);
						}
					}
				}
			}
		}
		// If this is an FP_ROUND or TRUNC followed by a store, fold this into a
		// truncating store.  We can do this even if this is already a truncstore.
		if (((value.Opcode == ISD.FP_ROUND) || (value.Opcode == ISD.TRUNCATE)) && value.mNode.HasOneUse && st.IsUnindexed &&
			mTLI.CanCombineTruncStore(value[0].Type, st.mMemoryVT, mLegalOperations))
			return mDAG.GetTruncStore(chain, n, value[0], ptr, st.mMemoryVT, st.mMMO);
		// Always perform this optimization before types are legal. If the target
		// prefers, also try this after legalization to catch stores that were created
		// by intrinsics or other nodes.
		if (!mLegalTypes || mTLI.MergeStoresAfterLegalization(st.mMemoryVT))
		{
			while (true)
			{
				// There can be multiple store sequences on the same chain.
				// Keep trying to merge store sequences until we are unable to do so
				// or until we merge the last store on the chain.
				let changed = MergeConsecutiveStores(st);
				if (!changed)
					break;
				// Return N as merge only uses CombineTo and no worklist clean
				// up is necessary.
				if ((n.mOpcode == ISD.DELETED_NODE) || !(n is StoreSDNode))
					return SDValue(n, 0);
			}
		}
		// Try transforming N to an indexed store.
		if (CombineToPreIndexedLoadStore(n) || CombineToPostIndexedLoadStore(n))
			return SDValue(n, 0);
		// Turn 'store float 1.0, Ptr' -> 'store int 0x12345678, Ptr'
		// Make sure to do this only after attempting to merge stores in order to
		//  avoid changing the types of some subset of stores due to visit order,
		//  preventing their merging.
		if (st.Val.mNode is ConstantFPSDNode)
		{
			let newSt = ReplaceStoreOfFPConstant(st);
			if (newSt.IsValid)
				return newSt;
		}
		let newSt = SplitMergedValStore(st);
		if (newSt.IsValid)
			return newSt;
		let maskedStore = FoldToMaskedStore(st, mDAG, n);
		if (maskedStore.IsValid)
			return maskedStore;
		return ReduceLoadOpStoreWidth(n);
	}

	SDValue VisitLIFETIMEEND(SDNode n)
	{
		let lifetimeEnd = (LifetimeSDNode)n;
		let lifetimeEndBase = BaseIndexOffset(n[1], SDValue(), 0, false);
		// We walk up the chains to find stores.
		let chains = scope List<SDValue>()..Add(n[0]);
		while (!chains.IsEmpty)
		{
			var chain = chains.PopBack();
			if (!chain.HasOneUse)
				continue;
			switch (chain.Opcode)
			{
			case ISD.TokenFactor:
				for (var nops = chain.NumOperands; nops != 0; )
					chains.Add(chain[--nops]);
			case ISD.LIFETIME_START, ISD.LIFETIME_END:
				if (!MayAlias(chain.mNode, n))
					chains.Add(chain[0]);
			case ISD.STORE:
				let st = chain.mNode as StoreSDNode;
				// TODO: Can relax for unordered atomics (see D66309)
				if (!st.IsSimple || st.IsIndexed)
					continue;
				let storeSize = st.mMemoryVT.StoreSize;
				let storeBase = BaseIndexOffset.Match(st, mDAG);
				// If we store purely within object bounds just before its lifetime ends,
				// we can remove the store.
				let mfi = mDAG.mMF.mFrame;
				if (lifetimeEndBase.Contains(mDAG, (int)mfi[lifetimeEnd.FrameIndex].mSize * 8, storeBase, storeSize * 8, ?))
				{
					CombineTo(st, st.Chain);
					return SDValue(n, 0);
				}
			}
		}
		return default;
	}

	/// For the instruction sequence of store below, F and I values
	/// are bundled together as an i64 value before being stored into memory.
	/// Sometimes it is more efficent to generate separate stores for F and I,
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
	SDValue SplitMergedValStore(StoreSDNode st)
	{
		if (mOptLevel == CodeGenOptLevel.None)
			return default;
		// Can't change the number of memory accesses for a volatile store or break
		// atomicity for an atomic one.
		if (!st.IsSimple)
			return default;
		let val = st.Val;
		SDLoc loc = st;
		// Match OR operand.
		if (!val.Type.IsScalarInteger || (val.Opcode != ISD.OR))
			return default;
		// Match SHL operand and get Lower and Higher parts of Val.
		var op1 = val[0];
		var op2 = val[1];
		SDValue lo = default;
		SDValue hi = default;
		if (op1.Opcode != ISD.SHL)
		{
			Swap!(op1, op2);
			if (op1.Opcode != ISD.SHL)
				return default;
		}
		lo = op2;
		hi = op1[0];
		if (!op1.HasOneUse)
			return default;
		// Match shift amount to HalfValBitSize.
		int halfValBitSize = val.Bits / 2;
		let shAmt = op1[1].mNode as ConstantSDNode;
		if ((shAmt == null) || (shAmt.APIntValue != ((uint64)halfValBitSize)))
			return default;
		// Lo and Hi are zero-extended from int with size less equal than 32
		// to i64.
		if ((lo.Opcode != ISD.ZERO_EXTEND) || !lo.HasOneUse || !lo[0].Type.IsScalarInteger || (lo[0].Bits > halfValBitSize) ||
			(hi.Opcode != ISD.ZERO_EXTEND) || !hi.HasOneUse || !hi[0].Type.IsScalarInteger || (hi[0].Bits > halfValBitSize))
			return default;
		// Use the EVT of low and high parts before bitcast as the input
		// of target query.
		let lowTy = (lo[0].Opcode == ISD.BITCAST) ? lo[0].Type : lo.Type;
		let highTy = (hi[0].Opcode == ISD.BITCAST) ? hi[0].Type : hi.Type;
		if (!mTLI.IsMultiStoresCheaperThanBitsMerge(lowTy, highTy))
			return default;
		// Start to split store.
		let mmoFlags = st.mMMO.mFlags;
		let aaInfo = st.AAInfo;
		// Change the sizes of Lo and Hi's value types to HalfValBitSize.
		let type = EVT.Integer(halfValBitSize);
		lo = mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, lo[0]);
		hi = mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, hi[0]);
		let chain = st.Chain;
		var ptr = st.BasePtr;
		// Lower value store.
		let st0 = mDAG.GetStore(chain, loc, lo, ptr, st.PointerInfo, st.BaseAlign, mmoFlags, aaInfo);
		ptr = mDAG.GetMemBasePlusOffset(ptr, (uint64)(halfValBitSize / 8), loc);
		// Higher value store.
		let st1 = mDAG.GetStore(st0, loc, hi, ptr, st.PointerInfo.WithOffset(halfValBitSize / 8), st.BaseAlign, mmoFlags, aaInfo);
		return st1;
	}
}
