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
	/// The covered offsets from a base, as sorted intervals without their ends. Adjacent ones are joined.
	class OffsetIntervals
	{
		readonly List<(int64 start, int64 stop)> mItems = new .() ~ delete _;

		/// Adds an interval that overlaps no other one.
		public void Add(int64 start, int64 stop)
		{
			var stop;
			let index = Find(start);
			if ((index < mItems.Count) && (mItems[index].start == stop))
			{
				stop = mItems[index].stop;
				mItems.RemoveAt(index);
			}
			if ((index > 0) && (mItems[index - 1].stop == start))
				mItems[index - 1].stop = stop;
			else
				mItems.Insert(index, (start, stop));
		}

		/// The index of the first interval that ends after the offset.
		public int Find(int64 offset)
		{
			int index = 0;
			while ((index < mItems.Count) && (mItems[index].stop <= offset))
				index++;
			return index;
		}

		/// Whether the interval can't be added: it reaches into the next one, or it is after another one.
		public bool IsBlocked(int64 start, int64 stop)
		{
			let index = Find(start);
			return ((index < mItems.Count) && (mItems[index].start < stop)) || ((index > 0) && (mItems[index - 1].stop <= start));
		}
	}

	/// What matters of a memory access to know whether it can be reordered.
	struct MemUseCharacteristics
	{
		public bool mIsVolatile;
		public bool mIsAtomic;
		public SDValue mBasePtr;
		public int64 mOffset;
		public LocationSize mNumBytes;
		public MachineMemOperand mMMO;

		public this(bool isVolatile, bool isAtomic, SDValue basePtr, int64 offset, LocationSize numBytes, MachineMemOperand mmo)
		{
			mIsVolatile = isVolatile;
			mIsAtomic = isAtomic;
			mBasePtr = basePtr;
			mOffset = offset;
			mNumBytes = numBytes;
			mMMO = mmo;
		}
	}

	/// Return true if there is any possibility that the two addresses overlap.
	bool MayAlias(SDNode op0, SDNode op1)
	{
		MemUseCharacteristics GetCharacteristics(SDNode n)
		{
			if (let lsn = n as LSBaseSDNode)
			{
				int64 offset = 0;
				if (let c = lsn.Offset.mNode as ConstantSDNode)
					offset = (lsn.AddressingMode == MemIndexedMode.PreInc) ? c.SExtValue : ((lsn.AddressingMode == MemIndexedMode.PreDec) ? (-1 * c.SExtValue) : 0);
				let size = lsn.mMemoryVT.StoreSize;
				return .(lsn.IsVolatile, lsn.IsAtomic, lsn.BasePtr, offset, LocationSize.Precise((uint64)size), lsn.mMMO);
			}
			if (let ln = n as LifetimeSDNode)
			{
				let mfi = mDAG.mMF.mFrame;
				return .(false, false, ln[1], 0, LocationSize.Precise((uint64)mfi[ln.FrameIndex].mSize), null);
			}
			// Default.
			return .(false, false, SDValue(), 0, LocationSize.BeforeOrAfterPointer, null);
		}
		let muc0 = GetCharacteristics(op0);
		let muc1 = GetCharacteristics(op1);
		// If they are to the same address, then they must be aliases.
		if ((muc0.mBasePtr.mNode != null) && (muc0.mBasePtr == muc1.mBasePtr) && (muc0.mOffset == muc1.mOffset))
			return true;
		// If they are both volatile then they cannot be reordered.
		if (muc0.mIsVolatile && muc1.mIsVolatile)
			return true;
		// Be conservative about atomics for the moment
		// TODO: This is way overconservative for unordered atomics (see D66309)
		if (muc0.mIsAtomic && muc1.mIsAtomic)
			return true;
		if ((muc0.mMMO != null) && (muc1.mMMO != null))
		{
			if ((muc0.mMMO.IsInvariant && muc1.mMMO.IsStore) || (muc1.mMMO.IsInvariant && muc0.mMMO.IsStore))
				return false;
		}
		// If NumBytes is scalable and offset is not 0, conservatively return may
		// alias
		if ((muc0.mNumBytes.HasValue && muc0.mNumBytes.IsScalable && (muc0.mOffset != 0)) || (muc1.mNumBytes.HasValue && muc1.mNumBytes.IsScalable &&
			(muc1.mOffset != 0)))
			return true;
		// Try to prove that there is aliasing, or that there is no aliasing. Either
		// way, we can return now. If nothing can be proved, proceed with more tests.
		let isAlias = BaseIndexOffset.ComputeAliasing(op0, muc0.mNumBytes, op1, muc1.mNumBytes, mDAG);
		if (isAlias.HasValue)
			return isAlias.Value;
		// The following all rely on MMO0 and MMO1 being valid. Fail conservatively if
		// either are not known.
		if ((muc0.mMMO == null) || (muc1.mMMO == null))
			return true;
		// If one operation reads from invariant memory, and the other may store, they
		// cannot alias. These should really be checking the equivalent of mayWrite,
		// but it only matters for memory nodes other than load /store.
		if ((muc0.mMMO.IsInvariant && muc1.mMMO.IsStore) || (muc1.mMMO.IsInvariant && muc0.mMMO.IsStore))
			return false;
		// If we know required SrcValue1 and SrcValue2 have relatively large
		// alignment compared to the size and offset of the access, we may be able
		// to prove they do not alias. This check is conservative for now to catch
		// cases created by splitting vector types, it only works when the offsets are
		// multiples of the size of the data.
		let srcValOffset0 = muc0.mMMO.Offset;
		let srcValOffset1 = muc1.mMMO.Offset;
		let origAlignment0 = muc0.mMMO.mBaseAlign;
		let origAlignment1 = muc1.mMMO.mBaseAlign;
		let size0 = muc0.mNumBytes;
		let size1 = muc1.mNumBytes;
		if ((origAlignment0 == origAlignment1) && (srcValOffset0 != srcValOffset1) && size0.HasValue && size1.HasValue && !size0.IsScalable &&
			!size1.IsScalable && (size0 == size1) && (origAlignment0 > size0.Value) && ((srcValOffset0 % (int64)size0.Value) == 0) && ((srcValOffset1 % (int64)size1.Value) == 0))
		{
			int64 offAlign0 = (int64)((uint64)srcValOffset0 % origAlignment0);
			int64 offAlign1 = (int64)((uint64)srcValOffset1 % origAlignment1);
			// There is no overlap between these relatively aligned accesses of
			// similar size. Return no alias.
			if (((offAlign0 + (int64)size0.Value) <= offAlign1) || ((offAlign1 + (int64)size1.Value) <= offAlign0))
				return false;
		}
		// All the subtargets of x86 use alias analysis in the code generator.
		if ((mAA != null) && (muc0.mMMO.Value != null) && (muc1.mMMO.Value != null) && size0.HasValue && size1.HasValue &&
			(!size0.IsScalable || (srcValOffset0 == 0)) && (!size1.IsScalable || (srcValOffset1 == 0)))
		{
			// Use alias analysis information.
			let minOffset = Math.Min(srcValOffset0, srcValOffset1);
			int64 overlap0 = ((int64)size0.Value + srcValOffset0) - minOffset;
			int64 overlap1 = ((int64)size1.Value + srcValOffset1) - minOffset;
			let loc0 = size0.IsScalable ? size0 : LocationSize.Precise((uint64)overlap0);
			let loc1 = size1.IsScalable ? size1 : LocationSize.Precise((uint64)overlap1);
			if (mAA.IsNoAlias(MemoryLocation(muc0.mMMO.Value, loc0, muc0.mMMO.mAAInfo), MemoryLocation(muc1.mMMO.Value, loc1, muc1.mMMO.mAAInfo)))
				return false;
		}
		// Otherwise we have to assume they alias.
		return true;
	}

	/// Walk up chain skipping non-aliasing memory nodes,
	/// looking for aliasing nodes and adding them to the Aliases vector.
	void GatherAllAliases(SDNode n, SDValue originalChain, List<SDValue> aliases)
	{
		let chains = scope List<SDValue>();
		// List of chains to visit.
		let visited = scope HashSet<SDNode>();
		// Visited node set.
		// Get alias information for node.
		// TODO: relax aliasing for unordered atomics (see D66309)
		let isLoad = (n is LoadSDNode) && ((LoadSDNode)n).IsSimple;
		// Starting off.
		chains.Add(originalChain);
		int depth = 0;
		// Attempt to improve chain by a single step
		bool ImproveChain(ref SDValue c)
		{
			switch (c.Opcode)
			{
			case ISD.EntryToken:
				c = default;
				return true;
			case ISD.LOAD, ISD.STORE:
				// Get alias information for C.
				// TODO: Relax aliasing for unordered atomics (see D66309)
				let isOpLoad = (c.mNode is LoadSDNode) && ((LSBaseSDNode)c.mNode).IsSimple;
				if ((isLoad && isOpLoad) || !MayAlias(n, c.mNode))
				{
					// Look further up the chain.
					c = c[0];
					return true;
				}
				// Alias, so stop here.
				return false;
			case ISD.CopyFromReg:
				c = c[0];
				return true;
			case ISD.LIFETIME_START, ISD.LIFETIME_END:
				// We can forward past any lifetime start/end that can be proven not to
				// alias the memory access.
				if (!MayAlias(n, c.mNode))
				{
					// Look further up the chain.
					c = c[0];
					return true;
				}
				return false;
			default:
				return false;
			}
		}
		// Look at each chain and determine if it is an alias.  If so, add it to the
		// aliases list.  If not, then continue up the chain looking for the next
		// candidate.
		while (!chains.IsEmpty)
		{
			var chain = chains.PopBack();
			// Don't bother if we've seen Chain before.
			if (!visited.Add(chain.mNode))
				continue;
			// For TokenFactor nodes, look at each operand and only continue up the
			// chain until we reach the depth limit.
			// FIXME: The depth check could be made to return the last non-aliasing
			// chain we found before we hit a tokenfactor rather than the original
			// chain.
			if (depth > mTLI.mGatherAllAliasesMaxDepth)
			{
				aliases.Clear();
				aliases.Add(originalChain);
				return;
			}
			if (chain.Opcode == ISD.TokenFactor)
			{
				// We have to check each of the operands of the token factor for "small"
				// token factors, so we queue them up.  Adding the operands to the queue
				// (stack) in reverse order maintains the original order and increases the
				// likelihood that getNode will find a matching token factor (CSE.)
				if (chain.NumOperands > 16)
				{
					aliases.Add(chain);
					continue;
				}
				for (var n = chain.NumOperands; n != 0; )
					chains.Add(chain[--n]);
				depth++;
				continue;
			}
			// Everything else
			if (ImproveChain(ref chain))
			{
				// Updated Chain Found, Consider new chain if one exists.
				if (chain.mNode != null)
					chains.Add(chain);
				depth++;
				continue;
			}
			// No Improved Chain Possible, treat as Alias.
			aliases.Add(chain);
		}
	}

	/// Walk up chain skipping non-aliasing memory nodes, looking for a better chain
	/// (aliasing node.)
	SDValue FindBetterChain(SDNode n, SDValue oldChain)
	{
		if (mOptLevel == CodeGenOptLevel.None)
			return oldChain;
		// Ops for replacing token factor.
		let aliases = scope List<SDValue>();
		// Accumulate all the aliases to this node.
		GatherAllAliases(n, oldChain, aliases);
		// If no operands then chain to entry token.
		if (aliases.IsEmpty)
			return mDAG.EntryNode;
		// If a single operand then chain to it.  We don't need to revisit it.
		if (aliases.Count == 1)
			return aliases[0];
		// Construct a custom tailored token factor.
		return mDAG.GetTokenFactor(n, aliases);
	}

	/// This function tries to collect a bunch of potentially interesting
	/// nodes to improve the chains of, all at once. This might seem
	/// redundant, as this function gets called when visiting every store
	/// node, so why not let the work be done on each store as it's visited?
	/// I believe this is mainly important because mergeConsecutiveStores
	/// is unable to deal with merging stores of different sizes, so unless
	/// we improve the chains of all the potential candidates up-front
	/// before running mergeConsecutiveStores, it might only see some of
	/// the nodes that will eventually be candidates, and then not be able
	/// to go from a partially-merged state to the desired final
	/// fully-merged state.
	bool ParallelizeChainedStores(StoreSDNode st)
	{
		let chainedStores = scope List<StoreSDNode>();
		var stChain = st;
		// Intervals records which offsets from BaseIndex have been covered. In
		// the common case, every store writes to the immediately previous address
		// space and thus merged with the previous interval at insertion time.
		let intervals = scope OffsetIntervals();
		// This holds the base pointer, index, and the offset in bytes from the base
		// pointer.
		let basePtr = BaseIndexOffset.Match(st, mDAG);
		// We must have a base and an offset.
		if (basePtr.mBase.mNode == null)
			return false;
		// Do not handle stores to undef base pointers.
		if (basePtr.mBase.IsUndef)
			return false;
		// Do not handle stores to opaque types
		if (st.mMemoryVT.IsZeroSized)
			return false;
		// BaseIndexOffset assumes that offsets are fixed-size, which
		// is not valid for scalable vectors where the offsets are
		// scaled by `vscale`, so bail out early.
		if (st.mMemoryVT.IsScalableVector)
			return false;
		// Add ST's interval.
		intervals.Add(0, (st.mMemoryVT.Bits + 7) / 8);
		while (true)
		{
			let chain = stChain.Chain.mNode as StoreSDNode;
			if (chain == null)
				break;
			if (chain.mMemoryVT.IsScalableVector)
				return false;
			// If the chain has more than one use, then we can't reorder the mem ops.
			if (!(SDValue(chain, 0).mNode.HasOneUse))
				break;
			// TODO: Relax for unordered atomics (see D66309)
			if (!chain.IsSimple || chain.IsIndexed)
				break;
			// Find the base pointer and offset for this memory node.
			let ptr = BaseIndexOffset.Match(chain, mDAG);
			// Check that the base pointer is the same as the original one.
			int64 offset = 0;
			if (!basePtr.EqualBaseIndex(ptr, mDAG, out offset))
				break;
			int64 length = (chain.mMemoryVT.Bits + 7) / 8;
			// Make sure we don't overlap with other intervals by checking the ones to
			// the left or right before inserting.
			if (intervals.IsBlocked(offset, offset + length))
				break;
			intervals.Add(offset, offset + length);
			chainedStores.Add(chain);
			stChain = chain;
		}
		// If we didn't find a chained store, exit.
		if (chainedStores.IsEmpty)
			return false;
		// Improve all chained stores (St and ChainedStores members) starting from
		// where the store chain ended and return single TokenFactor.
		let newChain = stChain.Chain;
		let tfOps = scope List<SDValue>();
		for (var i = chainedStores.Count; i != 0; )
		{
			var s = chainedStores[--i];
			let betterChain = FindBetterChain(s, newChain);
			s = (StoreSDNode)mDAG.UpdateNodeOperands(s, betterChain, s[1], s[2], s[3]);
			tfOps.Add(SDValue(s, 0));
			chainedStores[i] = s;
		}
		// Improve St's chain. Use a new node to avoid creating a loop from CombineTo.
		let betterChain = FindBetterChain(st, newChain);
		SDValue newST = default;
		if (st.IsTruncatingStore)
			newST = mDAG.GetTruncStore(betterChain, st, st.Val, st.BasePtr, st.mMemoryVT, st.mMMO);
		else
			newST = mDAG.GetStore(betterChain, st, st.Val, st.BasePtr, st.mMMO);
		tfOps.Add(newST);
		// If we improved every element of TFOps, then we've lost the dependence on
		// NewChain to successors of St and we need to add it back to TFOps. Do so at
		// the beginning to keep relative order consistent with FindBetterChains.
		bool HasImprovedChain(SDValue st) => st.mNode[0] != newChain;
		let addNewChain = Algorithms.AllOf(tfOps, scope => HasImprovedChain);
		if (addNewChain)
			tfOps.AddRange(tfOps);
		let tf = mDAG.GetTokenFactor(stChain, tfOps);
		CombineTo(st, tf);
		// Add TF and its operands to the worklist.
		AddToWorklist(tf.mNode);
		for (let op in tf.mNode.Operands)
			AddToWorklist(op.mNode);
		AddToWorklist(stChain);
		return true;
	}

	bool FindBetterNeighborChains(StoreSDNode st)
	{
		if (mOptLevel == CodeGenOptLevel.None)
			return false;
		let basePtr = BaseIndexOffset.Match(st, mDAG);
		// We must have a base and an offset.
		if (basePtr.mBase.mNode == null)
			return false;
		// Do not handle stores to undef base pointers.
		if (basePtr.mBase.IsUndef)
			return false;
		// Directly improve a chain of disjoint stores starting at St.
		if (ParallelizeChainedStores(st))
			return true;
		// Improve St's Chain..
		let betterChain = FindBetterChain(st, st.Chain);
		if (st.Chain != betterChain)
		{
			ReplaceStoreChain(st, betterChain);
			return true;
		}
		return false;
	}

}

extension SelectionDAG
{
	/// Simplifies the graph. The level says what has been legalized; alias analysis can be null.
	public void Combine(CombineLevel level, AAResults aa, CodeGenOptLevel optLevel) => scope DAGCombiner(this, aa, optLevel).Run(level);
}
