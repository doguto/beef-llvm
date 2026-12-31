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
	SDValue GetMergeStoreChains(List<MemOpLink> storeNodes, int numStores)
	{
		let chains = scope List<SDValue>();
		let visited = scope HashSet<SDNode>();
		SDLoc storeDL = storeNodes[0].mMemNode;
		for (int i = 0; i < numStores; i++)
			visited.Add(storeNodes[i].mMemNode);
		// don't include nodes that are children or repeated nodes.
		for (int i = 0; i < numStores; i++)
		{
			if (visited.Add(storeNodes[i].mMemNode.Chain.mNode))
				chains.Add(storeNodes[i].mMemNode.Chain);
		}
		return mDAG.GetTokenFactor(storeDL, chains);
	}

	bool HasSameUnderlyingObj(Span<MemOpLink> storeNodes)
	{
		Value underlyingObj = null;
		for (let memOp in storeNodes)
		{
			let mmo = memOp.mMemNode.mMMO;
			// Pseudo value like stack frame has its own frame index and size, should
			// not use the first store's frame index for other frames.
			if (mmo.PseudoValue != null)
				return false;
			if (mmo.Value == null)
				return false;
			let obj = ValueTracking.GetUnderlyingObject(mmo.Value);
			if ((underlyingObj != null) && (underlyingObj != obj))
				return false;
			if (underlyingObj == null)
				underlyingObj = obj;
		}
		return true;
	}

	bool MergeStoresOfConstantsOrVecElts(List<MemOpLink> storeNodes, EVT memVT, int numStores, bool isConstantSrc, bool useVector, bool useTrunc)
	{
		// Make sure we have something to merge.
		if (numStores < 2)
			return false;
		// The latest Node in the DAG.
		SDLoc loc = storeNodes[0].mMemNode;
		let elementSizeBits = memVT.StoreSizeInBits;
		int sizeInBits = numStores * elementSizeBits;
		int numMemElts = memVT.IsVector ? memVT.Count : 1;
		MachineMemOperand.Flags? flags = null;
		AAMDNodes aaInfo = default;
		for (int i = 0; i != numStores; i++)
		{
			let st = (StoreSDNode)storeNodes[i].mMemNode;
			if (!flags.HasValue)
			{
				flags = st.mMMO.mFlags;
				aaInfo = st.AAInfo;
				continue;
			}
			// Skip merging if there's an inconsistent flag.
			if (flags != st.mMMO.mFlags)
				return false;
			// Concatenate AA metadata.
			aaInfo = aaInfo.Concat(st.AAInfo);
		}
		EVT storeTy = default;
		if (useVector)
		{
			int elts = numStores * numMemElts;
			// Get the type for the merged vector store.
			storeTy = EVT.Vector(memVT.Scalar, elts, memVT.IsScalableVector);
		}
		else
			storeTy = EVT.Integer(sizeInBits);
		SDValue storedVal = default;
		if (useVector)
		{
			if (isConstantSrc)
			{
				let buildVector = scope List<SDValue>();
				for (int i = 0; i != numStores; i++)
				{
					let st = (StoreSDNode)storeNodes[i].mMemNode;
					var val = st.Val;
					// If constant is of the wrong type, convert it now.  This comes up
					// when one of our stores was truncating.
					if (memVT != val.Type)
					{
						val = SDPattern.PeekThroughBitcasts(val);
						// Deal with constants of wrong size.
						if (elementSizeBits != val.Bits)
						{
							let c = val.mNode as ConstantSDNode;
							if (c == null)
								return false;
							let intMemVT = EVT.Integer(memVT.Bits);
							val = mDAG.GetConstant(c.APIntValue.ZExtOrTrunc(val.Bits).ZExtOrTrunc(elementSizeBits), c, intMemVT);
						}
						// Make sure correctly size type is the correct type.
						val = mDAG.GetBitcast(memVT, val);
					}
					buildVector.Add(val);
				}
				storedVal = mDAG.GetNode(memVT.IsVector ? ISD.CONCAT_VECTORS : ISD.BUILD_VECTOR, loc, storeTy, buildVector);
			}
			else
			{
				let ops = scope List<SDValue>();
				for (int i = 0; i < numStores; i++)
				{
					let st = (StoreSDNode)storeNodes[i].mMemNode;
					var val = SDPattern.PeekThroughBitcasts(st.Val);
					// All operands of BUILD_VECTOR / CONCAT_VECTOR must be of
					// type MemVT. If the underlying value is not the correct
					// type, but it is an extraction of an appropriate vector we
					// can recast Val to be of the correct type. This may require
					// converting between EXTRACT_VECTOR_ELT and
					// EXTRACT_SUBVECTOR.
					if ((memVT != val.Type) && ((val.Opcode == ISD.EXTRACT_VECTOR_ELT) || (val.Opcode == ISD.EXTRACT_SUBVECTOR)))
					{
						let memVTScalarTy = memVT.Scalar;
						// We may need to add a bitcast here to get types to line up.
						if (memVTScalarTy != val.Type.Scalar)
							val = mDAG.GetBitcast(memVT, val);
						else if (memVT.IsVector && (val.Opcode == ISD.EXTRACT_VECTOR_ELT))
							val = mDAG.GetNode(ISD.BUILD_VECTOR, loc, memVT, val);
						else
						{
							int32 opC = memVT.IsVector ? ISD.EXTRACT_SUBVECTOR : ISD.EXTRACT_VECTOR_ELT;
							let vec = val[0];
							let idx = val[1];
							val = mDAG.GetNode(opC, val, memVT, vec, idx);
						}
					}
					ops.Add(val);
				}
				// Build the extracted vector elements back into a vector.
				storedVal = mDAG.GetNode(memVT.IsVector ? ISD.CONCAT_VECTORS : ISD.BUILD_VECTOR, loc, storeTy, ops);
			}
		}
		else
		{
			// We should always use a vector store when merging extracted vector
			// elements, so this path implies a store of constants.
			var storeInt = APInt(sizeInBits, 0);
			// Construct a single integer constant which is made of the smaller
			// constant inputs.
			let isLE = !mDAG.mDataLayout.mBigEndian;
			for (int i = 0; i < numStores; i++)
			{
				int idx = isLE ? ((numStores - 1) - i) : i;
				let st = (StoreSDNode)storeNodes[idx].mMemNode;
				var val = st.Val;
				val = SDPattern.PeekThroughBitcasts(val);
				storeInt <<= elementSizeBits;
				if (let c = val.mNode as ConstantSDNode)
					storeInt |= c.APIntValue.ZExtOrTrunc(elementSizeBits).ZExtOrTrunc(sizeInBits);
				else if (let c = val.mNode as ConstantFPSDNode)
				{
					storeInt |= c.APFValue.mBits.ZExtOrTrunc(elementSizeBits).ZExtOrTrunc(sizeInBits);
					// If fp truncation is necessary give up for now.
					if (memVT.Bits != elementSizeBits)
						return false;
				}
				else if (SDPattern.IsBuildVectorOfConstants(val.mNode) || SDPattern.IsBuildVectorOfConstantFPs(val.mNode))
				{
					// Not yet handled
					return false;
				}
				else
					Runtime.FatalError("Invalid constant element type");
			}
			// Create the new Load and Store operations.
			storedVal = mDAG.GetConstant(storeInt, loc, storeTy);
		}
		let firstInChain = storeNodes[0].mMemNode;
		let newChain = GetMergeStoreChains(storeNodes, numStores);
		let canReusePtrInfo = HasSameUnderlyingObj(storeNodes);
		// make sure we use trunc store if it's necessary to be legal.
		// When generate the new widen store, if the first store's pointer info can
		// not be reused, discard the pointer info except the address space because
		// now the widen store can not be represented by the original pointer info
		// which is for the narrow memory object.
		SDValue newStore = default;
		if (!useTrunc)
		{
			newStore = mDAG.GetStore(newChain, loc, storedVal, firstInChain.BasePtr, canReusePtrInfo ?
				firstInChain.PointerInfo : MachinePointerInfo.Unknown(firstInChain.PointerInfo.mAddressSpace), firstInChain.Align, flags.Value, aaInfo);
		}
		else
		{
			// Must be realized as a trunc store
			let legalizedStoredValTy = mTLI.GetTypeToTransformTo(storedVal.Type);
			int legalizedStoreSize = legalizedStoredValTy.Bits;
			let c = (ConstantSDNode)storedVal.mNode;
			let extendedStoreVal = mDAG.GetConstant(c.APIntValue.ZExtOrTrunc(legalizedStoreSize), loc, legalizedStoredValTy);
			newStore = mDAG.GetTruncStore(newChain, loc, extendedStoreVal, firstInChain.BasePtr, canReusePtrInfo ?
				firstInChain.PointerInfo : MachinePointerInfo.Unknown(firstInChain.PointerInfo.mAddressSpace), storedVal.Type, firstInChain.Align, flags.Value, aaInfo);
		}
		// Replace all merged stores with the new store.
		for (int i = 0; i < numStores; i++)
			CombineTo(storeNodes[i].mMemNode, newStore);
		AddToWorklist(newChain.mNode);
		return true;
	}

	SDNode GetStoreMergeCandidates(StoreSDNode st, List<MemOpLink> storeNodes)
	{
		// This holds the base pointer, index, and the offset in bytes from the base
		// pointer. We must have a base and an offset. Do not handle stores to undef
		// base pointers.
		let basePtr = BaseIndexOffset.Match(st, mDAG);
		if ((basePtr.mBase.mNode == null) || basePtr.mBase.IsUndef)
			return null;
		var val = SDPattern.PeekThroughBitcasts(st.Val);
		let storeSrc = GetStoreSource(val);
		// Match on loadbaseptr if relevant.
		let memVT = st.mMemoryVT;
		BaseIndexOffset lBasePtr = default;
		EVT loadVT = default;
		if (storeSrc == DAGCombiner.StoreSource.Load)
		{
			let ld = (LoadSDNode)val.mNode;
			lBasePtr = BaseIndexOffset.Match(ld, mDAG);
			loadVT = ld.mMemoryVT;
			// Load and store should be the same type.
			if (memVT != loadVT)
				return null;
			// Loads must only have one use.
			if (!ld.HasNUsesOfValue(1, 0))
				return null;
			// The memory operands must not be volatile/indexed/atomic.
			// TODO: May be able to relax for unordered atomics (see D66309)
			if (!ld.IsSimple || ld.IsIndexed)
				return null;
		}
		bool CandidateMatch(StoreSDNode other, ref BaseIndexOffset ptr, ref int64 offset)
		{
			// The memory operands must not be volatile/indexed/atomic.
			// TODO: May be able to relax for unordered atomics (see D66309)
			if (!other.IsSimple || other.IsIndexed)
				return false;
			// Don't mix temporal stores with non-temporal stores.
			if (st.IsNonTemporal != other.IsNonTemporal)
				return false;
			if (!mTLI.AreTwoSDNodeTargetMMOFlagsMergeable(st, other))
				return false;
			var otherBC = SDPattern.PeekThroughBitcasts(other.Val);
			// Allow merging constants of different types as integers.
			let noTypeMatch = memVT.IsInteger ? !memVT.BitsEQ(other.mMemoryVT) : (other.mMemoryVT != memVT);
			switch (storeSrc)
			{
			case DAGCombiner.StoreSource.Load:
				if (noTypeMatch)
					return false;
				// The Load's Base Ptr must also match.
				let otherLd = otherBC.mNode as LoadSDNode;
				if (otherLd == null)
					return false;
				let lPtr = BaseIndexOffset.Match(otherLd, mDAG);
				if (loadVT != otherLd.mMemoryVT)
					return false;
				// Loads must only have one use.
				if (!otherLd.HasNUsesOfValue(1, 0))
					return false;
				// The memory operands must not be volatile/indexed/atomic.
				// TODO: May be able to relax for unordered atomics (see D66309)
				if (!otherLd.IsSimple || otherLd.IsIndexed)
					return false;
				// Don't mix temporal loads with non-temporal loads.
				if (((LoadSDNode)val.mNode).IsNonTemporal != otherLd.IsNonTemporal)
					return false;
				if (!mTLI.AreTwoSDNodeTargetMMOFlagsMergeable(((LoadSDNode)val.mNode), otherLd))
					return false;
				if (!lBasePtr.EqualBaseIndex(lPtr, mDAG, ?))
					return false;
			case DAGCombiner.StoreSource.Constant:
				if (noTypeMatch)
					return false;
				if (GetStoreSource(otherBC) != DAGCombiner.StoreSource.Constant)
					return false;
			case DAGCombiner.StoreSource.Extract:
				if (other.IsTruncatingStore)
					return false;
				if (!memVT.BitsEQ(otherBC.Type))
					return false;
				if ((otherBC.Opcode != ISD.EXTRACT_VECTOR_ELT) && (otherBC.Opcode != ISD.EXTRACT_SUBVECTOR))
					return false;
			default:
				Runtime.FatalError("Unhandled store source for merging");
			}
			ptr = BaseIndexOffset.Match(other, mDAG);
			return basePtr.EqualBaseIndex(ptr, mDAG, out offset);
		}
		// We are looking for a root node which is an ancestor to all mergable
		// stores. We search up through a load, to our root and then down
		// through all children. For instance we will find Store{1,2,3} if
		// St is Store1, Store2. or Store3 where the root is not a load
		// which always true for nonvolatile ops. TODO: Expand
		// the search to find all valid candidates through multiple layers of loads.
		// Root
		// |-------|-------|
		// Load    Load    Store3
		// |       |
		// Store1   Store2
		// FIXME: We should be able to climb and
		// descend TokenFactors to find candidates as well.
		var rootNode = st.Chain.mNode;
		// Bail out if we already analyzed this root node and found nothing.
		if (mChainsWithoutMergeableStores.Contains(rootNode))
			return null;
		// Check if the pair of StoreNode and the RootNode already bail out many
		// times which is over the limit in dependence check.
		bool OverLimitInDependenceCheck(SDNode storeNode, SDNode rootNode)
		{
			return mStoreRootCountMap.TryGetValue(storeNode, let rootCount) && (rootCount.root == rootNode) && (rootCount.count > cStoreMergeDependenceLimit);
		}
		void TryToAddCandidate(SDUse* use)
		{
			// This must be a chain use.
			if (use.OperandNo != 0)
				return;
			if (let otherStore = use.mUser as StoreSDNode)
			{
				BaseIndexOffset ptr = default;
				int64 ptrDiff = 0;
				if (CandidateMatch(otherStore, ref ptr, ref ptrDiff) && !OverLimitInDependenceCheck(otherStore, rootNode))
					storeNodes.Add(MemOpLink(otherStore, ptrDiff));
			}
		}
		int numNodesExplored = 0;
		int maxSearchNodes = 1024;
		if (let ldn = rootNode as LoadSDNode)
		{
			rootNode = ldn.Chain.mNode;
			// Bail out if we already analyzed this root node and found nothing.
			if (mChainsWithoutMergeableStores.Contains(rootNode))
				return null;
			for (let i in rootNode.Uses)
			{
				if (numNodesExplored++ >= maxSearchNodes)
					break;
				let user = i.mUser;
				if ((i.OperandNo == 0) && (user is LoadSDNode))
				{
					// walk down chain
					for (let u2 in user.Uses)
						TryToAddCandidate(u2);
				}
				// Check stores that depend on the root (e.g. Store 3 in the chart above).
				if ((i.OperandNo == 0) && (user is StoreSDNode))
					TryToAddCandidate(i);
			}
		}
		else
		{
			for (let i in rootNode.Uses)
			{
				if (numNodesExplored++ >= maxSearchNodes)
					break;
				TryToAddCandidate(i);
			}
		}
		return rootNode;
	}

	/// We need to check that merging these stores does not cause a loop in the
	/// DAG. Any store candidate may depend on another candidate indirectly through
	/// its operands. Check in parallel by searching up from operands of candidates.
	bool CheckMergeStoreCandidatesForDependencies(List<MemOpLink> storeNodes, int numStores, SDNode rootNode)
	{
		// FIXME: We should be able to truncate a full search of
		// predecessors by doing a BFS and keeping tabs the originating
		// stores from which worklist nodes come from in a similar way to
		// TokenFactor simplfication.
		let visited = scope HashSet<SDNode>();
		let worklist = scope List<SDNode>();
		// RootNode is a predecessor to all candidates so we need not search
		// past it. Add RootNode (peeking through TokenFactors). Do not count
		// these towards size check.
		worklist.Add(rootNode);
		while (!worklist.IsEmpty)
		{
			let n = worklist.PopBack();
			if (!visited.Add(n))
				continue;
			// Already present in Visited.
			if (n.mOpcode == ISD.TokenFactor)
			{
				for (let op in n.Operands)
					worklist.Add(op.mNode);
			}
		}
		// Don't count pruning nodes towards max.
		int max = 1024 + visited.Count;
		// Search Ops of store candidates.
		for (int i = 0; i < numStores; i++)
		{
			let n = storeNodes[i].mMemNode;
			// Of the 4 Store Operands:
			//   * Chain (Op 0) -> We have already considered these
			//                     in candidate selection, but only by following the
			//                     chain dependencies. We could still have a chain
			//                     dependency to a load, that has a non-chain dep to
			//                     another load, that depends on a store, etc. So it is
			//                     possible to have dependencies that consist of a mix
			//                     of chain and non-chain deps, and we need to include
			//                     chain operands in the analysis here..
			//   * Value (Op 1) -> Cycles may happen (e.g. through load chains)
			//   * Address (Op 2) -> Merged addresses may only vary by a fixed constant,
			//                       but aren't necessarily fromt the same base node, so
			//                       cycles possible (e.g. via indexed store).
			//   * (Op 3) -> Represents the pre or post-indexing offset (or undef for
			//               non-indexed stores). Not constant on all targets (e.g. ARM)
			//               and so can participate in a cycle.
			for (let op in n.Operands)
				worklist.Add(op.mNode);
		}
		// Search through DAG. We can stop early if we find a store node.
		for (int i = 0; i < numStores; i++)
		{
			if (SDNode.HasPredecessorHelper(storeNodes[i].mMemNode, visited, worklist, max))
			{
				// If the searching bail out, record the StoreNode and RootNode in the
				// StoreRootCountMap. If we have seen the pair many times over a limit,
				// we won't add the StoreNode into StoreNodes set again.
				if (visited.Count >= max)
				{
					let store = storeNodes[i].mMemNode;
					var count = 1;
					if (mStoreRootCountMap.TryGetValue(store, let rootCount) && (rootCount.root == rootNode))
						count += rootCount.count;
					mStoreRootCountMap[store] = (rootNode, count);
				}
				return false;
			}
		}
		return true;
	}

	bool HasCallInLdStChain(StoreSDNode st, LoadSDNode ld)
	{
		let visited = scope HashSet<SDNode>();
		let worklist = scope List<(SDNode, bool)>();
		worklist.Add((st.Chain.mNode, false));
		while (!worklist.IsEmpty)
		{
			let (node, foundCall) = worklist.PopBack();
			if (!visited.Add(node) || (node.NumOperands == 0))
				continue;
			switch (node.mOpcode)
			{
			case ISD.CALLSEQ_END:
				worklist.Add((node[0].mNode, true));
			case ISD.TokenFactor:
				for (let op in node.Operands)
					worklist.Add((op.mNode, foundCall));
			case ISD.LOAD:
				if (node == ld)
					return foundCall;
				fallthrough;
			default:
				worklist.Add((node[0].mNode, foundCall));
			}
		}
		return false;
	}

	int GetConsecutiveStores(List<MemOpLink> storeNodes, int64 elementSizeBytes)
	{
		while (true)
		{
			// Find a store past the width of the first store.
			int startIdx = 0;
			while (((startIdx + 1) < storeNodes.Count) && ((storeNodes[startIdx].mOffsetFromBase + elementSizeBytes) != storeNodes[startIdx + 1].mOffsetFromBase))
				startIdx++;
			// Bail if we don't have enough candidates to merge.
			if ((startIdx + 1) >= storeNodes.Count)
				return 0;
			// Trim stores that overlapped with the first store.
			if (startIdx != 0)
				storeNodes.RemoveRange(0, startIdx);
			// Scan the memory operations on the chain and find the first
			// non-consecutive store memory address.
			int numConsecutiveStores = 1;
			let startAddress = storeNodes[0].mOffsetFromBase;
			// Check that the addresses are consecutive starting from the second
			// element in the list of stores.
			let e = storeNodes.Count;
			for (int i = 1; i < e; i++)
			{
				let currAddress = storeNodes[i].mOffsetFromBase;
				if ((currAddress - startAddress) != (elementSizeBytes * i))
					break;
				numConsecutiveStores = i + 1;
			}
			if (numConsecutiveStores > 1)
				return numConsecutiveStores;
			// There are no consecutive stores at the start of the list.
			// Remove the first store and try again.
			storeNodes.RemoveRange(0, 1);
		}
	}

	bool TryStoreMergeOfConstants(List<MemOpLink> storeNodes, int numConsecutiveStores, EVT memVT, SDNode rootNode, bool allowVectors)
	{
		var numConsecutiveStores;
		let context = mDAG.mContext;
		let loc = mDAG.mDataLayout;
		int64 elementSizeBytes = memVT.StoreSize;
		int numMemElts = memVT.IsVector ? memVT.Count : 1;
		var madeChange = false;
		// Store the constants into memory as one consecutive store.
		while (numConsecutiveStores >= 2)
		{
			let firstInChain = storeNodes[0].mMemNode;
			let firstStoreAS = firstInChain.AddressSpace;
			let firstStoreAlign = firstInChain.Align;
			int lastLegalType = 1;
			int lastLegalVectorType = 1;
			var lastIntegerTrunc = false;
			var nonZero = false;
			var firstZeroAfterNonZero = numConsecutiveStores;
			for (int i = 0; i < numConsecutiveStores; i++)
			{
				let st = (StoreSDNode)storeNodes[i].mMemNode;
				var storedVal = st.Val;
				var isElementZero = false;
				if (let c = storedVal.mNode as ConstantSDNode)
					isElementZero = c.IsZero;
				else if (let c = storedVal.mNode as ConstantFPSDNode)
					isElementZero = c.mValue.IsNullValue;
				else if (SDPattern.IsBuildVectorAllZeros(storedVal.mNode))
					isElementZero = true;
				if (isElementZero)
				{
					if (nonZero && (firstZeroAfterNonZero == numConsecutiveStores))
						firstZeroAfterNonZero = i;
				}
				nonZero |= !isElementZero;
				// Find a legal type for the constant store.
				int sizeInBits = ((i + 1) * elementSizeBytes) * 8;
				let storeTy = EVT.Integer(sizeInBits);
				int isFast;
				// Break early when size is too large to be legal.
				if (storeTy.Bits > mMaximumLegalStoreInBits)
					break;
				if (mTLI.IsTypeLegal(storeTy) && mTLI.CanMergeStoresTo(firstStoreAS, storeTy, mDAG.mMF) &&
					mTLI.AllowsMemoryAccess(context, loc, storeTy, firstInChain.mMMO, out isFast) && (isFast != 0))
				{
					lastIntegerTrunc = false;
					lastLegalType = i + 1;
					// Or check whether a truncstore is legal.
				}
				else if (mTLI.GetTypeAction(storeTy) == .PromoteInteger)
				{
					let legalizedStoredValTy = mTLI.GetTypeToTransformTo(storedVal.Type);
					if (mTLI.IsTruncStoreLegal(legalizedStoredValTy, storeTy) && mTLI.CanMergeStoresTo(firstStoreAS, legalizedStoredValTy, mDAG.mMF) &&
						mTLI.AllowsMemoryAccess(context, loc, storeTy, firstInChain.mMMO, out isFast) && (isFast != 0))
					{
						lastIntegerTrunc = true;
						lastLegalType = i + 1;
					}
				}
				// We only use vectors if the target allows it and the function is not
				// marked with the noimplicitfloat attribute.
				if (mTLI.StoreOfVectorConstantIsCheap(!nonZero, memVT, i + 1, firstStoreAS) && allowVectors)
				{
					// Find a legal type for the vector store.
					int elts = (i + 1) * numMemElts;
					let ty = EVT.Vector(memVT.Scalar, elts, memVT.IsScalableVector);
					if (mTLI.IsTypeLegal(ty) && mTLI.IsTypeLegal(memVT) && mTLI.CanMergeStoresTo(firstStoreAS, ty, mDAG.mMF) &&
						mTLI.AllowsMemoryAccess(context, loc, ty, firstInChain.mMMO, out isFast) && (isFast != 0))
						lastLegalVectorType = i + 1;
				}
			}
			let useVector = (lastLegalVectorType > lastLegalType) && allowVectors;
			int numElem = useVector ? lastLegalVectorType : lastLegalType;
			let useTrunc = lastIntegerTrunc && !useVector;
			// Check if we found a legal integer type that creates a meaningful
			// merge.
			if (numElem < 2)
			{
				// We know that candidate stores are in order and of correct
				// shape. While there is no mergeable sequence from the
				// beginning one may start later in the sequence. The only
				// reason a merge of size N could have failed where another of
				// the same size would not have, is if the alignment has
				// improved or we've dropped a non-zero value. Drop as many
				// candidates as we can here.
				int numSkip = 1;
				while ((numSkip < numConsecutiveStores) && (numSkip < firstZeroAfterNonZero) && (storeNodes[numSkip].mMemNode.Align <= firstStoreAlign))
					numSkip++;
				storeNodes.RemoveRange(0, numSkip);
				numConsecutiveStores -= numSkip;
				continue;
			}
			// Check that we can merge these candidates without causing a cycle.
			if (!CheckMergeStoreCandidatesForDependencies(storeNodes, numElem, rootNode))
			{
				storeNodes.RemoveRange(0, numElem);
				numConsecutiveStores -= numElem;
				continue;
			}
			madeChange |= MergeStoresOfConstantsOrVecElts(storeNodes, memVT, numElem, true, useVector, useTrunc);
			// Remove merged stores for next iteration.
			storeNodes.RemoveRange(0, numElem);
			numConsecutiveStores -= numElem;
		}
		return madeChange;
	}

	bool TryStoreMergeOfExtracts(List<MemOpLink> storeNodes, int numConsecutiveStores, EVT memVT, SDNode rootNode)
	{
		var numConsecutiveStores;
		let context = mDAG.mContext;
		let loc = mDAG.mDataLayout;
		int numMemElts = memVT.IsVector ? memVT.Count : 1;
		var madeChange = false;
		// Loop on Consecutive Stores on success.
		while (numConsecutiveStores >= 2)
		{
			let firstInChain = storeNodes[0].mMemNode;
			let firstStoreAS = firstInChain.AddressSpace;
			let firstStoreAlign = firstInChain.Align;
			int numStoresToMerge = 1;
			for (int i = 0; i < numConsecutiveStores; i++)
			{
				// Find a legal type for the vector store.
				int elts = (i + 1) * numMemElts;
				let ty = EVT.Vector(memVT.Scalar, elts, memVT.IsScalableVector);
				int isFast;
				// Break early when size is too large to be legal.
				if (ty.Bits > mMaximumLegalStoreInBits)
					break;
				if (mTLI.IsTypeLegal(ty) && mTLI.CanMergeStoresTo(firstStoreAS, ty, mDAG.mMF) &&
					mTLI.AllowsMemoryAccess(context, loc, ty, firstInChain.mMMO, out isFast) && (isFast != 0))
					numStoresToMerge = i + 1;
			}
			// Check if we found a legal integer type creating a meaningful
			// merge.
			if (numStoresToMerge < 2)
			{
				// We know that candidate stores are in order and of correct
				// shape. While there is no mergeable sequence from the
				// beginning one may start later in the sequence. The only
				// reason a merge of size N could have failed where another of
				// the same size would not have, is if the alignment has
				// improved. Drop as many candidates as we can here.
				int numSkip = 1;
				while ((numSkip < numConsecutiveStores) && (storeNodes[numSkip].mMemNode.Align <= firstStoreAlign))
					numSkip++;
				storeNodes.RemoveRange(0, numSkip);
				numConsecutiveStores -= numSkip;
				continue;
			}
			// Check that we can merge these candidates without causing a cycle.
			if (!CheckMergeStoreCandidatesForDependencies(storeNodes, numStoresToMerge, rootNode))
			{
				storeNodes.RemoveRange(0, numStoresToMerge);
				numConsecutiveStores -= numStoresToMerge;
				continue;
			}
			madeChange |= MergeStoresOfConstantsOrVecElts(storeNodes, memVT, numStoresToMerge, false, true, false);
			storeNodes.RemoveRange(0, numStoresToMerge);
			numConsecutiveStores -= numStoresToMerge;
		}
		return madeChange;
	}

	bool TryStoreMergeOfLoads(List<MemOpLink> storeNodes, int numConsecutiveStores, EVT memVT, SDNode rootNode, bool allowVectors, bool isNonTemporalStore,
		bool isNonTemporalLoad)
	{
		var numConsecutiveStores;
		let context = mDAG.mContext;
		let loc = mDAG.mDataLayout;
		int64 elementSizeBytes = memVT.StoreSize;
		int numMemElts = memVT.IsVector ? memVT.Count : 1;
		var madeChange = false;
		// Look for load nodes which are used by the stored values.
		let loadNodes = scope List<MemOpLink>();
		// Find acceptable loads. Loads need to have the same chain (token factor),
		// must not be zext, volatile, indexed, and they must be consecutive.
		BaseIndexOffset ldBasePtr = default;
		for (int i = 0; i < numConsecutiveStores; i++)
		{
			let st = (StoreSDNode)storeNodes[i].mMemNode;
			var val = SDPattern.PeekThroughBitcasts(st.Val);
			let ld = (LoadSDNode)val.mNode;
			let ldPtr = BaseIndexOffset.Match(ld, mDAG);
			// If this is not the first ptr that we check.
			int64 ldOffset = 0;
			if (ldBasePtr.mBase.mNode != null)
			{
				// The base ptr must be the same.
				if (!ldBasePtr.EqualBaseIndex(ldPtr, mDAG, out ldOffset))
					break;
			}
			else
			{
				// Check that all other base pointers are the same as this one.
				ldBasePtr = ldPtr;
			}
			// We found a potential memory operand to merge.
			loadNodes.Add(MemOpLink(ld, ldOffset));
		}
		while ((numConsecutiveStores >= 2) && (loadNodes.Count >= 2))
		{
			uint64 requiredAlignment = 0;
			var needRotate = false;
			if (loadNodes.Count == 2)
			{
				// If we have load/store pair instructions and we only have two values,
				// don't bother merging.
				if (mTLI.HasPairedLoad(memVT, ref requiredAlignment) && (storeNodes[0].mMemNode.Align >= requiredAlignment))
				{
					storeNodes.RemoveRange(0, 2);
					loadNodes.RemoveRange(0, 2);
					break;
				}
				// If the loads are reversed, see if we can rotate the halves into place.
				let offset0 = loadNodes[0].mOffsetFromBase;
				let offset1 = loadNodes[1].mOffsetFromBase;
				let pairVT = EVT.Integer((elementSizeBytes * 8) * 2);
				if (((offset0 - offset1) == elementSizeBytes) && (HasOperation(ISD.ROTL, pairVT) || HasOperation(ISD.ROTR, pairVT)))
				{
					Swap!(ref loadNodes[0], ref loadNodes[1]);
					needRotate = true;
				}
			}
			let firstInChain = storeNodes[0].mMemNode;
			let firstStoreAS = firstInChain.AddressSpace;
			let firstStoreAlign = firstInChain.Align;
			let firstLoad = (LoadSDNode)loadNodes[0].mMemNode;
			// Scan the memory operations on the chain and find the first
			// non-consecutive load memory address. These variables hold the index in
			// the store node array.
			int lastConsecutiveLoad = 1;
			// This variable refers to the size and not index in the array.
			int lastLegalVectorType = 1;
			int lastLegalIntegerType = 1;
			var isDereferenceable = true;
			var doIntegerTruncate = false;
			let startAddress = loadNodes[0].mOffsetFromBase;
			let loadChain = firstLoad.Chain;
			for (int i = 1; i < loadNodes.Count; i++)
			{
				// All loads must share the same chain.
				if (loadNodes[i].mMemNode.Chain != loadChain)
					break;
				let currAddress = loadNodes[i].mOffsetFromBase;
				if ((currAddress - startAddress) != (elementSizeBytes * i))
					break;
				lastConsecutiveLoad = i;
				if (isDereferenceable && !(loadNodes[i].mMemNode.IsDereferenceable))
					isDereferenceable = false;
				// Find a legal type for the vector store.
				int elts = (i + 1) * numMemElts;
				var storeTy = EVT.Vector(memVT.Scalar, elts, memVT.IsScalableVector);
				// Break early when size is too large to be legal.
				if (storeTy.Bits > mMaximumLegalStoreInBits)
					break;
				int isFastSt = 0;
				int isFastLd = 0;
				// Don't try vector types if we need a rotate. We may still fail the
				// legality checks for the integer type, but we can't handle the rotate
				// case with vectors.
				// FIXME: We could use a shuffle in place of the rotate.
				if (!needRotate && mTLI.IsTypeLegal(storeTy) && mTLI.CanMergeStoresTo(firstStoreAS, storeTy, mDAG.mMF) &&
					mTLI.AllowsMemoryAccess(context, loc, storeTy, firstInChain.mMMO, out isFastSt) && (isFastSt != 0) &&
					mTLI.AllowsMemoryAccess(context, loc, storeTy, firstLoad.mMMO, out isFastLd) && (isFastLd != 0))
					lastLegalVectorType = i + 1;
				// Find a legal type for the integer store.
				int sizeInBits = ((i + 1) * elementSizeBytes) * 8;
				storeTy = EVT.Integer(sizeInBits);
				if (mTLI.IsTypeLegal(storeTy) && mTLI.CanMergeStoresTo(firstStoreAS, storeTy, mDAG.mMF) &&
					mTLI.AllowsMemoryAccess(context, loc, storeTy, firstInChain.mMMO, out isFastSt) && (isFastSt != 0) &&
					mTLI.AllowsMemoryAccess(context, loc, storeTy, firstLoad.mMMO, out isFastLd) && (isFastLd != 0))
				{
					lastLegalIntegerType = i + 1;
					doIntegerTruncate = false;
					// Or check whether a truncstore and extload is legal.
				}
				else if (mTLI.GetTypeAction(storeTy) == .PromoteInteger)
				{
					let legalizedStoredValTy = mTLI.GetTypeToTransformTo(storeTy);
					if (mTLI.IsTruncStoreLegal(legalizedStoredValTy, storeTy) && mTLI.CanMergeStoresTo(firstStoreAS, legalizedStoredValTy, mDAG.mMF) &&
						mTLI.IsLoadExtLegal(LoadExtType.ZExtLoad, legalizedStoredValTy, storeTy) &&
						mTLI.IsLoadExtLegal(LoadExtType.SExtLoad, legalizedStoredValTy, storeTy) &&
						mTLI.IsLoadExtLegal(LoadExtType.ExtLoad, legalizedStoredValTy, storeTy) &&
						mTLI.AllowsMemoryAccess(context, loc, storeTy, firstInChain.mMMO, out isFastSt) && (isFastSt != 0) &&
						mTLI.AllowsMemoryAccess(context, loc, storeTy, firstLoad.mMMO, out isFastLd) && (isFastLd != 0))
					{
						lastLegalIntegerType = i + 1;
						doIntegerTruncate = true;
					}
				}
			}
			// Only use vector types if the vector type is larger than the integer
			// type. If they are the same, use integers.
			let useVectorTy = (lastLegalVectorType > lastLegalIntegerType) && allowVectors;
			let lastLegalType = Math.Max(lastLegalVectorType, lastLegalIntegerType);
			// We add +1 here because the LastXXX variables refer to location while
			// the NumElem refers to array/index size.
			var numElem = Math.Min(numConsecutiveStores, lastConsecutiveLoad + 1);
			numElem = Math.Min(lastLegalType, numElem);
			let firstLoadAlign = firstLoad.Align;
			if (numElem < 2)
			{
				// We know that candidate stores are in order and of correct
				// shape. While there is no mergeable sequence from the
				// beginning one may start later in the sequence. The only
				// reason a merge of size N could have failed where another of
				// the same size would not have is if the alignment or either
				// the load or store has improved. Drop as many candidates as we
				// can here.
				int numSkip = 1;
				while ((numSkip < loadNodes.Count) && (loadNodes[numSkip].mMemNode.Align <= firstLoadAlign) &&
					(storeNodes[numSkip].mMemNode.Align <= firstStoreAlign))
					numSkip++;
				storeNodes.RemoveRange(0, numSkip);
				loadNodes.RemoveRange(0, numSkip);
				numConsecutiveStores -= numSkip;
				continue;
			}
			// Check that we can merge these candidates without causing a cycle.
			if (!CheckMergeStoreCandidatesForDependencies(storeNodes, numElem, rootNode))
			{
				storeNodes.RemoveRange(0, numElem);
				loadNodes.RemoveRange(0, numElem);
				numConsecutiveStores -= numElem;
				continue;
			}
			// Find if it is better to use vectors or integers to load and store
			// to memory.
			EVT jointMemOpVT = default;
			if (useVectorTy)
			{
				// Find a legal type for the vector store.
				int elts = numElem * numMemElts;
				jointMemOpVT = EVT.Vector(memVT.Scalar, elts, memVT.IsScalableVector);
			}
			else
			{
				int sizeInBits = (numElem * elementSizeBytes) * 8;
				jointMemOpVT = EVT.Integer(sizeInBits);
			}
			// Check if there is a call in the load/store chain.
			if (!mTLI.ShouldMergeStoreOfLoadsOverCall(memVT, jointMemOpVT) &&
				HasCallInLdStChain((StoreSDNode)storeNodes[0].mMemNode, (LoadSDNode)loadNodes[0].mMemNode))
			{
				storeNodes.RemoveRange(0, numElem);
				loadNodes.RemoveRange(0, numElem);
				numConsecutiveStores -= numElem;
				continue;
			}
			SDLoc loadDL = loadNodes[0].mMemNode;
			SDLoc storeDL = storeNodes[0].mMemNode;
			// The merged loads are required to have the same incoming chain, so
			// using the first's chain is acceptable.
			let newStoreChain = GetMergeStoreChains(storeNodes, numElem);
			let canReusePtrInfo = HasSameUnderlyingObj(storeNodes);
			AddToWorklist(newStoreChain.mNode);
			var ldMMOFlags = isDereferenceable ? MachineMemOperand.Flags.Dereferenceable : MachineMemOperand.Flags.None;
			if (isNonTemporalLoad)
				ldMMOFlags |= MachineMemOperand.Flags.NonTemporal;
			ldMMOFlags |= mTLI.GetTargetMMOFlags(firstLoad);
			var stMMOFlags = isNonTemporalStore ? MachineMemOperand.Flags.NonTemporal : MachineMemOperand.Flags.None;
			stMMOFlags |= mTLI.GetTargetMMOFlags(storeNodes[0].mMemNode);
			SDValue newLoad = default;
			SDValue newStore = default;
			if (useVectorTy || !doIntegerTruncate)
			{
				newLoad = mDAG.GetLoad(jointMemOpVT, loadDL, firstLoad.Chain, firstLoad.BasePtr, firstLoad.PointerInfo, firstLoadAlign, ldMMOFlags);
				var storeOp = newLoad;
				if (needRotate)
				{
					int loadWidth = (elementSizeBytes * 8) * 2;
					let rotAmt = mDAG.GetShiftAmountConstant((uint64)(loadWidth / 2), jointMemOpVT, loadDL);
					// Target can convert to the identical ROTR if it does not have ROTL.
					storeOp = mDAG.GetNode(ISD.ROTL, loadDL, jointMemOpVT, newLoad, rotAmt);
				}
				newStore = mDAG.GetStore(newStoreChain, storeDL, storeOp, firstInChain.BasePtr, canReusePtrInfo ?
					firstInChain.PointerInfo : MachinePointerInfo.Unknown(firstStoreAS), firstStoreAlign, stMMOFlags);
			}
			else
			{
				// This must be the truncstore/extload case
				let extendedTy = mTLI.GetTypeToTransformTo(jointMemOpVT);
				newLoad = mDAG.GetExtLoad(LoadExtType.ExtLoad, loadDL, extendedTy, firstLoad.Chain, firstLoad.BasePtr, firstLoad.PointerInfo, jointMemOpVT,
					firstLoadAlign, ldMMOFlags);
				newStore = mDAG.GetTruncStore(newStoreChain, storeDL, newLoad, firstInChain.BasePtr, canReusePtrInfo ?
					firstInChain.PointerInfo : MachinePointerInfo.Unknown(firstStoreAS), jointMemOpVT, firstInChain.Align, firstInChain.mMMO.mFlags);
			}
			// Transfer chain users from old loads to the new load.
			for (int i = 0; i < numElem; i++)
			{
				let ld = (LoadSDNode)loadNodes[i].mMemNode;
				mDAG.ReplaceAllUsesOfValueWith(SDValue(ld, 1), SDValue(newLoad.mNode, 1));
			}
			// Replace all stores with the new store. Recursively remove corresponding
			// values if they are no longer used.
			for (int i = 0; i < numElem; i++)
			{
				let val = storeNodes[i].mMemNode[1];
				CombineTo(storeNodes[i].mMemNode, newStore);
				if (val.mNode.UseEmpty)
					RecursivelyDeleteUnusedNodes(val.mNode);
			}
			madeChange = true;
			storeNodes.RemoveRange(0, numElem);
			loadNodes.RemoveRange(0, numElem);
			numConsecutiveStores -= numElem;
		}
		return madeChange;
	}

	bool MergeConsecutiveStores(StoreSDNode st)
	{
		if (mOptLevel == CodeGenOptLevel.None)
			return false;
		// TODO: Extend this function to merge stores of scalable vectors.
		// (i.e. two <vscale x 8 x i8> stores can be merged to one <vscale x 16 x i8>
		// store since we know <vscale x 16 x i8> is exactly twice as large as
		// <vscale x 8 x i8>). Until then, bail out for scalable vectors.
		let memVT = st.mMemoryVT;
		if (memVT.IsScalableVector)
			return false;
		if (!memVT.IsSimple || (memVT.Bits * 2 > mMaximumLegalStoreInBits))
			return false;
		// This function cannot currently deal with non-byte-sized memory sizes.
		int64 elementSizeBytes = memVT.StoreSize;
		if ((elementSizeBytes * 8) != memVT.Bits)
			return false;
		// Do not bother looking at stored values that are not constants, loads, or
		// extracted vector elements.
		var storedVal = SDPattern.PeekThroughBitcasts(st.Val);
		let storeSrc = GetStoreSource(storedVal);
		if (storeSrc == DAGCombiner.StoreSource.Unknown)
			return false;
		let storeNodes = scope List<MemOpLink>();
		// Find potential store merge candidates by searching through chain sub-DAG
		let rootNode = GetStoreMergeCandidates(st, storeNodes);
		// Check if there is anything to merge.
		if (storeNodes.Count < 2)
			return false;
		// Sort the memory operands according to their distance from the
		// base pointer.
		Algorithms.StableSort<MemOpLink>(storeNodes, scope (lhs, rhs) => lhs.mOffsetFromBase < rhs.mOffsetFromBase);
		let allowVectors = !mDAG.mMF.mSource.HasFnAttribute(.NoImplicitFloat);
		let isNonTemporalStore = st.IsNonTemporal;
		let isNonTemporalLoad = (storeSrc == DAGCombiner.StoreSource.Load) && ((LoadSDNode)storedVal.mNode).IsNonTemporal;
		// Store Merge attempts to merge the lowest stores. This generally
		// works out as if successful, as the remaining stores are checked
		// after the first collection of stores is merged. However, in the
		// case that a non-mergeable store is found first, e.g., {p[-2],
		// p[0], p[1], p[2], p[3]}, we would fail and miss the subsequent
		// mergeable cases. To prevent this, we prune such stores from the
		// front of StoreNodes here.
		var madeChange = false;
		while (storeNodes.Count > 1)
		{
			let numConsecutiveStores = GetConsecutiveStores(storeNodes, elementSizeBytes);
			// There are no more stores in the list to examine.
			if (numConsecutiveStores == 0)
				return madeChange;
			// We have at least 2 consecutive stores. Try to merge them.
			switch (storeSrc)
			{
			case DAGCombiner.StoreSource.Constant:
				madeChange |= TryStoreMergeOfConstants(storeNodes, numConsecutiveStores, memVT, rootNode, allowVectors);
			case DAGCombiner.StoreSource.Extract:
				madeChange |= TryStoreMergeOfExtracts(storeNodes, numConsecutiveStores, memVT, rootNode);
			case DAGCombiner.StoreSource.Load:
				madeChange |= TryStoreMergeOfLoads(storeNodes, numConsecutiveStores, memVT, rootNode, allowVectors, isNonTemporalStore, isNonTemporalLoad);
			default:
				Runtime.FatalError("Unhandled store source type");
			}
		}
		// Remember if we failed to optimize, to save compile time.
		if (!madeChange)
			mChainsWithoutMergeableStores.Add(rootNode);
		return madeChange;
	}
}
