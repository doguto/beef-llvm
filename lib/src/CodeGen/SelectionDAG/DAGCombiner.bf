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

/// Simplifies the graph of a block: before types are legalized, after that, after vector operations are, and after all is.
class DAGCombiner
{
	/// Limits the number of operands to inline for token factors.
	const int cTokenFactorInlineLimit = 2048;
	/// Limits how often the same store and root may give up in the dependence check of merged stores.
	const int cStoreMergeDependenceLimit = 10;

	/// Where a stored value comes from.
	enum StoreSource : uint8
	{
		case Unknown, Constant, Extract, Load;
	}

	/// Holds a pointer to an LSBaseSDNode as well as information on where it
	/// is located in a sequence of memory operations connected by a chain.
	struct MemOpLink
	{
		// Ptr to the mem node.
		public LSBaseSDNode mMemNode;
		// Offset from the base ptr.
		public int64 mOffsetFromBase;

		public this(LSBaseSDNode node, int64 offset)
		{
			mMemNode = node;
			mOffsetFromBase = offset;
		}
	}

	/// This class is a DAGUpdateListener that removes any deleted
	/// nodes from the worklist.
	class WorklistRemover : DAGUpdateListener
	{
		readonly DAGCombiner mCombiner;

		public this(DAGCombiner combiner) : base(combiner.mDAG)
		{
			mCombiner = combiner;
		}

		public override void NodeDeleted(SDNode node, SDNode replacement) => mCombiner.RemoveFromWorklist(node);
	}

	class WorklistInserter : DAGUpdateListener
	{
		readonly DAGCombiner mCombiner;

		public this(DAGCombiner combiner) : base(combiner.mDAG)
		{
			mCombiner = combiner;
		}

		// Adding the node to the worklist here causes exponential compile time costs in large graphs.
		public override void NodeInserted(SDNode node) => mCombiner.ConsiderForPruning(node);
	}

	readonly SelectionDAG mDAG;
	readonly TargetLowering mTLI;
	readonly SelectionDAGTargetInfo mSTI;
	CombineLevel mLevel = .BeforeLegalizeTypes;
	readonly CodeGenOptLevel mOptLevel;
	bool mLegalDAG;
	bool mLegalOperations;
	bool mLegalTypes;
	readonly bool mForCodeSize;
	readonly bool mDisableGenericCombines;

	/// Worklist of all of the nodes that need to be simplified.
	/// This must behave as a stack -- new nodes to process are pushed onto the
	/// back and when processing we pop off of the back.
	/// The worklist will not contain duplicates but may contain null entries
	/// due to nodes being deleted from the underlying DAG. For fast lookup and
	/// deduplication, the index of the node in this vector is stored in the
	/// node in SDNode::CombinerWorklistIndex.
	readonly List<SDNode> mWorklist = new .() ~ delete _;

	/// This records all nodes attempted to be added to the worklist since we
	/// considered a new worklist entry. As we keep do not add duplicate nodes
	/// in the worklist, this is different from the tail of the worklist.
	readonly SetVector<SDNode> mPruningList = new .() ~ delete _;

	/// Map from candidate StoreNode to the pair of RootNode and count.
	/// The count is used to track how many times we have seen the StoreNode
	/// with the same RootNode bail out in dependence check. If we have seen
	/// the bail out for the same pair many times over a limit, we won't
	/// consider the StoreNode with the same RootNode as store merging
	/// candidate again.
	readonly Dictionary<SDNode, (SDNode root, int count)> mStoreRootCountMap = new .() ~ delete _;

	/// Used for load and store alias analysis. Can be null.
	readonly AAResults mAA;

	/// This caches all chains that have already been processed in
	/// DAGCombiner::getStoreMergeCandidates() and found to have no mergeable
	/// stores candidates.
	readonly HashSet<SDNode> mChainsWithoutMergeableStores = new .() ~ delete _;

	readonly int mMaximumLegalStoreInBits;

	public this(SelectionDAG dag, AAResults aa, CodeGenOptLevel optLevel)
	{
		mDAG = dag;
		mTLI = dag.mTLI;
		mSTI = dag.mTSI;
		mOptLevel = optLevel;
		mAA = aa;
		mForCodeSize = dag.ShouldOptForSize;
		mDisableGenericCombines = (mSTI != null) && mSTI.DisableGenericCombines(optLevel);
		// We use the minimum store size here, since that's all we can guarantee
		// for the scalable vector types.
		int maximum = 0;
		for (int32 i = 0; i <= (int32)MVT.cLast; i++)
		{
			let type = (MVT)i;
			if ((type != MVT.Other) && mTLI.IsTypeLegal(type) && (EVT(type).Bits >= maximum))
				maximum = EVT(type).Bits;
		}
		mMaximumLegalStoreInBits = maximum;
	}

	/// When an instruction is simplified, add all users of the instruction to
	/// the work lists because they might get more simplified now.
	void AddUsersToWorklist(SDNode n)
	{
		for (let node in n.Users)
			AddToWorklist(node);
	}

	/// Convenient shorthand to add a node and all of its user to the worklist.
	void AddToWorklistWithUsers(SDNode n)
	{
		AddUsersToWorklist(n);
		AddToWorklist(n);
	}

	/// Prune potentially dangling nodes. This is called after
	/// any visit to a node, but should also be called during a visit after any
	/// failed combine which may have created a DAG node.
	void ClearAddedDanglingWorklistEntries()
	{
		// Check any nodes added to the worklist to see if they are prunable.
		while (!mPruningList.IsEmpty)
		{
			let n = mPruningList.PopBack();
			if (n.UseEmpty)
				RecursivelyDeleteUnusedNodes(n);
		}
	}

	SDNode GetNextWorklistEntry()
	{
		// Before we do any work, remove nodes that are not in use.
		ClearAddedDanglingWorklistEntries();
		SDNode n = null;
		// The Worklist holds the SDNodes in order, but it may contain null
		// entries.
		while ((n == null) && !mWorklist.IsEmpty)
			n = mWorklist.PopBack();
		if (n != null)
		{
			// Set to -2 to indicate that we combined the node.
			n.mCombinerWorklistIndex = (.)(-2);
		}
		return n;
	}


	void ConsiderForPruning(SDNode n)
	{
		// Mark this for potential pruning.
		mPruningList.Add(n);
	}

	/// Add to the worklist making sure its instance is at the back (next to be
	/// processed.)
	public void AddToWorklist(SDNode n, bool isCandidateForPruning = true, bool skipIfCombinedBefore = false)
	{
		// Skip handle nodes as they can't usefully be combined and confuse the
		// zero-use deletion strategy.
		if (n.mOpcode == ISD.HANDLENODE)
			return;
		if (skipIfCombinedBefore && (n.mCombinerWorklistIndex == -2))
			return;
		if (isCandidateForPruning)
			ConsiderForPruning(n);
		if (n.mCombinerWorklistIndex < 0)
		{
			n.mCombinerWorklistIndex = (.)(mWorklist.Count);
			mWorklist.Add(n);
		}
	}

	/// Remove all instances of N from the worklist.
	void RemoveFromWorklist(SDNode n)
	{
		mPruningList.Remove(n);
		mStoreRootCountMap.Remove(n);
		let worklistIndex = n.mCombinerWorklistIndex;
		// If not in the worklist, the index might be -1 or -2 (was combined
		// before). As the node gets deleted anyway, there's no need to update
		// the index.
		if (worklistIndex < 0)
			return;
		// Not in the worklist.
		// Null out the entry rather than erasing it to avoid a linear operation.
		mWorklist[worklistIndex] = null;
		n.mCombinerWorklistIndex = (.)(-1);
	}

	/// Replaces all uses of the results of one DAG node with new values.
	public SDValue CombineTo(SDNode n, SDValue res, bool addTo = true)
	{
		var res;
		return CombineTo(n, Span<SDValue>(&res, 1), addTo);
	}

	/// Replaces all uses of the results of one DAG node with new values.
	public SDValue CombineTo(SDNode n, SDValue res0, SDValue res1, bool addTo = true)
	{
		SDValue[?] to = .(res0, res1);
		return CombineTo(n, to, addTo);
	}

	/// Check the specified integer node value to see if it can be simplified or
	/// if things it uses can be simplified by bit propagation.
	/// If so, return true.
	bool SimplifyDemandedBits(SDValue op)
	{
		int bitWidth = op.ScalarBits;
		let demandedBits = APInt.AllOnes(bitWidth);
		return SimplifyDemandedBits(op, demandedBits);
	}

	bool SimplifyDemandedBits(SDValue op, APInt demandedBits)
	{
		let type = op.Type;
		let demandedElts = type.IsFixedLengthVector ? APInt.AllOnes(type.Count) : APInt(1, 1);
		return SimplifyDemandedBits(op, demandedBits, demandedElts, false);
	}

	/// Check the specified vector node value to see if it can be simplified or
	/// if things it uses can be simplified as it only uses some of the
	/// elements. If so, return true.
	bool SimplifyDemandedVectorElts(SDValue op)
	{
		// TODO: For now just pretend it cannot be simplified.
		if (op.Type.IsScalableVector)
			return false;
		let numElts = op.Type.Count;
		let demandedElts = APInt.AllOnes(numElts);
		return SimplifyDemandedVectorElts(op, demandedElts);
	}

	StoreSource GetStoreSource(SDValue storeVal)
	{
		switch (storeVal.Opcode)
		{
		case ISD.Constant, ISD.ConstantFP:
			return DAGCombiner.StoreSource.Constant;
		case ISD.BUILD_VECTOR:
			if (SDPattern.IsBuildVectorOfConstants(storeVal.mNode) || SDPattern.IsBuildVectorOfConstantFPs(storeVal.mNode))
				return DAGCombiner.StoreSource.Constant;
			return DAGCombiner.StoreSource.Unknown;
		case ISD.EXTRACT_VECTOR_ELT, ISD.EXTRACT_SUBVECTOR:
			return DAGCombiner.StoreSource.Extract;
		case ISD.LOAD:
			return DAGCombiner.StoreSource.Load;
		default:
			return DAGCombiner.StoreSource.Unknown;
		}
	}

	/// Helper function to determine whether the target supports operation
	/// given by \p Opcode for type \p VT, that is, whether the operation
	/// is legal or custom before legalizing operations, and whether is
	/// legal (but not custom) after legalization.
	bool HasOperation(int32 opcode, EVT type) => mTLI.IsOperationLegalOrCustom(opcode, type, mLegalOperations);

	bool HasUMin(EVT type)
	{
		let action = mTLI.GetTypeConversion(type, let result);
		return ((action == .Legal) || (action == .PromoteInteger)) && mTLI.IsOperationLegalOrCustom(ISD.UMIN, result);
	}

	SelectionDAG GetDAG() => mDAG;

	/// Convenience wrapper around TargetLowering::getShiftAmountTy.
	EVT GetShiftAmountTy(EVT lhsTy) => mTLI.GetShiftAmountTy(lhsTy, mDAG.mDataLayout);

	/// This method returns true if we are running before type legalization or
	/// if the specified VT is legal.
	bool IsTypeLegal(EVT type)
	{
		if (!mLegalTypes)
			return true;
		return mTLI.IsTypeLegal(type);
	}

	/// Convenience wrapper around TargetLowering::getSetCCResultType
	EVT GetSetCCResultType(EVT type) => mTLI.GetSetCCResultType(mDAG.mDataLayout, type);

	/// Helper Functions
	void DeleteAndRecombine(SDNode n)
	{
		RemoveFromWorklist(n);
		// If the operands of this node are only used by the node, they will now be
		// dead. Make sure to re-visit them and recursively delete dead nodes.
		for (let op in n.Operands)
		{
			if (op.mNode.HasOneUse || (op.mNode.NumValues > 1))
				AddToWorklist(op.mNode);
		}
		mDAG.DeleteNode(n);
	}

	/// APInts must be the same size for most operations, this helper
	/// function zero extends the shorter of the pair so that they match.
	/// We provide an Offset so that we can create bitwidths that won't overflow.
	void ZeroExtendToMatch(ref APInt lhs, ref APInt rhs, int offset = 0)
	{
		int bits = offset + Math.Max(lhs.Width, rhs.Width);
		lhs = lhs.ZExt(bits);
		rhs = rhs.ZExt(bits);
	}

	/// Return true if this node is a setcc, or is a select_cc
	/// that selects between the target values used for true and false, making it
	/// equivalent to a setcc. Also, set the incoming LHS, RHS, and CC references to
	/// the appropriate nodes based on the type of node we are checking. This
	/// simplifies life a bit for the callers.
	bool IsSetCCEquivalent(SDValue n, ref SDValue lhs, ref SDValue rhs, ref SDValue cc, bool matchStrict = false)
	{
		if (n.Opcode == ISD.SETCC)
		{
			lhs = n[0];
			rhs = n[1];
			cc = n[2];
			return true;
		}
		if (matchStrict && ((n.Opcode == ISD.STRICT_FSETCC) || (n.Opcode == ISD.STRICT_FSETCCS)))
		{
			lhs = n[1];
			rhs = n[2];
			cc = n[3];
			return true;
		}
		if ((n.Opcode != ISD.SELECT_CC) || !mTLI.IsConstTrueVal(n[2]) || !mTLI.IsConstFalseVal(n[3]))
			return false;
		if (mTLI.GetBooleanContents(n.Type) == BooleanContent.Undefined)
			return false;
		lhs = n[0];
		rhs = n[1];
		cc = n[4];
		return true;
	}

	/// Return true if this is a SetCC-equivalent operation with only one use.
	/// If this is true, it allows the users to invert the operation for free when
	/// it is profitable to do so.
	bool IsOneUseSetCC(SDValue n)
	{
		SDValue n0 = default;
		SDValue n1 = default;
		SDValue n2 = default;
		if (IsSetCCEquivalent(n, ref n0, ref n1, ref n2) && n.mNode.HasOneUse)
			return true;
		return false;
	}

	bool IsConstantSplatVectorMaskForType(SDNode n, EVT scalarTy)
	{
		if (!scalarTy.IsSimple)
			return false;
		uint64 maskForTy = 0;
		switch (scalarTy.Simple)
		{
		case MVT.i8:
			maskForTy = 0xFF;
		case MVT.i16:
			maskForTy = 0xFFFF;
		case MVT.i32:
			maskForTy = 0xFFFFFFFF;
		default:
			return false;
		}
		APInt val = default;
		if (SDPattern.IsConstantSplatVector(n, out val))
			return val.LimitedValue() == maskForTy;
		return false;
	}

	/// Determines if it is a constant integer or a splat/build vector of constant
	/// integers (and undefs).
	/// Do not permit build vector implicit truncation unless AllowTruncation is set.
	bool IsConstantOrConstantVector(SDValue n, bool noOpaques = false, bool allowTruncation = false)
	{
		var n;
		if (let constValue = n.mNode as ConstantSDNode)
			return !(constValue.IsOpaque && noOpaques);
		if ((n.Opcode != ISD.BUILD_VECTOR) && (n.Opcode != ISD.SPLAT_VECTOR))
			return false;
		int bitWidth = n.ScalarBits;
		for (let op in n.mNode.Operands)
		{
			if (op.IsUndef)
				continue;
			let constValue = op.mNode as ConstantSDNode;
			if ((constValue == null) || (constValue.IsOpaque && noOpaques))
				return false;
			// When AllowTruncation is true, allow constants that have been promoted
			// during type legalization as long as the value fits in the target type.
			if ((allowTruncation && (constValue.APIntValue.ActiveBits > bitWidth)) || (!allowTruncation && (constValue.APIntValue.Width != bitWidth)))
				return false;
		}
		return true;
	}

	/// Determines if a BUILD_VECTOR is composed of all-constants possibly mixed with
	/// undef's.
	bool IsAnyConstantBuildVector(SDValue v, bool noOpaques = false)
	{
		if (v.Opcode != ISD.BUILD_VECTOR)
			return false;
		return IsConstantOrConstantVector(v, noOpaques) || SDPattern.IsBuildVectorOfConstantFPs(v.mNode);
	}

	/// Determine if this an indexed load with an opaque target constant index.
	bool CanSplitIdx(LoadSDNode ld) => ((ld[2].Opcode != ISD.TargetConstant) || !(((ConstantSDNode)ld[2].mNode).IsOpaque));

	bool ReassociationCanBreakAddressingModePattern(int32 opc, SDLoc loc, SDNode n, SDValue n0, SDValue n1)
	{
		var n1;
		// Currently this only tries to ensure we don't undo the GEP splits done by
		// CodeGenPrepare when shouldConsiderGEPOffsetSplit is true. To ensure this,
		// we check if the following transformation would be problematic:
		// (load/store (add, (add, x, offset1), offset2)) ->
		// (load/store (add, x, offset1+offset2)).
		// (load/store (add, (add, x, y), offset2)) ->
		// (load/store (add, (add, x, offset2), y)).
		if (!n0.IsAnyAdd)
			return false;
		// Check for vscale addressing modes.
		// (load/store (add/sub (add x, y), vscale))
		// (load/store (add/sub (add x, y), (lsl vscale, C)))
		// (load/store (add/sub (add x, y), (mul vscale, C)))
		if (((n1.Opcode == ISD.VSCALE) || (((n1.Opcode == ISD.SHL) || (n1.Opcode == ISD.MUL)) && (n1[0].Opcode == ISD.VSCALE) &&
			(n1[1].mNode is ConstantSDNode))) && (n1.Type.Bits <= 64))
		{
			int64 scalableOffset = (n1.Opcode == ISD.VSCALE) ? (int64)n1.GetConstantOperand(0) : ((int64)(n1[0].GetConstantOperand(0) * ((n1.Opcode == ISD.SHL) ?
				((uint64)(1 << n1.GetConstantOperand(1))) : n1.GetConstantOperand(1))));
			if (opc == ISD.SUB)
				scalableOffset = -scalableOffset;
			if (Algorithms.AllOf(n.Users, scope (node) =>
			{
				let loadStore = node as MemSDNode;
				if ((loadStore != null) && (loadStore.BasePtr.mNode == n))
				{
					AddrMode am = default;
					am.mHasBaseReg = true;
					am.mScalableOffset = scalableOffset;
					let type = loadStore.mMemoryVT;
					let asValue = loadStore.AddressSpace;
					let accessTy = type.GetType(mDAG.mContext);
					return mTLI.IsLegalAddressingMode(mDAG.mDataLayout, am, accessTy, asValue);
				}
				return false;
			}))
				return true;
		}
		if ((opc != ISD.ADD) && (opc != ISD.PTRADD))
			return false;
		let c2 = n1.mNode as ConstantSDNode;
		if (c2 == null)
			return false;
		let c2APIntVal = c2.APIntValue;
		if (c2APIntVal.SignificantBits > 64)
			return false;
		if (let c1 = n0[1].mNode as ConstantSDNode)
		{
			if (n0.HasOneUse)
				return false;
			let c1APIntVal = c1.APIntValue;
			let combinedValueIntVal = c1APIntVal + c2APIntVal;
			if (combinedValueIntVal.SignificantBits > 64)
				return false;
			let combinedValue = combinedValueIntVal.SExtValue;
			for (let node in n.Users)
			{
				if (let loadStore = node as MemSDNode)
				{
					// Is x[offset2] already not a legal addressing mode? If so then
					// reassociating the constants breaks nothing (we test offset2 because
					// that's the one we hope to fold into the load or store).
					AddrMode am = default;
					am.mHasBaseReg = true;
					am.mBaseOffset = c2APIntVal.SExtValue;
					let type = loadStore.mMemoryVT;
					let asValue = loadStore.AddressSpace;
					let accessTy = type.GetType(mDAG.mContext);
					if (!mTLI.IsLegalAddressingMode(mDAG.mDataLayout, am, accessTy, asValue))
						continue;
					// Would x[offset1+offset2] still be a legal addressing mode?
					am.mBaseOffset = combinedValue;
					if (!mTLI.IsLegalAddressingMode(mDAG.mDataLayout, am, accessTy, asValue))
						return true;
				}
			}
		}
		else
		{
			if (let ga = n0[1].mNode as GlobalAddressSDNode)
			{
				if ((ga.mOpcode == ISD.GlobalAddress) && mTLI.IsOffsetFoldingLegal(ga))
					return false;
			}
			for (let node in n.Users)
			{
				let loadStore = node as MemSDNode;
				if (loadStore == null)
					return false;
				// Is x[offset2] a legal addressing mode? If so then
				// reassociating the constants breaks address pattern
				AddrMode am = default;
				am.mHasBaseReg = true;
				am.mBaseOffset = c2APIntVal.SExtValue;
				let type = loadStore.mMemoryVT;
				let asValue = loadStore.AddressSpace;
				let accessTy = type.GetType(mDAG.mContext);
				if (!mTLI.IsLegalAddressingMode(mDAG.mDataLayout, am, accessTy, asValue))
					return false;
			}
			return true;
		}
		return false;
	}

	/// Helper for DAGCombiner::reassociateOps. Try to reassociate (Opc N0, N1) if
	/// \p N0 is the same kind of operation as \p Opc.
	SDValue ReassociateOpsCommutative(int32 opc, SDLoc loc, SDValue n0, SDValue n1, SDNodeFlags flags)
	{
		let type = n0.Type;
		if (n0.Opcode != opc)
			return default;
		let n00 = n0[0];
		let n01 = n0[1];
		if (mDAG.IsConstantIntBuildVectorOrConstantInt(n01))
		{
			SDNodeFlags newFlags = default;
			if ((n0.Opcode == ISD.ADD) && n0.mNode.mFlags.Has(.NoUnsignedWrap) && flags.Has(.NoUnsignedWrap))
				newFlags |= SDNodeFlags.NoUnsignedWrap;
			if (mDAG.IsConstantIntBuildVectorOrConstantInt(n1))
			{
				// Reassociate: (op (op x, c1), c2) -> (op x, (op c1, c2))
				let opNode = mDAG.FoldConstantArithmetic(opc, loc, type, SDValue[?](n01, n1));
				if (opNode.IsValid)
				{
					newFlags = newFlags.With(.Disjoint, flags.Has(.Disjoint) && n0.mNode.mFlags.Has(.Disjoint));
					return mDAG.GetNode(opc, loc, type, n00, opNode, newFlags);
				}
				return default;
			}
			if (mTLI.IsReassocProfitable(mDAG, n0, n1))
			{
				// Reassociate: (op (op x, c1), y) -> (op (op x, y), c1)
				//              iff (op x, c1) has one use
				let opNode = mDAG.GetNode(opc, n0, type, n00, n1, newFlags);
				return mDAG.GetNode(opc, loc, type, opNode, n01, newFlags);
			}
		}
		// Check for repeated operand logic simplifications.
		if ((opc == ISD.AND) || (opc == ISD.OR))
		{
			// (N00 & N01) & N00 --> N00 & N01
			// (N00 & N01) & N01 --> N00 & N01
			// (N00 | N01) | N00 --> N00 | N01
			// (N00 | N01) | N01 --> N00 | N01
			if ((n1 == n00) || (n1 == n01))
				return n0;
		}
		if (opc == ISD.XOR)
		{
			// (N00 ^ N01) ^ N00 --> N01
			if (n1 == n00)
				return n01;
			// (N00 ^ N01) ^ N01 --> N00
			if (n1 == n01)
				return n00;
		}
		if (mTLI.IsReassocProfitable(mDAG, n0, n1))
		{
			if (n1 != n01)
			{
				// Reassociate if (op N00, N1) already exist
				let ne = mDAG.GetNodeIfExists(opc, mDAG.GetVTList(type), SDValue[?](n00, n1));
				if (ne != null)
				{
					// if Op (Op N00, N1), N01 already exist
					// we need to stop reassciate to avoid dead loop
					if (!mDAG.DoesNodeExist(opc, mDAG.GetVTList(type), SDValue[?](SDValue(ne, 0), n01)))
						return mDAG.GetNode(opc, loc, type, SDValue(ne, 0), n01);
				}
			}
			if (n1 != n00)
			{
				// Reassociate if (op N01, N1) already exist
				let ne = mDAG.GetNodeIfExists(opc, mDAG.GetVTList(type), SDValue[?](n01, n1));
				if (ne != null)
				{
					// if Op (Op N01, N1), N00 already exist
					// we need to stop reassciate to avoid dead loop
					if (!mDAG.DoesNodeExist(opc, mDAG.GetVTList(type), SDValue[?](SDValue(ne, 0), n00)))
						return mDAG.GetNode(opc, loc, type, SDValue(ne, 0), n00);
				}
			}
			// Reassociate the operands from (OR/AND (OR/AND(N00, N001)), N1) to (OR/AND
			// (OR/AND(N00, N1)), N01) when N00 and N1 are comparisons with the same
			// predicate or to (OR/AND (OR/AND(N1, N01)), N00) when N01 and N1 are
			// comparisons with the same predicate. This enables optimizations as the
			// following one:
			// CMP(A,C)||CMP(B,C) => CMP(MIN/MAX(A,B), C)
			// CMP(A,C)&&CMP(B,C) => CMP(MIN/MAX(A,B), C)
			if ((opc == ISD.AND) || (opc == ISD.OR))
			{
				if ((n1.mNode.mOpcode == ISD.SETCC) && (n00.mNode.mOpcode == ISD.SETCC) && (n01.mNode.mOpcode == ISD.SETCC))
				{
					let cc1 = ((CondCodeSDNode)n1[2].mNode).mCondition;
					let cc00 = ((CondCodeSDNode)n00[2].mNode).mCondition;
					let cc01 = ((CondCodeSDNode)n01[2].mNode).mCondition;
					if ((cc1 == cc00) && (cc1 != cc01))
					{
						let opNode = mDAG.GetNode(opc, n0, type, n00, n1, flags);
						return mDAG.GetNode(opc, loc, type, opNode, n01, flags);
					}
					if ((cc1 == cc01) && (cc1 != cc00))
					{
						let opNode = mDAG.GetNode(opc, n0, type, n01, n1, flags);
						return mDAG.GetNode(opc, loc, type, opNode, n00, flags);
					}
				}
			}
		}
		return default;
	}

	/// Try to reassociate commutative (Opc N0, N1) if either \p N0 or \p N1 is the
	/// same kind of operation as \p Opc.
	SDValue ReassociateOps(int32 opc, SDLoc loc, SDValue n0, SDValue n1, SDNodeFlags flags)
	{
		// Floating-point reassociation is not allowed without loose FP math.
		if (n0.Type.IsFloatingPoint || n1.Type.IsFloatingPoint)
		{
			if (!flags.Has(.AllowReassociation) || !flags.Has(.NoSignedZeros))
				return default;
		}
		let combined = ReassociateOpsCommutative(opc, loc, n0, n1, flags);
		if (combined.IsValid)
			return combined;
		let combined = ReassociateOpsCommutative(opc, loc, n1, n0, flags);
		if (combined.IsValid)
			return combined;
		return default;
	}

	/// Try to fold Opc(vecreduce(x), vecreduce(y)) -> vecreduce(Opc(x, y))
	/// Note that we only expect Flags to be passed from FP operations. For integer
	/// operations they need to be dropped.
	SDValue ReassociateReduction(int32 redOpc, int32 opc, SDLoc loc, EVT type, SDValue n0, SDValue n1, SDNodeFlags flags = default)
	{
		if ((n0.Opcode == redOpc) && (n1.Opcode == redOpc) && (n0[0].Type == n1[0].Type) && n0.mNode.HasOneUse && n1.mNode.HasOneUse &&
			mTLI.IsOperationLegalOrCustom(opc, n0[0].Type) && mTLI.ShouldReassociateReduction(redOpc, n0[0].Type))
		{
			let flagsInserter = scope SDFlagInserter(mDAG, flags);
			return mDAG.GetNode(redOpc, loc, type, mDAG.GetNode(opc, loc, n0[0].Type, n0[0], n1[0]));
		}
		// Reassociate op(op(vecreduce(a), b), op(vecreduce(c), d)) into
		// op(vecreduce(op(a, c)), op(b, d)), to combine the reductions into a
		// single node.
		SDValue a = default;
		SDValue b = default;
		SDValue c = default;
		SDValue d = default;
		SDValue redA = default;
		SDValue redB = default;
		if (SDMatch(n0, m_OneUse(m_c_BinOp(opc, m_AllOf(m_OneUse(m_UnaryOp(redOpc, m_Value(ref a))), m_Value(ref redA)), m_Value(ref b)))) &&
			SDMatch(n1, m_OneUse(m_c_BinOp(opc, m_AllOf(m_OneUse(m_UnaryOp(redOpc, m_Value(ref c))), m_Value(ref redB)), m_Value(ref d)))) &&
			!SDMatch(b, m_UnaryOp(redOpc, m_Value())) && !SDMatch(d, m_UnaryOp(redOpc, m_Value())) && (a.Type == c.Type) && HasOperation(opc, a.Type) &&
			mTLI.ShouldReassociateReduction(redOpc, type))
		{
			if (((opc == ISD.FADD) || (opc == ISD.FMUL)) && (!n0.mNode.mFlags.Has(.AllowReassociation) || !n1.mNode.mFlags.Has(.AllowReassociation) ||
				!redA.mNode.mFlags.Has(.AllowReassociation) || !redB.mNode.mFlags.Has(.AllowReassociation)))
				return default;
			let flagsInserter = scope SDFlagInserter(mDAG, (((flags & n0.mNode.mFlags) & n1.mNode.mFlags) & redA.mNode.mFlags) & redB.mNode.mFlags);
			let op = mDAG.GetNode(opc, loc, a.Type, a, c);
			let red = mDAG.GetNode(redOpc, loc, type, op);
			let op2 = mDAG.GetNode(opc, loc, type, b, d);
			return mDAG.GetNode(opc, loc, type, red, op2);
		}
		return default;
	}

	public SDValue CombineTo(SDNode n, Span<SDValue> to, bool addTo = true)
	{
		let deadNodes = scope WorklistRemover(this);
		mDAG.ReplaceAllUsesWith(n, to);
		if (addTo)
		{
			// Push the new nodes and any users onto the worklist
			for (let value in to)
			{
				if (value.mNode != null)
					AddToWorklistWithUsers(value.mNode);
			}
		}
		// Finally, if the node is now dead, remove it from the graph.  The node
		// may not be dead if the replacement process recursively simplified to
		// something else needing this node.
		if (n.UseEmpty)
			DeleteAndRecombine(n);
		return SDValue(n, 0);
	}

	public void CommitTargetLoweringOpt(TargetLoweringOpt tlo)
	{
		// Replace the old value with the new one.
		// Replace all uses.
		mDAG.ReplaceAllUsesOfValueWith(tlo.mOld, tlo.mNew);
		// Push the new node and any (possibly new) users onto the worklist.
		AddToWorklistWithUsers(tlo.mNew.mNode);
		// Finally, if the node is now dead, remove it from the graph.
		RecursivelyDeleteUnusedNodes(tlo.mOld.mNode);
	}

	/// Check the specified integer node value to see if it can be simplified or if
	/// things it uses can be simplified by bit propagation. If so, return true.
	bool SimplifyDemandedBits(SDValue op, APInt demandedBits, APInt demandedElts, bool assumeSingleUse = false)
	{
		var tlo = TargetLoweringOpt(mDAG, mLegalTypes, mLegalOperations);
		KnownBits known = default;
		if (!mTLI.SimplifyDemandedBits(op, demandedBits, demandedElts, ref known, ref tlo, 0, assumeSingleUse))
			return false;
		// Revisit the node.
		AddToWorklist(op.mNode);
		CommitTargetLoweringOpt(tlo);
		return true;
	}

	/// Check the specified vector node value to see if it can be simplified or
	/// if things it uses can be simplified as it only uses some of the elements.
	/// If so, return true.
	bool SimplifyDemandedVectorElts(SDValue op, APInt demandedElts, bool assumeSingleUse = false)
	{
		var tlo = TargetLoweringOpt(mDAG, mLegalTypes, mLegalOperations);
		APInt knownUndef = default;
		APInt knownZero = default;
		if (!mTLI.SimplifyDemandedVectorElts(op, demandedElts, ref knownUndef, ref knownZero, ref tlo, 0, assumeSingleUse))
			return false;
		// Revisit the node.
		AddToWorklist(op.mNode);
		CommitTargetLoweringOpt(tlo);
		return true;
	}

	void ReplaceLoadWithPromotedLoad(SDNode load, SDNode extLoad)
	{
		SDLoc loc = load;
		let type = load.GetType(0);
		let trunc = mDAG.GetNode(ISD.TRUNCATE, loc, type, SDValue(extLoad, 0));
		mDAG.ReplaceAllUsesOfValueWith(SDValue(load, 0), trunc);
		mDAG.ReplaceAllUsesOfValueWith(SDValue(load, 1), SDValue(extLoad, 1));
		AddToWorklist(trunc.mNode);
		RecursivelyDeleteUnusedNodes(load);
	}

	SDValue PromoteOperand(SDValue op, EVT pvt, ref bool replace)
	{
		var op;
		replace = false;
		SDLoc loc = op;
		if (SDPattern.IsUnindexedLoad(op.mNode))
		{
			let ld = (LoadSDNode)op.mNode;
			let memVT = ld.mMemoryVT;
			let extType = SDPattern.IsNonExtLoad(ld) ? LoadExtType.ExtLoad : ld.ExtensionType;
			replace = true;
			return mDAG.GetExtLoad(extType, loc, pvt, ld.Chain, ld.BasePtr, memVT, ld.mMMO);
		}
		int32 opc = op.Opcode;
		switch (opc)
		{
		case ISD.AssertSext:
			let op0 = SExtPromoteOperand(op[0], pvt);
			if (op0.IsValid)
				return mDAG.GetNode(ISD.AssertSext, loc, pvt, op0, op[1]);
		case ISD.AssertZext:
			let op0 = ZExtPromoteOperand(op[0], pvt);
			if (op0.IsValid)
				return mDAG.GetNode(ISD.AssertZext, loc, pvt, op0, op[1]);
		case ISD.Constant:
			int32 extOpc = op.Type.IsByteSized ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
			return mDAG.GetNode(extOpc, loc, pvt, op);
		default:
			break;
		}
		if (!mTLI.IsOperationLegal(ISD.ANY_EXTEND, pvt))
			return default;
		return mDAG.GetNode(ISD.ANY_EXTEND, loc, pvt, op);
	}

	SDValue SExtPromoteOperand(SDValue op, EVT pvt)
	{
		if (!mTLI.IsOperationLegal(ISD.SIGN_EXTEND_INREG, pvt))
			return default;
		let oldVT = op.Type;
		SDLoc loc = op;
		var replace = false;
		let newOp = PromoteOperand(op, pvt, ref replace);
		if (newOp.mNode == null)
			return default;
		AddToWorklist(newOp.mNode);
		if (replace)
			ReplaceLoadWithPromotedLoad(op.mNode, newOp.mNode);
		return mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, newOp.Type, newOp, mDAG.GetValueType(oldVT));
	}

	SDValue ZExtPromoteOperand(SDValue op, EVT pvt)
	{
		let oldVT = op.Type;
		SDLoc loc = op;
		var replace = false;
		let newOp = PromoteOperand(op, pvt, ref replace);
		if (newOp.mNode == null)
			return default;
		AddToWorklist(newOp.mNode);
		if (replace)
			ReplaceLoadWithPromotedLoad(op.mNode, newOp.mNode);
		return mDAG.GetZeroExtendInReg(newOp, loc, oldVT);
	}

	/// Promote the specified integer binary operation if the target indicates it is
	/// beneficial. e.g. On x86, it's usually better to promote i16 operations to
	/// i32 since i16 instructions are longer.
	SDValue PromoteIntBinOp(SDValue op)
	{
		if (!mLegalOperations)
			return default;
		let type = op.Type;
		if (type.IsVector || !type.IsInteger)
			return default;
		// If operation type is 'undesirable', e.g. i16 on x86, consider
		// promoting it.
		int32 opc = op.Opcode;
		if (mTLI.IsTypeDesirableForOp(opc, type))
			return default;
		var pvt = type;
		// Consult target whether it is a good idea to promote this operation and
		// what's the right type to promote it to.
		if (mTLI.IsDesirableToPromoteOp(op, ref pvt))
		{
			var replace0 = false;
			var n0 = op[0];
			var nn0 = PromoteOperand(n0, pvt, ref replace0);
			var replace1 = false;
			var n1 = op[1];
			var nn1 = PromoteOperand(n1, pvt, ref replace1);
			SDLoc loc = op;
			let rv = mDAG.GetNode(ISD.TRUNCATE, loc, type, mDAG.GetNode(opc, loc, pvt, nn0, nn1));
			// We are always replacing N0/N1's use in N and only need additional
			// replacements if there are additional uses.
			// Note: We are checking uses of the *nodes* (SDNode) rather than values
			//       (SDValue) here because the node may reference multiple values
			//       (for example, the chain value of a load node).
			replace0 &= !n0.mNode.HasOneUse;
			replace1 &= (n0 != n1) && !n1.mNode.HasOneUse;
			// Combine Op here so it is preserved past replacements.
			CombineTo(op.mNode, rv);
			// If operands have a use ordering, make sure we deal with
			// predecessor first.
			if (replace0 && replace1 && n0.mNode.IsPredecessorOf(n1.mNode))
			{
				Swap!(n0, n1);
				Swap!(nn0, nn1);
			}
			if (replace0)
			{
				AddToWorklist(nn0.mNode);
				ReplaceLoadWithPromotedLoad(n0.mNode, nn0.mNode);
			}
			if (replace1)
			{
				AddToWorklist(nn1.mNode);
				ReplaceLoadWithPromotedLoad(n1.mNode, nn1.mNode);
			}
			return op;
		}
		return default;
	}

	/// Promote the specified integer shift operation if the target indicates it is
	/// beneficial. e.g. On x86, it's usually better to promote i16 operations to
	/// i32 since i16 instructions are longer.
	SDValue PromoteIntShiftOp(SDValue op)
	{
		if (!mLegalOperations)
			return default;
		let type = op.Type;
		if (type.IsVector || !type.IsInteger)
			return default;
		// If operation type is 'undesirable', e.g. i16 on x86, consider
		// promoting it.
		int32 opc = op.Opcode;
		if (mTLI.IsTypeDesirableForOp(opc, type))
			return default;
		var pvt = type;
		// Consult target whether it is a good idea to promote this operation and
		// what's the right type to promote it to.
		if (mTLI.IsDesirableToPromoteOp(op, ref pvt))
		{
			var replace = false;
			var n0 = op[0];
			if (opc == ISD.SRA)
				n0 = SExtPromoteOperand(n0, pvt);
			else if (opc == ISD.SRL)
				n0 = ZExtPromoteOperand(n0, pvt);
			else
				n0 = PromoteOperand(n0, pvt, ref replace);
			if (n0.mNode == null)
				return default;
			SDLoc loc = op;
			let n1 = op[1];
			let rv = mDAG.GetNode(ISD.TRUNCATE, loc, type, mDAG.GetNode(opc, loc, pvt, n0, n1));
			if (replace)
				ReplaceLoadWithPromotedLoad(op[0].mNode, n0.mNode);
			// Deal with Op being deleted.
			if (op.IsValid && (op.Opcode != ISD.DELETED_NODE))
				return rv;
		}
		return default;
	}

	SDValue PromoteExtend(SDValue op)
	{
		if (!mLegalOperations)
			return default;
		let type = op.Type;
		if (type.IsVector || !type.IsInteger)
			return default;
		// If operation type is 'undesirable', e.g. i16 on x86, consider
		// promoting it.
		int32 opc = op.Opcode;
		if (mTLI.IsTypeDesirableForOp(opc, type))
			return default;
		var pvt = type;
		// Consult target whether it is a good idea to promote this operation and
		// what's the right type to promote it to.
		if (mTLI.IsDesirableToPromoteOp(op, ref pvt))
		{
			// fold (aext (aext x)) -> (aext x)
			// fold (aext (zext x)) -> (zext x)
			// fold (aext (sext x)) -> (sext x)
			return mDAG.GetNode(op.Opcode, op, type, op[0]);
		}
		return default;
	}

	bool PromoteLoad(SDValue op)
	{
		if (!mLegalOperations)
			return false;
		if (!SDPattern.IsUnindexedLoad(op.mNode))
			return false;
		let type = op.Type;
		if (type.IsVector || !type.IsInteger)
			return false;
		// If operation type is 'undesirable', e.g. i16 on x86, consider
		// promoting it.
		int32 opc = op.Opcode;
		if (mTLI.IsTypeDesirableForOp(opc, type))
			return false;
		var pvt = type;
		// Consult target whether it is a good idea to promote this operation and
		// what's the right type to promote it to.
		if (mTLI.IsDesirableToPromoteOp(op, ref pvt))
		{
			SDLoc loc = op;
			let n = op.mNode;
			let ld = (LoadSDNode)n;
			let memVT = ld.mMemoryVT;
			let extType = SDPattern.IsNonExtLoad(ld) ? LoadExtType.ExtLoad : ld.ExtensionType;
			let newLD = mDAG.GetExtLoad(extType, loc, pvt, ld.Chain, ld.BasePtr, memVT, ld.mMMO);
			let result = mDAG.GetNode(ISD.TRUNCATE, loc, type, newLD);
			mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 0), result);
			mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 1), newLD.GetValue(1));
			AddToWorklist(result.mNode);
			RecursivelyDeleteUnusedNodes(n);
			return true;
		}
		return false;
	}

	/// Recursively delete a node which has no uses and any operands for
	/// which it is the only use.
	/// Note that this both deletes the nodes and removes them from the worklist.
	/// It also adds any nodes who have had a user deleted to the worklist as they
	/// may now have only one use and subject to other combines.
	public bool RecursivelyDeleteUnusedNodes(SDNode n)
	{
		var n;
		if (!n.UseEmpty)
			return false;
		let nodes = scope SetVector<SDNode>();
		nodes.Add(n);
		repeat
		{
			n = nodes.PopBack();
			if (n == null)
				continue;
			if (n.UseEmpty)
			{
				for (let childN in n.Operands)
					nodes.Add(childN.mNode);
				RemoveFromWorklist(n);
				mDAG.DeleteNode(n);
			}
			else
				AddToWorklist(n);
		}
		while (!nodes.IsEmpty);
		return true;
	}

	///  Main DAG Combiner implementation
	public void Run(CombineLevel atLevel)
	{
		// set the instance variables, so that the various visit routines may use it.
		mLevel = atLevel;
		mLegalDAG = mLevel >= CombineLevel.AfterLegalizeDAG;
		mLegalOperations = mLevel >= CombineLevel.AfterLegalizeVectorOps;
		mLegalTypes = mLevel >= CombineLevel.AfterLegalizeTypes;
		let addNodes = scope WorklistInserter(this);
		// Add all the dag nodes to the worklist.
		// Note: All nodes are not added to PruningList here, this is because the only
		// nodes which can be deleted are those which have no uses and all other nodes
		// which would otherwise be added to the worklist by the first call to
		// getNextWorklistEntry are already present in it.
		for (var node = mDAG.FirstNode; node != null; node = node.mNextNode)
			AddToWorklist(node, node.UseEmpty);
		// Create a dummy node (which is not added to allnodes), that adds a reference
		// to the root node, preventing it from being deleted, and tracking any
		// changes of the root.
		let dummy = scope HandleSDNode(mDAG.Root);
		// While we have a valid worklist entry node, try to combine it.
		while (true)
		{
			let n = GetNextWorklistEntry();
			if (n == null)
				break;
			// If N has no uses, it is dead.  Make sure to revisit all N's operands once
			// N is deleted from the DAG, since they too may now be dead or may have a
			// reduced number of uses, allowing other xforms.
			if (RecursivelyDeleteUnusedNodes(n))
				continue;
			let deadNodes = scope WorklistRemover(this);
			// If this combine is running after legalizing the DAG, re-legalize any
			// nodes pulled off the worklist.
			if (mLegalDAG)
			{
				let updatedNodes = scope SetVector<SDNode>();
				let nIsValid = mDAG.LegalizeOp(n, updatedNodes);
				for (let ln in updatedNodes)
					AddToWorklistWithUsers(ln);
				if (!nIsValid)
					continue;
			}
			// Add any operands of the new node which have not yet been combined to the
			// worklist as well. getNextWorklistEntry flags nodes that have been
			// combined before. Because the worklist uniques things already, this won't
			// repeatedly process the same operand.
			for (let childN in n.Operands)
				AddToWorklist(childN.mNode, true, true);
			var rv = Combine(n);
			if (rv.mNode == null)
				continue;
			// Invalidate cached info.
			mChainsWithoutMergeableStores.Clear();
			// If we get back the same node we passed in, rather than a new node or
			// zero, we know that the node must have defined multiple values and
			// CombineTo was used.  Since CombineTo takes care of the worklist
			// mechanics for us, we have no work to do in this case.
			if (rv.mNode == n)
				continue;
			if (n.NumValues == rv.mNode.NumValues)
				mDAG.ReplaceAllUsesWith(n, rv.mNode);
			else
				{
				SDValue[1] to = .(rv);
				mDAG.ReplaceAllUsesWith(n, to);
			}
			// Push the new node and any users onto the worklist.  Omit this if the
			// new node is the EntryToken (e.g. if a store managed to get optimized
			// out), because re-visiting the EntryToken and its users will not uncover
			// any additional opportunities, but there may be a large number of such
			// users, potentially causing compile time explosion.
			if (rv.Opcode != ISD.EntryToken)
				AddToWorklistWithUsers(rv.mNode);
			// Finally, if the node is now dead, remove it from the graph.  The node
			// may not be dead if the replacement process recursively simplified to
			// something else needing this node. This will also take care of adding any
			// operands which have lost a user to the worklist.
			RecursivelyDeleteUnusedNodes(n);
		}
		// If the root changed (e.g. it was a dead load, update the root).
		mDAG.SetRoot(dummy.Value);
		mDAG.RemoveDeadNodes();
	}

	SDValue Visit(SDNode n)
	{
		// clang-format off
		switch (n.mOpcode)
		{
		case ISD.TokenFactor:
			return VisitTokenFactor(n);
		case ISD.MERGE_VALUES:
			return VisitMERGEVALUES(n);
		case ISD.ADD:
			return VisitADD(n);
		case ISD.PTRADD:
			return VisitPTRADD(n);
		case ISD.SUB:
			return VisitSUB(n);
		case ISD.SADDSAT, ISD.UADDSAT:
			return VisitADDSAT(n);
		case ISD.SSUBSAT, ISD.USUBSAT:
			return VisitSUBSAT(n);
		case ISD.ADDC:
			return VisitADDC(n);
		case ISD.SADDO, ISD.UADDO:
			return VisitADDO(n);
		case ISD.SUBC:
			return VisitSUBC(n);
		case ISD.SSUBO, ISD.USUBO:
			return VisitSUBO(n);
		case ISD.ADDE:
			return VisitADDE(n);
		case ISD.UADDO_CARRY:
			return VisitUADDOCARRY(n);
		case ISD.SADDO_CARRY:
			return VisitSADDOCARRY(n);
		case ISD.SUBE:
			return VisitSUBE(n);
		case ISD.USUBO_CARRY:
			return VisitUSUBOCARRY(n);
		case ISD.SSUBO_CARRY:
			return VisitSSUBOCARRY(n);
		case ISD.SMULFIX, ISD.SMULFIXSAT, ISD.UMULFIX, ISD.UMULFIXSAT:
			return VisitMULFIX(n);
		case ISD.MUL:
			return VisitMUL(n);
		case ISD.SDIV:
			return VisitSDIV(n);
		case ISD.UDIV:
			return VisitUDIV(n);
		case ISD.SREM, ISD.UREM:
			return VisitREM(n);
		case ISD.MULHU:
			return VisitMULHU(n);
		case ISD.MULHS:
			return VisitMULHS(n);
		case ISD.AVGFLOORS, ISD.AVGFLOORU, ISD.AVGCEILS, ISD.AVGCEILU:
			return VisitAVG(n);
		case ISD.ABDS, ISD.ABDU:
			return VisitABD(n);
		case ISD.SMUL_LOHI:
			return VisitSMULLOHI(n);
		case ISD.UMUL_LOHI:
			return VisitUMULLOHI(n);
		case ISD.SMULO, ISD.UMULO:
			return VisitMULO(n);
		case ISD.SMIN, ISD.SMAX, ISD.UMIN, ISD.UMAX:
			return VisitIMINMAX(n);
		case ISD.AND:
			return VisitAND(n);
		case ISD.OR:
			return VisitOR(n);
		case ISD.XOR:
			return VisitXOR(n);
		case ISD.SHL:
			return VisitSHL(n);
		case ISD.SRA:
			return VisitSRA(n);
		case ISD.SRL:
			return VisitSRL(n);
		case ISD.ROTR, ISD.ROTL:
			return VisitRotate(n);
		case ISD.FSHL, ISD.FSHR:
			return VisitFunnelShift(n);
		case ISD.SSHLSAT, ISD.USHLSAT:
			return VisitSHLSAT(n);
		case ISD.ABS:
			return VisitABS(n);
		case ISD.BSWAP:
			return VisitBSWAP(n);
		case ISD.BITREVERSE:
			return VisitBITREVERSE(n);
		case ISD.CTLZ:
			return VisitCTLZ(n);
		case ISD.CTLZ_ZERO_UNDEF:
			return VisitCTLZZEROUNDEF(n);
		case ISD.CTTZ:
			return VisitCTTZ(n);
		case ISD.CTTZ_ZERO_UNDEF:
			return VisitCTTZZEROUNDEF(n);
		case ISD.CTPOP:
			return VisitCTPOP(n);
		case ISD.SELECT:
			return VisitSELECT(n);
		case ISD.VSELECT:
			return VisitVSELECT(n);
		case ISD.SELECT_CC:
			return VisitSELECTCC(n);
		case ISD.SETCC:
			return VisitSETCC(n);
		case ISD.SETCCCARRY:
			return VisitSETCCCARRY(n);
		case ISD.SIGN_EXTEND:
			return VisitSIGNEXTEND(n);
		case ISD.ZERO_EXTEND:
			return VisitZEROEXTEND(n);
		case ISD.ANY_EXTEND:
			return VisitANYEXTEND(n);
		case ISD.AssertSext, ISD.AssertZext:
			return VisitAssertExt(n);
		case ISD.AssertAlign:
			return VisitAssertAlign(n);
		case ISD.SIGN_EXTEND_INREG:
			return VisitSIGNEXTENDINREG(n);
		case ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG, ISD.ANY_EXTEND_VECTOR_INREG:
			return VisitEXTENDVECTORINREG(n);
		case ISD.TRUNCATE:
			return VisitTRUNCATE(n);
		case ISD.TRUNCATE_USAT_U:
			return VisitTRUNCATEUSATU(n);
		case ISD.BITCAST:
			return VisitBITCAST(n);
		case ISD.BUILD_PAIR:
			return VisitBUILDPAIR(n);
		case ISD.FADD:
			return VisitFADD(n);
		case ISD.STRICT_FADD:
			return VisitSTRICTFADD(n);
		case ISD.FSUB:
			return VisitFSUB(n);
		case ISD.FMUL:
			return VisitFMUL(n);
		case ISD.FMA:
			return VisitFMA(n);
		case ISD.FMAD:
			return VisitFMAD(n);
		case ISD.FMULADD:
			return VisitFMULADD(n);
		case ISD.FDIV:
			return VisitFDIV(n);
		case ISD.FREM:
			return VisitFREM(n);
		case ISD.FSQRT:
			return VisitFSQRT(n);
		case ISD.FCOPYSIGN:
			return VisitFCOPYSIGN(n);
		case ISD.FPOW:
			return VisitFPOW(n);
		case ISD.SINT_TO_FP:
			return VisitSINTTOFP(n);
		case ISD.UINT_TO_FP:
			return VisitUINTTOFP(n);
		case ISD.FP_TO_SINT:
			return VisitFPTOSINT(n);
		case ISD.FP_TO_UINT:
			return VisitFPTOUINT(n);
		case ISD.LROUND, ISD.LLROUND, ISD.LRINT, ISD.LLRINT:
			return VisitXROUND(n);
		case ISD.FP_ROUND:
			return VisitFPROUND(n);
		case ISD.FP_EXTEND:
			return VisitFPEXTEND(n);
		case ISD.FNEG:
			return VisitFNEG(n);
		case ISD.FABS:
			return VisitFABS(n);
		case ISD.FFLOOR:
			return VisitFFLOOR(n);
		case ISD.FMINNUM, ISD.FMAXNUM, ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM:
			return VisitFMinMax(n);
		case ISD.FCEIL:
			return VisitFCEIL(n);
		case ISD.FTRUNC:
			return VisitFTRUNC(n);
		case ISD.FFREXP:
			return VisitFFREXP(n);
		case ISD.BRCOND:
			return VisitBRCOND(n);
		case ISD.BR_CC:
			return VisitBRCC(n);
		case ISD.LOAD:
			return VisitLOAD(n);
		case ISD.STORE:
			return VisitSTORE(n);
		case ISD.ATOMIC_STORE:
			return VisitATOMICSTORE(n);
		case ISD.INSERT_VECTOR_ELT:
			return VisitINSERTVECTORELT(n);
		case ISD.EXTRACT_VECTOR_ELT:
			return VisitEXTRACTVECTORELT(n);
		case ISD.BUILD_VECTOR:
			return VisitBUILDVECTOR(n);
		case ISD.CONCAT_VECTORS:
			return VisitCONCATVECTORS(n);
		case ISD.VECTOR_INTERLEAVE:
			return VisitVECTORINTERLEAVE(n);
		case ISD.EXTRACT_SUBVECTOR:
			return VisitEXTRACTSUBVECTOR(n);
		case ISD.VECTOR_SHUFFLE:
			return VisitVECTORSHUFFLE(n);
		case ISD.SCALAR_TO_VECTOR:
			return VisitSCALARTOVECTOR(n);
		case ISD.INSERT_SUBVECTOR:
			return VisitINSERTSUBVECTOR(n);
		case ISD.MGATHER:
			return VisitMGATHER(n);
		case ISD.MLOAD:
			return VisitMLOAD(n);
		case ISD.MSCATTER:
			return VisitMSCATTER(n);
		case ISD.MSTORE:
			return VisitMSTORE(n);
		case ISD.EXPERIMENTAL_VECTOR_HISTOGRAM:
			return VisitMHISTOGRAM(n);
		case ISD.PARTIAL_REDUCE_SMLA, ISD.PARTIAL_REDUCE_UMLA, ISD.PARTIAL_REDUCE_SUMLA, ISD.PARTIAL_REDUCE_FMLA:
			return VisitPARTIALREDUCEMLA(n);
		case ISD.VECTOR_COMPRESS:
			return VisitVECTORCOMPRESS(n);
		case ISD.LIFETIME_END:
			return VisitLIFETIMEEND(n);
		case ISD.FP_TO_FP16:
			return VisitFPTOFP16(n);
		case ISD.FP16_TO_FP:
			return VisitFP16TOFP(n);
		case ISD.FP_TO_BF16:
			return VisitFPTOBF16(n);
		case ISD.BF16_TO_FP:
			return VisitBF16TOFP(n);
		case ISD.FREEZE:
			return VisitFREEZE(n);
		case ISD.GET_FPENV_MEM:
			return VisitGETFPENVMEM(n);
		case ISD.SET_FPENV_MEM:
			return VisitSETFPENVMEM(n);
		case ISD.FCANONICALIZE:
			return VisitFCANONICALIZE(n);
		case ISD.VECREDUCE_FADD, ISD.VECREDUCE_FMUL, ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND, ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR,
			ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN, ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN, ISD.VECREDUCE_FMAX, ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMAXIMUM,
			ISD.VECREDUCE_FMINIMUM:
			return VisitVECREDUCE(n);
		case ISD.VP_ADD, ISD.VP_AND, ISD.VP_SRA, ISD.VP_SRL, ISD.VP_MUL, ISD.VP_OR, ISD.VP_SDIV, ISD.VP_SHL, ISD.VP_SREM, ISD.VP_SUB, ISD.VP_UDIV, ISD.VP_UREM,
			ISD.VP_XOR, ISD.VP_SMIN, ISD.VP_SMAX, ISD.VP_UMIN, ISD.VP_UMAX, ISD.VP_ABS, ISD.VP_BSWAP, ISD.VP_BITREVERSE, ISD.VP_CTPOP, ISD.VP_CTLZ,
			ISD.VP_CTLZ_ZERO_UNDEF, ISD.VP_CTTZ, ISD.VP_CTTZ_ZERO_UNDEF, ISD.VP_CTTZ_ELTS, ISD.VP_CTTZ_ELTS_ZERO_UNDEF, ISD.VP_FSHL, ISD.VP_FSHR, ISD.VP_SADDSAT,
			ISD.VP_UADDSAT, ISD.VP_SSUBSAT, ISD.VP_USUBSAT, ISD.VP_FADD, ISD.VP_FSUB, ISD.VP_FMUL, ISD.VP_FDIV, ISD.VP_FREM, ISD.VP_FNEG, ISD.VP_FABS,
			ISD.VP_SQRT, ISD.VP_FMA, ISD.VP_FMULADD, ISD.VP_FCOPYSIGN, ISD.VP_FMINNUM, ISD.VP_FMAXNUM, ISD.VP_FMINIMUM, ISD.VP_FMAXIMUM, ISD.VP_FCEIL,
			ISD.VP_FFLOOR, ISD.VP_FROUND, ISD.VP_FROUNDEVEN, ISD.VP_FROUNDTOZERO, ISD.VP_FRINT, ISD.VP_FNEARBYINT, ISD.VP_LRINT, ISD.VP_LLRINT, ISD.VP_FP_TO_UINT,
			ISD.VP_FP_TO_SINT, ISD.VP_UINT_TO_FP, ISD.VP_SINT_TO_FP, ISD.VP_FP_ROUND, ISD.VP_FP_EXTEND, ISD.VP_TRUNCATE, ISD.VP_ZERO_EXTEND, ISD.VP_SIGN_EXTEND,
			ISD.VP_PTRTOINT, ISD.VP_INTTOPTR, ISD.VP_SETCC, ISD.VP_IS_FPCLASS, ISD.VP_STORE, ISD.EXPERIMENTAL_VP_STRIDED_STORE, ISD.VP_SCATTER, ISD.VP_LOAD,
			ISD.VP_LOAD_FF, ISD.EXPERIMENTAL_VP_STRIDED_LOAD, ISD.VP_GATHER, ISD.VP_REDUCE_ADD, ISD.VP_REDUCE_MUL, ISD.VP_REDUCE_AND, ISD.VP_REDUCE_OR,
			ISD.VP_REDUCE_XOR, ISD.VP_REDUCE_SMAX, ISD.VP_REDUCE_SMIN, ISD.VP_REDUCE_UMAX, ISD.VP_REDUCE_UMIN, ISD.VP_REDUCE_FMAX, ISD.VP_REDUCE_FMIN,
			ISD.VP_REDUCE_FMAXIMUM, ISD.VP_REDUCE_FMINIMUM, ISD.VP_REDUCE_FADD, ISD.VP_REDUCE_SEQ_FADD, ISD.VP_REDUCE_FMUL, ISD.VP_REDUCE_SEQ_FMUL, ISD.VP_SELECT,
			ISD.VP_MERGE, ISD.EXPERIMENTAL_VP_SPLICE, ISD.EXPERIMENTAL_VP_REVERSE:
			return VisitVPOp(n);
		default:
			break;
		}
		// clang-format on
		return default;
	}

	SDValue Combine(SDNode n)
	{
		SDValue rv = default;
		if (!mDisableGenericCombines)
			rv = Visit(n);
		// If nothing happened, try a target-specific DAG combine.
		if (rv.mNode == null)
		{
			if ((n.mOpcode >= ISD.BUILTIN_OP_END) || mTLI.HasTargetDAGCombine((int32)n.mOpcode))
			{
				// Expose the DAG combiner to the target combiner impls.
				let dagCombineInfo = scope DAGCombinerInfo(mDAG, mLevel, false, this);
				rv = mTLI.PerformDAGCombine(n, dagCombineInfo);
			}
		}
		// If nothing happened still, try promoting the operation.
		if (rv.mNode == null)
		{
			switch (n.mOpcode)
			{
			case ISD.ADD, ISD.SUB, ISD.MUL, ISD.AND, ISD.OR, ISD.XOR:
				rv = PromoteIntBinOp(SDValue(n, 0));
			case ISD.SHL, ISD.SRA, ISD.SRL:
				rv = PromoteIntShiftOp(SDValue(n, 0));
			case ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.ANY_EXTEND:
				rv = PromoteExtend(SDValue(n, 0));
			case ISD.LOAD:
				if (PromoteLoad(SDValue(n, 0)))
					rv = SDValue(n, 0);
			default:
				break;
			}
		}
		// If N is a commutative binary node, try to eliminate it if the commuted
		// version is already present in the DAG.
		if ((rv.mNode == null) && mTLI.IsCommutativeBinOp(n.mOpcode))
		{
			let n0 = n[0];
			let n1 = n[1];
			// Constant operands are canonicalized to RHS.
			if ((n0 != n1) && ((n0.mNode is ConstantSDNode) || !(n1.mNode is ConstantSDNode)))
			{
				SDValue[?] ops = .(n1, n0);
				let cseNode = mDAG.GetNodeIfExists(n.mOpcode, n.mTypes, ops, n.mFlags);
				if (cseNode != null)
					return SDValue(cseNode, 0);
			}
		}
		return rv;
	}

	/// Given a node, return its input chain if it has one, otherwise return a null
	/// sd operand.
	SDValue GetInputChainForNode(SDNode n)
	{
		let numOps = n.NumOperands;
		if (numOps != 0)
		{
			if (n[0].Type == MVT.Other)
				return n[0];
			if (n[numOps - 1].Type == MVT.Other)
				return n[numOps - 1];
			for (int i = 1; i < (numOps - 1); i++)
			{
				if (n[i].Type == MVT.Other)
					return n[i];
			}
		}
		return default;
	}

	SDValue VisitFCANONICALIZE(SDNode n)
	{
		let operand = n[0];
		let type = operand.Type;
		SDLoc loc = n;
		// Canonicalize undef to quiet NaN.
		if (operand.IsUndef)
		{
			let canonicalQNaN = APFloat.QuietNaN(type.FloatKind);
			return mDAG.GetConstantFP(canonicalQNaN, loc, type);
		}
		return default;
	}

	SDValue VisitTokenFactor(SDNode n)
	{
		// If N has two operands, where one has an input chain equal to the other,
		// the 'other' chain is redundant.
		if (n.NumOperands == 2)
		{
			if (GetInputChainForNode(n[0].mNode) == n[1])
				return n[0];
			if (GetInputChainForNode(n[1].mNode) == n[0])
				return n[1];
		}
		// Don't simplify token factors if optnone.
		if (mOptLevel == CodeGenOptLevel.None)
			return default;
		// Don't simplify the token factor if the node itself has too many operands.
		if (n.NumOperands > cTokenFactorInlineLimit)
			return default;
		// If the sole user is a token factor, we should make sure we have a
		// chance to merge them together. This prevents TF chains from inhibiting
		// optimizations.
		if (n.HasOneUse && (n.FirstUser.mOpcode == ISD.TokenFactor))
			AddToWorklist(n.FirstUser);
		let tfs = scope List<SDNode>();
		// List of token factors to visit.
		let ops = scope List<SDValue>();
		// Ops for replacing token factor.
		let seenOps = scope HashSet<SDNode>();
		var changed = false;
		// If we should replace this token factor.
		// Start out with this token factor.
		tfs.Add(n);
		// Iterate through token factors.  The TFs grows when new token factors are
		// encountered.
		for (int i = 0; i < tfs.Count; i++)
		{
			// Limit number of nodes to inline, to avoid quadratic compile times.
			// We have to add the outstanding Token Factors to Ops, otherwise we might
			// drop Ops from the resulting Token Factors.
			if (ops.Count > cTokenFactorInlineLimit)
			{
				for (int j = i; j < tfs.Count; j++)
					ops.Add(.(tfs[j], 0));
				// Drop unprocessed Token Factors from TFs, so we do not add them to the
				// combiner worklist later.
				tfs.Resize(i);
				break;
			}
			let tf = tfs[i];
			// Check each of the operands.
			for (let op in tf.Operands)
			{
				switch (op.Opcode)
				{
				case ISD.EntryToken:
					changed = true;
				case ISD.TokenFactor:
					if (op.HasOneUse && !tfs.Contains(op.mNode))
					{
						// Queue up for processing.
						tfs.Add(op.mNode);
						changed = true;
						break;
					}
					fallthrough;
				default:
					if (seenOps.Add(op.mNode))
						ops.Add(op);
					else
						changed = true;
				}
			}
		}
		// Re-visit inlined Token Factors, to clean them up in case they have been
		// removed. Skip the first Token Factor, as this is the current node.
		for (int i = 1; i < tfs.Count; i++)
			AddToWorklist(tfs[i]);
		// Remove Nodes that are chained to another node in the list. Do so
		// by walking up chains breath-first stopping when we've seen
		// another operand. In general we must climb to the EntryNode, but we can exit
		// early if we find all remaining work is associated with just one operand as
		// no further pruning is possible.
		// List of nodes to search through and original Ops from which they originate.
		let worklist = scope List<(SDNode, int)>();
		let opWorkCount = scope List<int32>();
		// Count of work for each Op.
		let seenChains = scope HashSet<SDNode>();
		var didPruneOps = false;
		int numLeftToConsider = 0;
		for (let op in ops)
		{
			worklist.Add((op.mNode, numLeftToConsider++));
			opWorkCount.Add(1);
		}
		void Follow(int curIdx, SDNode op, int opNumber)
		{
			var opNumber;
			// If this is an Op, we can remove the op from the list. Remark any
			// search associated with it as from the current OpNumber.
			if (seenOps.Contains(op))
			{
				changed = true;
				didPruneOps = true;
				int origOpNumber = 0;
				while ((origOpNumber < ops.Count) && (ops[origOpNumber].mNode != op))
					origOpNumber++;
				// Re-mark worklist from OrigOpNumber to OpNumber
				for (int i = curIdx + 1; i < worklist.Count; i++)
				{
					if (worklist[i].1 == origOpNumber)
						worklist[i].1 = opNumber;
				}
				opWorkCount[opNumber] += opWorkCount[origOpNumber];
				opWorkCount[origOpNumber] = 0;
				numLeftToConsider--;
			}
			// Add if it's a new chain
			if (seenChains.Add(op))
			{
				opWorkCount[opNumber]++;
				worklist.Add((op, opNumber));
			}
		}
		for (int i = 0; (i < worklist.Count) && (i < 1024); i++)
		{
			// We need at least be consider at least 2 Ops to prune.
			if (numLeftToConsider <= 1)
				break;
			let curNode = worklist[i].0;
			let curOpNumber = worklist[i].1;
			switch (curNode.mOpcode)
			{
			case ISD.EntryToken:
				numLeftToConsider++;
			case ISD.TokenFactor:
				for (let op in curNode.Operands)
					Follow(i, op.mNode, curOpNumber);
			case ISD.LIFETIME_START, ISD.LIFETIME_END, ISD.CopyFromReg, ISD.CopyToReg:
				Follow(i, curNode[0].mNode, curOpNumber);
			default:
				if (let memNode = curNode as MemSDNode)
					Follow(i, memNode.Chain.mNode, curOpNumber);
			}
			opWorkCount[curOpNumber]--;
			if (opWorkCount[curOpNumber] == 0)
				numLeftToConsider--;
		}
		// If we've changed things around then replace token factor.
		if (changed)
		{
			SDValue result = default;
			if (ops.IsEmpty)
			{
				// The entry token is the only possible outcome.
				result = mDAG.EntryNode;
			}
			else
			{
				if (didPruneOps)
				{
					let prunedOps = scope List<SDValue>();
					for (let op in ops)
					{
						if (!seenChains.Contains(op.mNode))
							prunedOps.Add(op);
					}
					result = mDAG.GetTokenFactor(n, prunedOps);
				}
				else
					result = mDAG.GetTokenFactor(n, ops);
			}
			return result;
		}
		return default;
	}

	/// MERGE_VALUES can always be eliminated.
	SDValue VisitMERGEVALUES(SDNode n)
	{
		let deadNodes = scope WorklistRemover(this);
		// Replacing results may cause a different MERGE_VALUES to suddenly
		// be CSE'd with N, and carry its uses with it. Iterate until no
		// uses remain, to ensure that the node can be safely deleted.
		// First add the users of this node to the work list so that they
		// can be tried again once they have new operands.
		AddUsersToWorklist(n);
		repeat
		{
			// Do as a single replacement to avoid rewalking use lists.
			let ops = scope List<SDValue>(n.Operands);
			mDAG.ReplaceAllUsesWith(n, ops);
		}
		while (!n.UseEmpty);
		DeleteAndRecombine(n);
		return SDValue(n, 0);
		// Return N so it doesn't get rechecked!
	}

	/// If \p N is a ConstantSDNode with isOpaque() == false return it casted to a
	/// ConstantSDNode pointer else nullptr.
	ConstantSDNode GetAsNonOpaqueConstant(SDValue n)
	{
		var n;
		let constValue = n.mNode as ConstantSDNode;
		return ((constValue != null) && !constValue.IsOpaque) ? constValue : null;
	}

	/// isTruncateOf - If N is a truncate of some other value, return true, record
	/// the value being truncated in Op and which of Op's bits are zero/one in Known.
	/// This function computes KnownBits to avoid a duplicated call to
	/// computeKnownBits in the caller.
	bool IsTruncateOf(SelectionDAG dag, SDValue n, ref SDValue op, ref KnownBits known)
	{
		if (n.mNode.mOpcode == ISD.TRUNCATE)
		{
			op = n.mNode[0];
			known = dag.ComputeKnownBits(op);
			if (n.mNode.mFlags.Has(.NoUnsignedWrap))
				known.mZero.SetBitsFrom(n.ScalarBits);
			return true;
		}
		if ((n.Type.Scalar != MVT.i1) || !SDMatch(n, m_c_SetCC(m_Value(ref op), m_Zero(), m_SpecificCondCode(CondCode.SETNE))))
			return false;
		known = dag.ComputeKnownBits(op);
		return (known.mZero | 1).IsAllOnes;
	}

	/// Return true if 'Use' is a load or a store that uses N as its base pointer
	/// and that N may be folded in the load / store addressing mode.
	bool CanFoldInAddressingMode(SDNode n, SDNode use, SelectionDAG dag, TargetLowering tli)
	{
		EVT type = default;
		int asValue = 0;
		if (let ld = use as LoadSDNode)
		{
			if (ld.IsIndexed || (ld.BasePtr.mNode != n))
				return false;
			type = ld.mMemoryVT;
			asValue = ld.AddressSpace;
		}
		else if (let st = use as StoreSDNode)
		{
			if (st.IsIndexed || (st.BasePtr.mNode != n))
				return false;
			type = st.mMemoryVT;
			asValue = st.AddressSpace;
		}
		else if (let ld = use as MaskedLoadSDNode)
		{
			if (ld.IsIndexed || (ld.BasePtr.mNode != n))
				return false;
			type = ld.mMemoryVT;
			asValue = ld.AddressSpace;
		}
		else if (let st = use as MaskedStoreSDNode)
		{
			if (st.IsIndexed || (st.BasePtr.mNode != n))
				return false;
			type = st.mMemoryVT;
			asValue = st.AddressSpace;
		}
		else
			return false;
		AddrMode am = default;
		if (n.IsAnyAdd)
		{
			am.mHasBaseReg = true;
			let offset = n[1].mNode as ConstantSDNode;
			if (offset != null)
				am.mBaseOffset = offset.SExtValue;
			else
				am.mScale = 1;
		}
		else if (n.mOpcode == ISD.SUB)
		{
			am.mHasBaseReg = true;
			let offset = n[1].mNode as ConstantSDNode;
			if (offset != null)
				am.mBaseOffset = -offset.SExtValue;
			else
				am.mScale = 1;
		}
		else
			return false;
		return tli.IsLegalAddressingMode(dag.mDataLayout, am, type.GetType(dag.mContext), asValue);
	}

	/// This inverts a canonicalization in IR that replaces a variable select arm
	/// with an identity constant. Codegen improves if we re-use the variable
	/// operand rather than load a constant. This can also be converted into a
	/// masked vector operation if the target supports it.
	SDValue FoldSelectWithIdentityConstant(SDNode n, SelectionDAG dag, bool shouldCommuteOperands)
	{
		var n0 = n[0];
		var n1 = n[1];
		// Match a select as operand 1. The identity constant that we are looking for
		// is only valid as operand 1 of a non-commutative binop.
		if (shouldCommuteOperands)
			Swap!(n0, n1);
		SDValue cond = default;
		SDValue tVal = default;
		SDValue fVal = default;
		if (!SDMatch(n1, m_OneUse(m_SelectLike(m_Value(ref cond), m_Value(ref tVal), m_Value(ref fVal)))))
			return default;
		// We can't hoist all instructions because of immediate UB (not speculatable).
		// For example div/rem by zero.
		if (!dag.IsSafeToSpeculativelyExecuteNode(n))
			return default;
		int32 selOpcode = n1.Opcode;
		int32 opcode = n.mOpcode;
		let type = n.GetType(0);
		let tli = dag.mTLI;
		// This transform increases uses of N0, so freeze it to be safe.
		// binop N0, (vselect Cond, IDC, FVal) --> vselect Cond, N0, (binop N0, FVal)
		int opNo = shouldCommuteOperands ? 0 : 1;
		if (SDPattern.IsNeutralConstant(opcode, n.mFlags, tVal, opNo) && tli.ShouldFoldSelectWithIdentityConstant(opcode, type, selOpcode, n0, fVal))
		{
			let f0 = dag.GetFreeze(n0);
			let newBO = dag.GetNode(opcode, n, type, f0, fVal, n.mFlags);
			return dag.GetSelect(n, type, cond, f0, newBO);
		}
		// binop N0, (vselect Cond, TVal, IDC) --> vselect Cond, (binop N0, TVal), N0
		if (SDPattern.IsNeutralConstant(opcode, n.mFlags, fVal, opNo) && tli.ShouldFoldSelectWithIdentityConstant(opcode, type, selOpcode, n0, tVal))
		{
			let f0 = dag.GetFreeze(n0);
			let newBO = dag.GetNode(opcode, n, type, f0, tVal, n.mFlags);
			return dag.GetSelect(n, type, cond, newBO, f0);
		}
		return default;
	}

	SDValue FoldBinOpIntoSelect(SDNode bo)
	{
		let tli = mDAG.mTLI;
		let sel = FoldSelectWithIdentityConstant(bo, mDAG, false);
		if (sel.IsValid)
			return sel;
		if (tli.IsCommutativeBinOp(bo.mOpcode))
		{
			let sel = FoldSelectWithIdentityConstant(bo, mDAG, true);
			if (sel.IsValid)
				return sel;
		}
		// Don't do this unless the old select is going away. We want to eliminate the
		// binary operator, not replace a binop with a select.
		// TODO: Handle ISD::SELECT_CC.
		int selOpNo = 0;
		var sel = bo[0];
		int32 binOpcode = bo.mOpcode;
		if ((sel.Opcode != ISD.SELECT) || !sel.HasOneUse)
		{
			selOpNo = 1;
			sel = bo[1];
			// Peek through trunc to shift amount type.
			if (((binOpcode == ISD.SHL) || (binOpcode == ISD.SRA) || (binOpcode == ISD.SRL)) && sel.HasOneUse)
			{
				// This is valid when the truncated bits of x are already zero.
				SDValue op = default;
				KnownBits known = default;
				if (IsTruncateOf(mDAG, sel, ref op, ref known) && (known.CountMaxActiveBits < sel.ScalarBits))
					sel = op;
			}
		}
		if ((sel.Opcode != ISD.SELECT) || !sel.HasOneUse)
			return default;
		let ct = sel[1];
		if (!IsConstantOrConstantVector(ct, true) && !mDAG.IsConstantFPBuildVectorOrConstantFP(ct))
			return default;
		let cf = sel[2];
		if (!IsConstantOrConstantVector(cf, true) && !mDAG.IsConstantFPBuildVectorOrConstantFP(cf))
			return default;
		// Bail out if any constants are opaque because we can't constant fold those.
		// The exception is "and" and "or" with either 0 or -1 in which case we can
		// propagate non constant operands into select. I.e.:
		// and (select Cond, 0, -1), X --> select Cond, 0, X
		// or X, (select Cond, -1, 0) --> select Cond, -1, X
		let canFoldNonConst = ((binOpcode == ISD.AND) || (binOpcode == ISD.OR)) && ((SDPattern.IsNullOrNullSplat(ct) &&
			SDPattern.IsAllOnesOrAllOnesSplat(cf)) || (SDPattern.IsNullOrNullSplat(cf) && SDPattern.IsAllOnesOrAllOnesSplat(ct)));
		let cbo = bo[selOpNo ^ 1];
		if (!canFoldNonConst && !IsConstantOrConstantVector(cbo, true) && !mDAG.IsConstantFPBuildVectorOrConstantFP(cbo))
			return default;
		SDLoc loc = sel;
		SDValue newCT = default;
		SDValue newCF = default;
		let type = bo.GetType(0);
		if (canFoldNonConst)
		{
			// If CBO is an opaque constant, we can't rely on getNode to constant fold.
			if (((binOpcode == ISD.AND) && SDPattern.IsNullOrNullSplat(ct)) || ((binOpcode == ISD.OR) && SDPattern.IsAllOnesOrAllOnesSplat(ct)))
				newCT = ct;
			else
				newCT = cbo;
			if (((binOpcode == ISD.AND) && SDPattern.IsNullOrNullSplat(cf)) || ((binOpcode == ISD.OR) && SDPattern.IsAllOnesOrAllOnesSplat(cf)))
				newCF = cf;
			else
				newCF = cbo;
		}
		else
		{
			// We have a select-of-constants followed by a binary operator with a
			// constant. Eliminate the binop by pulling the constant math into the
			// select. Example: add (select Cond, CT, CF), CBO --> select Cond, CT +
			// CBO, CF + CBO
			newCT = (selOpNo != 0) ? mDAG.FoldConstantArithmetic(binOpcode, loc, type, SDValue[?](cbo, ct)) : mDAG.FoldConstantArithmetic(binOpcode, loc, type,
				SDValue[?](ct, cbo));
			if (!newCT.IsValid)
				return default;
			newCF = (selOpNo != 0) ? mDAG.FoldConstantArithmetic(binOpcode, loc, type, SDValue[?](cbo, cf)) : mDAG.FoldConstantArithmetic(binOpcode, loc, type,
				SDValue[?](cf, cbo));
			if (!newCF.IsValid)
				return default;
		}
		return mDAG.GetSelect(loc, type, sel[0], newCT, newCF, bo.mFlags);
	}

	SDValue FoldAddSubBoolOfMaskedVal(SDNode n, SDLoc loc, SelectionDAG dag)
	{
		// Match a constant operand and a zext operand for the math instruction:
		// add Z, C
		// sub C, Z
		let isAdd = n.mOpcode == ISD.ADD;
		var c = isAdd ? n[1] : n[0];
		let z = isAdd ? n[0] : n[1];
		let cn = c.mNode as ConstantSDNode;
		if ((cn == null) || (z.Opcode != ISD.ZERO_EXTEND))
			return default;
		// Match the zext operand as a setcc of a boolean.
		if (z[0].Type != MVT.i1)
			return default;
		// Match the compare as: setcc (X & 1), 0, eq.
		if (!SDMatch(z[0], m_SetCC(m_And(m_Value(), m_One()), m_Zero(), m_SpecificCondCode(CondCode.SETEQ))))
			return default;
		// We are adding/subtracting a constant and an inverted low bit. Turn that
		// into a subtract/add of the low bit with incremented/decremented constant:
		// add (zext i1 (seteq (X & 1), 0)), C --> sub C+1, (zext (X & 1))
		// sub C, (zext i1 (seteq (X & 1), 0)) --> add C-1, (zext (X & 1))
		let type = c.Type;
		let lowBit = dag.GetZExtOrTrunc(z[0][0], loc, type);
		let c1 = isAdd ? dag.GetConstant(cn.APIntValue + 1, loc, type) : dag.GetConstant(cn.APIntValue - 1, loc, type);
		return dag.GetNode(isAdd ? ISD.SUB : ISD.ADD, loc, type, c1, lowBit);
	}

	/// Attempt to form avgceil(A, B) from (A | B) - ((A ^ B) >> 1)
	SDValue FoldSubToAvg(SDNode n, SDLoc loc)
	{
		let n0 = n[0];
		let type = n0.Type;
		SDValue a = default;
		SDValue b = default;
		if ((!mLegalOperations || HasOperation(ISD.AVGCEILU, type)) && SDMatch(n, m_Sub(m_Or(m_Value(ref a), m_Value(ref b)), m_Srl(m_Xor(m_Deferred(ref a),
			m_Deferred(ref b)), m_One()))))
			return mDAG.GetNode(ISD.AVGCEILU, loc, type, a, b);
		if ((!mLegalOperations || HasOperation(ISD.AVGCEILS, type)) && SDMatch(n, m_Sub(m_Or(m_Value(ref a), m_Value(ref b)), m_Sra(m_Xor(m_Deferred(ref a),
			m_Deferred(ref b)), m_One()))))
			return mDAG.GetNode(ISD.AVGCEILS, loc, type, a, b);
		return default;
	}
}
