// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGISel.cpp, llvm/include/llvm/CodeGen/SelectionDAGISel.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Where to go on when a match fails.
struct MatchScope
{
	/// FailIndex - If this match fails, this is the index to continue with.
	public int mFailIndex;
	/// The node stack when the scope was formed, as a part of the list that all scopes share.
	public int mFirstNode, mNumNodes;
	/// NumRecordedNodes - The number of recorded nodes when the scope was formed.
	public int mNumRecordedNodes;
	/// NumMatchedMemRefs - The number of matched memref entries.
	public int mNumMatchedMemRefs;
	/// InputChain/InputGlue - The current chain/glue
	public SDValue mInputChain, mInputGlue;
	/// HasChainNodesMatched - True if the ChainNodesMatched list is non-empty.
	public bool mHasChainNodesMatched;
}

/// A DAG update listener to keep the matching state
/// (i.e. RecordedNodes and MatchScope) uptodate if the target is allowed to
/// change the DAG while matching.  X86 addressing mode matcher is an example
/// for this.
class MatchStateUpdater : DAGUpdateListener
{
	SDNode* mNodeToMatch;
	List<(SDValue, SDNode)> mRecordedNodes;
	List<SDValue> mScopeNodes;

	public this(SelectionDAG dag, SDNode* nodeToMatch, List<(SDValue, SDNode)> recordedNodes, List<SDValue> scopeNodes) : base(dag)
	{
		mNodeToMatch = nodeToMatch;
		mRecordedNodes = recordedNodes;
		mScopeNodes = scopeNodes;
	}

	public override void NodeDeleted(SDNode node, SDNode replacement)
	{
		// Some early-returns here to avoid the search if we deleted the node or
		// if the update comes from MorphNodeTo (MorphNodeTo is the last thing we
		// do, so it's unnecessary to update matching state at that point).
		// Neither of these can occur currently because we only install this
		// update listener during matching a complex patterns.
		if ((replacement == null) || replacement.IsMachineOpcode)
			return;
		// Check if NodeToMatch was updated.
		if (node == *mNodeToMatch)
			*mNodeToMatch = replacement;
		// Performing linear search here does not matter because we almost never
		// run this code.  You'd have to have a CSE during complex pattern
		// matching.
		for (var recorded in ref mRecordedNodes)
		{
			if (recorded.0.mNode == node)
				recorded.0.mNode = replacement;
		}
		for (var value in ref mScopeNodes)
		{
			if (value.mNode == node)
				value.mNode = replacement;
		}
	}
}

/// SelectionDAGISel - This is the common base class used for SelectionDAG-based
/// pattern-matching instruction selectors.
abstract class SelectionDAGISel
{
	// What the matcher table consists of
	public const int32 OPC_Scope = 0;
	public const int32 OPC_RecordNode = 1;
	public const int32 OPC_RecordChild0 = 2;
	public const int32 OPC_RecordChild1 = 3;
	public const int32 OPC_RecordChild2 = 4;
	public const int32 OPC_RecordChild3 = 5;
	public const int32 OPC_RecordChild4 = 6;
	public const int32 OPC_RecordChild5 = 7;
	public const int32 OPC_RecordChild6 = 8;
	public const int32 OPC_RecordChild7 = 9;
	public const int32 OPC_RecordMemRef = 10;
	public const int32 OPC_CaptureGlueInput = 11;
	public const int32 OPC_CaptureDeactivationSymbol = 12;
	public const int32 OPC_MoveChild = 13;
	public const int32 OPC_MoveChild0 = 14;
	public const int32 OPC_MoveChild1 = 15;
	public const int32 OPC_MoveChild2 = 16;
	public const int32 OPC_MoveChild3 = 17;
	public const int32 OPC_MoveChild4 = 18;
	public const int32 OPC_MoveChild5 = 19;
	public const int32 OPC_MoveChild6 = 20;
	public const int32 OPC_MoveChild7 = 21;
	public const int32 OPC_MoveSibling = 22;
	public const int32 OPC_MoveSibling0 = 23;
	public const int32 OPC_MoveSibling1 = 24;
	public const int32 OPC_MoveSibling2 = 25;
	public const int32 OPC_MoveSibling3 = 26;
	public const int32 OPC_MoveSibling4 = 27;
	public const int32 OPC_MoveSibling5 = 28;
	public const int32 OPC_MoveSibling6 = 29;
	public const int32 OPC_MoveSibling7 = 30;
	public const int32 OPC_MoveParent = 31;
	public const int32 OPC_CheckSame = 32;
	public const int32 OPC_CheckChild0Same = 33;
	public const int32 OPC_CheckChild1Same = 34;
	public const int32 OPC_CheckChild2Same = 35;
	public const int32 OPC_CheckChild3Same = 36;
	public const int32 OPC_CheckPatternPredicate = 37;
	public const int32 OPC_CheckPatternPredicate0 = 38;
	public const int32 OPC_CheckPatternPredicate1 = 39;
	public const int32 OPC_CheckPatternPredicate2 = 40;
	public const int32 OPC_CheckPatternPredicate3 = 41;
	public const int32 OPC_CheckPatternPredicate4 = 42;
	public const int32 OPC_CheckPatternPredicate5 = 43;
	public const int32 OPC_CheckPatternPredicate6 = 44;
	public const int32 OPC_CheckPatternPredicate7 = 45;
	public const int32 OPC_CheckPatternPredicateTwoByte = 46;
	public const int32 OPC_CheckPredicate = 47;
	public const int32 OPC_CheckPredicate0 = 48;
	public const int32 OPC_CheckPredicate1 = 49;
	public const int32 OPC_CheckPredicate2 = 50;
	public const int32 OPC_CheckPredicate3 = 51;
	public const int32 OPC_CheckPredicate4 = 52;
	public const int32 OPC_CheckPredicate5 = 53;
	public const int32 OPC_CheckPredicate6 = 54;
	public const int32 OPC_CheckPredicate7 = 55;
	public const int32 OPC_CheckPredicateWithOperands = 56;
	public const int32 OPC_CheckOpcode = 57;
	public const int32 OPC_SwitchOpcode = 58;
	public const int32 OPC_CheckType = 59;
	public const int32 OPC_CheckTypeI32 = 60;
	public const int32 OPC_CheckTypeI64 = 61;
	public const int32 OPC_CheckTypeRes = 62;
	public const int32 OPC_SwitchType = 63;
	public const int32 OPC_CheckChild0Type = 64;
	public const int32 OPC_CheckChild1Type = 65;
	public const int32 OPC_CheckChild2Type = 66;
	public const int32 OPC_CheckChild3Type = 67;
	public const int32 OPC_CheckChild4Type = 68;
	public const int32 OPC_CheckChild5Type = 69;
	public const int32 OPC_CheckChild6Type = 70;
	public const int32 OPC_CheckChild7Type = 71;
	public const int32 OPC_CheckChild0TypeI32 = 72;
	public const int32 OPC_CheckChild1TypeI32 = 73;
	public const int32 OPC_CheckChild2TypeI32 = 74;
	public const int32 OPC_CheckChild3TypeI32 = 75;
	public const int32 OPC_CheckChild4TypeI32 = 76;
	public const int32 OPC_CheckChild5TypeI32 = 77;
	public const int32 OPC_CheckChild6TypeI32 = 78;
	public const int32 OPC_CheckChild7TypeI32 = 79;
	public const int32 OPC_CheckChild0TypeI64 = 80;
	public const int32 OPC_CheckChild1TypeI64 = 81;
	public const int32 OPC_CheckChild2TypeI64 = 82;
	public const int32 OPC_CheckChild3TypeI64 = 83;
	public const int32 OPC_CheckChild4TypeI64 = 84;
	public const int32 OPC_CheckChild5TypeI64 = 85;
	public const int32 OPC_CheckChild6TypeI64 = 86;
	public const int32 OPC_CheckChild7TypeI64 = 87;
	public const int32 OPC_CheckInteger = 88;
	public const int32 OPC_CheckChild0Integer = 89;
	public const int32 OPC_CheckChild1Integer = 90;
	public const int32 OPC_CheckChild2Integer = 91;
	public const int32 OPC_CheckChild3Integer = 92;
	public const int32 OPC_CheckChild4Integer = 93;
	public const int32 OPC_CheckCondCode = 94;
	public const int32 OPC_CheckChild2CondCode = 95;
	public const int32 OPC_CheckValueType = 96;
	public const int32 OPC_CheckComplexPat = 97;
	public const int32 OPC_CheckComplexPat0 = 98;
	public const int32 OPC_CheckComplexPat1 = 99;
	public const int32 OPC_CheckComplexPat2 = 100;
	public const int32 OPC_CheckComplexPat3 = 101;
	public const int32 OPC_CheckComplexPat4 = 102;
	public const int32 OPC_CheckComplexPat5 = 103;
	public const int32 OPC_CheckComplexPat6 = 104;
	public const int32 OPC_CheckComplexPat7 = 105;
	public const int32 OPC_CheckAndImm = 106;
	public const int32 OPC_CheckOrImm = 107;
	public const int32 OPC_CheckImmAllOnesV = 108;
	public const int32 OPC_CheckImmAllZerosV = 109;
	public const int32 OPC_CheckFoldableChainNode = 110;
	public const int32 OPC_EmitInteger = 111;
	public const int32 OPC_EmitIntegerI8 = 112;
	public const int32 OPC_EmitIntegerI16 = 113;
	public const int32 OPC_EmitIntegerI32 = 114;
	public const int32 OPC_EmitIntegerI64 = 115;
	public const int32 OPC_EmitRegister = 116;
	public const int32 OPC_EmitRegisterI32 = 117;
	public const int32 OPC_EmitRegisterI64 = 118;
	public const int32 OPC_EmitRegister2 = 119;
	public const int32 OPC_EmitConvertToTarget = 120;
	public const int32 OPC_EmitConvertToTarget0 = 121;
	public const int32 OPC_EmitConvertToTarget1 = 122;
	public const int32 OPC_EmitConvertToTarget2 = 123;
	public const int32 OPC_EmitConvertToTarget3 = 124;
	public const int32 OPC_EmitConvertToTarget4 = 125;
	public const int32 OPC_EmitConvertToTarget5 = 126;
	public const int32 OPC_EmitConvertToTarget6 = 127;
	public const int32 OPC_EmitConvertToTarget7 = 128;
	public const int32 OPC_EmitMergeInputChains = 129;
	public const int32 OPC_EmitMergeInputChains1_0 = 130;
	public const int32 OPC_EmitMergeInputChains1_1 = 131;
	public const int32 OPC_EmitMergeInputChains1_2 = 132;
	public const int32 OPC_EmitCopyToReg = 133;
	public const int32 OPC_EmitCopyToReg0 = 134;
	public const int32 OPC_EmitCopyToReg1 = 135;
	public const int32 OPC_EmitCopyToReg2 = 136;
	public const int32 OPC_EmitCopyToReg3 = 137;
	public const int32 OPC_EmitCopyToReg4 = 138;
	public const int32 OPC_EmitCopyToReg5 = 139;
	public const int32 OPC_EmitCopyToReg6 = 140;
	public const int32 OPC_EmitCopyToReg7 = 141;
	public const int32 OPC_EmitCopyToRegTwoByte = 142;
	public const int32 OPC_EmitNodeXForm = 143;
	public const int32 OPC_EmitNode = 144;
	public const int32 OPC_EmitNode0 = 145;
	public const int32 OPC_EmitNode1 = 146;
	public const int32 OPC_EmitNode2 = 147;
	public const int32 OPC_EmitNode1None = 148;
	public const int32 OPC_EmitNode2None = 149;
	public const int32 OPC_EmitNode0Chain = 150;
	public const int32 OPC_EmitNode1Chain = 151;
	public const int32 OPC_EmitNode2Chain = 152;
	public const int32 OPC_MorphNodeTo = 153;
	public const int32 OPC_MorphNodeTo0 = 154;
	public const int32 OPC_MorphNodeTo1 = 155;
	public const int32 OPC_MorphNodeTo2 = 156;
	public const int32 OPC_MorphNodeTo1None = 157;
	public const int32 OPC_MorphNodeTo2None = 158;
	public const int32 OPC_MorphNodeTo0Chain = 159;
	public const int32 OPC_MorphNodeTo1Chain = 160;
	public const int32 OPC_MorphNodeTo2Chain = 161;
	public const int32 OPC_MorphNodeTo1GlueInput = 162;
	public const int32 OPC_MorphNodeTo2GlueInput = 163;
	public const int32 OPC_MorphNodeTo1GlueOutput = 164;
	public const int32 OPC_MorphNodeTo2GlueOutput = 165;
	public const int32 OPC_CompleteMatch = 166;
	public const int32 OPC_Coverage = 167;

	/// What EmitNode and MorphNodeTo add to the node.
	public const int32 OPFL_None = 0;
	public const int32 OPFL_Chain = 1;
	public const int32 OPFL_GlueInput = 2;
	public const int32 OPFL_GlueOutput = 4;
	public const int32 OPFL_MemRefs = 8;
	public const int32 OPFL_Variadic0 = 16;
	public const int32 OPFL_Variadic1 = 32;
	public const int32 OPFL_Variadic2 = 48;
	public const int32 OPFL_Variadic3 = 64;
	public const int32 OPFL_Variadic4 = 80;
	public const int32 OPFL_Variadic5 = 96;
	public const int32 OPFL_Variadic6 = 112;
	public const int32 OPFL_Variadic7 = 128;
	public const int32 OPFL_VariadicInfo = 240;

	public const int cStackMapConstantOp = 2;
	/// Chain, text, !srcloc and flags come before the groups of operands of INLINEASM.
	const int cInlineAsmFirstOperand = 4;

	public TargetMachine mTM;
	public TargetLowering mTLI;
	public TargetInstrInfo mTII;
	public CodeGenOptLevel mOptLevel;
	public MachineFunction mMF;
	public SelectionDAG mDAG;
	/// DAGSize - Size of DAG being instruction selected.
	protected int mDAGSize;
	/// The node that is being selected. All after it are done. Null is the end of the list.
	SDNode mISelPosition;
	/// OpcodeOffset - This is a cache used to dispatch efficiently into isel
	/// state machines that start with a OPC_SwitchOpcode node.
	List<int> mOpcodeOffset = new .() ~ delete _;

	class ISelUpdater : DAGUpdateListener
	{
		SelectionDAGISel mSelector;

		public this(SelectionDAGISel selector) : base(selector.mDAG)
		{
			mSelector = selector;
		}

		/// NodeDeleted - Handle nodes deleted from the graph. If the node being
		/// deleted is the current ISelPosition node, update ISelPosition.
		public override void NodeDeleted(SDNode node, SDNode replacement)
		{
			if (mSelector.mISelPosition == node)
				mSelector.mISelPosition = node.mNextNode;
		}

		/// NodeInserted - Handle new nodes inserted into the graph: propagate
		/// metadata from root nodes that also applies to new nodes, in case the root
		/// is later deleted.
		public override void NodeInserted(SDNode node)
		{
			if (mSelector.mISelPosition != null)
				mDAG.CopyExtraInfo(mSelector.mISelPosition, node);
		}
	}

	/// Has to be called before a function is selected.
	public virtual void SetFunction(MachineFunction func, SelectionDAG dag)
	{
		mMF = func;
		mDAG = dag;
		mTLI = dag.mTLI;
		mTII = func.mInstrInfo;
	}

	/// Has to be called before a block is selected.
	protected virtual void SetOptForSize(bool optForSize) => mDAG.mOptForSize = optForSize;

	public this(TargetMachine tm, CodeGenOptLevel optLevel)
	{
		mTM = tm;
		mOptLevel = optLevel;
	}

	/// PreprocessISelDAG - This hook allows targets to hack on the graph before
	/// instruction selection starts.
	protected virtual void PreprocessISelDAG()
	{
	}

	/// PostprocessISelDAG() - This hook allows the target to hack on the graph
	/// right after selection.
	protected virtual void PostprocessISelDAG()
	{
	}

	/// Main hook for targets to transform nodes into machine nodes.
	protected abstract void Select(SDNode node);

	/// Select the specified address as a target addressing mode, according to the specified constraint.
	/// If this does not match or is not implemented, return true.
	protected virtual bool SelectInlineAsmMemoryOperand(SDValue op, int constraint, List<SDValue> outOps) => true;

	// What the matcher table refers to by number

	protected abstract bool CheckPatternPredicate(int predNo);
	protected abstract bool CheckNodePredicate(SDValue op, int predNo);
	protected abstract bool CheckComplexPattern(SDNode root, SDNode parent, SDValue n, int patternNo, List<(SDValue, SDNode)> result);
	protected abstract SDValue RunSDNodeXForm(SDValue v, int xFormNo);

	protected virtual bool CheckNodePredicateWithOperands(SDValue op, int predNo, Span<SDValue> operands)
	{
		Runtime.FatalError("the target has no predicates with operands");
	}

	/// Return true if complex patterns for this target can mutate the
	/// DAG.
	protected virtual bool ComplexPatternFuncMutatesDAG() => false;

	/// getNumFixedFromVariadicInfo - Transform an EmitNode flags word into the
	/// number of fixed arity values that should be skipped when copying from the
	/// root.
	static int GetNumFixedFromVariadicInfo(int flags) => ((flags & OPFL_VariadicInfo) >> 4) - 1;

	/// ReplaceUses - replace all uses of the old node F with the use
	/// of the new node T.
	protected void ReplaceUses(SDValue from, SDValue to)
	{
		mDAG.ReplaceAllUsesOfValueWith(from, to);
		EnforceNodeIdInvariant(to.mNode);
	}

	protected void ReplaceUses(SDNode from, SDNode to)
	{
		mDAG.ReplaceAllUsesWith(from, to);
		EnforceNodeIdInvariant(to);
	}

	/// Replace all uses of \c F with \c T, then remove \c F from the DAG.
	protected void ReplaceNode(SDNode from, SDNode to)
	{
		mDAG.ReplaceAllUsesWith(from, to);
		EnforceNodeIdInvariant(to);
		mDAG.RemoveDeadNode(from);
	}

	/// This function is used to enforce the topological node id property
	/// leveraged during instruction selection. Before the selection process all
	/// nodes are given a non-negative id such that all nodes have a greater id than
	/// their operands. As this holds transitively we can prune checks that a node N
	/// is a predecessor of M another by not recursively checking through M's
	/// operands if N's ID is larger than M's ID. This significantly improves
	/// performance of various legality checks (e.g. IsLegalToFold / UpdateChains).
	/// However, when we fuse multiple nodes into a single node during the
	/// selection we may induce a predecessor relationship between inputs and
	/// outputs of distinct nodes being merged, violating the topological property.
	/// Should a fused node have a successor which has yet to be selected,
	/// our legality checks would be incorrect. To avoid this we mark all unselected
	/// successor nodes, i.e. id != -1, as invalid for pruning by bit-negating (x =>
	/// (-(x+1))) the ids and modify our pruning check to ignore negative Ids of M.
	/// We use bit-negation to more clearly enforce that node id -1 can only be
	/// achieved by selected nodes. As the conversion is reversable to the original
	/// Id, topological pruning can still be leveraged when looking for unselected
	/// nodes. This method is called internally in all ISel replacement related
	/// functions.
	protected static void EnforceNodeIdInvariant(SDNode node)
	{
		let nodes = scope List<SDNode>();
		nodes.Add(node);
		while (!nodes.IsEmpty)
		{
			let n = nodes.PopBack();
			for (let u in n.Users)
			{
				let uId = u.mNodeID;
				if (uId > 0)
				{
					InvalidateNodeId(u);
					nodes.Add(u);
				}
			}
		}
	}

	/// InvalidateNodeId - As explained in EnforceNodeIdInvariant, mark a
	/// NodeId with the equivalent node id which is invalid for topological
	/// pruning.
	protected static void InvalidateNodeId(SDNode n)
	{
		n.mNodeID = -(n.mNodeID + 1);
	}

	/// getUninvalidatedNodeId - get original uninvalidated node id.
	protected static int GetUninvalidatedNodeId(SDNode n)
	{
		let id = n.mNodeID;
		if (id < -1)
			return -(id + 1);
		return id;
	}

	public void DoInstructionSelection()
	{
		PreprocessISelDAG();
		// Select target instructions for the DAG.
		{
			// Number all nodes with a topological order and set DAGSize.
			mDAGSize = mDAG.AssignTopologicalOrder();
			// Create a dummy node (which is not added to allnodes), that adds
			// a reference to the root node, preventing it from being deleted,
			// and tracking any changes of the root.
			let dummy = scope HandleSDNode(mDAG.Root);
			mISelPosition = mDAG.Root.mNode.mNextNode;
			// Make sure that ISelPosition gets properly updated when nodes are deleted
			// in calls made from this function. New nodes inherit relevant metadata.
			let isu = scope ISelUpdater(this);
			// The AllNodes list is now topological-sorted. Visit the
			// nodes by starting at the end of the list (the root of the
			// graph) and preceding back toward the beginning (the entry
			// node).
			while (mISelPosition != mDAG.FirstNode)
			{
				mISelPosition = (mISelPosition == null) ? mDAG.LastNode : mISelPosition.mPrevNode;
				var node = mISelPosition;
				// Skip dead nodes. DAGCombiner is expected to eliminate all dead nodes,
				// but there are currently some corner cases that it misses. Also, this
				// makes it theoretically possible to disable the DAGCombiner.
				if (node.UseEmpty)
					continue;
				// We rely on topological ordering of node ids for checking for
				// cycles when fusing nodes during selection. All unselected nodes
				// successors of an already selected node should have a negative id.
				// This assertion will catch such cases. If this assertion triggers
				// it is likely you using DAG-level Value/Node replacement functions
				// (versus equivalent ISEL replacement) in backend-specific
				// selections. See comment in EnforceNodeIdInvariant for more
				// details.
				// When we are using non-default rounding modes or FP exception behavior
				// FP operations are represented by StrictFP pseudo-operations.  For
				// targets that do not (yet) understand strict FP operations directly,
				// we convert them to normal FP opcodes instead at this point.  This
				// will allow them to be handled by existing target-specific instruction
				// selectors.
				if (!mTLI.mIsStrictFPEnabled && node.IsStrictFPOpcode)
				{
					// For some opcodes, we need to call TLI->getOperationAction using
					// the first operand type instead of the result type.  Note that this
					// must match what SelectionDAGLegalize::LegalizeOp is doing.
					EVT actionVT = default;
					switch (node.mOpcode)
					{
					case ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.STRICT_LRINT, ISD.STRICT_LLRINT, ISD.STRICT_LROUND, ISD.STRICT_LLROUND, ISD.STRICT_FSETCC,
						ISD.STRICT_FSETCCS:
						actionVT = node[1].Type;
					default:
						actionVT = node.GetType(0);
					}
					if (mTLI.GetOperationAction(node.mOpcode, actionVT) == LegalizeAction.Expand)
						node = mDAG.MutateStrictFPToFP(node);
				}
				Select(node);
			}
			mDAG.SetRoot(dummy.Value);
		}
		PostprocessISelDAG();
	}

	protected bool CheckAndMask(SDValue lhs, ConstantSDNode rhs, int64 desiredMaskS)
	{
		let actualMask = rhs.APIntValue;
		// TODO: Avoid implicit trunc?
		// See https://github.com/llvm/llvm-project/issues/112510.
		let desiredMask = APInt(lhs.Bits, (uint64)desiredMaskS);
		// If the actual mask exactly matches, success!
		if (actualMask == desiredMask)
			return true;
		// If the actual AND mask is allowing unallowed bits, this doesn't match.
		if (!actualMask.IsSubsetOf(desiredMask))
			return false;
		// Otherwise, the DAG Combiner may have proven that the value coming in is
		// either already zero or is not demanded.  Check for known zero input bits.
		let neededMask = desiredMask & ~actualMask;
		if (mDAG.MaskedValueIsZero(lhs, neededMask))
			return true;
		// TODO: check to see if missing bits are just not demanded.
		// Otherwise, this pattern doesn't match.
		return false;
	}

	/// CheckOrMask - The isel is trying to match something like (or X, 255).  If
	/// the dag combiner simplified the 255, we still want to match.  RHS is the
	/// actual value in the DAG on the RHS of an OR, and DesiredMaskS is the value
	/// specified in the .td file (e.g. 255).
	protected bool CheckOrMask(SDValue lhs, ConstantSDNode rhs, int64 desiredMaskS)
	{
		let actualMask = rhs.APIntValue;
		// TODO: Avoid implicit trunc?
		// See https://github.com/llvm/llvm-project/issues/112510.
		let desiredMask = APInt(lhs.Bits, (uint64)desiredMaskS);
		// If the actual mask exactly matches, success!
		if (actualMask == desiredMask)
			return true;
		// If the actual AND mask is allowing unallowed bits, this doesn't match.
		if (!actualMask.IsSubsetOf(desiredMask))
			return false;
		// Otherwise, the DAG Combiner may have proven that the value coming in is
		// either already zero or is not demanded.  Check for known zero input bits.
		let neededMask = desiredMask & ~actualMask;
		let known = mDAG.ComputeKnownBits(lhs);
		// If all the missing bits in the or are already known to be set, match!
		if (neededMask.IsSubsetOf(known.mOne))
			return true;
		// TODO: check to see if missing bits are just not demanded.
		// Otherwise, this pattern doesn't match.
		return false;
	}

	/// SelectInlineAsmMemoryOperands - Calls to this are automatically generated
	/// by tblgen.  Others should not call it.
	void SelectInlineAsmMemoryOperands(List<SDValue> ops, SDLoc loc)
	{
		// Change the vector of SDValue into a list of SDNodeHandle for x86 might call
		// replaceAllUses when matching address.
		let handles = scope List<HandleSDNode>();
		defer
		{
			// Listeners and uses end in the opposite order.
			while (!handles.IsEmpty)
				delete handles.PopBack();
		}
		void Add(SDValue value) => handles.Add(new HandleSDNode(value));
		for (int i < cInlineAsmFirstOperand)
			Add(ops[i]);
		int i = cInlineAsmFirstOperand;
		int e = ops.Count;
		if (ops[e - 1].Type == MVT.Glue)
			e--;
		// Don't process a glue operand if it is here.
		while (i != e)
		{
			var flags = InlineAsmFlag((.)ops[i].mNode.AsZExtValue);
			if (!flags.IsMem && !flags.IsFunc)
			{
				// Just skip over this operand, copying the operands verbatim.
				for (int k < flags.mCount + 1)
					Add(ops[i + k]);
				i += flags.mCount + 1;
				continue;
			}
			var tiedToOperand = flags.MatchedGroup;
			if (tiedToOperand >= 0)
			{
				// We need the constraint ID from the operand this is tied to.
				int curOp = cInlineAsmFirstOperand;
				flags = InlineAsmFlag((.)ops[curOp].mNode.AsZExtValue);
				for (; tiedToOperand != 0; tiedToOperand--)
				{
					curOp += flags.mCount + 1;
					flags = InlineAsmFlag((.)ops[curOp].mNode.AsZExtValue);
				}
			}
			// Otherwise, this is a memory operand.  Ask the target to select it.
			let selOps = scope List<SDValue>();
			let constraint = flags.MemConstraint;
			if (SelectInlineAsmMemoryOperand(ops[i + 1], constraint, selOps))
				Runtime.FatalError("Could not match memory address.  Inline asm failure!");
			// Add this to the output node.
			flags = InlineAsmFlag(flags.IsMem ? .Mem : .Func, selOps.Count);
			flags.MemConstraint = constraint;
			Add(mDAG.GetTargetConstant(flags.mBits, loc, MVT.i32));
			for (let value in selOps)
				Add(value);
			i += 2;
		}
		// Add the glue input back if present.
		if (e != ops.Count)
			Add(ops.Back);
		ops.Clear();
		for (let handle in handles)
			ops.Add(handle.Value);
	}

	/// findNonImmUse - Return true if "Def" is a predecessor of "Root" via a path
	/// beyond "ImmedUse".  We may ignore chains as they are checked separately.
	static bool FindNonImmUse(SDNode root, SDNode def, SDNode immedUse, bool ignoreChains)
	{
		let visited = scope HashSet<SDNode>();
		let workList = scope List<SDNode>();
		// Only check if we have non-immediate uses of Def.
		if (immedUse.IsOnlyUserOf(def))
			return false;
		// We don't care about paths to Def that go through ImmedUse so mark it
		// visited and mark non-def operands as used.
		visited.Add(immedUse);
		for (let op in immedUse.Operands)
		{
			let n = op.mNode;
			// Ignore chain deps (they are validated by
			// HandleMergeInputChains) and immediate uses
			if (((op.Type == MVT.Other) && ignoreChains) || (n == def))
				continue;
			if (!visited.Add(n))
				continue;
			workList.Add(n);
		}
		// Initialize worklist to operands of Root.
		if (root != immedUse)
		{
			for (let op in root.Operands)
			{
				let n = op.mNode;
				// Ignore chains (they are validated by HandleMergeInputChains)
				if (((op.Type == MVT.Other) && ignoreChains) || (n == def))
					continue;
				if (!visited.Add(n))
					continue;
				workList.Add(n);
			}
		}
		return SDNode.HasPredecessorHelper(def, visited, workList, 0, true);
	}

	/// IsProfitableToFold - Returns true if it's profitable to fold the specific
	/// operand node N of U during instruction selection that starts at Root.
	protected virtual bool IsProfitableToFold(SDValue n, SDNode u, SDNode root)
	{
		if (mOptLevel == CodeGenOptLevel.None)
			return false;
		return n.HasOneUse;
	}

	/// IsLegalToFold - Returns true if the specific operand node N of
	/// U can be folded during instruction selection that starts at Root.
	protected static bool IsLegalToFold(SDValue n, SDNode u, SDNode root, CodeGenOptLevel optLevel, bool ignoreChains = false)
	{
		var root;
		var ignoreChains;
		if (optLevel == CodeGenOptLevel.None)
			return false;
		// If Root use can somehow reach N through a path that doesn't contain
		// U then folding N would create a cycle. e.g. In the following
		// diagram, Root can reach N through X. If N is folded into Root, then
		// X is both a predecessor and a successor of U.
		//          [N*]           //
		//         ^   ^           //
		//        /     \          //
		//      [U*]    [X]?       //
		//        ^     ^          //
		//         \   /           //
		//          \ /            //
		//         [Root*]         //
		// * indicates nodes to be folded together.
		// If Root produces glue, then it gets (even more) interesting. Since it
		// will be "glued" together with its glue use in the scheduler, we need to
		// check if it might reach N.
		//          [N*]           //
		//         ^   ^           //
		//        /     \          //
		//      [U*]    [X]?       //
		//        ^       ^        //
		//         \       \       //
		//          \      |       //
		//         [Root*] |       //
		//          ^      |       //
		//          f      |       //
		//          |      /       //
		//         [Y]    /        //
		//           ^   /         //
		//           f  /          //
		//           | /           //
		//          [GU]           //
		// If GU (glue use) indirectly reaches N (the load), and Root folds N
		// (call it Fold), then X is a predecessor of GU and a successor of
		// Fold. But since Fold and GU are glued together, this will create
		// a cycle in the scheduling graph.
		// If the node has glue, walk down the graph to the "lowest" node in the
		// glued set.
		var type = root.GetType(root.NumValues - 1);
		while (type == MVT.Glue)
		{
			let gu = root.GluedUser;
			if (gu == null)
				break;
			root = gu;
			type = root.GetType(root.NumValues - 1);
			// If our query node has a glue result with a use, we've walked up it.  If
			// the user (which has already been selected) has a chain or indirectly uses
			// the chain, HandleMergeInputChains will not consider it.  Because of
			// this, we cannot ignore chains in this predicate.
			ignoreChains = false;
		}
		return !FindNonImmUse(root, n.mNode, u, ignoreChains);
	}

	void SelectINLINEASM(SDNode n)
	{
		SDLoc loc = n;
		let ops = scope List<SDValue>(n.Operands);
		SelectInlineAsmMemoryOperands(ops, loc);
				let newValue = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(MVT.Other, MVT.Glue), ops);
		newValue.mNode.mNodeID = -1;
		ReplaceUses(n, newValue.mNode);
		mDAG.RemoveDeadNode(n);
	}

	/// Upstream reads the string up to the first zero byte.
	static StringView RegisterName(StringView text) => text.Contains('\0') ? text.Substring(0, text.IndexOf('\0')) : text;

	void SelectREADREGISTER(SDNode op)
	{
		SDLoc loc = op;
		let md = (MDNodeSDNode)op[1].mNode;
		let regStr = ((MDString)md.mMD.mOperands[0]).mString;
		let type = op.GetType(0);
		let reg = mTLI.GetRegisterByName(RegisterName(regStr), type, mDAG.mMF);
		SDValue newValue;
		if (reg == 0)
			CodeGenError.Fatal(scope $"invalid register \"{regStr}\" for llvm.read_register");
		else
			newValue = mDAG.GetCopyFromReg(op[0], loc, reg, op.GetType(0));
		newValue.mNode.mNodeID = -1;
		ReplaceUses(op, newValue.mNode);
		mDAG.RemoveDeadNode(op);
	}

	void SelectWRITEREGISTER(SDNode op)
	{
		SDLoc loc = op;
		let md = (MDNodeSDNode)op[1].mNode;
		let regStr = ((MDString)md.mMD.mOperands[0]).mString;
		let type = op[2].Type;
		let reg = mTLI.GetRegisterByName(RegisterName(regStr), type, mDAG.mMF);
		if (reg == 0)
			CodeGenError.Fatal(scope $"invalid register \"{regStr}\" for llvm.write_register");
		let newValue = mDAG.GetCopyToReg(op[0], loc, reg, op[2]);
		newValue.mNode.mNodeID = -1;
		ReplaceUses(op, newValue.mNode);
		mDAG.RemoveDeadNode(op);
	}

	void SelectUNDEF(SDNode n)
	{
		mDAG.SelectNodeTo(n, TargetOpcode.IMPLICIT_DEF, n.GetType(0));
	}

	/// Use the generic target FAKE_USE target opcode. The chain operand
	/// must come last, because InstrEmitter::AddOperand() requires it.
	void SelectFAKEUSE(SDNode n)
	{
		mDAG.SelectNodeTo(n, TargetOpcode.FAKE_USE, n.GetType(0), n[1], n[0]);
	}

	void SelectRELOCNONE(SDNode n)
	{
		mDAG.SelectNodeTo(n, TargetOpcode.RELOC_NONE, n.GetType(0), n[1], n[0]);
	}

	void SelectFREEZE(SDNode n)
	{
		// TODO: We don't have FREEZE pseudo-instruction in MachineInstr-level now.
		// If FREEZE instruction is added later, the code below must be changed as
		// well.
		mDAG.SelectNodeTo(n, TargetOpcode.COPY, n.GetType(0), n[0]);
	}

	void SelectARITHFENCE(SDNode n)
	{
		mDAG.SelectNodeTo(n, TargetOpcode.ARITH_FENCE, n.GetType(0), n[0]);
	}

	void SelectMEMBARRIER(SDNode n)
	{
		mDAG.SelectNodeTo(n, TargetOpcode.MEMBARRIER, n.GetType(0), n[0]);
	}

	void SelectCONVERGENCECTRLANCHOR(SDNode n)
	{
		mDAG.SelectNodeTo(n, TargetOpcode.CONVERGENCECTRL_ANCHOR, n.GetType(0));
	}

	void SelectCONVERGENCECTRLENTRY(SDNode n)
	{
		mDAG.SelectNodeTo(n, TargetOpcode.CONVERGENCECTRL_ENTRY, n.GetType(0));
	}

	void SelectCONVERGENCECTRLLOOP(SDNode n)
	{
		mDAG.SelectNodeTo(n, TargetOpcode.CONVERGENCECTRL_LOOP, n.GetType(0), n[0]);
	}

	void PushStackMapLiveVariable(List<SDValue> ops, SDValue value, SDLoc loc)
	{
		// FrameIndex nodes should have been directly emitted to TargetFrameIndex
		// nodes at DAG-construction time.
		if (value.Opcode == ISD.Constant)
		{
			ops.Add(mDAG.GetTargetConstant(cStackMapConstantOp, loc, MVT.i64));
			ops.Add(mDAG.GetTargetConstant(value.mNode.AsZExtValue, loc, value.Type));
		}
		else
			ops.Add(value);
	}

	void SelectSTACKMAP(SDNode n)
	{
		// Chain, glue, <id>, <numShadowBytes>, live variables. The chain and glue move to the end.
		let ops = scope List<SDValue>();
		SDLoc loc = .(n);
		ops.Add(n[2]);
		ops.Add(n[3]);
		for (int i = 4; i < n.NumOperands; i++)
			PushStackMapLiveVariable(ops, n[i], loc);
		ops.Add(n[0]);
		ops.Add(n[1]);
		mDAG.SelectNodeTo(n, TargetOpcode.STACKMAP, mDAG.GetVTList(MVT.Other, MVT.Glue), ops);
	}

	void SelectPATCHPOINT(SDNode n)
	{
		let ops = scope List<SDValue>();
		SDLoc loc = .(n);
		// Cache arguments that will be moved to the end in the target node.
		int next = 0;
		let chain = n[next++];
		SDValue glue = default;
		if (n[next].Type == MVT.Glue)
			glue = n[next++];
		let regMask = n[next++];
		// <id>, <numShadowBytes> and the callee.
		for (int i < 3)
			ops.Add(n[next++]);
		// Add <numArgs> and the calling convention.
		let numArgs = n[next++];
		ops.Add(numArgs);
		ops.Add(n[next++]);
		// Push the args for the call.
		for (int i < (int)numArgs.mNode.AsZExtValue)
			ops.Add(n[next++]);
		// Now push the live variables.
		for (; next < n.NumOperands; next++)
			PushStackMapLiveVariable(ops, n[next], loc);
		// Finally, the regmask, chain and (if present) glue are moved to the end.
		ops.Add(regMask);
		ops.Add(chain);
		if (glue.IsValid)
			ops.Add(glue);
		mDAG.SelectNodeTo(n, TargetOpcode.PATCHPOINT, n.mTypes, ops);
	}

	/// GetVBR - decode a vbr encoding whose top bit is set.
	static uint64 GetVBR(uint64 val, uint8* matcherTable, ref int idx)
	{
		var val;
		val &= 127;
		// Remove first vbr bit.
		int shift = 7;
		uint64 nextBits = 0;
		repeat
		{
			nextBits = matcherTable[idx++];
			val |= (nextBits & 127) << shift;
			shift += 7;
		}
		while ((nextBits & 128) != 0);
		return val;
	}

	static int64 GetSignedVBR(uint8* matcherTable, ref int idx)
	{
		int64 val = 0;
		int shift = 0;
		uint64 nextBits = 0;
		repeat
		{
			nextBits = matcherTable[idx++];
			val |= (nextBits & 127) << shift;
			shift += 7;
		}
		while ((nextBits & 128) != 0);
		if ((shift < 64) && ((nextBits & 0x40) != 0))
			val |= ((uint64)-1) << shift;
		return val;
	}

	/// getSimpleVT - Decode a value in MatcherTable, if it's a VBR encoded value,
	/// use GetVBR to decode it.
	static MVT GetSimpleVT(uint8* matcherTable, ref int matcherIndex)
	{
		int simpleVT = matcherTable[matcherIndex++];
		if ((simpleVT & 128) != 0)
			simpleVT = (int)GetVBR((uint64)simpleVT, matcherTable, ref matcherIndex);
		return (MVT)simpleVT;
	}

	void SelectJUMPTABLEDEBUGINFO(SDNode n)
	{
		SDLoc loc = n;
		mDAG.SelectNodeTo(n, TargetOpcode.JUMP_TABLE_DEBUG_INFO, MVT.Glue, mDAG.GetTargetConstant(n.GetConstantOperand(1), loc, MVT.i64, true));
	}

	/// When a match is complete, this method updates uses of interior chain results
	/// to use the new results.
	void UpdateChains(SDNode nodeToMatch, SDValue inputChain, List<SDNode> chainNodesMatched, bool isMorphNodeTo)
	{
		let nowDeadNodes = scope List<SDNode>();
		// Now that all the normal results are replaced, we replace the chain and
		// glue results if present.
		if (!chainNodesMatched.IsEmpty)
		{
			// Loop over all of the nodes we matched that produced a chain result.
			// Replace all the chain results with the final chain we ended up with.
			for (int i < chainNodesMatched.Count)
			{
				let chainNode = chainNodesMatched[i];
				// If ChainNode is null, it's because we replaced it on a previous
				// iteration and we cleared it out of the map. Just skip it.
				if (chainNode == null)
					continue;
				// Don't replace the results of the root node if we're doing a
				// MorphNodeTo.
				if ((chainNode == nodeToMatch) && isMorphNodeTo)
					continue;
				var chainVal = SDValue(chainNode, chainNode.NumValues - 1);
				if (chainVal.Type == MVT.Glue)
					chainVal = chainVal.GetValue(chainVal.mNode.NumValues - 2);
				let ndl = scope DAGNodeDeletedListener(mDAG, scope (node, replacement) =>
				{
					for (var matched in ref chainNodesMatched)
					{
						if (matched == node)
							matched = null;
					}
				});
				if (chainNode.mOpcode != ISD.TokenFactor)
					ReplaceUses(chainVal, inputChain);
				// If the node became dead and we haven't already seen it, delete it.
				if ((chainNode != nodeToMatch) && chainNode.UseEmpty && !nowDeadNodes.Contains(chainNode))
					nowDeadNodes.Add(chainNode);
			}
		}
		if (!nowDeadNodes.IsEmpty)
			mDAG.RemoveDeadNodes(nowDeadNodes);
	}

	/// HandleMergeInputChains - This implements the OPC_EmitMergeInputChains
	/// operation for when the pattern matched at least one node with a chains.  The
	/// input vector contains a list of all of the chained nodes that we match.  We
	/// must determine if this is a valid thing to cover (i.e. matching it won't
	/// induce cycles in the DAG) and if so, creating a TokenFactor node. that will
	/// be used as the input node chain for the generated nodes.
	static SDValue HandleMergeInputChains(List<SDNode> chainNodesMatched, SDValue inputGlue, SelectionDAG dag)
	{
		let visited = scope HashSet<SDNode>();
		let worklist = scope List<SDNode>();
		let inputChains = scope List<SDValue>();
		int max = 8192;
		// Quick exit on trivial merge.
		if (chainNodesMatched.Count == 1)
			return chainNodesMatched[0][0];
		// Add chains that aren't already added (internal). Peek through
		// token factors.
		void AddChains(SDValue v)
		{
			if (v.Type != MVT.Other)
				return;
			if (v.mNode.mOpcode == ISD.EntryToken)
				return;
			if (!visited.Add(v.mNode))
				return;
			if (v.mNode.mOpcode == ISD.TokenFactor)
			{
				for (let op in v.mNode.Operands)
					AddChains(op);
			}
			else
				inputChains.Add(v);
		}
		for (let n in chainNodesMatched)
		{
			worklist.Add(n);
			visited.Add(n);
		}
		while (!worklist.IsEmpty)
			AddChains(worklist.PopBack()[0]);
		// Skip the search if there are no chain dependencies.
		if (inputChains.Count == 0)
			return dag.EntryNode;
		// If one of these chains is a successor of input, we must have a
		// node that is both the predecessor and successor of the
		// to-be-merged nodes. Fail.
		visited.Clear();
		for (let v in inputChains)
		{
			// If we need to create a TokenFactor, and any of the input chain nodes will
			// also be glued to the output, we cannot merge the chains. The TokenFactor
			// would prevent the glue from being honored.
			if ((inputChains.Count != 1) && (v.mNode.GetType(v.mNode.NumValues - 1) == MVT.Glue) && (inputGlue.mNode == v.mNode))
				return default;
			worklist.Add(v.mNode);
		}
		for (let n in chainNodesMatched)
		{
			if (SDNode.HasPredecessorHelper(n, visited, worklist, max, true))
				return default;
		}
		// Return merged chain.
		if (inputChains.Count == 1)
			return inputChains[0];
		return dag.GetNode(ISD.TokenFactor, chainNodesMatched[0], MVT.Other, inputChains);
	}

	/// MorphNode - Handle morphing a node in place for the selector.
	SDNode MorphNode(SDNode node, int32 targetOpc, SDVTList vtList, Span<SDValue> ops, int emitNodeInfo)
	{
		// It is possible we're using MorphNodeTo to replace a node with no
		// normal results with one that has a normal result (or we could be
		// adding a chain) and the input could have glue and chains as well.
		// In this case we need to shift the operands down.
		// FIXME: This is a horrible hack and broken in obscure cases, no worse
		// than the old isel though.
		int oldGlueResultNo = -1;
		int oldChainResultNo = -1;
		let ntmNumResults = node.NumValues;
		if (node.GetType(ntmNumResults - 1) == MVT.Glue)
		{
			oldGlueResultNo = ntmNumResults - 1;
			if ((ntmNumResults != 1) && (node.GetType(ntmNumResults - 2) == MVT.Other))
				oldChainResultNo = ntmNumResults - 2;
		}
		else if (node.GetType(ntmNumResults - 1) == MVT.Other)
			oldChainResultNo = ntmNumResults - 1;
		// Call the underlying SelectionDAG routine to do the transmogrification. Note
		// that this deletes operands of the old node that become dead.
		let res = mDAG.MorphNodeTo(node, ~targetOpc, vtList, ops);
		// MorphNodeTo can operate in two ways: if an existing node with the
		// specified operands exists, it can just return it.  Otherwise, it
		// updates the node in place to have the requested operands.
		if (res == node)
		{
			// If we updated the node in place, reset the node ID.  To the isel,
			// this should be just like a newly allocated machine node.
			res.mNodeID = -1;
		}
		var resNumResults = res.NumValues;
		// Move the glue if needed.
		if (((emitNodeInfo & OPFL_GlueOutput) != 0) && (oldGlueResultNo != -1) && (oldGlueResultNo != (resNumResults - 1)))
			ReplaceUses(SDValue(node, oldGlueResultNo), SDValue(res, resNumResults - 1));
		if ((emitNodeInfo & OPFL_GlueOutput) != 0)
			resNumResults--;
		// Move the chain reference if needed.
		if (((emitNodeInfo & OPFL_Chain) != 0) && (oldChainResultNo != -1) && (oldChainResultNo != (resNumResults - 1)))
			ReplaceUses(SDValue(node, oldChainResultNo), SDValue(res, resNumResults - 1));
		// Otherwise, no replacement happened because the node already exists. Replace
		// Uses of the old node with the new one.
		if (res != node)
			ReplaceNode(node, res);
		else
			EnforceNodeIdInvariant(res);
		return res;
	}

	/// CheckSame - Implements OP_CheckSame.
	static bool CheckSame(uint8* matcherTable, ref int matcherIndex, SDValue n, List<(SDValue, SDNode)> recordedNodes)
	{
		// Accept if it is exactly the same as a previously recorded node.
		int recNo = matcherTable[matcherIndex++];
		return n == recordedNodes[recNo].0;
	}

	/// CheckChildSame - Implements OP_CheckChildXSame.
	static bool CheckChildSame(uint8* matcherTable, ref int matcherIndex, SDValue n, List<(SDValue, SDNode)> recordedNodes, int childNo)
	{
		if (childNo >= n.NumOperands)
			return false;
		// Match fails if out of range child #.
		return CheckSame(matcherTable, ref matcherIndex, n[childNo], recordedNodes);
	}

	/// CheckPatternPredicate - Implements OP_CheckPatternPredicate.
	static bool CheckPatternPredicate(int32 opcode, uint8* matcherTable, ref int matcherIndex, SelectionDAGISel sdiSel)
	{
		let twoBytePredNo = opcode == OPC_CheckPatternPredicateTwoByte;
		int predNo = (twoBytePredNo || (opcode == OPC_CheckPatternPredicate)) ?
			matcherTable[matcherIndex++] : (opcode - OPC_CheckPatternPredicate0);
		if (twoBytePredNo)
			predNo |= (.)((int32)matcherTable[matcherIndex++] << 8);
		return sdiSel.CheckPatternPredicate(predNo);
	}

	/// CheckNodePredicate - Implements OP_CheckNodePredicate.
	static bool CheckNodePredicate(int32 opcode, uint8* matcherTable, ref int matcherIndex, SelectionDAGISel sdiSel, SDValue op)
	{
		int predNo = (opcode == OPC_CheckPredicate) ? matcherTable[matcherIndex++] : (opcode - OPC_CheckPredicate0);
		return sdiSel.CheckNodePredicate(op, predNo);
	}

	static bool CheckOpcode(uint8* matcherTable, ref int matcherIndex, SDNode n)
	{
		int32 opc = matcherTable[matcherIndex++];
		opc |= (.)((int32)matcherTable[matcherIndex++] << 8);
		return n.mOpcode == opc;
	}

	static bool CheckType(MVT type, SDValue n, TargetLowering tli, DataLayout loc)
	{
		if (n.Type == type)
			return true;
		// Handle the case when VT is iPTR.
		return (type == MVT.iPTR) && (n.Type == tli.GetPointerTy(loc));
	}

	static bool CheckChildType(MVT type, SDValue n, TargetLowering tli, DataLayout loc, int childNo)
	{
		if (childNo >= n.NumOperands)
			return false;
		// Match fails if out of range child #.
		return CheckType(type, n[childNo], tli, loc);
	}

	static bool CheckCondCode(uint8* matcherTable, ref int matcherIndex, SDValue n)
	{
		var n;
		return ((CondCodeSDNode)n.mNode).mCondition == ((CondCode)matcherTable[matcherIndex++]);
	}

	static bool CheckChild2CondCode(uint8* matcherTable, ref int matcherIndex, SDValue n)
	{
		if (2 >= n.NumOperands)
			return false;
		return CheckCondCode(matcherTable, ref matcherIndex, n[2]);
	}

	static bool CheckValueType(uint8* matcherTable, ref int matcherIndex, SDValue n, TargetLowering tli, DataLayout loc)
	{
		var n;
		let type = GetSimpleVT(matcherTable, ref matcherIndex);
		if (((VTSDNode)n.mNode).mVT == type)
			return true;
		// Handle the case when VT is iPTR.
		return (type == MVT.iPTR) && (((VTSDNode)n.mNode).mVT == tli.GetPointerTy(loc));
	}

	static bool CheckInteger(uint8* matcherTable, ref int matcherIndex, SDValue n)
	{
		var n;
		let val = GetSignedVBR(matcherTable, ref matcherIndex);
		let c = n.mNode as ConstantSDNode;
		return (c != null) && (c.APIntValue.SignificantBits <= 64) && (c.SExtValue == val);
	}

	static bool CheckChildInteger(uint8* matcherTable, ref int matcherIndex, SDValue n, int childNo)
	{
		if (childNo >= n.NumOperands)
			return false;
		// Match fails if out of range child #.
		return CheckInteger(matcherTable, ref matcherIndex, n[childNo]);
	}

	static bool CheckAndImm(uint8* matcherTable, ref int matcherIndex, SDValue n, SelectionDAGISel sdiSel)
	{
		int64 val = matcherTable[matcherIndex++];
		if ((val & 128) != 0)
			val = (int64)GetVBR((uint64)val, matcherTable, ref matcherIndex);
		if (n.mNode.mOpcode != ISD.AND)
			return false;
		let c = n.mNode[1].mNode as ConstantSDNode;
		return (c != null) && sdiSel.CheckAndMask(n[0], c, val);
	}

	static bool CheckOrImm(uint8* matcherTable, ref int matcherIndex, SDValue n, SelectionDAGISel sdiSel)
	{
		int64 val = matcherTable[matcherIndex++];
		if ((val & 128) != 0)
			val = (int64)GetVBR((uint64)val, matcherTable, ref matcherIndex);
		if (n.mNode.mOpcode != ISD.OR)
			return false;
		let c = n.mNode[1].mNode as ConstantSDNode;
		return (c != null) && sdiSel.CheckOrMask(n[0], c, val);
	}

	/// IsPredicateKnownToFail - If we know how and can do so without pushing a
	/// scope, evaluate the current node.  If the current predicate is known to
	/// fail, set Result=true and return anything.  If the current predicate is
	/// known to pass, set Result=false and return the MatcherIndex to continue
	/// with.  If the current predicate is unknown, set Result=false and return the
	/// MatcherIndex to continue with.
	static int IsPredicateKnownToFail(uint8* table, int index, SDValue n, ref bool result, SelectionDAGISel sdiSel, List<(SDValue, SDNode)> recordedNodes)
	{
		var index;
		int32 opcode = table[index++];
		switch (opcode)
		{
		// Could not evaluate this predicate.
		case OPC_CheckSame:
			result = !CheckSame(table, ref index, n, recordedNodes);
			return index;
		case OPC_CheckChild0Same, OPC_CheckChild1Same, OPC_CheckChild2Same,
			OPC_CheckChild3Same:
			result = !CheckChildSame(table, ref index, n, recordedNodes, table[index - 1] - OPC_CheckChild0Same);
			return index;
		case OPC_CheckPatternPredicate, OPC_CheckPatternPredicate0, OPC_CheckPatternPredicate1,
			OPC_CheckPatternPredicate2, OPC_CheckPatternPredicate3, OPC_CheckPatternPredicate4,
			OPC_CheckPatternPredicate5, OPC_CheckPatternPredicate6, OPC_CheckPatternPredicate7,
			OPC_CheckPatternPredicateTwoByte:
			result = !CheckPatternPredicate(opcode, table, ref index, sdiSel);
			return index;
		case OPC_CheckPredicate, OPC_CheckPredicate0, OPC_CheckPredicate1,
			OPC_CheckPredicate2, OPC_CheckPredicate3, OPC_CheckPredicate4,
			OPC_CheckPredicate5, OPC_CheckPredicate6, OPC_CheckPredicate7:
			result = !CheckNodePredicate(opcode, table, ref index, sdiSel, n);
			return index;
		case OPC_CheckOpcode:
			result = !CheckOpcode(table, ref index, n.mNode);
			return index;
		case OPC_CheckType, OPC_CheckTypeI32, OPC_CheckTypeI64:
			MVT type = default;
			switch (opcode)
			{
			case OPC_CheckTypeI32:
				type = MVT.i32;
			case OPC_CheckTypeI64:
				type = MVT.i64;
			default:
				type = GetSimpleVT(table, ref index);
			}
			result = !CheckType(type, n, sdiSel.mTLI, sdiSel.mDAG.mDataLayout);
			return index;
		case OPC_CheckTypeRes:
			int res = table[index++];
			result = !CheckType(GetSimpleVT(table, ref index), n.GetValue(res), sdiSel.mTLI, sdiSel.mDAG.mDataLayout);
			return index;
		case OPC_CheckChild0Type, OPC_CheckChild1Type, OPC_CheckChild2Type,
			OPC_CheckChild3Type, OPC_CheckChild4Type, OPC_CheckChild5Type,
			OPC_CheckChild6Type, OPC_CheckChild7Type, OPC_CheckChild0TypeI32,
			OPC_CheckChild1TypeI32, OPC_CheckChild2TypeI32, OPC_CheckChild3TypeI32,
			OPC_CheckChild4TypeI32, OPC_CheckChild5TypeI32, OPC_CheckChild6TypeI32,
			OPC_CheckChild7TypeI32, OPC_CheckChild0TypeI64, OPC_CheckChild1TypeI64,
			OPC_CheckChild2TypeI64, OPC_CheckChild3TypeI64, OPC_CheckChild4TypeI64,
			OPC_CheckChild5TypeI64, OPC_CheckChild6TypeI64, OPC_CheckChild7TypeI64:
			MVT type = default;
			int childNo = 0;
			if ((opcode >= OPC_CheckChild0TypeI32) && (opcode <= OPC_CheckChild7TypeI32))
			{
				type = MVT.i32;
				childNo = opcode - OPC_CheckChild0TypeI32;
			}
			else if ((opcode >= OPC_CheckChild0TypeI64) && (opcode <= OPC_CheckChild7TypeI64))
			{
				type = MVT.i64;
				childNo = opcode - OPC_CheckChild0TypeI64;
			}
			else
			{
				type = GetSimpleVT(table, ref index);
				childNo = opcode - OPC_CheckChild0Type;
			}
			result = !CheckChildType(type, n, sdiSel.mTLI, sdiSel.mDAG.mDataLayout, childNo);
			return index;
		case OPC_CheckCondCode:
			result = !CheckCondCode(table, ref index, n);
			return index;
		case OPC_CheckChild2CondCode:
			result = !CheckChild2CondCode(table, ref index, n);
			return index;
		case OPC_CheckValueType:
			result = !CheckValueType(table, ref index, n, sdiSel.mTLI, sdiSel.mDAG.mDataLayout);
			return index;
		case OPC_CheckInteger:
			result = !CheckInteger(table, ref index, n);
			return index;
		case OPC_CheckChild0Integer, OPC_CheckChild1Integer, OPC_CheckChild2Integer,
			OPC_CheckChild3Integer, OPC_CheckChild4Integer:
			result = !CheckChildInteger(table, ref index, n, table[index - 1] - OPC_CheckChild0Integer);
			return index;
		case OPC_CheckAndImm:
			result = !CheckAndImm(table, ref index, n, sdiSel);
			return index;
		case OPC_CheckOrImm:
			result = !CheckOrImm(table, ref index, n, sdiSel);
			return index;
		default:
			result = false;
			return index - 1;
		}
	}

	protected void SelectCodeCommon(SDNode nodeToMatch, uint8* matcherTable, int tableSize)
	{
		var nodeToMatch;
		// FIXME: Should these even be selected?  Handle these cases in the caller?
		switch (nodeToMatch.mOpcode)
		{
		case ISD.EntryToken, ISD.BasicBlock, ISD.Register, ISD.RegisterMask, ISD.HANDLENODE, ISD.MDNODE_SDNODE, ISD.TargetConstant, ISD.TargetConstantFP,
			ISD.TargetConstantPool, ISD.TargetFrameIndex, ISD.TargetExternalSymbol, ISD.MCSymbol, ISD.TargetBlockAddress, ISD.TargetJumpTable,
			ISD.TargetGlobalTLSAddress, ISD.TargetGlobalAddress, ISD.TokenFactor, ISD.CopyFromReg, ISD.CopyToReg, ISD.EH_LABEL, ISD.ANNOTATION_LABEL,
			ISD.LIFETIME_START, ISD.LIFETIME_END, ISD.PSEUDO_PROBE, ISD.DEACTIVATION_SYMBOL:
			nodeToMatch.mNodeID = -1;
			// Mark selected.
			return;
		case ISD.AssertSext, ISD.AssertZext, ISD.AssertNoFPClass, ISD.AssertAlign:
			ReplaceUses(SDValue(nodeToMatch, 0), nodeToMatch[0]);
			mDAG.RemoveDeadNode(nodeToMatch);
			return;
		case ISD.INLINEASM, ISD.INLINEASM_BR:
			SelectINLINEASM(nodeToMatch);
			return;
		case ISD.READ_REGISTER:
			SelectREADREGISTER(nodeToMatch);
			return;
		case ISD.WRITE_REGISTER:
			SelectWRITEREGISTER(nodeToMatch);
			return;
		case ISD.POISON, ISD.UNDEF:
			SelectUNDEF(nodeToMatch);
			return;
		case ISD.FAKE_USE:
			SelectFAKEUSE(nodeToMatch);
			return;
		case ISD.RELOC_NONE:
			SelectRELOCNONE(nodeToMatch);
			return;
		case ISD.FREEZE:
			SelectFREEZE(nodeToMatch);
			return;
		case ISD.ARITH_FENCE:
			SelectARITHFENCE(nodeToMatch);
			return;
		case ISD.MEMBARRIER:
			SelectMEMBARRIER(nodeToMatch);
			return;
		case ISD.STACKMAP:
			SelectSTACKMAP(nodeToMatch);
			return;
		case ISD.PATCHPOINT:
			SelectPATCHPOINT(nodeToMatch);
			return;
		case ISD.JUMP_TABLE_DEBUG_INFO:
			SelectJUMPTABLEDEBUGINFO(nodeToMatch);
			return;
		case ISD.CONVERGENCECTRL_ANCHOR:
			SelectCONVERGENCECTRLANCHOR(nodeToMatch);
			return;
		case ISD.CONVERGENCECTRL_ENTRY:
			SelectCONVERGENCECTRLENTRY(nodeToMatch);
			return;
		case ISD.CONVERGENCECTRL_LOOP:
			SelectCONVERGENCECTRLLOOP(nodeToMatch);
			return;
		default:
			break;
		}
		// Set up the node stack with NodeToMatch as the only node on the stack.
		let nodeStack = scope List<SDValue>();
		var n = SDValue(nodeToMatch, 0);
		nodeStack.Add(n);
		// MatchScopes - Scopes used when matching, if a match failure happens, this
		// indicates where to continue checking.
		let matchScopes = scope List<MatchScope>();
		let scopeNodes = scope List<SDValue>();
		// RecordedNodes - This is the set of nodes that have been recorded by the
		// state machine.  The second value is the parent of the node, or null if the
		// root is recorded.
		let recordedNodes = scope List<(SDValue, SDNode)>();
		// MatchedMemRefs - This is the set of MemRef's we've seen in the input
		// pattern.
		let matchedMemRefs = scope List<MachineMemOperand>();
		// These are the current input chain and glue for use when generating nodes.
		// Various Emit operations change these.  For example, emitting a copytoreg
		// uses and updates these.
		SDValue inputChain = default;
		SDValue inputGlue = default;
		SDValue deactivationSymbol = default;
		// ChainNodesMatched - If a pattern matches nodes that have input/output
		// chains, the OPC_EmitMergeInputChains operation is emitted which indicates
		// which ones they are.  The result is captured into this list so that we can
		// update the chain results when the pattern is complete.
		let chainNodesMatched = scope List<SDNode>();
		// Determine where to start the interpreter.  Normally we start at opcode #0,
		// but if the state machine starts with an OPC_SwitchOpcode, then we
		// accelerate the first lookup (which is guaranteed to be hot) with the
		// OpcodeOffset table.
		int matcherIndex = 0;
		if (!mOpcodeOffset.IsEmpty)
		{
			// Already computed the OpcodeOffset table, just index into it.
			if (n.Opcode < mOpcodeOffset.Count)
				matcherIndex = mOpcodeOffset[n.Opcode];
		}
		else if (matcherTable[0] == OPC_SwitchOpcode)
		{
			// Otherwise, the table isn't computed, but the state machine does start
			// with an OPC_SwitchOpcode instruction.  Populate the table now, since this
			// is the first time we're selecting an instruction.
			int idx = 1;
			while (true)
			{
				// Get the size of this case.
				int caseSize = matcherTable[idx++];
				if ((caseSize & 128) != 0)
					caseSize = (int)GetVBR((uint64)caseSize, matcherTable, ref idx);
				if (caseSize == 0)
					break;
				// Get the opcode, add the index to the table.
				int32 opc = matcherTable[idx++];
				opc |= (int32)matcherTable[idx++] << 8;
				if (opc >= mOpcodeOffset.Count)
					mOpcodeOffset.Resize((opc + 1) * 2);
				mOpcodeOffset[opc] = idx;
				idx += caseSize;
			}
			// Okay, do the lookup for the first opcode.
			if (n.Opcode < mOpcodeOffset.Count)
				matcherIndex = mOpcodeOffset[n.Opcode];
		}
		while (true)
		{
			let opcode = (int32)matcherTable[matcherIndex++];
			switch (opcode)
			{
			case OPC_Scope:
				// Okay, the semantics of this operation are that we should push a scope
				// then evaluate the first child.  However, pushing a scope only to have
				// the first check fail (which then pops it) is inefficient.  If we can
				// determine immediately that the first check (or first several) will
				// immediately fail, don't even bother pushing a scope for them.
				int failIndex = 0;
				while (true)
				{
					int numToSkip = matcherTable[matcherIndex++];
					if ((numToSkip & 128) != 0)
						numToSkip = (int)GetVBR((uint64)numToSkip, matcherTable, ref matcherIndex);
					// Found the end of the scope with no match.
					if (numToSkip == 0)
					{
						failIndex = 0;
						break;
					}
					failIndex = matcherIndex + numToSkip;
					let matcherIndexOfPredicate = matcherIndex;
					// silence warning.
					// If we can't evaluate this predicate without pushing a scope (e.g. if
					// it is a 'MoveParent') or if the predicate succeeds on this node, we
					// push the scope and evaluate the full predicate chain.
					bool result = false;
					matcherIndex = IsPredicateKnownToFail(matcherTable, matcherIndex, n, ref result, this, recordedNodes);
					if (!result)
						break;
						// Otherwise, we know that this case of the Scope is guaranteed to fail,
					// move to the next case.
					matcherIndex = failIndex;
				}
				// If the whole scope failed to match, bail.
				if (failIndex == 0)
					break;
				// Push a MatchScope which indicates where to go if the first child fails
				// to match.
				matchScopes.Add(.()
					{
						mFailIndex = failIndex,
						mFirstNode = scopeNodes.Count,
						mNumNodes = nodeStack.Count,
						mNumRecordedNodes = recordedNodes.Count,
						mNumMatchedMemRefs = matchedMemRefs.Count,
						mInputChain = inputChain,
						mInputGlue = inputGlue,
						mHasChainNodesMatched = !chainNodesMatched.IsEmpty
					});
				scopeNodes.AddRange(nodeStack);
				continue;
			case OPC_RecordNode:
				// Remember this node, it may end up being an operand in the pattern.
				SDNode parent = null;
				if (nodeStack.Count > 1)
					parent = nodeStack[nodeStack.Count - 2].mNode;
				recordedNodes.Add((n, parent));
				continue;
			case OPC_RecordChild0, OPC_RecordChild1, OPC_RecordChild2, OPC_RecordChild3,
				OPC_RecordChild4, OPC_RecordChild5, OPC_RecordChild6, OPC_RecordChild7:
				int childNo = opcode - OPC_RecordChild0;
				if (childNo >= n.NumOperands)
					break;
				// Match fails if out of range child #.
				recordedNodes.Add((n.mNode[childNo], n.mNode));
				continue;
			case OPC_RecordMemRef:
				if (let mn = n.mNode as MemSDNode)
					matchedMemRefs.Add(mn.mMMO);
				else
				{
				}
				continue;
			case OPC_CaptureGlueInput:
				if ((n.mNode.NumOperands != 0) && (n.mNode[n.mNode.NumOperands - 1].Type == MVT.Glue))
					inputGlue = n.mNode[n.mNode.NumOperands - 1];
				continue;
			case OPC_CaptureDeactivationSymbol:
				if ((n.mNode.NumOperands != 0) && (n.mNode[n.mNode.NumOperands - 1].Opcode == ISD.DEACTIVATION_SYMBOL))
					deactivationSymbol = n.mNode[n.mNode.NumOperands - 1];
				continue;
			case OPC_MoveChild:
				int childNo = matcherTable[matcherIndex++];
				if (childNo >= n.NumOperands)
					break;
				// Match fails if out of range child #.
				n = n[childNo];
				nodeStack.Add(n);
				continue;
			case OPC_MoveChild0, OPC_MoveChild1, OPC_MoveChild2, OPC_MoveChild3,
				OPC_MoveChild4, OPC_MoveChild5, OPC_MoveChild6, OPC_MoveChild7:
				int childNo = opcode - OPC_MoveChild0;
				if (childNo >= n.NumOperands)
					break;
				// Match fails if out of range child #.
				n = n[childNo];
				nodeStack.Add(n);
				continue;
			case OPC_MoveSibling, OPC_MoveSibling0, OPC_MoveSibling1, OPC_MoveSibling2,
				OPC_MoveSibling3, OPC_MoveSibling4, OPC_MoveSibling5, OPC_MoveSibling6,
				OPC_MoveSibling7:
				// Pop the current node off the NodeStack.
				nodeStack.PopBack();
				n = nodeStack.Back;
				int siblingNo = (opcode == OPC_MoveSibling) ? matcherTable[matcherIndex++] : (opcode - OPC_MoveSibling0);
				if (siblingNo >= n.NumOperands)
					break;
				// Match fails if out of range sibling #.
				n = n[siblingNo];
				nodeStack.Add(n);
				continue;
			case OPC_MoveParent:
				nodeStack.PopBack();
				n = nodeStack.Back;
				continue;
			case OPC_CheckSame:
				if (!CheckSame(matcherTable, ref matcherIndex, n, recordedNodes))
					break;
				continue;
			case OPC_CheckChild0Same, OPC_CheckChild1Same, OPC_CheckChild2Same,
				OPC_CheckChild3Same:
				if (!CheckChildSame(matcherTable, ref matcherIndex, n, recordedNodes, opcode - OPC_CheckChild0Same))
					break;
				continue;
			case OPC_CheckPatternPredicate, OPC_CheckPatternPredicate0, OPC_CheckPatternPredicate1,
				OPC_CheckPatternPredicate2, OPC_CheckPatternPredicate3, OPC_CheckPatternPredicate4,
				OPC_CheckPatternPredicate5, OPC_CheckPatternPredicate6, OPC_CheckPatternPredicate7,
				OPC_CheckPatternPredicateTwoByte:
				if (!CheckPatternPredicate(opcode, matcherTable, ref matcherIndex, this))
					break;
				continue;
			case OPC_CheckPredicate0, OPC_CheckPredicate1, OPC_CheckPredicate2,
				OPC_CheckPredicate3, OPC_CheckPredicate4, OPC_CheckPredicate5,
				OPC_CheckPredicate6, OPC_CheckPredicate7, OPC_CheckPredicate:
				if (!CheckNodePredicate(opcode, matcherTable, ref matcherIndex, this, n))
					break;
				continue;
			case OPC_CheckPredicateWithOperands:
				int opNum = matcherTable[matcherIndex++];
				let operands = scope List<SDValue>();
				for (int i < opNum)
					operands.Add(recordedNodes[matcherTable[matcherIndex++]].0);
				int predNo = matcherTable[matcherIndex++];
				if (!CheckNodePredicateWithOperands(n, predNo, operands))
					break;
				continue;
			case OPC_CheckComplexPat, OPC_CheckComplexPat0, OPC_CheckComplexPat1,
				OPC_CheckComplexPat2, OPC_CheckComplexPat3, OPC_CheckComplexPat4,
				OPC_CheckComplexPat5, OPC_CheckComplexPat6, OPC_CheckComplexPat7:
				int cpNum = (opcode == OPC_CheckComplexPat) ? matcherTable[matcherIndex++] : (opcode - OPC_CheckComplexPat0);
				int recNo = matcherTable[matcherIndex++];
				// If target can modify DAG during matching, keep the matching state
				// consistent.
				bool matches;
				// The list may move while the pattern adds to it.
				let recorded = recordedNodes[recNo];
				if (ComplexPatternFuncMutatesDAG())
				{
					let updater = scope MatchStateUpdater(mDAG, &nodeToMatch, recordedNodes, scopeNodes);
					matches = CheckComplexPattern(nodeToMatch, recorded.1, recorded.0, cpNum, recordedNodes);
				}
				else
					matches = CheckComplexPattern(nodeToMatch, recorded.1, recorded.0, cpNum, recordedNodes);
				if (!matches)
					break;
				continue;
			case OPC_CheckOpcode:
				if (!CheckOpcode(matcherTable, ref matcherIndex, n.mNode))
					break;
				continue;
			case OPC_CheckType, OPC_CheckTypeI32, OPC_CheckTypeI64:
				MVT type = default;
				switch (opcode)
				{
				case OPC_CheckTypeI32:
					type = MVT.i32;
				case OPC_CheckTypeI64:
					type = MVT.i64;
				default:
					type = GetSimpleVT(matcherTable, ref matcherIndex);
				}
				if (!CheckType(type, n, mTLI, mDAG.mDataLayout))
					break;
				continue;
			case OPC_CheckTypeRes:
				int res = matcherTable[matcherIndex++];
				if (!CheckType(GetSimpleVT(matcherTable, ref matcherIndex), n.GetValue(res), mTLI, mDAG.mDataLayout))
					break;
				continue;
			case OPC_SwitchOpcode:
				int32 curNodeOpcode = n.Opcode;
				int switchStart = matcherIndex - 1;
				int caseSize = 0;
				while (true)
				{
					// Get the size of this case.
					caseSize = matcherTable[matcherIndex++];
					if ((caseSize & 128) != 0)
						caseSize = (int)GetVBR((uint64)caseSize, matcherTable, ref matcherIndex);
					if (caseSize == 0)
						break;
					int32 opc = matcherTable[matcherIndex++];
					opc |= (.)((int32)matcherTable[matcherIndex++] << 8);
					// If the opcode matches, then we will execute this case.
					if (curNodeOpcode == opc)
						break;
					// Otherwise, skip over this case.
					matcherIndex += caseSize;
				}
				// If no cases matched, bail out.
				if (caseSize == 0)
					break;
				// Otherwise, execute the case we found.
				continue;
			case OPC_SwitchType:
				let curNodeVT = n.SimpleType;
				int switchStart = matcherIndex - 1;
				int caseSize = 0;
				while (true)
				{
					// Get the size of this case.
					caseSize = matcherTable[matcherIndex++];
					if ((caseSize & 128) != 0)
						caseSize = (int)GetVBR((uint64)caseSize, matcherTable, ref matcherIndex);
					if (caseSize == 0)
						break;
					var caseVT = GetSimpleVT(matcherTable, ref matcherIndex);
					if (caseVT == MVT.iPTR)
						caseVT = mTLI.GetPointerTy(mDAG.mDataLayout);
					// If the VT matches, then we will execute this case.
					if (curNodeVT == caseVT)
						break;
					// Otherwise, skip over this case.
					matcherIndex += caseSize;
				}
				// If no cases matched, bail out.
				if (caseSize == 0)
					break;
				// Otherwise, execute the case we found.
				continue;
			case OPC_CheckChild0Type, OPC_CheckChild1Type, OPC_CheckChild2Type,
				OPC_CheckChild3Type, OPC_CheckChild4Type, OPC_CheckChild5Type,
				OPC_CheckChild6Type, OPC_CheckChild7Type, OPC_CheckChild0TypeI32,
				OPC_CheckChild1TypeI32, OPC_CheckChild2TypeI32, OPC_CheckChild3TypeI32,
				OPC_CheckChild4TypeI32, OPC_CheckChild5TypeI32, OPC_CheckChild6TypeI32,
				OPC_CheckChild7TypeI32, OPC_CheckChild0TypeI64, OPC_CheckChild1TypeI64,
				OPC_CheckChild2TypeI64, OPC_CheckChild3TypeI64, OPC_CheckChild4TypeI64,
				OPC_CheckChild5TypeI64, OPC_CheckChild6TypeI64, OPC_CheckChild7TypeI64:
				MVT type = default;
				int childNo = 0;
				if ((opcode >= OPC_CheckChild0TypeI32) && (opcode <= OPC_CheckChild7TypeI32))
				{
					type = MVT.i32;
					childNo = opcode - OPC_CheckChild0TypeI32;
				}
				else if ((opcode >= OPC_CheckChild0TypeI64) && (opcode <= OPC_CheckChild7TypeI64))
				{
					type = MVT.i64;
					childNo = opcode - OPC_CheckChild0TypeI64;
				}
				else
				{
					type = GetSimpleVT(matcherTable, ref matcherIndex);
					childNo = opcode - OPC_CheckChild0Type;
				}
				if (!CheckChildType(type, n, mTLI, mDAG.mDataLayout, childNo))
					break;
				continue;
			case OPC_CheckCondCode:
				if (!CheckCondCode(matcherTable, ref matcherIndex, n))
					break;
				continue;
			case OPC_CheckChild2CondCode:
				if (!CheckChild2CondCode(matcherTable, ref matcherIndex, n))
					break;
				continue;
			case OPC_CheckValueType:
				if (!CheckValueType(matcherTable, ref matcherIndex, n, mTLI, mDAG.mDataLayout))
					break;
				continue;
			case OPC_CheckInteger:
				if (!CheckInteger(matcherTable, ref matcherIndex, n))
					break;
				continue;
			case OPC_CheckChild0Integer, OPC_CheckChild1Integer, OPC_CheckChild2Integer,
				OPC_CheckChild3Integer, OPC_CheckChild4Integer:
				if (!CheckChildInteger(matcherTable, ref matcherIndex, n, opcode - OPC_CheckChild0Integer))
					break;
				continue;
			case OPC_CheckAndImm:
				if (!CheckAndImm(matcherTable, ref matcherIndex, n, this))
					break;
				continue;
			case OPC_CheckOrImm:
				if (!CheckOrImm(matcherTable, ref matcherIndex, n, this))
					break;
				continue;
			case OPC_CheckImmAllOnesV:
				if (!SDPattern.IsConstantSplatVectorAllOnes(n.mNode))
					break;
				continue;
			case OPC_CheckImmAllZerosV:
				if (!SDPattern.IsConstantSplatVectorAllZeros(n.mNode))
					break;
				continue;
			case OPC_CheckFoldableChainNode:
				// Verify that all intermediate nodes between the root and this one have
				// a single use (ignoring chains, which are handled in UpdateChains).
				var hasMultipleUses = false;
				for (int i = 1; i < nodeStack.Count - 1; i++)
				{
					int nNonChainUses = 0;
					let ns = nodeStack[i].mNode;
					for (let u in ns.Uses)
					{
						if (u.Type != MVT.Other)
						{
							if (++nNonChainUses > 1)
							{
								hasMultipleUses = true;
								break;
							}
						}
					}
					if (hasMultipleUses)
						break;
				}
				if (hasMultipleUses)
					break;
				// Check to see that the target thinks this is profitable to fold and that
				// we can fold it without inducing cycles in the graph.
				if (!IsProfitableToFold(n, nodeStack[nodeStack.Count - 2].mNode, nodeToMatch) ||
					!IsLegalToFold(n, nodeStack[nodeStack.Count - 2].mNode, nodeToMatch, mOptLevel, true))
					break;
				continue;
			case OPC_EmitInteger, OPC_EmitIntegerI8, OPC_EmitIntegerI16, OPC_EmitIntegerI32,
				OPC_EmitIntegerI64:
				MVT type = default;
				switch (opcode)
				{
				case OPC_EmitIntegerI8:
					type = MVT.i8;
				case OPC_EmitIntegerI16:
					type = MVT.i16;
				case OPC_EmitIntegerI32:
					type = MVT.i32;
				case OPC_EmitIntegerI64:
					type = MVT.i64;
				default:
					type = GetSimpleVT(matcherTable, ref matcherIndex);
				}
				let val = GetSignedVBR(matcherTable, ref matcherIndex);
				recordedNodes.Add((mDAG.GetSignedConstant(val, nodeToMatch, type, true), null));
				continue;
			case OPC_EmitRegister, OPC_EmitRegisterI32, OPC_EmitRegisterI64:
				MVT type = default;
				switch (opcode)
				{
				case OPC_EmitRegisterI32:
					type = MVT.i32;
				case OPC_EmitRegisterI64:
					type = MVT.i64;
				default:
					type = GetSimpleVT(matcherTable, ref matcherIndex);
				}
				int regNo = matcherTable[matcherIndex++];
				recordedNodes.Add((mDAG.GetRegister(Register((.)regNo), type), null));
				continue;
			case OPC_EmitRegister2:
				// For targets w/ more than 256 register names, the register enum
				// values are stored in two bytes in the matcher table (just like
				// opcodes).
				let type = GetSimpleVT(matcherTable, ref matcherIndex);
				int regNo = matcherTable[matcherIndex++];
				regNo |= (.)((int32)matcherTable[matcherIndex++] << 8);
				recordedNodes.Add((mDAG.GetRegister(Register((.)regNo), type), null));
				continue;
			case OPC_EmitConvertToTarget, OPC_EmitConvertToTarget0, OPC_EmitConvertToTarget1,
				OPC_EmitConvertToTarget2, OPC_EmitConvertToTarget3, OPC_EmitConvertToTarget4,
				OPC_EmitConvertToTarget5, OPC_EmitConvertToTarget6, OPC_EmitConvertToTarget7:
				// Convert from IMM/FPIMM to target version.
				int recNo = (opcode == OPC_EmitConvertToTarget) ? matcherTable[matcherIndex++] : (opcode - OPC_EmitConvertToTarget0);
				var imm = recordedNodes[recNo].0;
				if (imm.mNode.mOpcode == ISD.Constant)
				{
					let val = ((ConstantSDNode)imm.mNode).APIntValue;
					imm = mDAG.GetTargetConstant(val, nodeToMatch, imm.Type);
				}
				else if (imm.mNode.mOpcode == ISD.ConstantFP)
				{
					let val = ((ConstantFPSDNode)imm.mNode).APFValue;
					imm = mDAG.GetTargetConstantFP(val, nodeToMatch, imm.Type);
				}
				recordedNodes.Add((imm, recordedNodes[recNo].1));
				continue;
			case OPC_EmitMergeInputChains1_0, OPC_EmitMergeInputChains1_1, OPC_EmitMergeInputChains1_2:
				// OPC_EmitMergeInputChains, 1, 2
				// These are space-optimized forms of OPC_EmitMergeInputChains.
				// Read all of the chained nodes.
				int recNo = opcode - OPC_EmitMergeInputChains1_0;
				chainNodesMatched.Add(recordedNodes[recNo].0.mNode);
				// If the chained node is not the root, we can't fold it if it has
				// multiple uses.
				// FIXME: What if other value results of the node have uses not matched
				// by this pattern?
				if ((chainNodesMatched.Back != nodeToMatch) && !recordedNodes[recNo].0.HasOneUse)
				{
					chainNodesMatched.Clear();
					break;
				}
				// Merge the input chains if they are not intra-pattern references.
				inputChain = HandleMergeInputChains(chainNodesMatched, inputGlue, mDAG);
				if (inputChain.mNode == null)
					break;
				// Failed to merge.
				continue;
			case OPC_EmitMergeInputChains:
				// This node gets a list of nodes we matched in the input that have
				// chains.  We want to token factor all of the input chains to these nodes
				// together.  However, if any of the input chains is actually one of the
				// nodes matched in this pattern, then we have an intra-match reference.
				// Ignore these because the newly token factored chain should not refer to
				// the old nodes.
				int numChains = matcherTable[matcherIndex++];
				// Read all of the chained nodes.
				for (int i < numChains)
				{
					int recNo = matcherTable[matcherIndex++];
					chainNodesMatched.Add(recordedNodes[recNo].0.mNode);
					// If the chained node is not the root, we can't fold it if it has
					// multiple uses.
					// FIXME: What if other value results of the node have uses not matched
					// by this pattern?
					if ((chainNodesMatched.Back != nodeToMatch) && !recordedNodes[recNo].0.HasOneUse)
					{
						chainNodesMatched.Clear();
						break;
					}
				}
				// If the inner loop broke out, the match fails.
				if (chainNodesMatched.IsEmpty)
					break;
				// Merge the input chains if they are not intra-pattern references.
				inputChain = HandleMergeInputChains(chainNodesMatched, inputGlue, mDAG);
				if (inputChain.mNode == null)
					break;
				// Failed to merge.
				continue;
			case OPC_EmitCopyToReg, OPC_EmitCopyToReg0, OPC_EmitCopyToReg1, OPC_EmitCopyToReg2,
				OPC_EmitCopyToReg3, OPC_EmitCopyToReg4, OPC_EmitCopyToReg5, OPC_EmitCopyToReg6,
				OPC_EmitCopyToReg7, OPC_EmitCopyToRegTwoByte:
				int recNo = ((opcode >= OPC_EmitCopyToReg0) &&
					(opcode <= OPC_EmitCopyToReg7)) ? (opcode - OPC_EmitCopyToReg0) : matcherTable[matcherIndex++];
				int destPhysReg = matcherTable[matcherIndex++];
				if (opcode == OPC_EmitCopyToRegTwoByte)
					destPhysReg |= (.)((int32)matcherTable[matcherIndex++] << 8);
				if (inputChain.mNode == null)
					inputChain = mDAG.EntryNode;
				inputChain = mDAG.GetCopyToReg(inputChain, nodeToMatch, Register((.)destPhysReg), recordedNodes[recNo].0, inputGlue);
				inputGlue = inputChain.GetValue(1);
				continue;
			case OPC_EmitNodeXForm:
				int xFormNo = matcherTable[matcherIndex++];
				int recNo = matcherTable[matcherIndex++];
				var res = RunSDNodeXForm(recordedNodes[recNo].0, xFormNo);
				recordedNodes.Add((res, null));
				continue;
			case OPC_Coverage:
				// This is emitted right before MorphNode/EmitNode.
				// So it should be safe to assume that this node has been selected
				int index = matcherTable[matcherIndex++];
				index |= (.)((int32)matcherTable[matcherIndex++] << 8);
				index |= (int)matcherTable[matcherIndex++] << 16;
				index |= (int)matcherTable[matcherIndex++] << 24;
				continue;
			case OPC_EmitNode, OPC_EmitNode0, OPC_EmitNode1, OPC_EmitNode2,
				OPC_EmitNode1None, OPC_EmitNode2None, OPC_EmitNode0Chain, OPC_EmitNode1Chain,
				OPC_EmitNode2Chain, OPC_MorphNodeTo, OPC_MorphNodeTo0, OPC_MorphNodeTo1,
				OPC_MorphNodeTo2, OPC_MorphNodeTo1None, OPC_MorphNodeTo2None,
				OPC_MorphNodeTo0Chain, OPC_MorphNodeTo1Chain, OPC_MorphNodeTo2Chain,
				OPC_MorphNodeTo1GlueInput, OPC_MorphNodeTo2GlueInput, OPC_MorphNodeTo1GlueOutput,
				OPC_MorphNodeTo2GlueOutput:
				int32 targetOpc = matcherTable[matcherIndex++];
				targetOpc |= (.)((int32)matcherTable[matcherIndex++] << 8);
				int emitNodeInfo = 0;
				if ((opcode >= OPC_EmitNode1None) && (opcode <= OPC_EmitNode2Chain))
				{
					if ((opcode >= OPC_EmitNode0Chain) && (opcode <= OPC_EmitNode2Chain))
						emitNodeInfo = OPFL_Chain;
					else
						emitNodeInfo = OPFL_None;
				}
				else if ((opcode >= OPC_MorphNodeTo1None) && (opcode <= OPC_MorphNodeTo2GlueOutput))
				{
					if ((opcode >= OPC_MorphNodeTo0Chain) && (opcode <= OPC_MorphNodeTo2Chain))
						emitNodeInfo = OPFL_Chain;
					else if ((opcode >= OPC_MorphNodeTo1GlueInput) && (opcode <= OPC_MorphNodeTo2GlueInput))
						emitNodeInfo = OPFL_GlueInput;
					else if ((opcode >= OPC_MorphNodeTo1GlueOutput) && (opcode <= OPC_MorphNodeTo2GlueOutput))
						emitNodeInfo = OPFL_GlueOutput;
					else
						emitNodeInfo = OPFL_None;
				}
				else
					emitNodeInfo = matcherTable[matcherIndex++];
				// Get the result VT list.
				int numVTs = 0;
				// If this is one of the compressed forms, get the number of VTs based
				// on the Opcode. Otherwise read the next byte from the table.
				if ((opcode >= OPC_MorphNodeTo0) && (opcode <= OPC_MorphNodeTo2))
					numVTs = opcode - OPC_MorphNodeTo0;
				else if ((opcode >= OPC_MorphNodeTo1None) && (opcode <= OPC_MorphNodeTo2None))
					numVTs = (opcode - OPC_MorphNodeTo1None) + 1;
				else if ((opcode >= OPC_MorphNodeTo0Chain) && (opcode <= OPC_MorphNodeTo2Chain))
					numVTs = opcode - OPC_MorphNodeTo0Chain;
				else if ((opcode >= OPC_MorphNodeTo1GlueInput) && (opcode <= OPC_MorphNodeTo2GlueInput))
					numVTs = (opcode - OPC_MorphNodeTo1GlueInput) + 1;
				else if ((opcode >= OPC_MorphNodeTo1GlueOutput) && (opcode <= OPC_MorphNodeTo2GlueOutput))
					numVTs = (opcode - OPC_MorphNodeTo1GlueOutput) + 1;
				else if ((opcode >= OPC_EmitNode0) && (opcode <= OPC_EmitNode2))
					numVTs = opcode - OPC_EmitNode0;
				else if ((opcode >= OPC_EmitNode1None) && (opcode <= OPC_EmitNode2None))
					numVTs = (opcode - OPC_EmitNode1None) + 1;
				else if ((opcode >= OPC_EmitNode0Chain) && (opcode <= OPC_EmitNode2Chain))
					numVTs = opcode - OPC_EmitNode0Chain;
				else
					numVTs = matcherTable[matcherIndex++];
				let vts = scope List<EVT>();
				for (int i < numVTs)
				{
					var type = GetSimpleVT(matcherTable, ref matcherIndex);
					if (type == MVT.iPTR)
						type = mTLI.GetPointerTy(mDAG.mDataLayout);
					vts.Add(type);
				}
				if ((emitNodeInfo & OPFL_Chain) != 0)
					vts.Add(MVT.Other);
				if ((emitNodeInfo & OPFL_GlueOutput) != 0)
					vts.Add(MVT.Glue);
				// This is hot code, so optimize the two most common cases of 1 and 2
				// results.
				SDVTList vtList = default;
				if (vts.Count == 1)
					vtList = mDAG.GetVTList(vts[0]);
				else if (vts.Count == 2)
					vtList = mDAG.GetVTList(vts[0], vts[1]);
				else
					vtList = mDAG.GetVTList(vts);
				// Get the operand list.
				int numOps = matcherTable[matcherIndex++];
				let ops = scope List<SDValue>();
				for (int i < numOps)
				{
					int recNo = matcherTable[matcherIndex++];
					if ((recNo & 128) != 0)
						recNo = (int)GetVBR((uint64)recNo, matcherTable, ref matcherIndex);
					ops.Add(recordedNodes[recNo].0);
				}
				// If there are variadic operands to add, handle them now.
				if ((emitNodeInfo & OPFL_VariadicInfo) != 0)
				{
					// Determine the start index to copy from.
					var firstOpToCopy = GetNumFixedFromVariadicInfo(emitNodeInfo);
					firstOpToCopy += ((emitNodeInfo & OPFL_Chain) != 0) ? 1 : 0;
					// Copy all of the variadic operands, not including a potential glue
					// input.
					for (int i = firstOpToCopy; i < nodeToMatch.NumOperands; i++)
					{
						let v = nodeToMatch[i];
						if (v.Type == MVT.Glue)
							break;
						ops.Add(v);
					}
				}
				// If this has chain/glue inputs, add them.
				if ((emitNodeInfo & OPFL_Chain) != 0)
					ops.Add(inputChain);
				if (deactivationSymbol.mNode != null)
					ops.Add(deactivationSymbol);
				if (((emitNodeInfo & OPFL_GlueInput) != 0) && (inputGlue.mNode != null))
					ops.Add(inputGlue);
				// Check whether any matched node could raise an FP exception.  Since all
				// such nodes must have a chain, it suffices to check ChainNodesMatched.
				// We need to perform this check before potentially modifying one of the
				// nodes via MorphNode.
				bool mayRaiseFPException = false;
				for (let matched in chainNodesMatched)
				{
					if (MayRaiseFPException(matched) && !matched.mFlags.Has(.NoFPExcept))
						mayRaiseFPException = true;
				}
				// Create the node.
				MachineSDNode res = null;
				let isMorphNodeTo = (opcode == OPC_MorphNodeTo) || ((opcode >= OPC_MorphNodeTo0) &&
					(opcode <= OPC_MorphNodeTo2GlueOutput));
				if (!isMorphNodeTo)
				{
					// If this is a normal EmitNode command, just create the new node and
					// add the results to the RecordedNodes list.
					res = mDAG.GetMachineNode(targetOpc, nodeToMatch, vtList, ops);
					// Add all the non-glue/non-chain results to the RecordedNodes list.
					for (int i < vts.Count)
					{
						if ((vts[i] == MVT.Other) || (vts[i] == MVT.Glue))
							break;
						recordedNodes.Add((SDValue(res, i), null));
					}
				}
				else
				{
					let ndl = scope DAGNodeDeletedListener(mDAG, scope (node, replacement) =>
						{
							mDAG.SalvageDebugInfo(node);
							while (chainNodesMatched.Remove(node)) {}
						});
					res = (MachineSDNode)MorphNode(nodeToMatch, targetOpc, vtList, ops, emitNodeInfo);
				}
				// Set the NoFPExcept flag when no original matched node could
				// raise an FP exception, but the new node potentially might.
				if (!mayRaiseFPException && MayRaiseFPException(res))
					res.mFlags |= .NoFPExcept;
				// If the node had chain/glue results, update our notion of the current
				// chain and glue.
				if ((emitNodeInfo & OPFL_GlueOutput) != 0)
				{
					inputGlue = SDValue(res, vts.Count - 1);
					if ((emitNodeInfo & OPFL_Chain) != 0)
						inputChain = SDValue(res, vts.Count - 2);
				}
				else if ((emitNodeInfo & OPFL_Chain) != 0)
					inputChain = SDValue(res, vts.Count - 1);
				// If the OPFL_MemRefs glue is set on this node, slap all of the
				// accumulated memrefs onto it.
				// FIXME: This is vastly incorrect for patterns with multiple outputs
				// instructions that access memory and for ComplexPatterns that match
				// loads.
				if ((emitNodeInfo & OPFL_MemRefs) != 0)
				{
					// Only attach load or store memory operands if the generated
					// instruction may load or store.
					let mcid = mTII.Get(targetOpc);
					let mayLoad = mcid.MayLoad;
					let mayStore = mcid.MayStore;
					// We expect to have relatively few of these so just filter them into a
					// temporary buffer so that we can easily add them to the instruction.
					let filteredMemRefs = scope List<MachineMemOperand>();
					for (let mmo in matchedMemRefs)
					{
						if (mmo.IsLoad)
						{
							if (mayLoad)
								filteredMemRefs.Add(mmo);
						}
						else if (mmo.IsStore)
						{
							if (mayStore)
								filteredMemRefs.Add(mmo);
						}
						else
							filteredMemRefs.Add(mmo);
					}
					mDAG.SetNodeMemRefs(res, filteredMemRefs);
				}
				// If this was a MorphNodeTo then we're completely done!
				if (isMorphNodeTo)
				{
					// Update chain uses.
					UpdateChains(res, inputChain, chainNodesMatched, true);
					return;
				}
				continue;
			case OPC_CompleteMatch:
				// The match has been completed, and any new nodes (if any) have been
				// created.  Patch up references to the matched dag to use the newly
				// created nodes.
				int numResults = matcherTable[matcherIndex++];
				for (int i < numResults)
				{
					int resSlot = matcherTable[matcherIndex++];
					if ((resSlot & 128) != 0)
						resSlot = (int)GetVBR((uint64)resSlot, matcherTable, ref matcherIndex);
					let res = recordedNodes[resSlot].0;
					ReplaceUses(SDValue(nodeToMatch, i), res);
				}
				// Update chain uses.
				UpdateChains(nodeToMatch, inputChain, chainNodesMatched, false);
				// If the root node defines glue, we need to update it to the glue result.
				// TODO: This never happens in our tests and I think it can be removed /
				// replaced with an assert, but if we do it this the way the change is
				// NFC.
				if ((nodeToMatch.GetType(nodeToMatch.NumValues - 1) == MVT.Glue) && (inputGlue.mNode != null))
					ReplaceUses(SDValue(nodeToMatch, nodeToMatch.NumValues - 1), inputGlue);
				mDAG.RemoveDeadNode(nodeToMatch);
				return;
			}
			// If the code reached this point, then the match failed.  See if there is
			// another child to try in the current 'Scope', otherwise pop it until we
			// find a case to check.
			while (true)
			{
				if (matchScopes.IsEmpty)
				{
					CannotYetSelect(nodeToMatch);
					return;
				}
				// Restore the interpreter state back to the point where the scope was
				// formed.
				var lastScope = ref matchScopes.Back;
				recordedNodes.Resize(lastScope.mNumRecordedNodes);
				nodeStack.Clear();
				nodeStack.AddRange(((Span<SDValue>)scopeNodes).Slice(lastScope.mFirstNode, lastScope.mNumNodes));
				n = nodeStack.Back;
				if (lastScope.mNumMatchedMemRefs != matchedMemRefs.Count)
					matchedMemRefs.Resize(lastScope.mNumMatchedMemRefs);
				matcherIndex = lastScope.mFailIndex;
				inputChain = lastScope.mInputChain;
				inputGlue = lastScope.mInputGlue;
				if (!lastScope.mHasChainNodesMatched)
					chainNodesMatched.Clear();
				// Check to see what the offset is at the new MatcherIndex.  If it is zero
				// we have reached the end of this scope, otherwise we have another child
				// in the current scope to try.
				int numToSkip = matcherTable[matcherIndex++];
				if ((numToSkip & 128) != 0)
					numToSkip = (int)GetVBR((uint64)numToSkip, matcherTable, ref matcherIndex);
				// If we have another child in this scope to match, update FailIndex and
				// try it.
				if (numToSkip != 0)
				{
					lastScope.mFailIndex = matcherIndex + numToSkip;
					break;
				}
				// End of this scope, pop it and try the next child in the containing
				// scope.
				scopeNodes.Resize(lastScope.mFirstNode);
				matchScopes.PopBack();
			}
		}
	}

	/// Return whether the node may raise an FP exception.
	protected bool MayRaiseFPException(SDNode n)
	{
		// For machine opcodes, consult the MCID flag.
		if (n.IsMachineOpcode)
		{
			let mcid = mTII.Get(n.MachineOpcode);
			return mcid.Has(.MayRaiseFPException);
		}
		// For ISD opcodes, only StrictFP opcodes may raise an FP
		// exception.
		if (n.IsTargetOpcode)
		{
			let tsi = mDAG.mTSI;
			return tsi.MayRaiseFPException(n.mOpcode);
		}
		return n.IsStrictFPOpcode;
	}

	protected bool IsOrEquivalentToAdd(SDNode n)
	{
		let c = n[1].mNode as ConstantSDNode;
		if (c == null)
			return false;
		// Detect when "or" is used to add an offset to a stack object.
		if (let fn = n[0].mNode as FrameIndexSDNode)
		{
			let mfi = mMF.mFrame;
			let a = mfi[fn.mIndex].mAlign;
			let off = c.SExtValue;
			// If the alleged offset fits in the zero bits guaranteed by
			// the alignment, then this or is really an add.
			return (off >= 0) && (((int64)(a - 1) & off) == off);
		}
		return false;
	}

	void CannotYetSelect(SDNode n)
	{
		let message = scope String("Cannot select: ");
		if ((n.mOpcode != ISD.INTRINSIC_W_CHAIN) && (n.mOpcode != ISD.INTRINSIC_WO_CHAIN) && (n.mOpcode != ISD.INTRINSIC_VOID))
			scope SelectionDAGDumper(mDAG, message).Node(n);
		else
		{
			let id = n.GetConstantOperand((n[0].Type == MVT.Other) ? 1 : 0);
			message.AppendF("intrinsic %{}", (IntrinsicID)id);
		}
		message.AppendF("\nIn function: {}", mMF.mSource.Name);
		CodeGenError.Fatal(message);
	}
}
