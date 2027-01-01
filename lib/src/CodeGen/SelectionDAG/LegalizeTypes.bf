// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/LegalizeTypes.{h,cpp}
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

extension SelectionDAG
{
	/// This transforms the graph into one that only uses types natively supported by the target. Returns "true" if it made any changes.
	/// Note that this is an involved process that may invalidate pointers into the graph.
	public bool LegalizeTypes() => scope DAGTypeLegalizer(this).Run();
}

/// This takes an arbitrary SelectionDAG as input and transforms it until all types are legal: an illegal value is replaced by legal ones
/// (promoted, expanded, softened, split, ...), which are remembered in maps, then its users are changed to use them.
class DAGTypeLegalizer
{
	// This pass uses the node id to hold information about the state of the node. A positive one counts the operands that are not processed yet.

	/// All operands have been processed, so this node is ready to be handled.
	const int32 cReadyToProcess = 0;
	/// This is a new node, not before seen, that was created in the process of legalizing some other node.
	const int32 cNewNode = -1;
	/// This node's id needs to be set to the number of its unprocessed operands.
	const int32 cUnanalyzed = -2;
	/// This is a node that has already been processed.
	const int32 cProcessed = -3;

	readonly TargetLowering mTLI;
	readonly SelectionDAG mDAG;

	// Bijection from SDValue to unique id. As each created node gets a new id we do not need to worry about reuse expunging.
	int32 mNextValueId = 1;
	Dictionary<SDValue, int32> mValueToIdMap = new .() ~ delete _;
	Dictionary<int32, SDValue> mIdToValueMap = new .() ~ delete _;

	/// For integer nodes that are below legal width, this map indicates what promoted value to use.
	Dictionary<int32, int32> mPromotedIntegers = new .() ~ delete _;
	/// For integer nodes that need to be expanded this map indicates which operands are the expanded version of the input.
	Dictionary<int32, (int32, int32)> mExpandedIntegers = new .() ~ delete _;
	/// For floating-point nodes converted to integers of the same size, this map indicates the converted value to use.
	Dictionary<int32, int32> mSoftenedFloats = new .() ~ delete _;
	/// For floating-point nodes that have a smaller precision than the smallest supported precision, this map indicates what promoted value to use.
	Dictionary<int32, int32> mPromotedFloats = new .() ~ delete _;
	/// The same for those that are converted to integers.
	Dictionary<int32, int32> mSoftPromotedHalfs = new .() ~ delete _;
	/// For float nodes that need to be expanded this map indicates which operands are the expanded version of the input.
	Dictionary<int32, (int32, int32)> mExpandedFloats = new .() ~ delete _;
	/// For nodes that are <1 x ty>, this map indicates the scalar value of type 'ty' to use.
	Dictionary<int32, int32> mScalarizedVectors = new .() ~ delete _;
	/// For nodes that need to be split this map indicates which operands are the expanded version of the input.
	Dictionary<int32, (int32, int32)> mSplitVectors = new .() ~ delete _;
	/// For vector nodes that need to be widened, indicates the widened value to use.
	Dictionary<int32, int32> mWidenedVectors = new .() ~ delete _;
	/// For values that have been replaced with another, indicates the replacement value to use.
	Dictionary<int32, int32> mReplacedValues = new .() ~ delete _;

	/// This defines a worklist of nodes to process. In order to be pushed onto this worklist, all operands of a node must have already been processed.
	List<SDNode> mWorklist = new .() ~ delete _;

	public this(SelectionDAG dag)
	{
		mTLI = dag.mTLI;
		mDAG = dag;
	}

	/// Return how we should legalize values of this type.
	LegalizeTypeAction GetTypeAction(EVT type) => mTLI.GetTypeAction(type);
	bool IsTypeLegal(EVT type) => mTLI.GetTypeAction(type) == .Legal;
	/// Return true if this is a simple legal type.
	bool IsSimpleLegalType(EVT type) => type.IsSimple && mTLI.IsTypeLegal(type);
	EVT GetSetCCResultType(EVT type) => mTLI.GetSetCCResultType(mDAG.mDataLayout, type);
	/// Pretend all of this node's results are legal.
	static bool IgnoreNodeResults(SDNode node) => (node.mOpcode == ISD.TargetConstant) || (node.mOpcode == ISD.Register);

	int32 GetTableId(SDValue value)
	{
		Runtime.Assert(value.IsValid, "Getting table id of no value");
		if (mValueToIdMap.TryGetValue(value, var id))
		{
			// replace if there's been a shift.
			let old = id;
			RemapId(ref id);
			if (id != old)
				mValueToIdMap[value] = id;
			return id;
		}
		// Add if it's not there.
		id = mNextValueId++;
		mValueToIdMap[value] = id;
		mIdToValueMap[id] = value;
		return id;
	}

	SDValue GetSDValue(int32 id)
	{
		var id;
		RemapId(ref id);
		return mIdToValueMap[id];
	}

	void RemapId(ref int32 id)
	{
		if (!mReplacedValues.TryGetValue(id, var replacement))
			return;
		// Use path compression to speed up future lookups if values get multiply replaced with other values.
		let old = replacement;
		RemapId(ref replacement);
		if (replacement != old)
			mReplacedValues[id] = replacement;
		id = replacement;
		// Note that it is possible for the node to be new at this point because it is possible for a node to be put in the map before being processed.
	}

	/// Of a map to one value.
	SDValue GetMapped(Dictionary<int32, int32> map, SDValue op)
	{
		if (!map.TryGetValue(GetTableId(op), let id))
			Runtime.FatalError("operand was not legalized");
		return GetSDValue(id);
	}

	void GetMapped(Dictionary<int32, (int32, int32)> map, SDValue op, ref SDValue lo, ref SDValue hi)
	{
		if (!map.TryGetValue(GetTableId(op), let ids))
			Runtime.FatalError("operand was not expanded");
		lo = GetSDValue(ids.0);
		hi = GetSDValue(ids.1);
	}

	void SetMapped(Dictionary<int32, int32> map, SDValue op, SDValue value)
	{
		var value;
		AnalyzeNewValue(ref value);
		let id = GetTableId(op);
		Runtime.Assert(!map.ContainsKey(id), "Node is already legalized");
		map[id] = GetTableId(value);
	}

	void SetMapped(Dictionary<int32, (int32, int32)> map, SDValue op, SDValue lo, SDValue hi)
	{
		var lo;
		var hi;
		// Lo/Hi may have been newly allocated, if so, add nodeid's as relevant.
		AnalyzeNewValue(ref lo);
		AnalyzeNewValue(ref hi);
		// Remember that this is the result of the node.
		let id = GetTableId(op);
		Runtime.Assert(!map.ContainsKey(id), "Node already expanded");
		map[id] = (GetTableId(lo), GetTableId(hi));
	}

	/// Given a processed operand Op which was promoted to a larger integer type, this returns the promoted value. The low bits of the promoted value
	/// corresponding to the original type are exactly equal to Op. The extra bits contain rubbish, so the promoted value may need to be zero- or
	/// sign-extended from the original type before it is usable (the helpers SExtPromotedInteger and ZExtPromotedInteger can do this for you).
	SDValue GetPromotedInteger(SDValue op) => GetMapped(mPromotedIntegers, op);
	void SetPromotedInteger(SDValue op, SDValue result)
	{
		SetMapped(mPromotedIntegers, op, result);
		mDAG.TransferDbgValues(op, GetPromotedInteger(op));
	}

	/// Get a promoted operand and sign extend it to the final size.
	SDValue SExtPromotedInteger(SDValue op)
	{
		let promoted = GetPromotedInteger(op);
		return mDAG.GetNode(ISD.SIGN_EXTEND_INREG, op, promoted.Type, promoted, mDAG.GetValueType(op.Type));
	}

	/// Get a promoted operand and zero extend it to the final size.
	SDValue ZExtPromotedInteger(SDValue op) => mDAG.GetZeroExtendInReg(GetPromotedInteger(op), op, op.Type);

	/// Get a promoted operand and sign extend it to the final size.
	SDValue VPSExtPromotedInteger(SDValue op, SDValue mask, SDValue evl)
	{
		SDLoc loc = op;
		let promoted = GetPromotedInteger(op);
		let type = promoted.Type;
		let shift = mDAG.GetShiftAmountConstant((uint64)(type.ScalarBits - op.Type.ScalarBits), type, loc);
		return mDAG.GetNode(ISD.VP_SRA, loc, type, mDAG.GetNode(ISD.VP_SHL, loc, type, promoted, shift, mask, evl), shift, mask, evl);
	}

	/// Get a promoted operand and zero extend it to the final size.
	SDValue VPZExtPromotedInteger(SDValue op, SDValue mask, SDValue evl) => mDAG.GetVPZeroExtendInReg(GetPromotedInteger(op), mask, evl, op, op.Type);

	/// Given a processed operand Op which was expanded into two integers of half the size, this returns the two halves. The low bits of Op are exactly
	/// equal to the bits of Lo; the high bits exactly equal Hi.
	void GetExpandedInteger(SDValue op, ref SDValue lo, ref SDValue hi) => GetMapped(mExpandedIntegers, op, ref lo, ref hi);
	void SetExpandedInteger(SDValue op, SDValue first, SDValue second)
	{
		SetMapped(mExpandedIntegers, op, first, second);
		if (!op.mNode.HasDebugValue)
			return;
		// Don't invalidate the source debug value until it's been transferred to the high and low bits.
		SDValue lo = default, hi = default;
		GetExpandedInteger(op, ref lo, ref hi);
		mDAG.TransferDbgValues(op, lo, 0, (.)lo.Type.Bits, false);
		mDAG.TransferDbgValues(op, hi, (.)lo.Type.Bits, (.)hi.Type.Bits);
	}

	/// Given an operand Op of Float type, returns the integer if the Op is not supported in target HW and converted to the integer. The integer contains
	/// exactly the same bits as Op - only the type changed. If the Op doesn't need to be softened, it is returned itself.
	SDValue GetSoftenedFloat(SDValue op)
	{
		if (!mSoftenedFloats.TryGetValue(GetTableId(op), let id))
		{
			Runtime.Assert(IsSimpleLegalType(op.Type), "Operand wasn't converted to integer?");
			return op;
		}
		return GetSDValue(id);
	}
	void SetSoftenedFloat(SDValue op, SDValue result) => SetMapped(mSoftenedFloats, op, result);

	/// Given a processed operand Op which was expanded into two floating-point values of half the size, this returns the two halves.
	void GetExpandedFloat(SDValue op, ref SDValue lo, ref SDValue hi) => GetMapped(mExpandedFloats, op, ref lo, ref hi);
	void SetExpandedFloat(SDValue op, SDValue lo, SDValue hi) => SetMapped(mExpandedFloats, op, lo, hi);

	SDValue GetPromotedFloat(SDValue op) => GetMapped(mPromotedFloats, op);
	void SetPromotedFloat(SDValue op, SDValue result) => SetMapped(mPromotedFloats, op, result);
	SDValue GetSoftPromotedHalf(SDValue op) => GetMapped(mSoftPromotedHalfs, op);
	void SetSoftPromotedHalf(SDValue op, SDValue result) => SetMapped(mSoftPromotedHalfs, op, result);

	/// Given a processed one-element vector Op which was scalarized to its element type, this returns the element. For example, if Op is a v1i32, Op = < i32
	/// val >, this method returns val, an i32.
	SDValue GetScalarizedVector(SDValue op) => GetMapped(mScalarizedVectors, op);
	/// Note that in some cases vector operation operands may be greater than the vector element type. For example BUILD_VECTOR of type <1 x i1> with a
	/// constant i8 operand.
	void SetScalarizedVector(SDValue op, SDValue result) => SetMapped(mScalarizedVectors, op, result);

	/// Given a processed vector Op which was split into vectors of half the size, this method returns the halves. The first elements of Op coincide with the
	/// elements of Lo; the remaining elements of Op coincide with the elements of Hi.
	void GetSplitVector(SDValue op, ref SDValue lo, ref SDValue hi) => GetMapped(mSplitVectors, op, ref lo, ref hi);
	void SetSplitVector(SDValue op, SDValue lo, SDValue hi) => SetMapped(mSplitVectors, op, lo, hi);

	/// Given a processed vector Op which was widened into a larger vector, this method returns the larger vector. The elements of the returned vector consist
	/// of the elements of Op followed by elements containing rubbish.
	SDValue GetWidenedVector(SDValue op) => GetMapped(mWidenedVectors, op);
	void SetWidenedVector(SDValue op, SDValue result) => SetMapped(mWidenedVectors, op, result);

	/// Given a mask Mask, returns the larger vector into which Mask was widened.
	SDValue GetWidenedMask(SDValue mask, int count)
	{
		// For VP operations, we must also widen the mask. Note that the mask type may not actually need widening, leading it be split along with the VP
		// operation.
		// FIXME: This could lead to an infinite split/widen loop. We only handle the case where the mask needs widening to an identically-sized type as the
		// vector inputs.
		Runtime.Assert(GetTypeAction(mask.Type) == .WidenVector, "Unable to widen binary VP op");
		let widened = GetWidenedVector(mask);
		Runtime.Assert(widened.Type.Count == count, "Unable to widen binary VP op");
		return widened;
	}

	void GetSplitOp(SDValue op, ref SDValue lo, ref SDValue hi)
	{
		if (op.Type.IsVector)
			GetSplitVector(op, ref lo, ref hi);
		else
			GetExpandedOp(op, ref lo, ref hi);
	}

	void GetExpandedOp(SDValue op, ref SDValue lo, ref SDValue hi)
	{
		if (op.Type.IsInteger)
			GetExpandedInteger(op, ref lo, ref hi);
		else
			GetExpandedFloat(op, ref lo, ref hi);
	}

	void NoteDeletion(SDNode old, SDNode replacement)
	{
		Runtime.Assert(old != replacement, "node replaced with self");
		for (int i < old.NumValues)
		{
			let newId = GetTableId(SDValue(replacement, i));
			let oldId = GetTableId(SDValue(old, i));
			if (oldId != newId)
			{
				mReplacedValues[oldId] = newId;
				// Delete Node from tables. We cannot do this when OldId == NewId, because NewId can still have table references to it in ReplacedValues.
				mIdToValueMap.Remove(oldId);
				mPromotedIntegers.Remove(oldId);
				mExpandedIntegers.Remove(oldId);
				mSoftenedFloats.Remove(oldId);
				mPromotedFloats.Remove(oldId);
				mSoftPromotedHalfs.Remove(oldId);
				mExpandedFloats.Remove(oldId);
				mScalarizedVectors.Remove(oldId);
				mSplitVectors.Remove(oldId);
				mWidenedVectors.Remove(oldId);
			}
			mValueToIdMap.Remove(SDValue(old, i));
		}
	}

	/// This is the main entry point for the type legalizer. This does a top-down traversal of the dag, legalizing types as it goes. Returns "true" if it made
	/// any changes.
	public bool Run()
	{
		var changed = false;
		// Create a dummy node (which is not added to allnodes), that adds a reference to the root node, preventing it from being deleted, and tracking any
		// changes of the root.
		let dummy = scope HandleSDNode(mDAG.Root);
		dummy.mNodeID = cUnanalyzed;
		// The root of the dag may dangle to deleted nodes until the type legalizer is done. Set it to null to avoid confusion.
		mDAG.SetRoot(default);
		// Walk all nodes in the graph, assigning them a NodeId of 'ReadyToProcess' (and remembering them) if they are leaves and assigning 'Unanalyzed' if
		// non-leaves.
		for (var node = mDAG.FirstNode; node != null; node = node.mNextNode)
		{
			if (node.NumOperands == 0)
			{
				node.mNodeID = cReadyToProcess;
				mWorklist.Add(node);
			}
			else
				node.mNodeID = cUnanalyzed;
		}
		// Now that we have a set of nodes to process, handle them all.
		while (!mWorklist.IsEmpty)
		{
			let node = mWorklist.PopBack();
			// Preserve fast math flags
			let flagsInserter = scope SDFlagInserter(mDAG, node.mFlags & .FastMath);
			if (!IgnoreNodeResults(node) && LegalizeResults(node))
				changed = true;
			else if (LegalizeOperands(node, ref changed))
				continue;

			// If we reach here, the node was processed, potentially creating new nodes. Mark it as processed and add its users to the worklist as appropriate.
			Runtime.Assert(node.mNodeID == cReadyToProcess, "Node ID recalculated?");
			node.mNodeID = cProcessed;
			for (let user in node.Users)
			{
				let nodeId = user.mNodeID;
				// This node has two options: it can either be a new node or its Node ID may be a count of the number of operands it has that are not ready.
				if (nodeId > 0)
				{
					user.mNodeID = nodeId - 1;
					// If this was the last use it was waiting on, add it to the ready list.
					if (nodeId - 1 == cReadyToProcess)
						mWorklist.Add(user);
					continue;
				}
				// If this is an unreachable new node, then ignore it. If it ever becomes reachable by being used by a newly created node then it will be handled
				// by AnalyzeNewNode.
				if (nodeId == cNewNode)
					continue;
				// Otherwise, this node is new: this is the first operand of it that became ready. Its new NodeId is the number of operands it has minus 1 (as
				// this node is now processed).
				Runtime.Assert(nodeId == cUnanalyzed, "Unknown node ID!");
				user.mNodeID = (.)(user.NumOperands - 1);
				// If the node only has a single operand, it is now ready.
				if (user.NumOperands == 1)
					mWorklist.Add(user);
			}
		}
		// If the root changed (e.g. it was a dead load) update the root.
		mDAG.SetRoot(dummy.Value);
		// Remove dead nodes. This is important to do for cleanliness but also before the checking loop below. Implicit folding by the DAG.getNode operators and
		// node morphing can cause unreachable nodes to be around with their flags set to new.
		mDAG.RemoveDeadNodes();
#if DEBUG || TEST
		// Scan all the nodes to make sure we found them all. This ensures that there are no cycles and that everything got processed.
		for (var node = mDAG.FirstNode; node != null; node = node.mNextNode)
		{
			for (int i < node.NumValues)
				Runtime.Assert(IgnoreNodeResults(node) || IsTypeLegal(node.GetType(i)), "Result type illegal");
			for (let operand in node.Operands)
				Runtime.Assert(IgnoreNodeResults(operand.mNode) || IsTypeLegal(operand.Type), "Operand type illegal");
			Runtime.Assert(node.mNodeID == cProcessed, "Node not processed");
		}
#endif
		return changed;
	}

	/// Scan the values produced by the node, checking to see if any result types are illegal. Returns whether one was: then all results are done.
	bool LegalizeResults(SDNode node)
	{
		for (int i < node.NumValues)
		{
			// The following calls must take care of *all* of the node's results, not just the illegal result they were passed (this includes results with a
			// legal type). Results can be remapped using ReplaceValueWith, or their promoted/expanded/etc values registered in PromotedIntegers,
			// ExpandedIntegers etc.
			switch (GetTypeAction(node.GetType(i)))
			{
			case .Legal: continue;
			case .ScalarizeScalableVector: CodeGenError.Fatal("Scalarization of scalable vectors is not supported.");
			case .PromoteInteger: PromoteIntegerResult(node, i);
			case .ExpandInteger: ExpandIntegerResult(node, i);
			case .SoftenFloat: SoftenFloatResult(node, i);
			case .ExpandFloat: ExpandFloatResult(node, i);
			case .ScalarizeVector: ScalarizeVectorResult(node, i);
			case .SplitVector: SplitVectorResult(node, i);
			case .WidenVector: WidenVectorResult(node, i);
			case .PromoteFloat: PromoteFloatResult(node, i);
			case .SoftPromoteHalf: SoftPromoteHalfResult(node, i);
			}
			return true;
		}
		return false;
	}

	/// Scan the operand list for the node, handling any nodes with operands that are illegal. Returns whether the node is not finished, or gone.
	bool LegalizeOperands(SDNode node, ref bool changed)
	{
		var needsReanalyzing = false;
		for (int i < node.NumOperands)
		{
			if (IgnoreNodeResults(node[i].mNode))
				continue;
			// The following calls must either replace all of the node's results using ReplaceValueWith, and return "false"; or update the node's operands in
			// place, and return "true".
			switch (GetTypeAction(node[i].Type))
			{
			case .Legal: continue;
			case .ScalarizeScalableVector: CodeGenError.Fatal("Scalarization of scalable vectors is not supported.");
			case .PromoteInteger: needsReanalyzing = PromoteIntegerOperand(node, i);
			case .ExpandInteger: needsReanalyzing = ExpandIntegerOperand(node, i);
			case .SoftenFloat: needsReanalyzing = SoftenFloatOperand(node, i);
			case .ExpandFloat: needsReanalyzing = ExpandFloatOperand(node, i);
			case .ScalarizeVector: needsReanalyzing = ScalarizeVectorOperand(node, i);
			case .SplitVector: needsReanalyzing = SplitVectorOperand(node, i);
			case .WidenVector: needsReanalyzing = WidenVectorOperand(node, i);
			case .PromoteFloat: needsReanalyzing = PromoteFloatOperand(node, i);
			case .SoftPromoteHalf: needsReanalyzing = SoftPromoteHalfOperand(node, i);
			}
			changed = true;
			break;
		}
		// The sub-method updated N in place. Check to see if any operands are new, and if so, mark them. If the node needs revisiting, don't add all users to
		// the worklist etc.
		if (!needsReanalyzing)
			return false;
		Runtime.Assert(node.mNodeID == cReadyToProcess, "Node ID recalculated?");
		node.mNodeID = cNewNode;
		// Recompute the NodeId and correct processed operands, adding the node to the worklist if ready.
		let morphed = AnalyzeNewNode(node);
		// If the node didn't morph, there is nothing special to do, it will be revisited.
		if (morphed == node)
			return true;
		// The node morphed - this is equivalent to legalizing by replacing every value of N with the corresponding value of M. So do that now.
		Runtime.Assert(node.NumValues == morphed.NumValues, "Node morphing changed the number of results!");
		for (int i < node.NumValues)
		{
			// Replacing the value takes care of remapping the new value.
			ReplaceValueWith(SDValue(node, i), SDValue(morphed, i));
		}
		Runtime.Assert(node.mNodeID == cNewNode, "Unexpected node state!");
		// The node continues to live on as part of the NewNode fungus that grows on top of the useful nodes. Nothing more needs to be done with it - move on to
		// the next node.
		return true;
	}

	/// The specified node is the root of a subtree of potentially new nodes.
	/// Correct any processed operands (this may change the node) and calculate the
	/// NodeId. If the node itself changes to a processed node, it is not remapped -
	/// the caller needs to take care of this. Returns the potentially changed node.
	SDNode AnalyzeNewNode(SDNode n)
	{
		var n;
		// If this was an existing node that is already done, we're done.
		if ((n.mNodeID != cNewNode) && (n.mNodeID != cUnanalyzed))
			return n;
		// Okay, we know that this node is new.  Recursively walk all of its operands
		// to see if they are new also.  The depth of this walk is bounded by the size
		// of the new tree that was constructed (usually 2-3 nodes), so we don't worry
		// about revisiting of nodes.
		// As we walk the operands, keep track of the number of nodes that are
		// processed.  If non-zero, this will become the new nodeid of this node.
		// Operands may morph when they are analyzed.  If so, the node will be
		// updated after all operands have been analyzed.  Since this is rare,
		// the code tries to minimize overhead in the non-morphing case.
		let newOps = scope List<SDValue>();
		int numProcessed = 0;
		for (int i < n.NumOperands)
		{
			let origOp = n[i];
			var op = origOp;
			AnalyzeNewValue(ref op);
			// Op may morph.
			if (op.mNode.mNodeID == cProcessed)
				numProcessed++;
			if (!newOps.IsEmpty)
			{
				// Some previous operand changed.  Add this one to the list.
				newOps.Add(op);
			}
			else if (op != origOp)
			{
				// This is the first operand to change - add all operands so far.
				for (int j < i)
					newOps.Add(n[j]);
				newOps.Add(op);
			}
		}
		// Some operands changed - update the node.
		if (!newOps.IsEmpty)
		{
			let m = mDAG.UpdateNodeOperands(n, newOps);
			if (m != n)
			{
				// The node morphed into a different node.  Normally for this to happen
				// the original node would have to be marked NewNode.  However this can
				// in theory momentarily not be the case while ReplaceValueWith is doing
				// its stuff.  Mark the original node NewNode to help basic correctness
				// checking.
				n.mNodeID = cNewNode;
				if ((m.mNodeID != cNewNode) && (m.mNodeID != cUnanalyzed))
					return m;
				// It morphed into a different new node.  Do the equivalent of passing
				// it to AnalyzeNewNode: expunge it and calculate the NodeId.  No need
				// to remap the operands, since they are the same as the operands we
				// remapped above.
				n = m;
			}
		}
		// Calculate the NodeId.
		n.mNodeID = (.)(n.NumOperands - numProcessed);
		if (n.mNodeID == cReadyToProcess)
			mWorklist.Add(n);
		return n;
	}

	/// Call AnalyzeNewNode, updating the node in Val if needed.
	/// If the node changes to a processed node, then remap it.
	void AnalyzeNewValue(ref SDValue val)
	{
		val.mNode = AnalyzeNewNode(val.mNode);
		if (val.mNode.mNodeID == cProcessed)
			RemapValue(ref val);
	}

	/// If the specified value was already legalized to another value,
	/// replace it by that value.
	void RemapValue(ref SDValue v)
	{
		v = GetSDValue(GetTableId(v));
	}

	/// This class is a DAGUpdateListener that listens for updates to nodes and
	/// recomputes their ready state.
	class NodeUpdateListener : DAGUpdateListener
	{
		readonly DAGTypeLegalizer mLegalizer;
		readonly SetVector<SDNode> mNodesToAnalyze;

		public this(DAGTypeLegalizer legalizer, SetVector<SDNode> nodesToAnalyze) : base(legalizer.mDAG)
		{
			mLegalizer = legalizer;
			mNodesToAnalyze = nodesToAnalyze;
		}

		public override void NodeDeleted(SDNode node, SDNode replacement)
		{
			Runtime.Assert((node.mNodeID != cReadyToProcess) && (node.mNodeID != cProcessed), "Invalid node ID for RAUW deletion!");
			// It is possible, though rare, for the deleted node N to occur as a target in a map, so note the replacement N -> E in ReplacedValues.
			Runtime.Assert(replacement != null, "Node not replaced?");
			mLegalizer.NoteDeletion(node, replacement);
			// In theory the deleted node could also have been scheduled for analysis. So remove it from the set of nodes which will be analyzed.
			mNodesToAnalyze.Remove(node);
			// In general nothing needs to be done for E, since it didn't change but only gained new uses. However N -> E was just added to ReplacedValues, and
			// the result of a ReplacedValues mapping is not allowed to be marked NewNode. So if E is marked NewNode, then it needs to be analyzed.
			if (replacement.mNodeID == cNewNode)
				mNodesToAnalyze.Add(replacement);
		}

		public override void NodeUpdated(SDNode node)
		{
			// Node updates can mean pretty much anything. It is possible that an operand was set to something already processed (f.e.) in which case this node
			// could become ready. Recompute its flags.
			Runtime.Assert((node.mNodeID != cReadyToProcess) && (node.mNodeID != cProcessed), "Invalid node ID for RAUW deletion!");
			node.mNodeID = cNewNode;
			mNodesToAnalyze.Add(node);
		}
	}

	/// The specified value was legalized to the specified other value.
	/// Update the DAG and NodeIds replacing any uses of From to use To instead.
	void ReplaceValueWith(SDValue from, SDValue to)
	{
		var to;
		// If expansion produced new nodes, make sure they are properly marked.
		AnalyzeNewValue(ref to);
		// Anything that used the old node should now use the new one.  Note that this
		// can potentially cause recursive merging.
		let nodesToAnalyze = scope SetVector<SDNode>();
		let nul = scope NodeUpdateListener(this, nodesToAnalyze);
		repeat
		{
			// The old node may be present in a map like ExpandedIntegers or
			// PromotedIntegers. Inform maps about the replacement.
			let fromId = GetTableId(from);
			let toId = GetTableId(to);
			if (fromId != toId)
				mReplacedValues[fromId] = toId;
			mDAG.ReplaceAllUsesOfValueWith(from, to);
			// Process the list of nodes that need to be reanalyzed.
			while (!nodesToAnalyze.IsEmpty)
			{
				let n = nodesToAnalyze.PopBack();
				if (n.mNodeID != cNewNode)
					continue;
				// Analyze the node's operands and recalculate the node ID.
				let m = AnalyzeNewNode(n);
				if (m != n)
				{
					// The node morphed into a different node.  Make everyone use the new
					// node instead.
					for (int i < n.NumValues)
					{
						let oldVal = SDValue(n, i);
						var newVal = SDValue(m, i);
						if (m.mNodeID == cProcessed)
							RemapValue(ref newVal);
						// OldVal may be a target of the ReplacedValues map which was marked
						// NewNode to force reanalysis because it was updated.  Ensure that
						// anything that ReplacedValues mapped to OldVal will now be mapped
						// all the way to NewVal.
						let oldValId = GetTableId(oldVal);
						let newValId = GetTableId(newVal);
						mDAG.ReplaceAllUsesOfValueWith(oldVal, newVal);
						if (oldValId != newValId)
							mReplacedValues[oldValId] = newValId;
					}
					// The original node continues to exist in the DAG, marked NewNode.
				}
			}
			// When recursively update nodes with new nodes, it is possible to have
			// new uses of From due to CSE. If this happens, replace the new uses of
			// From with To.
		}
		while (!from.UseEmpty);
	}

	/// Convert to an integer of the same size.
	SDValue BitConvertToInteger(SDValue op)
	{
		int bitWidth = op.Bits;
		return mDAG.GetNode(ISD.BITCAST, op, EVT.Integer(bitWidth), op);
	}

	/// Convert to a vector of integers of the same size.
	SDValue BitConvertVectorToIntegerVector(SDValue op)
	{
		int eltWidth = op.ScalarBits;
		let eltNVT = EVT.Integer(eltWidth);
		let eltCnt = op.Type.Count;
		return mDAG.GetNode(ISD.BITCAST, op, EVT.Vector(eltNVT, eltCnt, op.Type.IsScalableVector), op);
	}

	SDValue CreateStackStoreLoad(SDValue op, EVT destVT)
	{
		SDLoc loc = op;
		// Create the stack frame object.  Make sure it is aligned for both
		// the source and destination types.
		// In cases where the vector is illegal it will be broken down into parts
		// and stored in parts - we should use the alignment for the smallest part.
		let destAlign = mDAG.GetReducedAlign(destVT, false);
		let opAlign = mDAG.GetReducedAlign(op.Type, false);
		let align = Math.Max(destAlign, opAlign);
		let stackPtr = mDAG.CreateStackTemporary(op.Type.StoreSize, align);
		// Emit a store to the stack slot.
		let store = mDAG.GetStore(mDAG.EntryNode, loc, op, stackPtr, .(), align);
		// Result is a load from the stack slot.
		return mDAG.GetLoad(destVT, loc, store, stackPtr, .(), align);
	}

	/// Replace the node's results with custom code provided by the target and
	/// return "true", or do nothing and return "false".
	/// The last parameter is FALSE if we are dealing with a node with legal
	/// result types and illegal operand. The second parameter denotes the type of
	/// illegal OperandNo in that case.
	/// The last parameter being TRUE means we are dealing with a
	/// node with illegal result types. The second parameter denotes the type of
	/// illegal ResNo in that case.
	bool CustomLowerNode(SDNode n, EVT type, bool legalizeResult)
	{
		// See if the target wants to custom lower this node.
		if (mTLI.GetOperationAction(n.mOpcode, type) != LegalizeAction.Custom)
			return false;
		let results = scope List<SDValue>();
		if (legalizeResult)
			mTLI.ReplaceNodeResults(n, results, mDAG);
		else
			mTLI.LowerOperationWrapper(n, results, mDAG);
		if (results.IsEmpty)
			return false;
		// Make everything that once used N's values now use those in Results instead.
		for (int i < results.Count)
			ReplaceValueWith(SDValue(n, i), results[i]);
		return true;
	}

	/// Widen the node's results with custom code provided by the target and return
	/// "true", or do nothing and return "false".
	bool CustomWidenLowerNode(SDNode n, EVT type)
	{
		// See if the target wants to custom lower this node.
		if (mTLI.GetOperationAction(n.mOpcode, type) != LegalizeAction.Custom)
			return false;
		let results = scope List<SDValue>();
		mTLI.ReplaceNodeResults(n, results, mDAG);
		if (results.IsEmpty)
			return false;
		// Update the widening map.
		for (int i < results.Count)
		{
			// If this is a chain output or already widened just replace it.
			let wasWidened = SDValue(n, i).Type != results[i].Type;
			if (wasWidened)
				SetWidenedVector(SDValue(n, i), results[i]);
			else
				ReplaceValueWith(SDValue(n, i), results[i]);
		}
		return true;
	}

	SDValue DisintegrateMERGEVALUES(SDNode n, int resNo)
	{
		for (int i < n.NumValues)
		{
			if (i != resNo)
				ReplaceValueWith(SDValue(n, i), n[i]);
		}
		return n[resNo];
	}

	/// Use ISD::EXTRACT_ELEMENT nodes to extract the low and high parts of the
	/// given value.
	void GetPairElements(SDValue pair, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = pair;
		let nvt = mTLI.GetTypeToTransformTo(pair.Type);
		(lo, hi) = mDAG.SplitScalar(pair, loc, nvt, nvt);
	}

	/// Build an integer with low bits Lo and high bits Hi.
	SDValue JoinIntegers(SDValue lo, SDValue hi)
	{
		var lo;
		var hi;
		// Arbitrarily use dlHi for result SDLoc
		SDLoc dlHi = hi;
		SDLoc dlLo = lo;
		let lvt = lo.Type;
		let hvt = hi.Type;
		let nvt = EVT.Integer((lvt.Bits + hvt.Bits));
		lo = mDAG.GetNode(ISD.ZERO_EXTEND, dlLo, nvt, lo);
		hi = mDAG.GetNode(ISD.ANY_EXTEND, dlHi, nvt, hi);
		hi = mDAG.GetNode(ISD.SHL, dlHi, nvt, hi, mDAG.GetShiftAmountConstant((uint64)lvt.Bits, nvt, dlHi));
		return mDAG.GetNode(ISD.OR, dlHi, nvt, lo, hi);
	}

	/// Promote the given target boolean to a target boolean of the given type.
	/// A target boolean is an integer value, not necessarily of type i1, the bits
	/// of which conform to getBooleanContents.
	/// ValVT is the type of values that produced the boolean.
	SDValue PromoteTargetBoolean(SDValue boolValue, EVT valVT) => mTLI.PromoteTargetBoolean(mDAG, boolValue, valVT);

	/// Return the lower LoVT bits of Op in Lo and the upper HiVT bits in Hi.
	void SplitInteger(SDValue op, EVT loVT, EVT hiVT, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = op;
		lo = mDAG.GetNode(ISD.TRUNCATE, loc, loVT, op);
		hi = mDAG.GetNode(ISD.SRL, loc, op.Type, op, mDAG.GetShiftAmountConstant((uint64)loVT.Bits, op.Type, loc));
		hi = mDAG.GetNode(ISD.TRUNCATE, loc, hiVT, hi);
	}

	/// Return the lower and upper halves of Op's bits in a value type half the
	/// size of Op's.
	void SplitInteger(SDValue op, ref SDValue lo, ref SDValue hi)
	{
		let halfVT = EVT.Integer(op.Bits / 2);
		SplitInteger(op, halfVT, halfVT, ref lo, ref hi);
	}
}
