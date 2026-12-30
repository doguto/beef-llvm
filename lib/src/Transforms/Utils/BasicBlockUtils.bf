// Port of llvm/lib/Transforms/Utils/BasicBlockUtils.cpp and of splitBasicBlock in llvm/lib/IR/BasicBlock.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

static class BasicBlockUtils
{
	/// A location without what ties it to one key instruction.
	public static MDNode WithoutAtom(MDNode location)
	{
		if ((location == null) || (location.GetField("atomGroup") == null))
			return location;
		return DebugInfo.GetLocation(location.mContext, DebugInfo.GetNumber(location, "line"), DebugInfo.GetNumber(location, "column"),
			DebugInfo.GetNode(location, "scope"), DebugInfo.GetNode(location, "inlinedAt"), location.GetField("isImplicitCode") != null);
	}

	/// Phi nodes in the successors of block name to in place of from.
	public static void ReplaceSuccessorsPhiUses(BasicBlock block, BasicBlock from, BasicBlock to)
	{
		for (let successor in block.GetSuccessors(.. scope .()))
		{
			for (var inst = successor.mFirst; (inst != null) && (inst.mOpcode == .PHI); inst = inst.mNext)
				inst.ReplaceUsesOfWith(from, to);
		}
	}

	/// Moves start and everything behind it into a new block, which the old one jumps to.
	public static BasicBlock SplitBasicBlock(Instruction start, StringView name = "")
	{
		let block = start.mParent, func = block.mFunc;
		let result = new BasicBlock(block.Context);
		func.Insert(result, block.mNext);
		func.mSymbols.SetName(result, name);
		let location = WithoutAtom(start.DebugLoc);
		block.MoveTail(start, result);
		let branch = new Instruction(.Br, block.Context.VoidType, result);
		block.Insert(branch);
		branch.DebugLoc = location;
		ReplaceSuccessorsPhiUses(result, block, result);
		return result;
	}

	/// Splits block in front of start or, when these come there, behind phi nodes and exception pads. The analyses given
	/// are updated.
	public static BasicBlock SplitBlock(BasicBlock block, Instruction start, DominatorTree tree = null, LoopInfo loops = null, StringView name = "")
	{
		var point = start;
		while ((point.mOpcode == .PHI) || point.IsEHPad)
			point = point.mNext;
		let result = SplitBasicBlock(point, name.IsEmpty ? scope:: $"{block.Name}.split" : name);
		let loop = loops?.GetLoop(block);
		if (loop != null)
			loops.AddBlock(result, loop);
		let node = tree?.GetNode(block);
		if (node != null)
		{
			let children = scope List<DomTreeNode<BasicBlock>>(node.mChildren.GetEnumerator());
			let newNode = tree.AddNewBlock(result, block);
			for (let child in children)
				tree.ChangeImmediateDominator(child.mBlock, newNode.mBlock);
		}
		return result;
	}

	static BasicBlock AddBranchBlock(BasicBlock tail, MDNode location)
	{
		let block = new BasicBlock(tail.Context);
		tail.mFunc.Insert(block, tail);
		let branch = new Instruction(.Br, tail.Context.VoidType, tail);
		block.Insert(branch);
		branch.DebugLoc = location;
		return block;
	}

	/// Splits the block in front of an instruction. When the condition holds, control passes a new block on the way, or
	/// another new one otherwise if withElse is set. Dominator trees must be recalculated.
	public static void SplitBlockAndInsertIfThenElse(Value condition, Instruction before, bool withElse, MDNode weights, out BasicBlock ifTrue,
		out BasicBlock ifFalse)
	{
		let head = before.mParent;
		let tail = SplitBasicBlock(before);
		ifTrue = AddBranchBlock(tail, before.DebugLoc);
		ifFalse = withElse ? AddBranchBlock(tail, before.DebugLoc) : tail;
		let old = head.mLast;
		let branch = new Instruction(.Br, head.Context.VoidType, condition, ifTrue, ifFalse);
		branch.SetMetadata((.)MDKind.Prof, weights);
		branch.DebugLoc = old.DebugLoc;
		branch.InsertBefore(old);
		old.EraseFromParent();
	}

	// Debug records

	/// Removes records that a later or an equal earlier one makes pointless. The ids are those of DebugInfo.GetLinkedIDs.
	public static bool RemoveRedundantDbgRecords(BasicBlock block, HashSet<MDNode> linkedIDs)
	{
		bool changed = RemoveShadowedRecords(block, linkedIDs);
		if (block.IsEntry && DebugInfo.IsAssignmentTrackingEnabled(block.mFunc.mModule))
			changed |= RemoveUndefAssignsFromEntry(block, linkedIDs);
		return RemoveRepeatedRecords(block, linkedIDs) || changed;
	}

	static bool IsLinkedAssign(DbgRecord record, HashSet<MDNode> linkedIDs) => record.IsAssign && linkedIDs.Contains(record.AssignID);

	/// Of records about the same part of a variable in front of one instruction, the last wins.
	static bool RemoveShadowedRecords(BasicBlock block, HashSet<MDNode> linkedIDs)
	{
		let removed = scope List<DbgRecord>();
		let seen = scope HashSet<DebugVariable>();
		for (var inst = block.mLast; inst != null; inst = inst.mPrev)
		{
			if (!inst.HasDbgRecords)
				continue;
			for (int i = inst.mDbgRecords.Count - 1; i >= 0; i--)
			{
				let record = inst.mDbgRecords[i];
				if (record.IsLabel || seen.Add(.(record, true)))
					continue;
				if (!IsLinkedAssign(record, linkedIDs))
					removed.Add(record);
			}
			seen.Clear();
		}
		for (let record in removed)
			record.EraseFromParent();
		return !removed.IsEmpty;
	}

	/// Removes records that say again what the last one about the variable said.
	static bool RemoveRepeatedRecords(BasicBlock block, HashSet<MDNode> linkedIDs)
	{
		bool changed = false;
		let last = scope Dictionary<DebugVariable, (List<Value> mValues, MDNode mExpression)>();
		defer { for (let entry in last.Values) delete entry.mValues; }
		for (let inst in block.Instructions)
		{
			if (!inst.HasDbgRecords)
				continue;
			for (int i = 0; i < inst.mDbgRecords.Count; i++)
			{
				let record = inst.mDbgRecords[i];
				if (record.IsLabel || record.IsDeclare)
					continue;
				let linked = IsLinkedAssign(record, linkedIDs);
				let values = record.GetLocationValues(.. scope .());
				if (last.TryAdd(.(record, false), let _, let entry))
					entry.mValues = new .();
				else
				{
					bool same = (entry.mValues.Count == values.Count) && (entry.mExpression == record.Expression);
					for (int j = 0; same && (j < values.Count); j++)
						same = values[j] == entry.mValues[j];
					if (same)
					{
						if (!linked)
						{
							record.EraseFromParent();
							i--;
							changed = true;
						}
						continue;
					}
				}
				entry.mValues.Clear();
				entry.mValues.AddRange(values);
				entry.mExpression = linked ? null : record.Expression;
			}
		}
		return changed;
	}

	/// A variable has no value where the function starts, so saying so is pointless.
	static bool RemoveUndefAssignsFromEntry(BasicBlock block, HashSet<MDNode> linkedIDs)
	{
		bool changed = false;
		let defined = scope HashSet<DebugVariable>();
		for (let inst in block.Instructions)
		{
			if (!inst.HasDbgRecords)
				continue;
			for (int i = 0; i < inst.mDbgRecords.Count; i++)
			{
				let record = inst.mDbgRecords[i];
				if (record.IsLabel || record.IsDeclare || defined.Contains(.(record, false)))
					continue;
				if (!record.IsKillLocation || IsLinkedAssign(record, linkedIDs))
					defined.Add(.(record, false));
				else if (record.IsAssign)
				{
					record.EraseFromParent();
					i--;
					changed = true;
				}
			}
		}
		return changed;
	}
}
