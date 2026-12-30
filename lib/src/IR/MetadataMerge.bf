// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the functions of llvm/lib/IR/Metadata.cpp that combine two nodes, MMRAMetadata::combine in
// llvm/lib/IR/MemoryModelRelaxationAnnotations.cpp and intersectAccessGroups in llvm/lib/Analysis/VectorUtils.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

/// Attachments for an instruction that takes the place of two. Null stands for no attachment.
static class MetadataMerge
{
	/// Nodes that list themselves first are distinct from tuples with the same operands.
	static MDNode GetOrSelfReference(Context context, List<Metadata> operands)
	{
		if (!operands.IsEmpty)
		{
			if (let node = operands[0] as MDNode)
			{
				bool same = (node.mOperands.Count == operands.Count) && (node.mOperands[0] == node);
				for (int i = 1; same && (i < operands.Count); i++)
					same = operands[i] == node.mOperands[i];
				if (same)
					return node;
			}
		}
		return context.GetTuple(params operands);
	}

	public static MDNode Concatenate(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return a ?? b;
		let nodes = scope SetVector<Metadata>();
		for (let node in a.mOperands)
			nodes.Add(node);
		for (let node in b.mOperands)
			nodes.Add(node);
		return GetOrSelfReference(a.mContext, nodes.mItems);
	}

	public static MDNode Intersect(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		let inB = scope HashSet<Metadata>();
		for (let node in b.mOperands)
			inB.Add(node);
		let nodes = scope SetVector<Metadata>();
		for (let node in a.mOperands)
		{
			if (inB.Contains(node))
				nodes.Add(node);
		}
		return GetOrSelfReference(a.mContext, nodes.mItems);
	}

	/// The union of the scopes in the domains that both know.
	public static MDNode AliasScope(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		MDNode Domain(Metadata node)
		{
			let aliasScope = node as MDNode;
			return ((aliasScope != null) && (aliasScope.mOperands.Count >= 2)) ? aliasScope.mOperands[1] as MDNode : null;
		}
		let domains = scope HashSet<MDNode>(), shared = scope HashSet<MDNode>();
		for (let node in a.mOperands)
		{
			if (let domain = Domain(node))
				domains.Add(domain);
		}
		let nodes = scope SetVector<Metadata>();
		for (let node in b.mOperands)
		{
			let domain = Domain(node);
			if ((domain != null) && domains.Contains(domain))
			{
				shared.Add(domain);
				nodes.Add(node);
			}
		}
		for (let node in a.mOperands)
		{
			let domain = Domain(node);
			if ((domain != null) && shared.Contains(domain))
				nodes.Add(node);
		}
		return nodes.IsEmpty ? null : GetOrSelfReference(a.mContext, nodes.mItems);
	}

	/// The smaller error bound.
	public static MDNode FPMath(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		APFloat Bound(MDNode node) => ((ConstantFP)((ValueAsMetadata)node.mOperands[0]).Value).mValue;
		return (Bound(a) < Bound(b)) ? a : b;
	}

	/// The smaller number, for align, dereferenceable and dereferenceable_or_null.
	public static MDNode Smaller(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		return (MDConst.Extract(a.mOperands[0]).ZExtValue < MDConst.Extract(b.mOperands[0]).ZExtValue) ? a : b;
	}

	// Ranges

	static bool TryMergeRange(List<ConstantInt> ends, ConstantInt low, ConstantInt high)
	{
		let added = ConstantRange(low.mValue, high.mValue);
		let last = ConstantRange(ends[ends.Count - 2].mValue, ends.Back.mValue);
		if (added.IntersectWith(last).IsEmptySet && (added.Upper != last.Lower) && (added.Lower != last.Upper))
			return false;
		let both = last.UnionWith(added);
		ends[ends.Count - 2] = (.)low.Context.GetInt(low.mType, both.Lower);
		ends[ends.Count - 1] = (.)low.Context.GetInt(low.mType, both.Upper);
		return true;
	}

	/// The union of two lists of ranges, each in signed order of the lower bounds.
	public static MDNode Range(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		if (a == b)
			return a;
		let ends = scope List<ConstantInt>();
		int atA = 0, atB = 0;
		while ((atA < a.mOperands.Count) || (atB < b.mOperands.Count))
		{
			bool takeA = atB >= b.mOperands.Count;
			if (!takeA && (atA < a.mOperands.Count))
				takeA = MDConst.Extract(a.mOperands[atA]).mValue.SLt(MDConst.Extract(b.mOperands[atB]).mValue);
			let node = takeA ? a : b;
			let index = takeA ? atA : atB;
			if (takeA)
				atA += 2;
			else
				atB += 2;
			let low = MDConst.Extract(node.mOperands[index]), high = MDConst.Extract(node.mOperands[index + 1]);
			if (ends.IsEmpty || !TryMergeRange(ends, low, high))
			{
				ends.Add(low);
				ends.Add(high);
			}
		}
		// The last range may wrap into the first.
		if ((ends.Count > 2) && TryMergeRange(ends, ends[0], ends[1]))
			ends.RemoveRange(0, 2);
		if ((ends.Count == 2) && ConstantRange(ends[0].mValue, ends[1].mValue).IsFullSet)
			return null;
		let nodes = scope List<Metadata>();
		for (let end in ends)
			nodes.Add(a.mContext.GetValueMetadata(end));
		return a.mContext.GetTuple(params nodes);
	}

	/// The address spaces that neither pointer is in.
	public static MDNode NoAliasAddrSpace(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		if (a == b)
			return a;
		let nodes = scope List<Metadata>();
		int atA = 0, atB = 0;
		while ((atA < a.mOperands.Count) && (atB < b.mOperands.Count))
		{
			let lowA = MDConst.Extract(a.mOperands[atA]), highA = MDConst.Extract(a.mOperands[atA + 1]);
			let lowB = MDConst.Extract(b.mOperands[atB]), highB = MDConst.Extract(b.mOperands[atB + 1]);
			let low = lowA.mValue.SLt(lowB.mValue) ? lowB : lowA;
			let high = highA.mValue.SLt(highB.mValue) ? highA : highB;
			if (low.mValue.SLt(high.mValue))
			{
				nodes.Add(a.mContext.GetValueMetadata(low));
				nodes.Add(a.mContext.GetValueMetadata(high));
			}
			if (highA.mValue.SLt(highB.mValue))
				atA += 2;
			else
				atB += 2;
		}
		return nodes.IsEmpty ? null : a.mContext.GetTuple(params nodes);
	}

	// Calls

	public static MDNode CalleeType(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		let nodes = scope SetVector<Metadata>();
		for (let node in a.mOperands)
			nodes.Add(node);
		for (let node in b.mOperands)
			nodes.Add(node);
		return a.mContext.GetTuple(params nodes.mItems);
	}

	/// Adds the counts of two direct calls. Other profiles only survive when just one instruction has one.
	public static MDNode Prof(MDNode a, MDNode b, Instruction instA, Instruction instB)
	{
		bool IsLegal(Instruction inst)
		{
			switch (inst.mOpcode)
			{
			case .Invoke, .Br, .Switch, .Call, .IndirectBr, .Select, .CallBr: return true;
			default: return false;
			}
		}
		if (!IsLegal(instA) || !IsLegal(instB))
			return null;
		if ((a == null) || (b == null))
			return a ?? b;
		if ((instA.mOpcode != .Call) || (instB.mOpcode != .Call) || (((CallBase)instA).CalledFunction == null) || (((CallBase)instB).CalledFunction == null))
			return null;
		if (((a.mOperands[0] as MDString)?.mString != "branch_weights") || ((b.mOperands[0] as MDString)?.mString != "branch_weights"))
			return null;
		let context = a.mContext;
		let first = MDConst.Extract(a.mOperands[ProfData.HasOrigin(a) ? 2 : 1]).ZExtValue;
		let second = MDConst.Extract(b.mOperands[ProfData.HasOrigin(b) ? 2 : 1]).ZExtValue;
		let sum = (first > uint64.MaxValue - second) ? uint64.MaxValue : first + second;
		return context.GetTuple(context.GetMDString("branch_weights"), context.GetValueMetadata(context.GetInt(context.Int64Type, sum)));
	}

	// Captures

	static uint64 GetCaptures(MDNode node)
	{
		if (node == null)
			return IRAttribute.cCaptureAddress | IRAttribute.cCaptureProvenance;
		uint64 result = 0;
		for (let operand in node.mOperands)
		{
			switch (((MDString)operand).mString)
			{
			case "address": result |= IRAttribute.cCaptureAddress;
			case "address_is_null": result |= IRAttribute.cCaptureAddressIsNull;
			case "provenance": result |= IRAttribute.cCaptureProvenance;
			case "read_provenance": result |= IRAttribute.cCaptureReadProvenance;
			}
		}
		return result;
	}

	public static MDNode Captures(Context context, MDNode a, MDNode b)
	{
		let captures = GetCaptures(a) | GetCaptures(b);
		if (captures == GetCaptures(null))
			return null;
		let nodes = scope List<Metadata>();
		if ((captures & IRAttribute.cCaptureAddress) == IRAttribute.cCaptureAddressIsNull)
			nodes.Add(context.GetMDString("address_is_null"));
		else if ((captures & IRAttribute.cCaptureAddress) != 0)
			nodes.Add(context.GetMDString("address"));
		if ((captures & IRAttribute.cCaptureProvenance) == IRAttribute.cCaptureReadProvenance)
			nodes.Add(context.GetMDString("read_provenance"));
		else if ((captures & IRAttribute.cCaptureProvenance) != 0)
			nodes.Add(context.GetMDString("provenance"));
		return context.GetTuple(params nodes);
	}

	// Memory model relaxation

	/// The tags of all prefixes that both have a tag with.
	public static MDNode MMRA(Context context, MDNode a, MDNode b)
	{
		void CollectTags(MDNode node, List<MDNode> tags)
		{
			if (node == null)
				return;
			if ((node.mOperands.Count == 2) && (node.mOperands[0] is MDString))
			{
				tags.Add(node);
				return;
			}
			for (let operand in node.mOperands)
				tags.Add((MDNode)operand);
		}
		StringView Part(MDNode tag, int index) => ((MDString)tag.mOperands[index]).mString;
		let tagsA = scope List<MDNode>(), tagsB = scope List<MDNode>();
		CollectTags(a, tagsA);
		CollectTags(b, tagsB);
		// Upstream keeps them in a sorted set.
		for (let tags in List<MDNode>[?](tagsA, tagsB))
		{
			tags.Sort(scope (x, y) =>
				{
					let order = StringView.Compare(Part(x, 0), Part(y, 0), false);
					return (order != 0) ? order : StringView.Compare(Part(x, 1), Part(y, 1), false);
				});
		}
		let result = scope List<Metadata>();
		void AddShared(List<MDNode> from, List<MDNode> other)
		{
			for (let tag in from)
			{
				for (let candidate in other)
				{
					if (Part(tag, 0) == Part(candidate, 0))
					{
						result.Add(tag);
						break;
					}
				}
			}
		}
		AddShared(tagsA, tagsB);
		AddShared(tagsB, tagsA);
		return context.GetTuple(params result);
	}

	// Access groups

	/// The groups that both belong to. Instructions without memory accesses do not count.
	public static MDNode AccessGroups(Instruction a, Instruction b)
	{
		let inA = a.MayReadOrWriteMemory, inB = b.MayReadOrWriteMemory;
		if (!inA && !inB)
			return null;
		let groupsA = a.GetMetadata((.)MDKind.AccessGroup), groupsB = b.GetMetadata((.)MDKind.AccessGroup);
		if (!inA)
			return groupsB;
		if (!inB)
			return groupsA;
		if ((groupsA == null) || (groupsB == null))
			return null;
		if (groupsA == groupsB)
			return groupsA;
		// A node without operands is a group, others are lists.
		let set = scope HashSet<Metadata>();
		if (groupsB.mOperands.IsEmpty)
			set.Add(groupsB);
		for (let group in groupsB.mOperands)
			set.Add(group);
		let shared = scope List<Metadata>();
		if (groupsA.mOperands.IsEmpty && set.Contains(groupsA))
			shared.Add(groupsA);
		for (let group in groupsA.mOperands)
		{
			if (set.Contains(group))
				shared.Add(group);
		}
		if (shared.IsEmpty)
			return null;
		return (shared.Count == 1) ? (MDNode)shared[0] : a.Context.GetTuple(params shared);
	}
}
