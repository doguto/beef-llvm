// Port of further parts of llvm/lib/IR/{Metadata,MemoryModelRelaxationAnnotations}.cpp, llvm/lib/Analysis/VectorUtils.cpp
// (intersectAccessGroups) and llvm/lib/Analysis/MemoryProfileInfo.cpp: metadata that holds for two instructions at once
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

extension MDNode
{
	public ConstantInt GetIntOperand(int index) => (ConstantInt)((ValueAsMetadata)mOperands[index]).Value;

	/// A tuple, or its first operand if that is a node with the same operands that refers to itself.
	static MDNode GetTupleOrSelf(Context context, List<Metadata> operands)
	{
		if (!operands.IsEmpty)
		{
			let first = operands[0] as MDNode;
			if ((first != null) && (first.mOperands.Count == operands.Count) && (first.mOperands[0] == first))
			{
				bool same = true;
				for (int i = 1; i < operands.Count; i++)
					same &= operands[i] == first.mOperands[i];
				if (same)
					return first;
			}
		}
		return context.GetTuple(params operands);
	}

	static void AddUnique(List<Metadata> list, Metadata item)
	{
		if (!list.Contains(item))
			list.Add(item);
	}

	public static MDNode Intersect(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		let common = scope List<Metadata>();
		for (let operand in a.mOperands)
		{
			if (b.mOperands.Contains(operand))
				AddUnique(common, operand);
		}
		return GetTupleOrSelf(a.mContext, common);
	}

	/// The union of the scopes in the domains that both lists have.
	public static MDNode GetMostGenericAliasScope(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		MDNode Domain(Metadata node)
		{
			let aliasScope = node as MDNode;
			return ((aliasScope == null) || (aliasScope.mOperands.Count < 2)) ? null : aliasScope.mOperands[1] as MDNode;
		}
		bool HasDomain(MDNode list, MDNode domain)
		{
			for (let operand in list.mOperands)
			{
				if (Domain(operand) == domain)
					return true;
			}
			return false;
		}
		let scopes = scope List<Metadata>();
		for (let operand in b.mOperands)
		{
			let domain = Domain(operand);
			if ((domain != null) && HasDomain(a, domain))
				AddUnique(scopes, operand);
		}
		for (let operand in a.mOperands)
		{
			let domain = Domain(operand);
			if ((domain != null) && HasDomain(b, domain))
				AddUnique(scopes, operand);
		}
		return scopes.IsEmpty ? null : GetTupleOrSelf(a.mContext, scopes);
	}

	public static MDNode GetMostGenericFPMath(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		let valueA = ((ConstantFP)((ValueAsMetadata)a.mOperands[0]).Value).mValue;
		let valueB = ((ConstantFP)((ValueAsMetadata)b.mOperands[0]).Value).mValue;
		return (valueA.Compare(valueB) == .Less) ? a : b;
	}

	public static MDNode GetMostGenericAlignmentOrDereferenceable(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		return (a.GetIntOperand(0).ZExtValue < b.GetIntOperand(0).ZExtValue) ? a : b;
	}

	/// Extends the last range in the list by another one if they overlap or touch.
	static bool TryMergeRange(List<ConstantInt> ends, ConstantInt low, ConstantInt high)
	{
		let added = ConstantRange(low.mValue, high.mValue);
		let last = ConstantRange(ends[ends.Count - 2].mValue, ends.Back.mValue);
		let isContiguous = (added.Upper == last.Lower) || (added.Lower == last.Upper);
		if (!isContiguous && added.IntersectWith(last).IsEmptySet)
			return false;
		let both = last.UnionWith(added);
		let context = low.Context;
		ends[ends.Count - 2] = (.)context.GetInt(low.mType, both.Lower);
		ends[ends.Count - 1] = (.)context.GetInt(low.mType, both.Upper);
		return true;
	}

	public static MDNode GetMostGenericRange(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		if (a == b)
			return a;
		// Go over both lists in the order of the lower ends, and merge each range with the one in front.
		let ends = scope List<ConstantInt>();
		int indexA = 0, indexB = 0;
		while ((indexA < a.mOperands.Count) || (indexB < b.mOperands.Count))
		{
			bool takeA = indexB >= b.mOperands.Count;
			if (!takeA && (indexA < a.mOperands.Count))
				takeA = a.GetIntOperand(indexA).mValue.SLt(b.GetIntOperand(indexB).mValue);
			let node = takeA ? a : b;
			let index = takeA ? indexA : indexB;
			let low = node.GetIntOperand(index), high = node.GetIntOperand(index + 1);
			if (takeA)
				indexA += 2;
			else
				indexB += 2;
			if (!ends.IsEmpty && TryMergeRange(ends, low, high))
				continue;
			ends.Add(low);
			ends.Add(high);
		}
		// The last range may wrap around into the first one.
		if ((ends.Count > 2) && TryMergeRange(ends, ends[0], ends[1]))
			ends.RemoveRange(0, 2);
		if ((ends.Count == 2) && ConstantRange(ends[0].mValue, ends[1].mValue).IsFullSet)
			return null;
		let operands = scope List<Metadata>();
		for (let end in ends)
			operands.Add(a.mContext.GetValueMetadata(end));
		return a.mContext.GetTuple(params operands);
	}

	/// The address spaces that both lists exclude. The ranges are sorted and do not wrap.
	public static MDNode GetMostGenericNoAliasAddrSpace(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		if (a == b)
			return a;
		let context = a.mContext;
		let type = a.GetIntOperand(0).mType;
		let operands = scope List<Metadata>();
		int indexA = 0, indexB = 0;
		while ((indexA < a.mOperands.Count) && (indexB < b.mOperands.Count))
		{
			let endA = a.GetIntOperand(indexA + 1).mValue, endB = b.GetIntOperand(indexB + 1).mValue;
			let start = APInt.SMax(a.GetIntOperand(indexA).mValue, b.GetIntOperand(indexB).mValue);
			let end = APInt.SMin(endA, endB);
			if (start.SLt(end))
			{
				operands.Add(context.GetValueMetadata(context.GetInt(type, start)));
				operands.Add(context.GetValueMetadata(context.GetInt(type, end)));
			}
			if (endA.SLt(endB))
				indexA += 2;
			else
				indexB += 2;
		}
		return operands.IsEmpty ? null : context.GetTuple(params operands);
	}

	public static MDNode GetMergedCalleeType(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		let operands = scope List<Metadata>();
		for (let operand in a.mOperands)
			AddUnique(operands, operand);
		for (let operand in b.mOperands)
			AddUnique(operands, operand);
		return a.mContext.GetTuple(params operands);
	}

	static bool MayHaveProfile(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Invoke, .Br, .Switch, .Call, .IndirectBr, .Select, .CallBr: return true;
		default: return false;
		}
	}

	/// The !prof of an instruction that replaces both.
	public static MDNode GetMergedProfile(Instruction instA, Instruction instB)
	{
		let a = instA.GetMetadata((.)MDKind.Prof), b = instB.GetMetadata((.)MDKind.Prof);
		if (!MayHaveProfile(instA) || !MayHaveProfile(instB))
			return null;
		if ((a == null) || (b == null))
			return a ?? b;
		if ((instA.mOpcode != .Call) || (instB.mOpcode != .Call) || (((CallBase)instA).CalledFunction == null) || (((CallBase)instB).CalledFunction == null))
			return null;
		// Direct calls count how often they ran.
		if ((((MDString)a.mOperands[0]).mString != "branch_weights") || (((MDString)b.mOperands[0]).mString != "branch_weights"))
			return null;
		uint64 Weight(MDNode node) => node.GetIntOperand((node.mOperands[1] is MDString) ? 2 : 1).ZExtValue;
		let context = a.mContext;
		let weightA = Weight(a), weightB = Weight(b);
		let sum = (weightA > uint64.MaxValue - weightB) ? uint64.MaxValue : weightA + weightB;
		return context.GetTuple(context.GetMDString("branch_weights"), context.GetValueMetadata(context.GetInt(context.Int64Type, sum)));
	}

	/// Tags are pairs of a prefix and a suffix. Those whose prefix occurs on both sides stay.
	public static MDNode CombineMMRA(Context context, MDNode a, MDNode b)
	{
		void GetTags(MDNode node, List<Metadata> tags)
		{
			if (node == null)
				return;
			if ((node.mOperands.Count == 2) && (node.mOperands[0] is MDString))
			{
				tags.Add(node);
				return;
			}
			for (let operand in node.mOperands)
				AddUnique(tags, operand);
		}
		let tagsA = GetTags(a, .. scope .()), tagsB = GetTags(b, .. scope .());
		let result = scope List<Metadata>();
		void AddShared(List<Metadata> from, List<Metadata> other)
		{
			for (let tag in from)
			{
				for (let candidate in other)
				{
					if (((MDNode)candidate).mOperands[0] == ((MDNode)tag).mOperands[0])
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

	/// The access groups that hold for an instruction in place of both.
	public static MDNode IntersectAccessGroups(Instruction instA, Instruction instB)
	{
		let mayAccessA = instA.MayReadOrWriteMemory, mayAccessB = instB.MayReadOrWriteMemory;
		if (!mayAccessA && !mayAccessB)
			return null;
		let a = instA.GetMetadata((.)MDKind.AccessGroup), b = instB.GetMetadata((.)MDKind.AccessGroup);
		if (!mayAccessA)
			return b;
		if (!mayAccessB)
			return a;
		if ((a == null) || (b == null))
			return null;
		if (a == b)
			return a;
		// A group is a node without operands; everything else is a list of groups.
		bool IsInB(Metadata group) => b.mOperands.IsEmpty ? (b == group) : b.mOperands.Contains(group);
		if (a.mOperands.IsEmpty)
			return IsInB(a) ? a : null;
		let common = scope List<Metadata>();
		for (let group in a.mOperands)
		{
			if (IsInB(group))
				common.Add(group);
		}
		if (common.IsEmpty)
			return null;
		return (common.Count == 1) ? (MDNode)common[0] : a.mContext.GetTuple(params common);
	}
}
