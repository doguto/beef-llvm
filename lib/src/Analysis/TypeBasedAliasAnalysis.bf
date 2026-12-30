// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/TypeBasedAliasAnalysis.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// Uses !tbaa: accesses of different types do not alias, unless one type contains the other.
///
/// An access tag is (base type, access type, offset, [size,] [immutable]). A type is (name, (member type, offset)*), or in the
/// new format (parent, size, name, (member type, offset, size)*). A scalar type has its parent as the only member.
class TypeBasedAA : AliasAnalysis
{
	static uint64 GetInt(MDNode node, int index) => ((ConstantInt)((ValueAsMetadata)node.mOperands[index]).Value).ZExtValue;
	static MDNode GetNode(MDNode node, int index) => node.mOperands[index] as MDNode;

	static bool IsNewFormatType(MDNode type) => (type.mOperands.Count >= 3) && (type.mOperands[0] is MDNode);
	static bool IsStructPath(MDNode tag) => (tag.mOperands[0] is MDNode) && (tag.mOperands.Count >= 3);

	static bool IsNewFormatTag(MDNode tag)
	{
		if (tag.mOperands.Count < 4)
			return false;
		let accessType = GetNode(tag, 1);
		return (accessType == null) || IsNewFormatType(accessType);
	}

	static MDNode GetParent(MDNode type)
	{
		if (IsNewFormatType(type))
			return GetNode(type, 0);
		return (type.mOperands.Count < 2) ? null : GetNode(type, 1);
	}

	/// The tag for an access of another length at the same address, or null. Only tags in the new format have a length.
	public static MDNode ExtendTo(MDNode tag, int64 length)
	{
		if (length == 0)
			return null;
		if (!IsStructPath(tag) || !IsNewFormatTag(tag))
			return tag;
		if (length < 0)
			return null;
		let size = (ConstantInt)((ValueAsMetadata)tag.mOperands[3]).Value;
		if (size.mValue.IsIntN(64) && (size.ZExtValue == (uint64)length))
			return tag;
		let fields = scope List<Metadata>(tag.mOperands.GetEnumerator());
		fields[3] = tag.mContext.GetValueMetadata(tag.mContext.GetInt(size.mType, (.)length));
		return tag.mContext.GetTuple(params fields);
	}

	/// The memory never changes while it is accessible.
	static bool IsImmutable(MDNode tag)
	{
		let index = !IsStructPath(tag) ? 2 : IsNewFormatTag(tag) ? 4 : 3;
		if (tag.mOperands.Count <= index)
			return false;
		let flag = (tag.mOperands[index] as ValueAsMetadata)?.Value as ConstantInt;
		return (flag != null) && flag.mValue[0];
	}

	/// The member at an offset, which becomes relative to that member. Null at the end of the path.
	static MDNode GetField(MDNode type, ref uint64 offset)
	{
		let isNew = IsNewFormatType(type);
		let count = type.mOperands.Count;
		if (count < (isNew ? 6 : 2))
			return null;
		if (!isNew && (count <= 3))
		{
			// A scalar, or a struct with one member.
			if (count == 3)
				offset -= GetInt(type, 2);
			return GetNode(type, 1);
		}
		let first = isNew ? 3 : 1, step = isNew ? 3 : 2;
		int found = count - step;
		for (int i = first; i < count; i += step)
		{
			if (GetInt(type, i + 1) > offset)
			{
				found = i - step;
				break;
			}
		}
		if (found < first)
			Runtime.FatalError("TBAA member offset in front of the first member");
		offset -= GetInt(type, found + 1);
		return GetNode(type, found);
	}

	/// The type occurs in base, at any depth.
	static bool HasField(MDNode base_, MDNode type)
	{
		let isNew = IsNewFormatType(base_);
		let step = isNew ? 3 : 2;
		for (int i = isNew ? 3 : 1; i + step <= base_.mOperands.Count; i += step)
		{
			let member = GetNode(base_, i);
			if ((member == type) || HasField(member, type))
				return true;
		}
		return false;
	}

	static MDNode GetLeastCommonType(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null))
			return null;
		if (a == b)
			return a;
		void GetPath(MDNode type, List<MDNode> path)
		{
			for (var node = type; node != null; node = GetParent(node))
			{
				if (path.Contains(node))
					Runtime.FatalError("Cycle found in TBAA metadata.");
				path.Add(node);
			}
		}
		let pathA = GetPath(a, .. scope .()), pathB = GetPath(b, .. scope .());
		MDNode common = null;
		for (int i = 1; (i <= pathA.Count) && (i <= pathB.Count) && (pathA[pathA.Count - i] == pathB[pathB.Count - i]); i++)
			common = pathA[pathA.Count - i];
		return common;
	}

	/// A tag for accesses of a scalar type, null for the root.
	static MDNode CreateAccessTag(MDNode type)
	{
		if ((type == null) || (type.mOperands.Count < 2))
			return null;
		let context = type.mContext;
		let offset = context.GetValueMetadata(context.GetInt(context.GetInt(64), (uint64)0));
		if (IsNewFormatType(type))
			return context.GetTuple(type, type, offset, context.GetValueMetadata(context.GetInt(context.GetInt(64), uint64.MaxValue)));
		return context.GetTuple(type, type, offset);
	}

	/// Whether an access through baseTag could be to an object that contains the one of subTag. If so, mayAlias tells whether
	/// they may access the same memory.
	static bool MayBeAccessToSubobject(MDNode baseTag, MDNode subTag, MDNode common, ref MDNode generic, out bool mayAlias)
	{
		mayAlias = false;
		let accessType = GetNode(baseTag, 1), subBase = GetNode(subTag, 0);
		// The base access is of the common type, like char, which contains everything.
		if ((accessType == GetNode(baseTag, 0)) && (accessType == common))
		{
			generic = CreateAccessTag(common);
			mayAlias = true;
			return true;
		}
		let isNew = IsNewFormatTag(baseTag);
		var type = GetNode(baseTag, 0);
		uint64 offset = GetInt(baseTag, 2);
		while (type != null)
		{
			if (type == subBase)
			{
				mayAlias = (offset == GetInt(subTag, 2)) || (type == accessType) || (subBase == GetNode(subTag, 1));
				generic = mayAlias ? subTag : CreateAccessTag(common);
				return true;
			}
			// The rest of the path was entered by the access itself.
			if (isNew && (type == accessType))
				break;
			type = GetField(type, ref offset);
		}
		// An access to an aggregate touches all of its members.
		if (isNew && (type != null) && HasField(type, subBase))
		{
			generic = CreateAccessTag(common);
			mayAlias = true;
			return true;
		}
		return false;
	}

	/// Whether accesses with these tags may alias. The generic tag holds for both.
	static bool Match(MDNode a, MDNode b, out MDNode generic)
	{
		generic = null;
		if (a == b)
		{
			generic = a;
			return true;
		}
		if ((a == null) || (b == null))
			return true;
		let common = GetLeastCommonType(GetNode(a, 1), GetNode(b, 1));
		// Different type systems.
		if (common == null)
			return true;
		bool mayAlias = false;
		if (MayBeAccessToSubobject(a, b, common, ref generic, out mayAlias))
			return mayAlias;
		if (MayBeAccessToSubobject(b, a, common, ref generic, out mayAlias))
			return mayAlias;
		generic = CreateAccessTag(common);
		return false;
	}

	public static bool Aliases(MDNode a, MDNode b) => Match(a, b, ?);

	/// A tag that describes either access (MDNode::getMostGenericTBAA).
	public static MDNode GetMostGeneric(MDNode a, MDNode b)
	{
		Match(a, b, let generic);
		return generic;
	}

	public override AliasResult Alias(MemoryLocation a, MemoryLocation b, AAQuery query, Instruction context) =>
		Aliases(a.mTags.mTBAA, b.mTags.mTBAA) ? .MayAlias : .NoAlias;

	public override AliasResult AliasErrno(MemoryLocation location, Module module)
	{
		let tag = location.mTags.mTBAA;
		NamedMDNode errno = null;
		for (let node in module.mNamedMetadata)
		{
			if (node.mName == "llvm.errno.tbaa")
				errno = node;
		}
		if ((tag == null) || (errno == null))
			return .MayAlias;
		for (let node in errno.mOperands)
		{
			if (Aliases(tag, node))
				return .MayAlias;
		}
		return .NoAlias;
	}

	public override ModRefInfo GetModRefInfoMask(MemoryLocation location, AAQuery query, bool ignoreLocals)
	{
		let tag = location.mTags.mTBAA;
		return ((tag != null) && IsImmutable(tag)) ? .NoModRef : .ModRef;
	}

	public override ModRefEffects GetEffects(CallBase call, AAQuery query)
	{
		let tag = call.GetMetadata((.)MDKind.TBAA);
		return ((tag != null) && IsImmutable(tag)) ? .None : .Unknown;
	}

	public override ModRefInfo GetModRefInfo(CallBase call, MemoryLocation location, AAQuery query) =>
		Aliases(location.mTags.mTBAA, call.GetMetadata((.)MDKind.TBAA)) ? .ModRef : .NoModRef;

	public override ModRefInfo GetModRefInfo(CallBase a, CallBase b, AAQuery query) =>
		Aliases(a.GetMetadata((.)MDKind.TBAA), b.GetMetadata((.)MDKind.TBAA)) ? .ModRef : .NoModRef;
}
