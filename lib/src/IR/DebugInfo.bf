// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of parts of llvm/lib/IR/{DebugInfo,DebugInfoMetadata,DebugProgramInstruction}.cpp and of the dbg.declare
// conversions in llvm/lib/Transforms/Utils/Local.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.IR;

/// Part of a variable, in bits.
struct DIFragment : IHashable
{
	public uint64 mSize;
	public uint64 mOffset;

	public this(uint64 size, uint64 offset)
	{
		mSize = size;
		mOffset = offset;
	}

	public int GetHashCode() => (int)(mSize &* 31 &+ mOffset);
	[Commutable]
	public static bool operator==(Self a, Self b) => (a.mSize == b.mSize) && (a.mOffset == b.mOffset);
}

/// A variable in one inlined copy of its function; also names one fragment when mFragment is set.
struct DebugVariable : IHashable
{
	public MDNode mVariable;
	public DIFragment? mFragment;
	public MDNode mInlinedAt;

	public this(DbgRecord record, bool withFragment)
	{
		mVariable = record.Variable;
		mFragment = withFragment ? DIExpr.GetFragment(record.Expression) : null;
		mInlinedAt = DebugInfo.GetNode(record.DebugLoc, "inlinedAt");
	}

	public this(MDNode variable, DIFragment? fragment, MDNode inlinedAt)
	{
		mVariable = variable;
		mFragment = fragment;
		mInlinedAt = inlinedAt;
	}

	public int GetHashCode() => (int)mVariable.mId &* 31 &+ ((mInlinedAt != null) ? mInlinedAt.mId : 0) &+ (mFragment.HasValue ? mFragment.Value.GetHashCode() : 0);
	[Commutable]
	public static bool operator==(Self a, Self b) => (a.mVariable == b.mVariable) && (a.mInlinedAt == b.mInlinedAt)
		&& (a.mFragment.HasValue == b.mFragment.HasValue) && (!a.mFragment.HasValue || (a.mFragment.Value == b.mFragment.Value));
}

/// Operations on DIExpression nodes. Nodes hold their elements as text.
static class DIExpr
{
	public const uint64 cDeref = 0x06, cConstu = 0x10, cConsts = 0x11, cMinus = 0x1C, cPlus = 0x22, cPlusUconst = 0x23, cShl = 0x24, cShr = 0x25,
		cShra = 0x26, cXderef = 0x18, cSwap = 0x16, cDerefSize = 0x94, cXderefSize = 0x95, cStackValue = 0x9F, cDerefType = 0xA6, cXderefType = 0xA7,
		cFragment = 0x1000, cConvert = 0x1001, cTagOffset = 0x1002, cEntryValue = 0x1003, cImplicitPointer = 0x1004, cArg = 0x1005,
		cExtractBitsSext = 0x1006, cExtractBitsZext = 0x1007;

	static Dictionary<StringView, uint64> sNumbers = CollectNames() ~ delete _;

	static Dictionary<StringView, uint64> CollectNames()
	{
		let names = new Dictionary<StringView, uint64>();
		for (let (name, number) in DwarfNames.cOperation)
			names.TryAdd(name, number);
		for (let (name, number) in DwarfNames.cEncoding)
			names.TryAdd(name, number);
		return names;
	}

	public static void GetElements(MDNode expression, List<uint64> elements)
	{
		if ((expression.mFields == null) || expression.mFields.IsEmpty)
			return;
		for (var word in expression.mFields[0].mText.Split(','))
		{
			word.Trim();
			elements.Add(word[0].IsDigit ? uint64.Parse(word).Value : sNumbers[word]);
		}
	}

	public static MDNode Get(Context context, Span<uint64> elements)
	{
		let node = context.CreateNode();
		node.mKind = DINodeKind.Find("DIExpression");
		if (!elements.IsEmpty)
		{
			node.mFields = new .();
			node.mFields.Add(new DIField() { mName = "", mText = new String() });
			DIExpressionText.Print(elements, node.mFields[0].mText);
		}
		return context.UniqueNode(node);
	}

	/// Appends the elements of an expression about one location, without a leading DW_OP_LLVM_arg 0. Fails for others.
	public static bool GetSingleLocationElements(MDNode expression, List<uint64> result)
	{
		let elements = GetElements(expression, .. scope .());
		if (!DIExpressionText.IsValid(elements))
			return false;
		int start = 0;
		if (!elements.IsEmpty && (elements[0] == cArg))
		{
			if (elements[1] != 0)
				return false;
			start = 2;
		}
		for (int i = start; i < elements.Count; i += 1 + DIExpressionText.NumArgs(elements[i]))
		{
			if (elements[i] == cArg)
				return false;
		}
		result.AddRange(elements.GetRange(start));
		return true;
	}

	public static bool StartsWithDeref(MDNode expression)
	{
		let elements = scope List<uint64>();
		return GetSingleLocationElements(expression, elements) && !elements.IsEmpty && (elements[0] == cDeref);
	}

	public static bool IsDeref(MDNode expression)
	{
		let elements = scope List<uint64>();
		return GetSingleLocationElements(expression, elements) && (elements.Count == 1) && (elements[0] == cDeref);
	}

	public static DIFragment? GetFragment(MDNode expression)
	{
		let elements = GetElements(expression, .. scope .());
		for (int i = 0; i < elements.Count; i += 1 + DIExpressionText.NumArgs(elements[i]))
		{
			if (elements[i] == cFragment)
				return DIFragment(elements[i + 2], elements[i + 1]);
		}
		return null;
	}

	/// The expression applied to an address offset bytes further on.
	public static MDNode PrependOffset(MDNode expression, int64 offset)
	{
		let elements = scope List<uint64>();
		if (offset > 0)
			elements.AddRange(scope uint64[](cPlusUconst, (uint64)offset));
		else if (offset < 0)
			elements.AddRange(scope uint64[](cConstu, (uint64)-offset, cMinus));
		GetElements(expression, elements);
		return Get(expression.mContext, elements);
	}

	/// The offset and size of the bits that the expression extracts.
	public static (uint64 mOffset, uint64 mSize)? GetExtractedBits(MDNode expression)
	{
		let elements = GetElements(expression, .. scope .());
		for (int i = 0; i < elements.Count; i += 1 + DIExpressionText.NumArgs(elements[i]))
		{
			if ((elements[i] == cExtractBitsZext) || (elements[i] == cExtractBitsSext))
				return (elements[i + 1], elements[i + 2]);
		}
		return null;
	}

	/// Works out which bits of a variable a slice of memory holds. The variable, or the part varFragment of it, lies at
	/// pointer plus pointerOffset, extractOffset further for extracted bits. All numbers are bits. Fails when that is not
	/// known. A result of null stands for all of varFragment; location is where the variable lies relative to the slice.
	public static bool IntersectFragment(DataLayout layout, Value sliceStart, uint64 sliceOffset, uint64 sliceSize, Value pointer,
		int64 pointerOffset, int64 extractOffset, DIFragment varFragment, out DIFragment? result, out int64 location)
	{
		result = null;
		location = 0;
		if (varFragment.mSize == 0)
			return false;
		let distance = sliceStart.GetPointerOffsetFrom(pointer, layout);
		if (!distance.HasValue)
			return false;
		let start = distance.Value * 8 + (int64)sliceOffset - (pointerOffset + extractOffset);
		location = -start;
		if (start + (int64)sliceSize < 0)
		{
			result = DIFragment(0, 0);
			return true;
		}
		let varStart = start + (int64)varFragment.mOffset;
		let from = (uint64)Math.Max(0, varStart);
		let to = Math.Max(from, (uint64)Math.Max(0, varStart + (int64)sliceSize));
		let trimmedFrom = Math.Max(from, varFragment.mOffset);
		let trimmedTo = Math.Max(trimmedFrom, Math.Min(to, varFragment.mOffset + varFragment.mSize));
		let trimmed = DIFragment(trimmedTo - trimmedFrom, trimmedFrom);
		if (trimmed != varFragment)
			result = trimmed;
		return true;
	}

	/// Bits of the variable that the expression describes.
	public static uint64? GetActiveBits(MDNode expression, MDNode variable)
	{
		let initial = DebugInfo.GetVariableSize(variable);
		var active = initial;
		let elements = GetElements(expression, .. scope .());
		for (int i = 0; i < elements.Count; i += 1 + DIExpressionText.NumArgs(elements[i]))
		{
			let op = elements[i];
			if ((op == cExtractBitsSext) || (op == cExtractBitsZext))
			{
				let isSigned = DebugInfo.IsVariableSigned(variable);
				if (!isSigned.HasValue || (isSigned.Value != (op == cExtractBitsSext)))
				{
					active = initial;
					continue;
				}
			}
			else if (op != cFragment)
			{
				active = initial;
				continue;
			}
			active = active.HasValue ? Math.Min(active.Value, elements[i + 2]) : elements[i + 2];
		}
		return active;
	}

	/// Splits an expression into a constant byte offset at its start and the operations behind it.
	public static bool ExtractLeadingOffset(MDNode expression, out int64 offset, List<uint64> rest)
	{
		offset = 0;
		let elements = scope List<uint64>();
		if (!GetSingleLocationElements(expression, elements))
			return false;
		int i = 0;
		while (i < elements.Count)
		{
			switch (elements[i])
			{
			case cDeref, cDerefSize, cDerefType, cFragment, cExtractBitsZext, cExtractBitsSext:
				rest.AddRange(elements.GetRange(i));
				return true;
			case cPlusUconst:
				offset += (int64)elements[i + 1];
				i += 2;
			case cConstu:
				let value = (int64)elements[i + 1];
				i += 2;
				if (i >= elements.Count)
					return false;
				if (elements[i] == cPlus)
					offset += value;
				else if (elements[i] == cMinus)
					offset -= value;
				else
					return false;
				i++;
			default: return false;
			}
		}
		return true;
	}

	/// The expression limited to a part of what it describes, or null when it cannot be split.
	public static MDNode CreateFragment(MDNode expression, uint64 offset, uint64 size)
	{
		var offset;
		let ops = scope List<uint64>();
		bool canSplitValue = true, emitFragment = true;
		let elements = GetElements(expression, .. scope .());
		int next = 0;
		for (int i = 0; i < elements.Count; i = next)
		{
			next = i + 1 + DIExpressionText.NumArgs(elements[i]);
			switch (elements[i])
			{
			case cShr, cShra, cShl, cPlus, cPlusUconst, cMinus:
				// Carries between fragments cannot be expressed.
				canSplitValue = false;
			case cDeref, cDerefSize, cDerefType, cXderef, cXderefSize, cXderefType:
				canSplitValue = true;
			case cStackValue:
				if (!canSplitValue)
					return null;
			case cFragment:
				if (!emitFragment)
					return null;
				offset += elements[i + 1];
				continue;
			case cExtractBitsZext, cExtractBitsSext:
				let extractOffset = elements[i + 1], extractSize = elements[i + 2];
				if ((extractOffset < offset) || (extractOffset + extractSize > offset + size))
					return null;
				ops.Add(elements[i]);
				ops.Add(extractOffset - offset);
				ops.Add(extractSize);
				emitFragment = false;
				continue;
			default:
			}
			ops.AddRange(elements.GetRange(i, next - i));
		}
		if (emitFragment)
			ops.AddRange(scope uint64[](cFragment, offset, size));
		return Get(expression.mContext, ops);
	}
}

/// Queries on debug info nodes, source locations, and records about values that change.
static class DebugInfo
{
	public static MDNode GetNode(MDNode node, StringView field) => node?.GetField(field)?.mNode as MDNode;
	/// The type of a function with another calling convention.
	static MDNode WithCallingConvention(MDNode type, StringView convention)
	{
		let context = type.mContext;
		let node = context.CreateNode();
		node.mKind = type.mKind;
		node.mFields = new .();
		let position = type.mKind.IndexOf("cc");
		bool isAdded = false;
		void Add()
		{
			if (!isAdded)
				node.mFields.Add(new DIField() { mName = type.mKind.mFields[position].mName, mText = new .(convention) });
			isAdded = true;
		}
		if (type.mFields != null)
		{
			for (let field in type.mFields)
			{
				let index = type.mKind.IndexOf(field.mName);
				if (index >= position)
					Add();
				if (index != position)
					node.mFields.Add(new DIField() { mName = field.mName, mNode = field.mNode, mText = (field.mText != null) ? new .(field.mText) : null, mHidden = field.mHidden });
			}
		}
		Add();
		return context.UniqueNode(node);
	}

	/// Tells the debugger that the function cannot be called in the usual way.
	public static void MarkNoCall(MDNode subprogram)
	{
		let field = subprogram?.GetField("type");
		if (let type = field?.mNode as MDNode)
			field.mNode = WithCallingConvention(type, "DW_CC_nocall");
	}

	public static bool IsKind(MDNode node, StringView kind) => (node?.mKind != null) && (node.mKind.mName == kind);

	/// A plain number, or 0 when the field is absent.
	public static uint64 GetNumber(MDNode node, StringView name)
	{
		let field = node?.GetField(name);
		if ((field == null) || (field.mText == null))
			return 0;
		return (uint64.Parse(field.mText) case .Ok(let value)) ? value : 0;
	}

	// Variables

	static bool IsType(MDNode node) => (node?.mKind != null) && node.mKind.mName.EndsWith("Type");

	public static uint64? GetVariableSize(MDNode variable)
	{
		var type = GetNode(variable, "type");
		while (type != null)
		{
			if (IsType(type))
			{
				var size = GetNumber(type, "size");
				if (let constant = type.GetField("size")?.mNode as ValueAsMetadata)
				{
					if (let value = constant.Value as ConstantInt)
						size = value.ZExtValue;
				}
				if (size != 0)
					return size;
			}
			if (!IsKind(type, "DIDerivedType"))
				break;
			type = GetNode(type, "baseType");
		}
		return null;
	}

	public static bool? IsVariableSigned(MDNode variable)
	{
		var type = GetNode(variable, "type");
		while (IsKind(type, "DIDerivedType"))
			type = GetNode(type, "baseType");
		if (!IsKind(type, "DIBasicType"))
			return null;
		let encoding = type.GetField("encoding")?.mText;
		if (encoding == null)
			return null;
		switch (encoding)
		{
		case "DW_ATE_signed", "DW_ATE_signed_char": return true;
		case "DW_ATE_unsigned", "DW_ATE_unsigned_char": return false;
		default: return null;
		}
	}

	// Source locations

	public static MDNode GetLocation(Context context, uint64 line, uint64 column, Metadata scopeNode, MDNode inlinedAt, bool isImplicit = false,
		uint64 atomGroup = 0, uint64 atomRank = 0)
	{
		let node = context.CreateNode();
		node.mKind = DINodeKind.Find("DILocation");
		node.mFields = new .();
		void AddNumber(StringView name, uint64 value)
		{
			node.mFields.Add(new DIField() { mName = name, mText = value.ToString(.. new .()) });
		}
		AddNumber("line", line);
		if (column != 0)
			AddNumber("column", column);
		node.mFields.Add(new DIField() { mName = "scope", mNode = scopeNode });
		if (inlinedAt != null)
			node.mFields.Add(new DIField() { mName = "inlinedAt", mNode = inlinedAt });
		if (isImplicit)
			node.mFields.Add(new DIField() { mName = "isImplicitCode", mText = new .("true") });
		if (atomGroup != 0)
			AddNumber("atomGroup", atomGroup);
		if (atomRank != 0)
			AddNumber("atomRank", atomRank);
		return context.UniqueNode(node);
	}

	/// The subprogram around a local scope.
	public static MDNode GetSubprogram(MDNode scopeNode)
	{
		var current = scopeNode;
		while ((current != null) && !IsKind(current, "DISubprogram"))
			current = GetNode(current, "scope");
		return current;
	}

	struct Position : this(uint64 mLine, uint64 mColumn)
	{
		[Commutable]
	public static bool operator==(Self a, Self b) => (a.mLine == b.mLine) && (a.mColumn == b.mColumn);
	}

	static Position GetScopePosition(MDNode scopeNode, Position otherwise)
	{
		if (IsKind(scopeNode, "DILexicalBlock"))
			return .(GetNumber(scopeNode, "line"), GetNumber(scopeNode, "column"));
		if (IsKind(scopeNode, "DISubprogram"))
			return .(GetNumber(scopeNode, "line"), 0);
		return otherwise;
	}

	/// The innermost scope around b that is also around a: the same node, or with byPosition one at the same place of
	/// the same file.
	static MDNode FindCommonScope(MDNode a, MDNode b, bool byPosition, out Position position)
	{
		let scopes = scope List<(MDNode mScope, Position mPosition)>();
		position = .(GetNumber(a, "line"), GetNumber(a, "column"));
		for (var current = GetNode(a, "scope"); current != null; current = GetNode(current, "scope"))
		{
			position = GetScopePosition(current, position);
			scopes.Add((current, position));
			if (IsKind(current, "DISubprogram"))
				break;
		}
		let start = Position(GetNumber(b, "line"), GetNumber(b, "column"));
		position = start;
		for (var current = GetNode(b, "scope"); current != null; current = GetNode(current, "scope"))
		{
			position = GetScopePosition(current, position);
			MDNode first = null;
			for (let (known, knownPosition) in scopes)
			{
				if (byPosition && ((knownPosition != position) || (GetNode(known, "file") != GetNode(current, "file"))))
					continue;
				if (known == current)
					return current;
				if (byPosition && (first == null))
					first = known;
			}
			if (first != null)
				return first;
			if (IsKind(current, "DISubprogram"))
				break;
		}
		position = start;
		return null;
	}

	/// Null when the two come from different functions.
	static MDNode MergePair(MDNode a, MDNode b, MDNode inlinedAt, bool sameInlining)
	{
		let context = a.mContext;
		if (a == b)
			return GetLocation(context, GetNumber(a, "line"), GetNumber(a, "column"), GetNode(a, "scope"), inlinedAt, a.GetField("isImplicitCode") != null,
				GetNumber(a, "atomGroup"), GetNumber(a, "atomRank"));
		if (GetSubprogram(GetNode(a, "scope")) != GetSubprogram(GetNode(b, "scope")))
			return null;
		var scopeNode = FindCommonScope(a, b, false, ?);
		let fileA = GetNode(GetNode(a, "scope"), "file"), fileB = GetNode(GetNode(b, "scope"), "file");
		if ((GetNode(scopeNode, "file") != fileA) || (fileA != fileB))
		{
			var common = FindCommonScope(a, b, true, let position);
			if ((common != scopeNode) && (IsKind(common, "DILexicalBlock") || IsKind(common, "DILexicalBlockFile")))
			{
				// Keep the nesting: the same block again, inside the nearest common scope.
				let copy = context.CreateNode();
				copy.mKind = common.mKind;
				copy.mFields = new .();
				for (let field in common.mFields)
				{
					let isScope = field.mName == "scope";
					copy.mFields.Add(new DIField() { mName = field.mName, mNode = isScope ? scopeNode : field.mNode,
						mText = (field.mText != null) ? new .(field.mText) : null, mHidden = field.mHidden });
				}
				common = context.UniqueNode(copy);
			}
			scopeNode = common;
			if ((GetNode(scopeNode, "file") != fileA) || (fileA != fileB))
				return GetLocation(context, position.mLine, position.mColumn, common, inlinedAt);
		}
		let sameLine = GetNumber(a, "line") == GetNumber(b, "line");
		let sameColumn = GetNumber(a, "column") == GetNumber(b, "column");
		let line = sameLine ? GetNumber(a, "line") : 0;
		let column = (sameLine && sameColumn) ? GetNumber(a, "column") : 0;
		let isImplicit = (a.GetField("isImplicitCode") != null) && (b.GetField("isImplicitCode") != null);
		let groupA = GetNumber(a, "atomGroup"), groupB = GetNumber(b, "atomGroup");
		if (!sameLine || ((groupA == 0) && (groupB == 0)))
			return GetLocation(context, line, column, scopeNode, inlinedAt, isImplicit);
		if (!sameInlining)
			return GetLocation(context, line, column, scopeNode, inlinedAt, isImplicit, ++context.mLastAtomGroup, 1);
		// The lowest rank wins, then the lowest group; 0 means none.
		let rankA = GetNumber(a, "atomRank"), rankB = GetNumber(b, "atomRank");
		bool useA;
		if (rankA == rankB)
			useA = ((groupA == 0) || (groupB == 0)) ? (groupB == 0) : (groupA < groupB);
		else
			useA = ((rankA == 0) || (rankB == 0)) ? (rankB == 0) : (rankA < rankB);
		return GetLocation(context, line, column, scopeNode, inlinedAt, isImplicit, useA ? groupA : groupB, useA ? rankA : rankB);
	}

	/// A location that stands for both, or null when either is missing.
	public static MDNode GetMergedLocation(MDNode a, MDNode b)
	{
		if (a == b)
			return a;
		if ((a == null) || (b == null))
			return null;
		let chainA = scope List<MDNode>(), chainB = scope List<MDNode>();
		for (var location = a; location != null; location = GetNode(location, "inlinedAt"))
			chainA.Add(location);
		int indexA = -1, indexB = -1;
		for (var location = b; (location != null) && (indexA < 0); location = GetNode(location, "inlinedAt"))
		{
			chainB.Add(location);
			for (let other in chainA)
			{
				if ((GetNode(other, "inlinedAt") == GetNode(location, "inlinedAt")) &&
					(GetSubprogram(GetNode(other, "scope")) == GetSubprogram(GetNode(location, "scope"))))
				{
					indexA = @other.Index;
					indexB = chainB.Count - 1;
					break;
				}
			}
		}
		var result = (indexA >= 0) ? GetNode(chainA[indexA], "inlinedAt") : null;
		let inlinedA = GetNode(a, "inlinedAt"), inlinedB = GetNode(b, "inlinedAt");
		for (; (indexA >= 0) && (indexB >= 0); indexA--, indexB--)
		{
			let merged = MergePair(chainA[indexA], chainB[indexB], result, (inlinedA == inlinedB) && (result == inlinedB));
			if (merged == null)
				break;
			result = merged;
		}
		return result ?? GetLocation(a.mContext, 0, 0, GetNode(a, "scope"), null);
	}

	/// For an instruction that moved to where the source has nothing like it. Calls keep a scope, in case they are inlined.
	public static void DropLocation(Instruction inst)
	{
		if (inst.DebugLoc == null)
			return;
		let call = inst as CallBase;
		let mayCall = (call != null) && ((call.IntrinsicBase.IsEmpty) || call.IntrinsicBase.StartsWith("llvm.objc."));
		MDNode subprogram = null;
		if (mayCall && (inst.Func.mMetadata != null))
		{
			for (let attachment in inst.Func.mMetadata)
			{
				if (attachment.mKind == (.)MDKind.Dbg)
					subprogram = attachment.mNode;
			}
		}
		inst.DebugLoc = (subprogram != null) ? GetLocation(inst.Context, 0, 0, subprogram, null) : null;
	}

	/// The scope of a declaration, without a line.
	static MDNode GetValueLocation(DbgRecord record)
	{
		let location = record.DebugLoc;
		return GetLocation(location.mContext, 0, 0, GetNode(location, "scope"), GetNode(location, "inlinedAt"));
	}

	// Records

	/// Records that mention the value: first those with just this value, latest first, then those with lists, earliest first.
	public static void FindUsers(Value value, List<DbgRecord> records)
	{
		let metadata = value.Context.FindValueMetadata(value);
		if (metadata?.mDbgUsers == null)
			return;
		for (int i = metadata.mDbgUsers.Count - 1; i >= 0; i--)
		{
			if (!(metadata.mDbgUsers[i].Location is DIArgList))
				records.Add(metadata.mDbgUsers[i]);
		}
		for (let record in metadata.mDbgUsers)
		{
			// Lists may have the value several times.
			if ((record.Location is DIArgList) && (records.IsEmpty || (records.Back != record)))
				records.Add(record);
		}
	}

	/// A new id that links stores to assign records.
	public static MDNode CreateAssignID(Context context)
	{
		let node = context.CreateNode();
		node.mKind = DINodeKind.Find("DIAssignID");
		node.mDistinct = true;
		return node;
	}

	/// Gives inst one id that stands for its own and those of all sources: stores that it replaces.
	public static void MergeAssignIDs(Instruction inst, params Span<Instruction> sources)
	{
		MDNode merged = null;
		void Add(Instruction source)
		{
			let id = source.GetMetadata((.)MDKind.DIAssignID);
			if ((id == null) || (id == merged))
				return;
			if (merged == null)
			{
				merged = id;
				return;
			}
			for (let record in GetAssignMarkers(source, .. scope .()))
				record.SetAssignID(merged);
			for (let block in inst.mParent.mFunc.Blocks)
			{
				for (let linked in block.Instructions)
				{
					if (linked.GetMetadata((.)MDKind.DIAssignID) == id)
						linked.SetMetadata((.)MDKind.DIAssignID, merged);
				}
			}
		}
		for (let source in sources)
			Add(source);
		Add(inst);
		if (merged != null)
			inst.SetMetadata((.)MDKind.DIAssignID, merged);
	}

	/// The assign records linked to a store or alloca.
	public static void GetAssignMarkers(Instruction inst, List<DbgRecord> records)
	{
		let id = inst.GetMetadata((.)MDKind.DIAssignID);
		if (id?.mDbgUsers == null)
			return;
		for (int i = id.mDbgUsers.Count - 1; i >= 0; i--)
			records.Add(id.mDbgUsers[i]);
	}

	/// The ids of all stores and allocas that assign records may refer to.
	public static void GetLinkedIDs(IRFunction func, HashSet<MDNode> ids)
	{
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let id = inst.GetMetadata((.)MDKind.DIAssignID);
				if (id != null)
					ids.Add(id);
			}
		}
	}

	/// The module flag that says that stores are linked to assign records.
	public static bool IsAssignmentTrackingEnabled(Module module)
	{
		for (let named in module.mNamedMetadata)
		{
			if (named.mName != "llvm.module.flags")
				continue;
			for (let flag in named.mOperands)
			{
				if ((flag.mOperands.Count == 3) && ((flag.mOperands[1] as MDString)?.mString == "debug-info-assignment-tracking"))
				{
					let value = (flag.mOperands[2] as ValueAsMetadata)?.Value as ConstantInt;
					return (value != null) && !value.IsNullValue;
				}
			}
		}
		return false;
	}

	public static void DeleteAssignMarkers(Instruction inst)
	{
		for (let record in GetAssignMarkers(inst, .. scope .()))
			record.EraseFromParent();
	}

	public static DbgRecord InsertValue(Value value, DbgRecord model, MDNode expression, Instruction before, bool atHead)
	{
		let record = new DbgRecord("value", value.Context.GetValueMetadata(value), model.Variable, expression, GetValueLocation(model));
		before.AddDbgRecord(record, atHead);
		return record;
	}

	public static bool CoversFragment(IRType type, DbgRecord record)
	{
		let layout = record.mInst.Module.mDataLayout;
		// Scalable sizes are multiples of vscale, which is at least 1.
		let size = layout.AllocSize(type) * 8;
		if (let bits = DIExpr.GetActiveBits(record.Expression, record.Variable))
			return size >= bits;
		// The variable may have no fixed size. Try the alloca.
		if (record.IsDeclare)
		{
			if (let alloca = record.LocationValue as AllocaInst)
			{
				if (alloca.GetAllocationSize(layout, let allocated) && (!alloca.mAllocatedType.IsScalable || type.IsScalable))
					return size >= allocated * 8;
			}
		}
		return false;
	}

	/// Describes the value stored to a declared variable in front of the store.
	public static void ConvertDeclare(DbgRecord record, MemoryInst store)
	{
		var value = store.GetOperand(0);
		let expression = record.Expression;
		// An address in memory can only be followed when dereferencing it is all the expression does.
		if (!DIExpr.IsDeref(expression) && (DIExpr.StartsWithDeref(expression) || !CoversFragment(value.mType, record)))
			value = value.Context.GetPoison(value.mType);
		InsertValue(value, record, expression, store, false);
	}

	public static void ConvertDeclare(DbgRecord record, PHINode phi)
	{
		for (let user in FindUsers(phi, .. scope .()))
		{
			if (!user.IsDeclare && !user.IsLabel && (user.Variable == record.Variable) && (user.Expression == record.Expression))
				return;
		}
		if (!CoversFragment(phi.mType, record))
			return;
		let point = phi.mParent.FirstInsertionPoint;
		if (point != null)
			InsertValue(phi, record, record.Expression, point, true);
	}

	/// For a record that describes the memory behind an address: the value stored there.
	public static void InsertValueAtStore(DbgRecord record, MemoryInst store)
	{
		let elements = DIExpr.GetElements(record.Expression, .. scope .());
		let rest = elements.GetRange((elements[0] == DIExpr.cArg) ? 3 : 1);
		InsertValue(store.GetOperand(0), record, DIExpr.Get(store.Context, rest), store, false);
	}
}
