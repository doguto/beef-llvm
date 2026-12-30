// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/DAGISelMatcherEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes matchers as a table of bytes, and the functions with the C++ code that they refer to by numbers.
class MatcherTableEmitter
{
	const int cIndexWidth = 7;
	/// The width of the comment with the position.
	const int cFullIndexWidth = cIndexWidth + 4;

	/// Whether to leave out comments.
	public static bool sOmitsComments;
	/// Whether to write tables that help to find out which patterns are used.
	public static bool sInstrumentsCoverage;

	CodeGenDAGPatterns mPatterns;
	ValueTypes mTypes;
	int32 mInt8;
	int32 mInt16;
	int32 mInt32;
	int32 mInt64;
	bool mHasComments;

	/// Things that get numbers by how often they are used.
	class UsageList<T> where T : IHashable
	{
		Dictionary<T, int> mNumbers = new .() ~ delete _;
		public List<(T item, int count)> mItems = new .() ~ delete _;

		public void Use(T item, int count = 1)
		{
			if (mNumbers.TryAdd(item, mItems.Count))
				mItems.Add((item, count));
			else
				mItems[mNumbers[item]].count += count;
		}

		public int GetNumber(T item) => mNumbers[item];

		public void Sort()
		{
			StableSort.Sort(mItems, scope (a, b) => b.count <=> a.count);
			for (let entry in mItems)
				mNumbers[entry.item] = @entry.Index;
		}
	}

	/// Fragments with the same code, of which the first one in the order of the names stands for all.
	class PredicateGroup
	{
		public String mCode = new .() ~ delete _;
		public List<TreePredicateFn> mPredicates = new .() ~ delete _;
	}

	UsageList<ComplexPattern> mComplexPatterns = new .() ~ delete _;
	UsageList<StringView> mConditions = new .() ~ delete _;
	List<PredicateGroup> mGroups = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<TreePredicateFn, PredicateGroup> mGroupOfPredicate = new .() ~ delete _;
	List<PredicateGroup> mPredicates = new .() ~ delete _;
	List<PredicateGroup> mPredicatesWithOperands = new .() ~ delete _;
	List<Record> mTransforms = new .() ~ delete _;
	Dictionary<Record, int> mTransformNumbers = new .() ~ delete _;
	List<String> mCoveredPatterns = new .() ~ DeleteContainerAndItems!(_);
	List<String> mCoveredPlaces = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<StringView, int> mCoverageNumbers = new .() ~ delete _;
	int[(int)Matcher.Kind.MorphNodeTo + 1] mCounts;

	this(Matcher matcher, CodeGenDAGPatterns patterns)
	{
		mPatterns = patterns;
		mTypes = patterns.mTypes;
		mInt8 = mTypes.GetNumber("i8");
		mInt16 = mTypes.GetNumber("i16");
		mInt32 = mTypes.GetNumber("i32");
		mInt64 = mTypes.GetNumber("i64");

		let predicates = scope UsageList<TreePredicateFn>();
		CountUses(matcher, predicates);
		mComplexPatterns.Sort();
		mConditions.Sort();
		GroupPredicates(predicates);
	}

	void CountUses(Matcher first, UsageList<TreePredicateFn> predicates)
	{
		for (var matcher = first; matcher != null; matcher = matcher.mNext)
		{
			for (let child in matcher.mChildren)
				CountUses(child, predicates);
			switch (matcher.mKind)
			{
			case .CheckComplexPat: mComplexPatterns.Use((ComplexPattern)matcher.mObject);
			case .CheckPatternPredicate: mConditions.Use(matcher.mText);
			case .CheckPredicate: predicates.Use((TreePredicateFn)matcher.mObject);
			default:
			}
		}
	}

	void GroupPredicates(UsageList<TreePredicateFn> predicates)
	{
		let groupOfCode = scope Dictionary<StringView, PredicateGroup>();
		let uses = scope UsageList<PredicateGroup>();
		for (let entry in predicates.mItems)
		{
			let code = entry.item.AppendCode(.. scope .());
			if (!groupOfCode.TryGetValue(code, var group))
			{
				group = new .();
				group.mCode.Set(code);
				mGroups.Add(group);
				groupOfCode.Add(group.mCode, group);
			}
			group.mPredicates.Add(entry.item);
			mGroupOfPredicate.Add(entry.item, group);
			uses.Use(group, entry.count);
		}
		uses.Sort();
		for (let entry in uses.mItems)
		{
			let group = entry.item;
			StableSort.Sort(group.mPredicates, scope (a, b) => StringView.Compare(a.Def.Name, b.Def.Name, false));
			(group.mPredicates[0].mUsesOperands ? mPredicatesWithOperands : mPredicates).Add(group);
		}
	}

	int GetPredicateNumber(TreePredicateFn predicate)
	{
		let list = predicate.mUsesOperands ? mPredicatesWithOperands : mPredicates;
		let number = list.IndexOf(mGroupOfPredicate[predicate]);
		return (number >= 0) ? number : list.Count;
	}

	int GetTransformNumber(Record transform)
	{
		if (mTransformNumbers.TryAdd(transform, mTransforms.Count))
			mTransforms.Add(transform);
		return mTransformNumbers[transform];
	}

	// Values in the table, with the number of bytes that they take

	/// The size of a number with 7 bits per byte.
	static int GetSizeOf(int number)
	{
		int size = 1;
		for (int rest = number >> 7; rest != 0; rest >>= 7)
			size++;
		return size;
	}

	int EmitNumber(uint64 number, String os)
	{
		var rest = number;
		int size = 1;
		for (; rest >= 128; rest >>= 7)
		{
			os.AppendF($"{rest & 127}|128,");
			size++;
		}
		rest.ToString(os);
		if (mHasComments && (size > 1))
			os.AppendF($"/*{number}*/");
		os.Append(',');
		return size;
	}

	int EmitSignedNumber(int64 number, String os)
	{
		let bytes = scope List<uint8>();
		LEB128.EncodeSLEB128(number, bytes);
		for (int i < bytes.Count - 1)
			os.AppendF($"{bytes[i] & 127}|128,");
		bytes.Back.ToString(os);
		if (mHasComments && ((bytes.Count > 1) || (number < 0)))
			os.AppendF($"/*{number}*/");
		os.Append(',');
		return bytes.Count;
	}

	int EmitType(int32 type, String os)
	{
		if (type <= 127)
		{
			os.AppendF($"MVT::{mTypes.GetName(type)},");
			return 1;
		}
		if (mHasComments)
			os.AppendF($"/*MVT::{mTypes.GetName(type)}*/");
		return EmitNumber((.)type, os);
	}

	void EmitPosition(int position, String os)
	{
		if (mHasComments)
		{
			let text = position.ToString(.. scope .());
			os.Append("/*");
			os.Append(' ', cIndexWidth - text.Length);
			os.AppendF($"{text}*/");
		}
	}

	/// Writes a comment up to the end of the line.
	void EndLine(StringView comment, String os)
	{
		if (mHasComments)
			os.Append(comment);
		os.Append('\n');
	}

	int EmitCoverage(PatternToMatch pattern, int indent, String os)
	{
		if (!sInstrumentsCoverage)
			return 0;
		let text = scope String();
		pattern.mSource.ToString(mTypes, text);
		text.Append(" -> ");
		pattern.mResult.ToString(mTypes, text);
		if (!mCoverageNumbers.TryGetValue(text, var number))
		{
			let locs = pattern.mRecord.mLocs;
			let loc = locs[(locs.Count > 1) ? 1 : 0];
			let buffer = mPatterns.mRecords.mDiag.mSourceMgr.FindBuffer(loc);
			mCoveredPlaces.Add(new $"{buffer.mName}:{buffer.GetLineNumber(loc.mPtr)}");
			number = mCoveredPatterns.Count;
			mCoveredPatterns.Add(new .(text));
			mCoverageNumbers.Add(mCoveredPatterns.Back, number);
		}
		os.AppendF($"OPC_Coverage, COVERAGE_IDX_VAL({number}),\n");
		os.Append(' ', cFullIndexWidth + indent);
		return 3;
	}

	// The table

	/// Computes the sizes of the children in a list, and the size of the list.
	int Measure(Matcher first)
	{
		int size = 0;
		let os = scope String();
		for (var matcher = first; matcher != null; matcher = matcher.mNext)
		{
			mCounts[(int)matcher.mKind]++;
			if ((matcher.mKind != .Scope) && (matcher.mKind != .SwitchOpcode) && (matcher.mKind != .SwitchType))
			{
				os.Clear();
				size += Emit(matcher, 0, 0, os);
				continue;
			}
			// The opcode and the zero at the end
			size += 2;
			for (let child in matcher.mChildren)
			{
				child.mSize = Measure(child);
				size += GetSizeOf(child.mSize) + child.mSize;
				if (matcher.mKind == .SwitchOpcode)
					size += 2;
				else if (matcher.mKind == .SwitchType)
					size += GetSizeOf(matcher.mTypes[@child.Index]);
			}
		}
		return size;
	}

	int EmitList(Matcher first, int indent, int start, String os)
	{
		int position = start;
		for (var matcher = first; matcher != null; matcher = matcher.mNext)
		{
			EmitPosition(position, os);
			position += Emit(matcher, indent, position, os);
		}
		return position - start;
	}

	/// Writes a scope or a switch.
	int EmitChildren(Matcher matcher, int indent, int start, String os)
	{
		int position = start + 1;
		let count = matcher.mChildren.Length;
		let kind = matcher.mKind;
		os.AppendF($"OPC_{kind}");
		if (kind != .Scope)
			os.Append(' ');
		if (mHasComments)
			os.AppendF($"{(kind == .Scope) ? " " : ""}/*{count} {(kind == .Scope) ? "children" : "cases"} */");
		os.Append(", ");
		for (let child in matcher.mChildren)
		{
			let i = @child.Index;
			if (i > 0)
			{
				EmitPosition(position, os);
				os.Append(' ', indent);
				if (mHasComments)
					os.AppendF($"/*{kind}*/ ");
			}
			position += EmitNumber((.)child.mSize, os);
			if (kind == .SwitchOpcode)
			{
				os.AppendF($" TARGET_VAL({matcher.mOpcodes[i]}),");
				position += 2;
			}
			else if (kind == .SwitchType)
			{
				os.Append(' ');
				position += EmitType(matcher.mTypes[i], os);
			}
			EndLine(scope $" // ->{position + child.mSize}", os);
			let size = EmitList(child, indent + 1, position, os);
			Runtime.Assert(size == child.mSize, "Emitted child size does not match calculated size");
			position += size;
		}
		EmitPosition(position, os);
		os.Append(' ', indent);
		os.Append("0,");
		EndLine((kind == .Scope) ? " // End of Scope" : scope $" // End{kind}", os);
		return position - start + 1;
	}

	/// Writes a matcher, and returns the number of bytes in the table.
	int Emit(Matcher matcher, int indent, int position, String os)
	{
		os.Append(' ', indent);
		let kind = matcher.mKind;
		let index = matcher.mIndex;
		switch (kind)
		{
		case .Scope, .SwitchOpcode, .SwitchType:
			return EmitChildren(matcher, indent, position, os);

		case .RecordNode, .RecordChild:
			os.AppendF($"OPC_{kind}");
			if (kind == .RecordChild)
				index.ToString(os);
			os.Append(',');
			EndLine(scope $" // #{matcher.mResult} = {matcher.mComment}", os);
			return 1;

		case .RecordMemRef, .CaptureGlueInput, .MoveParent, .CheckFoldableChainNode, .CheckImmAllOnesV, .CheckImmAllZerosV:
			os.AppendF($"OPC_{kind},\n");
			return 1;

		case .MoveChild, .MoveSibling:
			os.AppendF($"OPC_{kind}{(index >= 8) ? ", " : ""}{index},\n");
			return (index >= 8) ? 2 : 1;

		case .CheckSame:
			os.AppendF($"OPC_CheckSame, {matcher.mSlot},\n");
			return 2;

		case .CheckChildSame:
			os.AppendF($"OPC_CheckChild{index}Same, {matcher.mSlot},\n");
			return 2;

		case .CheckPatternPredicate:
			let number = mConditions.GetNumber(matcher.mText);
			if (number > 255)
				os.AppendF($"OPC_CheckPatternPredicateTwoByte, TARGET_VAL({number}),");
			else
				os.AppendF($"OPC_CheckPatternPredicate{(number < 8) ? "" : ", "}{number},");
			EndLine(scope $" // {matcher.mText}", os);
			return (number > 255) ? 3 : (number < 8) ? 1 : 2;

		case .CheckPredicate:
			let predicate = (TreePredicateFn)matcher.mObject;
			let number = GetPredicateNumber(predicate);
			int size = 2;
			if (predicate.mUsesOperands)
			{
				os.AppendF($"OPC_CheckPredicateWithOperands, {matcher.mSlots.Length}/*#Ops*/, ");
				for (let slot in matcher.mSlots)
					os.AppendF($"{slot}, ");
				os.AppendF($"{number},");
				size += 1 + matcher.mSlots.Length;
			}
			else
			{
				os.AppendF($"OPC_CheckPredicate{(number < 8) ? "" : ", "}{number},");
				if (number < 8)
					size = 1;
			}
			EndLine(scope $" // {predicate.AppendName(.. scope .())}", os);
			return size;

		case .CheckOpcode:
			os.AppendF($"OPC_CheckOpcode, TARGET_VAL({matcher.mText}),\n");
			return 3;

		case .CheckType:
			if (index != 0)
			{
				os.AppendF($"OPC_CheckTypeRes, {index}, ");
				let size = EmitType(matcher.mType, os);
				os.Append('\n');
				return size + 2;
			}
			return EmitTypeCheck("CheckType", matcher.mType, os);

		case .CheckChildType:
			return EmitTypeCheck(scope $"CheckChild{index}Type", matcher.mType, os);

		case .CheckInteger, .CheckChildInteger:
			if (kind == .CheckInteger)
				os.Append("OPC_CheckInteger, ");
			else
				os.AppendF($"OPC_CheckChild{index}Integer, ");
			let size = EmitSignedNumber(matcher.mValue, os);
			os.Append('\n');
			return size + 1;

		case .CheckCondCode, .CheckChild2CondCode:
			os.AppendF($"OPC_{kind}, ISD::{matcher.mText},\n");
			return 2;

		case .CheckValueType:
			os.Append("OPC_CheckValueType, ");
			let size = EmitType(matcher.mType, os);
			os.Append('\n');
			return size + 1;

		case .CheckComplexPat:
			let pattern = (ComplexPattern)matcher.mObject;
			let number = mComplexPatterns.GetNumber(pattern);
			os.AppendF($"OPC_CheckComplexPat{(number < 8) ? "" : ", /*CP*/"}{number}, /*#*/{matcher.mSlot},");
			let comment = scope $" // {pattern.mSelectFunction}:${matcher.mComment}";
			for (int i < pattern.mOperandCount)
				comment.AppendF($" #{matcher.mResult + i}");
			if (pattern.mProperties.Has(.HasChain))
				comment.Append(" + chain result");
			EndLine(comment, os);
			return (number < 8) ? 2 : 3;

		case .CheckAndImm, .CheckOrImm:
			os.AppendF($"OPC_{kind}, ");
			let size = EmitNumber((.)matcher.mValue, os);
			os.Append('\n');
			return size + 1;

		case .EmitInteger:
			return EmitInteger(matcher, os);
		case .EmitRegister:
			return EmitRegister(matcher, os);

		case .EmitConvertToTarget:
			os.AppendF($"OPC_EmitConvertToTarget{(matcher.mSlot >= 8) ? ", " : ""}{matcher.mSlot},");
			EndLine(scope $" // #{matcher.mResult}", os);
			return (matcher.mSlot >= 8) ? 2 : 1;

		case .EmitMergeInputChains:
			let slots = matcher.mSlots;
			if ((slots.Length == 1) && (slots[0] < 3))
			{
				os.AppendF($"OPC_EmitMergeInputChains1_{slots[0]},\n");
				return 1;
			}
			os.AppendF($"OPC_EmitMergeInputChains, {slots.Length},");
			for (let slot in slots)
				os.AppendF($" {slot},");
			os.Append('\n');
			return 2 + slots.Length;

		case .EmitCopyToReg:
			let reg = (CodeGenRegister)matcher.mObject;
			let name = CodeGenTarget.AppendQualifiedName(.. scope .(), reg.mDef);
			if (reg.mEnumValue > 255)
			{
				os.AppendF($"OPC_EmitCopyToRegTwoByte, {matcher.mSlot}, TARGET_VAL({name}),\n");
				return 4;
			}
			os.AppendF($"OPC_EmitCopyToReg{(matcher.mSlot < 8) ? "" : ", "}{matcher.mSlot}, {name},\n");
			return (matcher.mSlot < 8) ? 2 : 3;

		case .EmitNodeXForm:
			let transform = (Record)matcher.mObject;
			os.AppendF($"OPC_EmitNodeXForm, {GetTransformNumber(transform)}, {matcher.mSlot},");
			EndLine(scope $" // {transform.Name} #{matcher.mResult}", os);
			return 3;

		case .EmitNode, .MorphNodeTo:
			return EmitNode(matcher, indent, os);

		case .CompleteMatch:
			let coverageSize = EmitCoverage(matcher.mPattern, indent, os);
			os.AppendF($"OPC_CompleteMatch, {matcher.mSlots.Length},");
			int size = 2;
			for (let slot in matcher.mSlots)
			{
				os.Append(' ');
				size += EmitNumber((.)slot, os);
			}
			os.Append('\n');
			if (mHasComments)
				EmitPatternComment(matcher.mPattern, " // ", indent, os);
			else
				os.Append('\n');
			return size + coverageSize;
		}
	}

	int EmitTypeCheck(StringView name, int32 type, String os)
	{
		os.AppendF($"OPC_{name}");
		if ((type == mInt32) || (type == mInt64))
		{
			os.AppendF($"I{mTypes.GetSize(type)},\n");
			return 1;
		}
		os.Append(", ");
		let size = EmitType(type, os);
		os.Append('\n');
		return size + 1;
	}

	int EmitInteger(Matcher matcher, String os)
	{
		int size = 1;
		let type = matcher.mType;
		if ((type == mInt8) || (type == mInt16) || (type == mInt32) || (type == mInt64))
			os.AppendF($"OPC_EmitIntegerI{mTypes.GetSize(type)}, ");
		else
		{
			os.Append("OPC_EmitInteger, ");
			size += EmitType(type, os);
			os.Append(' ');
		}
		// The name is only right for numbers that take one byte.
		if (!matcher.mText.IsEmpty && (matcher.mValue <= 63))
		{
			os.AppendF($"{matcher.mText},");
			size++;
		}
		else
			size += EmitSignedNumber(matcher.mValue, os);
		let comment = scope $" // #{matcher.mResult} = ";
		if (matcher.mText.IsEmpty)
			matcher.mValue.ToString(comment);
		else
			comment.Append(matcher.mText);
		EndLine(comment, os);
		return size;
	}

	int EmitRegister(Matcher matcher, String os)
	{
		let reg = (CodeGenRegister)matcher.mObject;
		let name = scope String();
		if (reg != null)
			CodeGenTarget.AppendQualifiedName(name, reg.mDef);
		let type = matcher.mType;
		if ((reg != null) && (reg.mEnumValue > 255))
		{
			os.Append("OPC_EmitRegister2, ");
			let size = EmitType(type, os);
			os.AppendF($"TARGET_VAL({name}),\n");
			return size + 3;
		}
		int size = 2;
		if ((type == mInt32) || (type == mInt64))
			os.AppendF($"OPC_EmitRegisterI{mTypes.GetSize(type)}, ");
		else
		{
			os.Append("OPC_EmitRegister, ");
			size += EmitType(type, os);
		}
		if (reg != null)
			os.Append(name);
		else
			os.Append(mHasComments ? "0 /*zero_reg*/" : "0 ");
		os.Append(',');
		EndLine(scope $" // #{matcher.mResult}", os);
		return size;
	}

	void EmitPatternComment(PatternToMatch pattern, StringView start, int indent, String os)
	{
		os.Append(' ', cFullIndexWidth + indent);
		os.AppendF($"{start}Src: ");
		pattern.mSource.ToString(mTypes, os);
		os.AppendF($" - Complexity = {pattern.GetComplexity(mPatterns)}\n");
		os.Append(' ', cFullIndexWidth + indent);
		os.AppendF($"{start}Dst: ");
		pattern.mResult.ToString(mTypes, os);
		os.Append('\n');
	}

	int EmitNode(Matcher matcher, int indent, String os)
	{
		let isMorph = matcher.mKind == .MorphNodeTo;
		let instruction = (CodeGenInstruction)matcher.mObject;
		int size = 4;
		if (isMorph)
			size += EmitCoverage(matcher.mPattern, indent, os);
		if (instruction.mDef.GetBit("supportsDeactivationSymbol"))
		{
			os.Append("OPC_CaptureDeactivationSymbol,\n");
			os.Append(' ', cFullIndexWidth + indent);
			size++;
		}

		let types = matcher.mTypes;
		let flags = matcher.mFlags;
		// The most common flags have their own opcodes, if there are few results.
		StringView flagName = "";
		if ((types.Length < 3) && (matcher.mFixedOperandCount == -1))
		{
			if (flags == .HasChain)
				flagName = "Chain";
			else if (types.Length > 0)
			{
				if (flags == .None)
					flagName = "None";
				else if (isMorph && (flags == .HasInGlue))
					flagName = "GlueInput";
				else if (isMorph && (flags == .HasOutGlue))
					flagName = "GlueOutput";
			}
		}
		os.AppendF($"OPC_{matcher.mKind}");
		if (types.Length < 3)
			types.Length.ToString(os);
		os.AppendF($"{flagName}, TARGET_VAL({instruction.mNamespace}::{instruction.Name})");
		if (flagName.IsEmpty)
		{
			size++;
			os.Append(", 0");
			if (flags.HasFlag(.HasChain))
				os.Append("|OPFL_Chain");
			if (flags.HasFlag(.HasInGlue))
				os.Append("|OPFL_GlueInput");
			if (flags.HasFlag(.HasOutGlue))
				os.Append("|OPFL_GlueOutput");
			if (flags.HasFlag(.HasMemRefs))
				os.Append("|OPFL_MemRefs");
			if (matcher.mFixedOperandCount != -1)
				os.AppendF($"|OPFL_Variadic{matcher.mFixedOperandCount}");
		}
		os.Append(",\n");

		os.Append(' ', cFullIndexWidth + indent + 4);
		if (types.Length >= 3)
		{
			size++;
			os.AppendF($"{types.Length}{mHasComments ? "/*#VTs*/" : ""},");
		}
		for (let type in types)
		{
			os.Append(' ');
			size += EmitType(type, os);
		}
		os.AppendF($" {matcher.mSlots.Length}{mHasComments ? "/*#Ops*/" : ""},");
		for (let slot in matcher.mSlots)
		{
			os.Append(' ');
			size += EmitNumber((.)slot, os);
		}
		if (mHasComments && !isMorph && !types.IsEmpty)
		{
			os.Append(" // Results =");
			for (int i < types.Length)
				os.AppendF($" #{matcher.mResult + i}");
		}
		os.Append('\n');
		if (mHasComments && isMorph)
			EmitPatternComment(matcher.mPattern, "// ", indent, os);
		return size;
	}

	void EmitHistogram(String os)
	{
		if (!mHasComments)
			return;
		os.Append("  // Opcode Histogram:\n");
		for (int i < mCounts.Count)
		{
			let name = scope $"OPC_{(Matcher.Kind)i}";
			os.AppendF($"  // #{name}");
			os.Append(' ', 40 - name.Length);
			os.AppendF($" = {mCounts[i]}\n");
		}
		os.Append('\n');
	}

	// Functions

	static void BeginFunction(String os, StringView returnType, StringView declaration, bool isOverride = true)
	{
		os.AppendF($"#ifdef GET_DAGISEL_DECL\n{returnType} {declaration}{isOverride ? " override" : ""};\n");
		os.Append("#endif\n#if defined(GET_DAGISEL_BODY) || DAGISEL_INLINE\n");
		os.AppendF($"{returnType} DAGISEL_CLASS_COLONCOLON {declaration}\n");
		if (isOverride)
			os.Append("#if DAGISEL_INLINE\n  override\n#endif\n");
		os.Append("{\n");
	}

	static void EndFunction(String os) => os.Append("}\n#endif // GET_DAGISEL_BODY\n\n");

	void EmitPredicates(List<PredicateGroup> groups, StringView declaration, String os)
	{
		if (groups.IsEmpty)
			return;
		BeginFunction(os, "bool", declaration);
		os.Append("  switch (PredNo) {\n  default: llvm_unreachable(\"Invalid predicate in table?\");\n");
		for (let group in groups)
		{
			os.AppendF($"  case {@group.Index}: {{\n");
			for (let predicate in group.mPredicates)
			{
				os.Append("    // ");
				predicate.AppendName(os);
				os.Append('\n');
			}
			os.AppendF($"{group.mCode}\n  }}\n");
		}
		os.Append("  }\n");
		EndFunction(os);
	}

	void EmitComplexPatterns(String os)
	{
		if (mComplexPatterns.mItems.IsEmpty)
			return;
		BeginFunction(os, "bool", """
			CheckComplexPattern(SDNode *Root, SDNode *Parent,
			      SDValue N, unsigned PatternNo,
			      SmallVectorImpl<std::pair<SDValue, SDNode *>> &Result)
			""");
		os.Append("  unsigned NextRes = Result.size();\n  switch (PatternNo) {\n  default: llvm_unreachable(\"Invalid pattern # in table?\");\n");
		for (let entry in mComplexPatterns.mItems)
		{
			let pattern = entry.item;
			let count = pattern.mOperandCount + (pattern.mProperties.Has(.HasChain) ? 1 : 0);
			os.AppendF($"  case {@entry.Index}:\n");
			if (sInstrumentsCoverage)
				os.Append("  {\n");
			os.AppendF($"    Result.resize(NextRes+{count});\n");
			os.Append(sInstrumentsCoverage ? "    bool Succeeded = " : "  return ");
			os.AppendF($"{pattern.mSelectFunction}(");
			if (pattern.mWantsRoot)
				os.Append("Root, ");
			if (pattern.mWantsParent)
				os.Append("Parent, ");
			os.Append('N');
			for (int i < count)
				os.AppendF($", Result[NextRes+{i}].first");
			os.Append(");\n");
			if (sInstrumentsCoverage)
			{
				os.AppendF($"    if (Succeeded)\n       dbgs() << \"\\nCOMPLEX_PATTERN: {pattern.mSelectFunction}\\n\" ;\n");
				os.Append("    return Succeeded;\n    }\n");
			}
		}
		os.Append("  }\n");
		EndFunction(os);
	}

	void EmitTransforms(String os)
	{
		if (mTransforms.IsEmpty)
			return;
		BeginFunction(os, "SDValue", "RunSDNodeXForm(SDValue V, unsigned XFormNo)");
		os.Append("  switch (XFormNo) {\n  default: llvm_unreachable(\"Invalid xform # in table?\");\n");
		for (let transform in mTransforms)
		{
			os.AppendF($"  case {@transform.Index}: {{  ");
			EndLine(scope $"// {transform.Name}", os);
			let cls = mPatterns.GetNodeInfo(transform.GetDef("Opcode")).mClassName;
			if (cls == "SDNode")
				os.Append("    SDNode *N = V.getNode();\n");
			else
				os.AppendF($"    {cls} *N = cast<{cls}>(V.getNode());\n");
			os.AppendF($"{transform.GetString("XFormFunction")}\n  }}\n");
		}
		os.Append("  }\n");
		EndFunction(os);
	}

	void EmitFunctions(String os)
	{
		if (!mConditions.mItems.IsEmpty)
		{
			BeginFunction(os, "bool", "CheckPatternPredicate(unsigned PredNo) const");
			os.Append("  switch (PredNo) {\n  default: llvm_unreachable(\"Invalid predicate in table?\");\n");
			for (let entry in mConditions.mItems)
				os.AppendF($"  case {@entry.Index}: return {entry.item};\n");
			os.Append("  }\n");
			EndFunction(os);
		}
		EmitPredicates(mPredicates, "CheckNodePredicate(SDValue Op, unsigned PredNo) const", os);
		EmitPredicates(mPredicatesWithOperands, "CheckNodePredicateWithOperands(SDValue Op, unsigned PredNo, ArrayRef<SDValue> Operands) const", os);
		EmitComplexPatterns(os);
		EmitTransforms(os);
	}

	static void EmitCoverageTable(StringView declaration, StringView table, List<String> items, String os)
	{
		BeginFunction(os, "StringRef", declaration);
		os.AppendF($"static const char *{table}[] = {{\n");
		for (let item in items)
			os.AppendF($"\"{item}\",\n");
		os.AppendF($"\n}};\nreturn StringRef({table}[Index]);\n");
		EndFunction(os);
	}

	/// Writes everything for the patterns that a matcher finds, which is null if there are none.
	public static void Run(Matcher matcher, CodeGenDAGPatterns patterns, String os)
	{
		os.Append("""
			#if defined(GET_DAGISEL_DECL) && defined(GET_DAGISEL_BODY)
			#error GET_DAGISEL_DECL and GET_DAGISEL_BODY cannot be both defined, undef both for inline definitions
			#endif

			#ifdef GET_DAGISEL_BODY
			#define LOCAL_DAGISEL_STRINGIZE(X) LOCAL_DAGISEL_STRINGIZE_(X)
			#define LOCAL_DAGISEL_STRINGIZE_(X) #X
			static_assert(sizeof(LOCAL_DAGISEL_STRINGIZE(GET_DAGISEL_BODY)) > 1,
			   "GET_DAGISEL_BODY is empty: it should be defined with the class name");
			#undef LOCAL_DAGISEL_STRINGIZE_
			#undef LOCAL_DAGISEL_STRINGIZE
			#endif

			#if !defined(GET_DAGISEL_DECL) && !defined(GET_DAGISEL_BODY)
			#define DAGISEL_INLINE 1
			#else
			#define DAGISEL_INLINE 0
			#endif

			#if !DAGISEL_INLINE
			#define DAGISEL_CLASS_COLONCOLON GET_DAGISEL_BODY ::
			#else
			#define DAGISEL_CLASS_COLONCOLON
			#endif


			""");
		BeginFunction(os, "void", "SelectCode(SDNode *N)", false);
		let emitter = scope MatcherTableEmitter(matcher, patterns);
		// Positions behind the children are in comments and in the table, so the sizes have to be known first.
		emitter.Measure(matcher);
		emitter.mHasComments = !sOmitsComments;

		os.Append("""
			  // Some target values are emitted as 2 bytes, TARGET_VAL handles
			  // this. Coverage indexes are emitted as 4 bytes,
			  // COVERAGE_IDX_VAL handles this.
			  #define TARGET_VAL(X) X & 255, unsigned(X) >> 8
			  #define COVERAGE_IDX_VAL(X) X & 255, (unsigned(X) >> 8) & 255, (unsigned(X) >> 16) & 255, (unsigned(X) >> 24) & 255
			  static const uint8_t MatcherTable[] = {

			""");
		let size = emitter.EmitList(matcher, 1, 0, os);
		os.AppendF($"    0\n  }}; // Total Array size is {size + 1} bytes\n\n");
		emitter.EmitHistogram(os);
		os.Append("  #undef COVERAGE_IDX_VAL\n  #undef TARGET_VAL\n  SelectCodeCommon(N, MatcherTable, sizeof(MatcherTable));\n");
		EndFunction(os);

		emitter.EmitFunctions(os);
		if (sInstrumentsCoverage)
		{
			EmitCoverageTable("getPatternForIndex(unsigned Index)", "PATTERN_MATCH_TABLE", emitter.mCoveredPatterns, os);
			EmitCoverageTable("getIncludePathForIndex(unsigned Index)", "INCLUDE_PATH_TABLE", emitter.mCoveredPlaces, os);
		}
		os.Append('\n');
		for (let macro in StringView[?]("DAGISEL_INLINE", "DAGISEL_CLASS_COLONCOLON", "GET_DAGISEL_DECL", "GET_DAGISEL_BODY"))
			os.AppendF($"#ifdef {macro}\n#undef {macro}\n#endif\n");
	}
}
