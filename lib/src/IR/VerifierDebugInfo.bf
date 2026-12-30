// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/Verifier.cpp: debug info nodes and records
using System;
using System.Collections;

namespace BeefLLVM.IR;

extension Verifier
{
	/// What refers to each DIAssignID. Null until one is needed.
	Dictionary<MDNode, AssignUsers> mAssignUsers ~ if (_ != null) DeleteDictionaryAndValues!(_);

	class AssignUsers
	{
		public List<IRFunction> mInstructions = new .() ~ delete _;
		public List<IRFunction> mRecords = new .() ~ delete _;
		public bool mOtherUse;
	}

	// Fields

	static Metadata NodeField(MDNode node, StringView name) => node.GetField(name)?.mNode;

	/// The text of a field, or the given default when the field has its default value. Strings keep their escapes.
	static StringView TextField(MDNode node, StringView name, StringView defaultValue = "")
	{
		let text = node.GetField(name)?.mText;
		if (text == null)
			return defaultValue;
		return text.StartsWith('"') ? StringView(text, 1, text.Length - 2) : text;
	}

	static uint64 NumberField(MDNode node, StringView name) => uint64.Parse(TextField(node, name, "0")).GetValueOrDefault();

	static bool HasField(MDNode node, StringView name)
	{
		let field = node.GetField(name);
		return (field != null) && ((field.mNode != null) || (field.mText != null));
	}

	static bool HasFlag(MDNode node, StringView flag, StringView field = "flags")
	{
		for (var name in TextField(node, field).Split('|'))
		{
			if (name..Trim() == flag)
				return true;
		}
		return false;
	}

	// Classes

	static bool IsType(StringView kind)
	{
		switch (kind)
		{
		case "DIBasicType", "DIFixedPointType", "DIStringType", "DIDerivedType", "DISubrangeType", "DICompositeType", "DISubroutineType": return true;
		default: return false;
		}
	}

	static bool IsScope(StringView kind)
	{
		switch (kind)
		{
		case "DIFile", "DINamespace", "DICompileUnit", "DISubprogram", "DILexicalBlock", "DILexicalBlockFile", "DIModule", "DICommonBlock": return true;
		default: return IsType(kind);
		}
	}

	static bool IsDINode(StringView kind)
	{
		switch (kind)
		{
		case "GenericDINode", "DISubrange", "DIGenericSubrange", "DIEnumerator", "DITemplateTypeParameter", "DITemplateValueParameter",
			"DIGlobalVariable", "DILocalVariable", "DILabel", "DIObjCProperty", "DIImportedEntity":
			return true;
		default: return IsScope(kind);
		}
	}

	static bool IsTypeRef(Metadata metadata) => (metadata == null) || IsType(KindOf(metadata));
	static bool IsScopeRef(Metadata metadata) => (metadata == null) || IsScope(KindOf(metadata));
	static bool IsFileRef(Metadata metadata) => (metadata == null) || (KindOf(metadata) == "DIFile");
	static bool IsVariable(Metadata metadata) => (KindOf(metadata) == "DILocalVariable") || (KindOf(metadata) == "DIGlobalVariable");

	static bool IsLocalScope(Metadata metadata)
	{
		let kind = KindOf(metadata);
		return (kind == "DISubprogram") || (kind == "DILexicalBlock") || (kind == "DILexicalBlockFile");
	}

	static bool IsDefinition(MDNode subprogram) => HasFlag(subprogram, "DISPFlagDefinition", "spFlags");

	/// The subprogram around a local scope, or null when the chain of scopes is broken.
	static MDNode GetScopeSubprogram(Metadata scopeNode)
	{
		var current = scopeNode;
		let visited = scope HashSet<Metadata>();
		while ((current != null) && visited.Add(current))
		{
			if (KindOf(current) == "DISubprogram")
				return (MDNode)current;
			if (!IsLocalScope(current))
				return null;
			current = NodeField((MDNode)current, "scope");
		}
		return null;
	}

	/// The scope at the outermost place that a location was inlined into.
	static MDNode GetInlinedAtScope(MDNode location)
	{
		var current = location;
		let visited = scope HashSet<Metadata>();
		while (visited.Add(current) && (KindOf(NodeField(current, "inlinedAt")) == "DILocation"))
			current = (MDNode)NodeField(current, "inlinedAt");
		return NodeField(current, "scope") as MDNode;
	}

	/// The size of a variable's type in bits, or null when unknown.
	static uint64? GetVariableSize(MDNode variable)
	{
		var type = NodeField(variable, "type") as MDNode;
		let visited = scope HashSet<Metadata>();
		while ((type != null) && visited.Add(type))
		{
			let field = type.GetField("size");
			if (let number = GetConstantInt(field?.mNode))
				return number.ZExtValue;
			if ((field != null) && (field.mText != null) && (NumberField(type, "size") != 0))
				return NumberField(type, "size");
			if (KindOf(type) != "DIDerivedType")
				return null;
			type = NodeField(type, "baseType") as MDNode;
		}
		return null;
	}

	// Expressions. A valid one is stored with the names of its operations, any other as plain numbers.

	static bool IsValidExpression(MDNode expression)
	{
		let text = TextField(expression, "");
		return text.IsEmpty || text.StartsWith("DW_OP");
	}

	static bool GetFragment(MDNode expression, out uint64 offset, out uint64 size)
	{
		offset = 0;
		size = 0;
		let text = TextField(expression, "");
		const StringView cName = "DW_OP_LLVM_fragment, ";
		let start = text.IndexOf(cName);
		if (start < 0)
			return false;
		var parts = text.Substring(start + cName.Length).Split(',');
		offset = uint64.Parse(parts.GetNext().Value..Trim());
		size = uint64.Parse(parts.GetNext().Value..Trim());
		return true;
	}

	static bool IsEntryValue(MDNode expression)
	{
		let text = TextField(expression, "");
		return text.StartsWith("DW_OP_LLVM_entry_value") || text.StartsWith("DW_OP_LLVM_arg, 0, DW_OP_LLVM_entry_value");
	}

	void VerifyFragment(MDNode variable, uint64 offset, uint64 size)
	{
		let variableSize = GetVariableSize(variable);
		if (variableSize == null)
			return;
		CheckDI!(size + offset <= variableSize.Value, "fragment is larger than or outside of variable");
		CheckDI!(size != variableSize.Value, "fragment covers entire variable");
	}

	// Nodes

	/// Whether a field is missing, a constant, or one of the kinds of nodes that describe a value found at run time.
	static bool IsBound(MDNode node, StringView name, bool allowMember = false, bool allowConstant = true)
	{
		let field = node.GetField(name);
		if (field == null)
			return true;
		if (field.mNode == null)
			return allowConstant || (field.mText == null);
		let kind = KindOf(field.mNode);
		return (allowConstant && IsConstantMetadata(field.mNode)) || IsVariable(field.mNode) || (kind == "DIExpression") ||
			(allowMember && (kind == "DIDerivedType"));
	}

	static bool IsConstantSize(MDNode node) => (NodeField(node, "size") == null) || IsConstantMetadata(NodeField(node, "size"));

	static bool HasConflictingReferences(MDNode node) => (HasFlag(node, "DIFlagLValueReference") && HasFlag(node, "DIFlagRValueReference")) ||
		(HasFlag(node, "DIFlagTypePassByValue") && HasFlag(node, "DIFlagTypePassByReference"));

	static bool IsOneOf(StringView text, params Span<StringView> choices)
	{
		for (let choice in choices)
		{
			if (text == choice)
				return true;
		}
		return false;
	}

	void VisitDINode(MDNode node)
	{
		switch (node.mKind.mName)
		{
		case "DILocation":
			CheckDI!(IsLocalScope(NodeField(node, "scope")), "location requires a valid scope");
			CheckDI!((NodeField(node, "inlinedAt") == null) || (KindOf(NodeField(node, "inlinedAt")) == "DILocation"), "inlined-at should be a location");
			CheckDI!((KindOf(NodeField(node, "scope")) != "DISubprogram") || IsDefinition((MDNode)NodeField(node, "scope")), "scope points into the type hierarchy");
			if (NumberField(node, "atomGroup") != 0)
				CheckDI!((GetScopeSubprogram(NodeField(node, "scope")) == null) ||
					(TextField(GetScopeSubprogram(NodeField(node, "scope")), "keyInstructions") == "true"),
					"DbgLoc uses atomGroup but DISubprogram doesn't have Key Instructions enabled");
		case "GenericDINode": CheckDI!(TextField(node, "tag", "0") != "0", "invalid tag");
		case "DISubrangeType":
			CheckDI!(IsTypeRef(NodeField(node, "baseType")), "BaseType must be a type");
			CheckDI!(IsBound(node, "lowerBound", true), "LowerBound must be signed constant or DIVariable or DIExpression or DIDerivedType");
			CheckDI!(IsBound(node, "upperBound", true), "UpperBound must be signed constant or DIVariable or DIExpression or DIDerivedType");
			CheckDI!(IsBound(node, "stride"), "Stride must be signed constant or DIVariable or DIExpression");
			CheckDI!(IsBound(node, "bias"), "Bias must be signed constant or DIVariable or DIExpression");
			CheckDI!(IsConstantSize(node), "SizeInBits must be a constant");
		case "DISubrange":
			CheckDI!(!HasField(node, "count") || !HasField(node, "upperBound"), "Subrange can have any one of count or upperBound");
			CheckDI!(IsBound(node, "count"), "Count must be signed constant or DIVariable or DIExpression");
			if (HasField(node, "count"))
			{
				let number = GetConstantInt(NodeField(node, "count"));
				let count = (number != null) ? number.SExtValue : int64.Parse(TextField(node, "count", "0")).GetValueOrDefault();
				CheckDI!(count >= -1, "invalid subrange count");
			}
			CheckDI!(IsBound(node, "lowerBound"), "LowerBound must be signed constant or DIVariable or DIExpression");
			CheckDI!(IsBound(node, "upperBound"), "UpperBound must be signed constant or DIVariable or DIExpression");
			CheckDI!(IsBound(node, "stride"), "Stride must be signed constant or DIVariable or DIExpression");
		case "DIGenericSubrange": VisitGenericSubrange(node);
		case "DIBasicType":
			CheckDI!(IsOneOf(TextField(node, "tag", "DW_TAG_base_type"), "DW_TAG_base_type", "DW_TAG_unspecified_type", "DW_TAG_string_type"), "invalid tag");
			CheckDI!(IsConstantSize(node), "SizeInBits must be a constant");
		case "DIFixedPointType":
			CheckDI!(IsConstantSize(node), "SizeInBits must be a constant");
			CheckDI!(TextField(node, "tag", "DW_TAG_base_type") == "DW_TAG_base_type", "invalid tag");
			CheckDI!(IsOneOf(TextField(node, "encoding"), "DW_ATE_signed_fixed", "DW_ATE_unsigned_fixed"), "invalid encoding");
			let isRational = TextField(node, "kind") == "Rational";
			CheckDI!(!isRational || (TextField(node, "factor", "0") == "0"), "factor should be 0 for rationals");
			CheckDI!(isRational || ((TextField(node, "numerator", "0") == "0") && (TextField(node, "denominator", "0") == "0")),
				"numerator and denominator should be 0 for non-rationals");
		case "DIStringType":
			CheckDI!(TextField(node, "tag", "DW_TAG_string_type") == "DW_TAG_string_type", "invalid tag");
		case "DIDerivedType": VisitDerivedType(node);
		case "DICompositeType": VisitCompositeType(node);
		case "DISubroutineType":
			if (let types = NodeField(node, "types"))
			{
				CheckDI!(GetTuple(types) != null, "invalid composite elements");
				for (let type in ((MDNode)types).mOperands)
					CheckDI!(IsTypeRef(type), "invalid subroutine type ref");
			}
			CheckDI!(!HasConflictingReferences(node), "invalid reference flags");
		case "DIFile":
			let checksum = TextField(node, "checksum");
			if (HasField(node, "checksumkind"))
			{
				let kind = TextField(node, "checksumkind");
				CheckDI!(checksum.Length == ((kind == "CSK_MD5") ? 32 : (kind == "CSK_SHA1") ? 40 : 64), "invalid checksum length");
				for (let c in checksum.RawChars)
					CheckDI!(c.IsDigit || ((c >= 'a') && (c <= 'f')) || ((c >= 'A') && (c <= 'F')), "invalid checksum");
			}
		case "DICompileUnit": VisitCompileUnit(node);
		case "DISubprogram": VisitSubprogram(node);
		case "DILexicalBlock", "DILexicalBlockFile":
			let scopeNode = NodeField(node, "scope");
			CheckDI!(IsLocalScope(scopeNode), "invalid local scope");
			CheckDI!((KindOf(scopeNode) != "DISubprogram") || IsDefinition((MDNode)scopeNode), "scope points into the type hierarchy");
			CheckDI!((node.mKind.mName == "DILexicalBlockFile") || (NumberField(node, "line") != 0) || (NumberField(node, "column") == 0),
				"cannot have column info without line info");
		case "DICommonBlock":
			CheckDI!(IsScopeRef(NodeField(node, "scope")), "invalid scope ref");
			CheckDI!((NodeField(node, "declaration") == null) || (KindOf(NodeField(node, "declaration")) == "DIGlobalVariable"), "invalid declaration");
		case "DINamespace": CheckDI!(IsScopeRef(NodeField(node, "scope")), "invalid scope ref");
		case "DIMacro":
			CheckDI!(IsOneOf(TextField(node, "type"), "DW_MACINFO_define", "DW_MACINFO_undef"), "invalid macinfo type");
			CheckDI!(!TextField(node, "name").IsEmpty, "anonymous macro");
		case "DIMacroFile":
			CheckDI!(TextField(node, "type", "DW_MACINFO_start_file") == "DW_MACINFO_start_file", "invalid macinfo type");
			CheckDI!(IsFileRef(NodeField(node, "file")), "invalid file");
			VisitNodeList(node, "nodes", "invalid macro list", "invalid macro ref", scope (entry) => IsOneOf(KindOf(entry), "DIMacro", "DIMacroFile"));
		case "DIModule": CheckDI!(!TextField(node, "name").IsEmpty, "anonymous module");
		case "DITemplateTypeParameter": CheckDI!(IsTypeRef(NodeField(node, "type")), "invalid type ref");
		case "DITemplateValueParameter":
			CheckDI!(IsTypeRef(NodeField(node, "type")), "invalid type ref");
			CheckDI!(IsOneOf(TextField(node, "tag", "DW_TAG_template_value_parameter"), "DW_TAG_template_value_parameter",
				"DW_TAG_GNU_template_template_param", "DW_TAG_GNU_template_parameter_pack"), "invalid tag");
		case "DIGlobalVariable": VisitGlobalVariableNode(node);
		case "DILocalVariable":
			CheckDI!(IsScopeRef(NodeField(node, "scope")), "invalid scope");
			CheckDI!(IsFileRef(NodeField(node, "file")), "invalid file");
			CheckDI!(IsTypeRef(NodeField(node, "type")), "invalid type ref");
			CheckDI!(IsLocalScope(NodeField(node, "scope")), "local variable requires a valid scope");
			CheckDI!(KindOf(NodeField(node, "type")) != "DISubroutineType", "invalid type");
		case "DIAssignID": CheckDI!(node.mDistinct, "DIAssignID must be distinct");
		case "DILabel":
			CheckDI!(IsScopeRef(NodeField(node, "scope")), "invalid scope");
			CheckDI!(IsFileRef(NodeField(node, "file")), "invalid file");
			CheckDI!(IsLocalScope(NodeField(node, "scope")), "label requires a valid scope");
		case "DIExpression": CheckDI!(IsValidExpression(node), "invalid expression");
		case "DIGlobalVariableExpression":
			let variable = NodeField(node, "var") as MDNode;
			CheckDI!(variable != null, "missing variable");
			VisitGlobalVariableNode(variable);
			if (let expression = NodeField(node, "expr") as MDNode)
			{
				if (!IsValidExpression(expression))
					FailDebugInfo("invalid expression");
				else if (GetFragment(expression, let offset, let size))
					VerifyFragment(variable, offset, size);
			}
		case "DIObjCProperty":
			CheckDI!(IsTypeRef(NodeField(node, "type")), "invalid type ref");
			CheckDI!(IsFileRef(NodeField(node, "file")), "invalid file");
		case "DIImportedEntity":
			CheckDI!(IsOneOf(TextField(node, "tag"), "DW_TAG_imported_module", "DW_TAG_imported_declaration"), "invalid tag");
			CheckDI!(IsScopeRef(NodeField(node, "scope")), "invalid scope for imported entity");
			let entity = NodeField(node, "entity");
			CheckDI!((entity == null) || IsDINode(KindOf(entity)), "invalid imported entity");
		case "DIEnumerator":
		default: Runtime.FatalError(scope $"the verifier does not know {node.mKind.mName}");
		}
	}

	void VisitGenericSubrange(MDNode node)
	{
		CheckDI!(!HasField(node, "count") || !HasField(node, "upperBound"), "GenericSubrange can have any one of count or upperBound");
		// A number stands for a constant expression here.
		CheckDI!(IsBound(node, "count"), "Count must be signed constant or DIVariable or DIExpression");
		CheckDI!(HasField(node, "lowerBound"), "GenericSubrange must contain lowerBound");
		CheckDI!(IsBound(node, "lowerBound"), "LowerBound must be signed constant or DIVariable or DIExpression");
		CheckDI!(IsBound(node, "upperBound"), "UpperBound must be signed constant or DIVariable or DIExpression");
		CheckDI!(HasField(node, "stride"), "GenericSubrange must contain stride");
		CheckDI!(IsBound(node, "stride"), "Stride must be signed constant or DIVariable or DIExpression");
	}

	void VisitDerivedType(MDNode node)
	{
		CheckDI!(IsFileRef(NodeField(node, "file")), "invalid file");
		let tag = TextField(node, "tag");
		CheckDI!(IsOneOf(tag, "DW_TAG_typedef", "DW_TAG_pointer_type", "DW_TAG_ptr_to_member_type", "DW_TAG_reference_type", "DW_TAG_rvalue_reference_type",
			"DW_TAG_const_type", "DW_TAG_immutable_type", "DW_TAG_volatile_type", "DW_TAG_restrict_type", "DW_TAG_atomic_type", "DW_TAG_LLVM_ptrauth_type",
			"DW_TAG_member", "DW_TAG_inheritance", "DW_TAG_friend", "DW_TAG_set_type", "DW_TAG_template_alias") ||
			((tag == "DW_TAG_variable") && HasFlag(node, "DIFlagStaticMember")), "invalid tag");
		let extra = NodeField(node, "extraData");
		switch (tag)
		{
		case "DW_TAG_ptr_to_member_type": CheckDI!(IsTypeRef(extra), "invalid pointer to member type");
		case "DW_TAG_template_alias": CheckDI!((extra == null) || (GetTuple(extra) != null), "invalid template parameters");
		case "DW_TAG_inheritance", "DW_TAG_member", "DW_TAG_variable":
			let tuple = GetTuple(extra);
			CheckDI!((extra == null) || IsConstantMetadata(extra) || (extra is MDString) || (KindOf(extra) == "DIObjCProperty") ||
				((tuple != null) && (tuple.mOperands.Count == 1) && IsConstantMetadata(tuple.mOperands[0])),
				"extraData must be ConstantAsMetadata, MDString, DIObjCProperty, or MDTuple with single ConstantAsMetadata operand");
		default:
		}
		let baseType = NodeField(node, "baseType") as MDNode;
		if ((tag == "DW_TAG_set_type") && (NodeField(node, "baseType") != null))
		{
			let kind = KindOf(baseType);
			CheckDI!(((kind == "DICompositeType") && (TextField(baseType, "tag") == "DW_TAG_enumeration_type")) || (kind == "DISubrangeType") ||
				(((kind == "DIBasicType") || (kind == "DIFixedPointType")) && IsOneOf(TextField(baseType, "encoding"), "DW_ATE_unsigned", "DW_ATE_signed",
				"DW_ATE_unsigned_char", "DW_ATE_signed_char", "DW_ATE_boolean")), "invalid set base type");
		}
		CheckDI!(IsScopeRef(NodeField(node, "scope")), "invalid scope");
		CheckDI!(IsTypeRef(NodeField(node, "baseType")), "invalid base type");
		CheckDI!((NumberField(node, "dwarfAddressSpace") == 0) || !HasField(node, "dwarfAddressSpace") ||
			IsOneOf(tag, "DW_TAG_pointer_type", "DW_TAG_reference_type", "DW_TAG_rvalue_reference_type"),
			"DWARF address space only applies to pointer or reference types");
		CheckDI!(IsBound(node, "size"), "SizeInBits must be a constant or DIVariable or DIExpression");
	}

	void VisitTemplateParameters(MDNode node) => VisitNodeList(node, "templateParams", "invalid template params", "invalid template parameter",
		scope (entry) => IsOneOf(KindOf(entry), "DITemplateTypeParameter", "DITemplateValueParameter"));

	/// Checks a field that holds a tuple whose entries all satisfy a condition.
	void VisitNodeList(MDNode node, StringView name, StringView listMessage, StringView entryMessage, delegate bool(Metadata) isValid)
	{
		let list = NodeField(node, name);
		if (list == null)
			return;
		CheckDI!(GetTuple(list) != null, listMessage);
		for (let entry in ((MDNode)list).mOperands)
			CheckDI!(isValid(entry), entryMessage);
	}

	void VisitCompositeType(MDNode node)
	{
		CheckDI!(IsFileRef(NodeField(node, "file")), "invalid file");
		let tag = TextField(node, "tag");
		CheckDI!(IsOneOf(tag, "DW_TAG_array_type", "DW_TAG_structure_type", "DW_TAG_union_type", "DW_TAG_enumeration_type", "DW_TAG_class_type",
			"DW_TAG_variant_part", "DW_TAG_variant", "DW_TAG_namelist"), "invalid tag");
		CheckDI!(IsScopeRef(NodeField(node, "scope")), "invalid scope");
		CheckDI!(IsTypeRef(NodeField(node, "baseType")), "invalid base type");
		let elements = NodeField(node, "elements");
		CheckDI!((elements == null) || (GetTuple(elements) != null), "invalid composite elements");
		CheckDI!(IsTypeRef(NodeField(node, "vtableHolder")), "invalid vtable holder");
		CheckDI!(!HasConflictingReferences(node), "invalid reference flags");
		CheckDI!(!HasFlag(node, "DIFlagReservedBit4"), "DIBlockByRefStruct on DICompositeType is no longer supported");
		if (elements != null)
		{
			for (let element in ((MDNode)elements).mOperands)
				CheckDI!(element != null, "DISubprogram contains null entry in `elements` field");
		}
		if (HasFlag(node, "DIFlagVector"))
			CheckDI!((elements != null) && (((MDNode)elements).mOperands.Count == 1) &&
				IsOneOf(KindOf(((MDNode)elements).mOperands[0]), "DISubrange", "DISubrangeType"), "invalid vector, expected one element of type subrange");
		VisitTemplateParameters(node);
		CheckDI!((NodeField(node, "discriminator") == null) || ((KindOf(NodeField(node, "discriminator")) == "DIDerivedType") && (tag == "DW_TAG_variant_part")),
			"discriminator can only appear on variant part");
		let isArray = tag == "DW_TAG_array_type";
		CheckDI!(isArray || !HasField(node, "dataLocation"), "dataLocation can only appear in array type");
		CheckDI!(isArray || !HasField(node, "associated"), "associated can only appear in array type");
		CheckDI!(isArray || !HasField(node, "allocated"), "allocated can only appear in array type");
		CheckDI!(isArray || !HasField(node, "rank"), "rank can only appear in array type");
		CheckDI!(!isArray || (NodeField(node, "baseType") != null), "array types must have a base type");
		CheckDI!(IsBound(node, "size"), "SizeInBits must be a constant or DIVariable or DIExpression");
	}

	void VisitCompileUnit(MDNode node)
	{
		CheckDI!(node.mDistinct, "compile units must be distinct");
		let file = NodeField(node, "file") as MDNode;
		CheckDI!(KindOf(file) == "DIFile", "invalid file");
		CheckDI!(!TextField(file, "filename").IsEmpty, "invalid filename");
		VisitNodeList(node, "enums", "invalid enum list", "invalid enum type",
			scope (entry) => (KindOf(entry) == "DICompositeType") && (TextField((MDNode)entry, "tag") == "DW_TAG_enumeration_type"));
		VisitNodeList(node, "retainedTypes", "invalid retained type list", "invalid retained type",
			scope (entry) => IsType(KindOf(entry)) || ((KindOf(entry) == "DISubprogram") && !IsDefinition((MDNode)entry)));
		VisitNodeList(node, "globals", "invalid global variable list", "invalid global variable ref",
			scope (entry) => KindOf(entry) == "DIGlobalVariableExpression");
		VisitNodeList(node, "imports", "invalid imported entity list", "invalid imported entity ref", scope (entry) => KindOf(entry) == "DIImportedEntity");
		VisitNodeList(node, "macros", "invalid macro list", "invalid macro ref", scope (entry) => IsOneOf(KindOf(entry), "DIMacro", "DIMacroFile"));
	}

	void VisitSubprogram(MDNode node)
	{
		let scopeNode = NodeField(node, "scope");
		CheckDI!(IsScopeRef(scopeNode), "invalid scope");
		if (NodeField(node, "file") != null)
			CheckDI!(IsFileRef(NodeField(node, "file")), "invalid file");
		else
			CheckDI!(NumberField(node, "line") == 0, "line specified with no file");
		CheckDI!((NodeField(node, "type") == null) || (KindOf(NodeField(node, "type")) == "DISubroutineType"), "invalid subroutine type");
		CheckDI!(IsTypeRef(NodeField(node, "containingType")), "invalid containing type");
		VisitTemplateParameters(node);
		let declaration = NodeField(node, "declaration");
		CheckDI!((declaration == null) || ((KindOf(declaration) == "DISubprogram") && !IsDefinition((MDNode)declaration)), "invalid subprogram declaration");
		if (let retained = NodeField(node, "retainedNodes"))
		{
			CheckDI!(GetTuple(retained) != null, "invalid retained nodes list");
			for (let entry in ((MDNode)retained).mOperands)
			{
				CheckDI!(entry != null, "nullptr in retained nodes");
				CheckDI!(IsOneOf(KindOf(entry), "DILocalVariable", "DILabel", "DIImportedEntity"),
					"invalid retained nodes, expected DILocalVariable, DILabel or DIImportedEntity");
				let entryScope = NodeField((MDNode)entry, "scope");
				CheckDI!(IsLocalScope(entryScope), "invalid retained nodes, retained node is not local");
				CheckDI!(GetScopeSubprogram(entryScope) == node, "invalid retained nodes, retained node does not belong to subprogram");
			}
		}
		CheckDI!(!HasConflictingReferences(node), "invalid reference flags");
		let unit = NodeField(node, "unit");
		if (IsDefinition(node))
		{
			CheckDI!(node.mDistinct, "subprogram definitions must be distinct");
			CheckDI!(unit != null, "subprogram definitions must have a compile unit");
			CheckDI!(KindOf(unit) == "DICompileUnit", "invalid unit type");
			// Types with the same identifier are merged, as in the LLVM tools that read textual IR.
			if ((KindOf(scopeNode) == "DICompositeType") && HasField((MDNode)scopeNode, "identifier"))
				CheckDI!(declaration != null, "definition subprograms cannot be nested within DICompositeType when enabling ODR");
		}
		else
		{
			CheckDI!(unit == null, "subprogram declarations must not have a compile unit");
			CheckDI!(declaration == null, "subprogram declaration must not have a declaration field");
		}
		VisitNodeList(node, "thrownTypes", "invalid thrown types list", "invalid thrown type", scope (entry) => IsType(KindOf(entry)));
		CheckDI!(!HasFlag(node, "DIFlagAllCallsDescribed") || IsDefinition(node), "DIFlagAllCallsDescribed must be attached to a definition");
	}

	void VisitGlobalVariableNode(MDNode node)
	{
		CheckDI!(IsScopeRef(NodeField(node, "scope")), "invalid scope");
		CheckDI!(IsFileRef(NodeField(node, "file")), "invalid file");
		CheckDI!(IsTypeRef(NodeField(node, "type")), "invalid type ref");
		CheckDI!((TextField(node, "isDefinition", "true") != "true") || (NodeField(node, "type") != null), "missing global variable type");
		CheckDI!((NodeField(node, "declaration") == null) || (KindOf(NodeField(node, "declaration")) == "DIDerivedType"),
			"invalid static data member declaration");
	}

	// Records

	void VisitDebugRecords(Instruction inst)
	{
		if ((inst.mDbgRecords == null) || inst.mDbgRecords.IsEmpty)
			return;
		CheckDI!(inst.mOpcode != .PHI, "PHI Node must not have any attached DbgRecords", inst);
		for (let record in inst.mDbgRecords)
		{
			if (KindOf(record.mArgs.Back) == "DILocation")
				VisitNode((MDNode)record.mArgs.Back, true);
			if (record.mKind == "label")
			{
				VisitLabelRecord(record);
				continue;
			}
			VisitVariableRecord(record, inst.Func);
			let variable = record.mArgs[1] as MDNode;
			let expression = record.mArgs[2] as MDNode;
			if ((KindOf(expression) != "DIExpression") || !IsValidExpression(expression))
				continue;
			// Compilers describe members of anonymous unions as artificial variables, which may be smaller than what they share.
			if ((KindOf(variable) == "DILocalVariable") && !HasFlag(variable, "DIFlagArtificial") && GetFragment(expression, let offset, let size))
				VerifyFragment(variable, offset, size);
			VerifyNoEntryValue(record, expression);
		}
	}

	void VerifyNoEntryValue(DbgRecord record, MDNode expression)
	{
		if (let location = record.mArgs[0] as ValueAsMetadata)
		{
			let value = location.Value;
			if ((value is UndefValue) || (value is PoisonValue))
				return;
			let argument = value as Argument;
			if ((argument != null) && argument.mFunc.mAttributes.HasParam(argument.mIndex, .SwiftAsync))
				return;
		}
		CheckDI!(!IsEntryValue(expression), "Entry values are only allowed in MIR unless they target a swiftasync Argument");
	}

	void VisitLabelRecord(DbgRecord record)
	{
		let label = record.mArgs[0] as MDNode;
		CheckDI!(KindOf(label) == "DILabel", "invalid #dbg_label intrinsic variable");
		let location = record.mArgs.Back as MDNode;
		if ((location != null) && (KindOf(location) != "DILocation"))
			return;
		CheckDI!(location != null, "#dbg_label record requires a !dbg attachment");
		let labelSubprogram = GetScopeSubprogram(NodeField(label, "scope"));
		let subprogram = GetScopeSubprogram(NodeField(location, "scope"));
		CheckDI!((labelSubprogram == null) || (subprogram == null) || (labelSubprogram == subprogram),
			"mismatched subprogram between #dbg_label label and !dbg attachment");
	}

	static bool IsEmptyNode(Metadata metadata)
	{
		let node = metadata as MDNode;
		return (node != null) && node.mOperands.IsEmpty && (node.mFields == null);
	}

	void VisitVariableRecord(DbgRecord record, IRFunction func)
	{
		let location = record.mArgs[0];
		CheckDI!((location is ValueAsMetadata) || (location is DIArgList) || IsEmptyNode(location), "invalid #dbg record address/value");
		if (let value = location as ValueAsMetadata)
		{
			VisitValueAsMetadata(value, func);
			let type = value.Value.mType;
			CheckDI!((record.mKind != "declare") || type.IsPointer || type.IsInteger, "location of #dbg_declare must be a pointer or int");
		}
		else if (let list = location as DIArgList)
		{
			for (let value in list.mArgs)
				VisitValueAsMetadata(value, func);
		}
		let variable = record.mArgs[1] as MDNode;
		CheckDI!(KindOf(variable) == "DILocalVariable", "invalid #dbg record variable");
		VisitNode(variable, false);
		CheckDI!(KindOf(record.mArgs[2]) == "DIExpression", "invalid #dbg record expression");
		VisitNode((MDNode)record.mArgs[2], false);
		if (record.mKind == "assign")
		{
			let id = record.mArgs[3] as MDNode;
			CheckDI!(KindOf(id) == "DIAssignID", "invalid #dbg_assign DIAssignID");
			VisitNode(id, false);
			let address = record.mArgs[4];
			CheckDI!((address is ValueAsMetadata) || IsEmptyNode(address), "invalid #dbg_assign address");
			if (let value = address as ValueAsMetadata)
				VisitValueAsMetadata(value, func);
			CheckDI!(KindOf(record.mArgs[5]) == "DIExpression", "invalid #dbg_assign address expression");
			VisitNode((MDNode)record.mArgs[5], false);
			if (let users = GetAssignUsers(id))
			{
				for (let owner in users.mInstructions)
					CheckDI!(owner == func, "inst not in same function as #dbg_assign");
			}
		}
		CheckDI!(IsTypeRef(NodeField(variable, "type")), "invalid type ref");
		let place = record.mArgs.Back as MDNode;
		CheckDI!(KindOf(place) == "DILocation", "invalid #dbg record DILocation");
		let variableSubprogram = GetScopeSubprogram(NodeField(variable, "scope"));
		let subprogram = GetScopeSubprogram(NodeField(place, "scope"));
		if ((variableSubprogram == null) || (subprogram == null))
			return;
		CheckDI!(variableSubprogram == subprogram, "mismatched subprogram between #dbg record variable and DILocation");
		let number = (int)NumberField(variable, "arg");
		if (!mHasDebugInfo || (NodeField(place, "inlinedAt") != null) || (number == 0))
			return;
		while (mDebugArguments.Count < number)
			mDebugArguments.Add(null);
		let previous = mDebugArguments[number - 1];
		mDebugArguments[number - 1] = variable;
		CheckDI!((previous == null) || (previous == variable), "conflicting debug info for argument");
	}

	// Assignment tracking

	AssignUsers GetAssignUsers(MDNode id)
	{
		if (mAssignUsers == null)
		{
			mAssignUsers = new .();
			AssignUsers Entry(MDNode node)
			{
				if (!mAssignUsers.TryGetValue(node, var users))
				{
					users = new .();
					mAssignUsers[node] = users;
				}
				return users;
			}
			for (let func in mModule.mFunctions)
			{
				for (let block in func.Blocks)
				{
					for (let inst in block.Instructions)
					{
						if (let node = inst.GetMetadata((.)MDKind.DIAssignID))
							Entry(node).mInstructions.Add(func);
						if (inst.mDbgRecords != null)
						{
							for (let record in inst.mDbgRecords)
							{
								if ((record.mKind == "assign") && (KindOf(record.mArgs[3]) == "DIAssignID"))
									Entry((MDNode)record.mArgs[3]).mRecords.Add(func);
							}
						}
						if (let call = inst as CallBase)
						{
							for (int i < call.mNumArgs)
							{
								let argument = call.GetOperand(i) as MetadataAsValue;
								if ((argument != null) && (KindOf(argument.mMetadata) == "DIAssignID"))
									Entry((MDNode)argument.mMetadata).mOtherUse = true;
							}
						}
					}
				}
			}
		}
		return mAssignUsers.TryGetValue(id, let users) ? users : null;
	}

	void VisitAssignID(Instruction inst, MDNode id)
	{
		let call = inst as CallBase;
		CheckDI!((inst.mOpcode == .Alloca) || (inst.mOpcode == .Store) || ((call != null) && !call.IntrinsicName.IsEmpty),
			"!DIAssignID attached to unexpected instruction kind", inst);
		let users = GetAssignUsers(id);
		CheckDI!(!users.mOtherUse, "!DIAssignID should only be used by llvm.dbg.assign intrinsics", inst);
		for (let owner in users.mRecords)
			CheckDI!(owner == inst.Func, "DVRAssign not in same function as inst", inst);
	}
}
