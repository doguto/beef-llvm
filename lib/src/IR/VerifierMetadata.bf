// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/Verifier.cpp: metadata attached to instructions and functions, and TBAA
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

extension Verifier
{
	enum RangeKind
	{
		Range,
		AbsoluteSymbol,
		NoaliasAddrspace
	}

	/// TBAA nodes that were checked as struct types: null if invalid, else the width of their offsets.
	Dictionary<MDNode, int?> mTBAABases = new .() ~ delete _;
	Dictionary<MDNode, bool> mTBAAScalars = new .() ~ delete _;

	static StringView StringOf(Metadata metadata) => (metadata is MDString) ? ((MDString)metadata).mString : "";

	// Ranges

	/// Whether a range that may wrap around contains a value. Equal bounds mean the full set.
	static bool RangeContains(APInt low, APInt high, APInt value)
	{
		if (low == high)
			return true;
		return low.ULt(high) ? (low.ULe(value) && value.ULt(high)) : (low.ULe(value) || value.ULt(high));
	}

	static bool Overlap(APInt low, APInt high, APInt otherLow, APInt otherHigh) =>
		RangeContains(low, high, otherLow) || RangeContains(otherLow, otherHigh, low);

	void VerifyRangeLike(MDNode range, IRType type, RangeKind kind, Value subject)
	{
		let operands = range.mOperands;
		Check!(operands.Count % 2 == 0, "Unfinished range!");
		Check!(operands.Count >= 2, "It should have at least one range!");
		APInt lastLow = default, lastHigh = default;
		for (int i = 0; i < operands.Count; i += 2)
		{
			let lowValue = GetConstantInt(operands[i]);
			Check!(lowValue != null, "The lower limit must be an integer!");
			let highValue = GetConstantInt(operands[i + 1]);
			Check!(highValue != null, "The upper limit must be an integer!");
			Check!(lowValue.mType == highValue.mType, "Range pair types must match!", subject);
			if (kind == .NoaliasAddrspace)
				Check!(highValue.mType.IsIntegerOf(32), "noalias.addrspace type must be i32!", subject);
			else
				Check!(highValue.mType == type.ScalarType, "Range types must match instruction type!", subject);
			let low = lowValue.mValue, high = highValue.mValue;
			Check!((low != high) || low.IsAllOnes || low.IsZero, "The upper and lower limits cannot be the same value", subject);
			Check!((low != high) || (low.IsAllOnes && (kind == .AbsoluteSymbol)), "Range must not be empty!");
			if (i != 0)
			{
				Check!(!Overlap(low, high, lastLow, lastHigh), "Intervals are overlapping");
				Check!(low.SGt(lastLow), "Intervals are not in order");
				Check!((high != lastLow) && (low != lastHigh), "Intervals are contiguous");
			}
			lastLow = low;
			lastHigh = high;
		}
		if (operands.Count > 4)
		{
			let low = GetConstantInt(operands[0]).mValue, high = GetConstantInt(operands[1]).mValue;
			Check!(!Overlap(low, high, lastLow, lastHigh), "Intervals are overlapping");
			Check!((high != lastLow) && (low != lastHigh), "Intervals are contiguous");
		}
	}

	// Instructions

	void VisitInstructionMetadata(Instruction inst)
	{
		if ((inst.mMetadata == null) || inst.mMetadata.IsEmpty)
			return;
		let opcode = inst.mOpcode;
		let isCall = inst is CallBase;
		// The order of these checks decides which problem is reported first.
		for (let kind in MDKind[?](.FPMath, .Range, .NoAliasAddrSpace, .InvariantGroup, .NonNull, .Dereferenceable, .DereferenceableOrNull, .NoFree, .TBAA,
			.NoAlias, .AliasScope, .AccessGroup, .Align, .Prof, .MemProf, .CallSite, .CalleeType, .DIAssignID, .MMRA, .Annotation, .Captures, .AllocToken, .Dbg))
		{
			let node = inst.GetMetadata((.)kind);
			if (node == null)
				continue;
			let operands = node.mOperands;
			switch (kind)
			{
			case .FPMath:
				Check!(inst.mType.IsFPOrFPVector, "fpmath requires a floating point result!", inst);
				Check!(operands.Count == 1, "fpmath takes one operand!", inst);
				let accuracy = (operands[0] is ValueAsMetadata) ? ((ValueAsMetadata)operands[0]).Value as ConstantFP : null;
				Check!(accuracy != null, "invalid fpmath accuracy!", inst);
				Check!(accuracy.mType.mKind == .Float, "fpmath accuracy must have float type", inst);
				Check!(accuracy.mValue.IsFinite && !accuracy.mValue.IsZero && !accuracy.mValue.IsNegative, "fpmath accuracy not a positive number!", inst);
			case .Range:
				Check!((opcode == .Load) || (opcode == .Call) || (opcode == .Invoke), "Ranges are only for loads, calls and invokes!", inst);
				VerifyRangeLike(node, inst.mType, .Range, inst);
			case .NoAliasAddrSpace:
				Check!((opcode == .Load) || (opcode == .Store) || (opcode == .AtomicRMW) || (opcode == .AtomicCmpXchg) || (opcode == .Call),
					"noalias.addrspace are only for memory operations!", inst);
				VerifyRangeLike(node, inst.mType, .NoaliasAddrspace, inst);
			case .InvariantGroup:
				Check!((opcode == .Load) || (opcode == .Store), "invariant.group metadata is only for loads and stores", inst);
			case .NonNull:
				Check!(inst.mType.IsPointer, "nonnull applies only to pointer types", inst);
				Check!(opcode == .Load, "nonnull applies only to load instructions, use attributes for calls or invokes", inst);
				Check!(operands.IsEmpty, "nonnull metadata must be empty", inst);
			case .Dereferenceable, .DereferenceableOrNull: VisitDereferenceable(inst, node);
			case .NoFree:
				Check!(inst.mType.IsPointer, "nofree applies only to pointer types", inst);
				Check!(opcode == .IntToPtr, "nofree applies only to inttoptr instruction", inst);
				Check!(operands.IsEmpty, "nofree metadata must be empty", inst);
			case .TBAA: VisitTBAA(inst, node);
			case .NoAlias, .AliasScope: VisitAliasScopeList(node);
			case .AccessGroup: VisitAccessGroup(node);
			case .Align:
				Check!(inst.mType.IsPointer, "align applies only to pointer types", inst);
				Check!(opcode == .Load, "align applies only to load instructions, use attributes for calls or invokes", inst);
				Check!(operands.Count == 1, "align takes one operand!", inst);
				let align = GetConstantInt(operands[0]);
				Check!((align != null) && align.mType.IsIntegerOf(64), "align metadata value must be an i64!", inst);
				Check!(align.mValue.IsPowerOf2, "align metadata value must be a power of 2!", inst);
				Check!(align.ZExtValue <= cMaxAlign, "alignment is larger that implementation defined limit", inst);
			case .Prof: VisitProfile(inst, node);
			case .MemProf:
				Check!(isCall, "!memprof metadata should only exist on calls", inst);
				VisitMemProf(node);
			case .CallSite:
				Check!(isCall, "!callsite metadata should only exist on calls", inst);
				VisitCallStack(node);
			case .CalleeType:
				Check!(isCall, "!callee_type metadata should only exist on calls", inst);
				VisitCalleeType(node);
			case .DIAssignID: VisitAssignID(inst, node);
			case .MMRA: VisitMMRA(inst, node);
			case .Annotation: VisitAnnotation(node);
			case .Captures: VisitCaptures(inst, node);
			case .AllocToken:
				Check!(isCall, "!alloc_token should only exist on calls", inst);
				Check!(operands.Count == 2, "!alloc_token must have 2 operands");
				Check!(operands[0] is MDString, "expected string");
				Check!(GetConstantInt(operands[1]) != null, "expected integer constant");
			case .Dbg: CheckDI!(KindOf(node) == "DILocation", "invalid !dbg metadata attachment", inst);
			default:
			}
		}
		for (let attachment in inst.mMetadata)
			VisitNode(attachment.mNode, (attachment.mKind == (.)MDKind.Dbg) || (attachment.mKind == (.)MDKind.Loop));
	}

	void VisitDereferenceable(Instruction inst, MDNode node)
	{
		Check!(inst.mType.IsPointer, "dereferenceable, dereferenceable_or_null apply only to pointer types", inst);
		Check!((inst.mOpcode == .Load) || (inst.mOpcode == .IntToPtr),
			"dereferenceable, dereferenceable_or_null apply only to load and inttoptr instructions, use attributes for calls or invokes", inst);
		Check!(node.mOperands.Count == 1, "dereferenceable, dereferenceable_or_null take one operand!", inst);
		let size = GetConstantInt(node.mOperands[0]);
		Check!((size != null) && size.mType.IsIntegerOf(64), "dereferenceable, dereferenceable_or_null metadata value must be an i64!", inst);
	}

	static int CountBranchWeights(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Br, .Switch, .IndirectBr, .CallBr: return inst.NumSuccessors;
		case .Call: return 1;
		case .Select: return 2;
		default: return 0;
		}
	}

	void VerifyUnknownProfile(MDNode node)
	{
		Check!(node.mOperands.Count == 2, "'unknown' !prof should have a single additional operand");
		Check!(node.mOperands[1] is MDString, "'unknown' !prof should have an additional operand of type string");
		Check!(!StringOf(node.mOperands[1]).IsEmpty, "the 'unknown' !prof operand should not be an empty string");
	}

	void VisitProfile(Instruction inst, MDNode node)
	{
		let operands = node.mOperands;
		Check!(operands.Count >= 1, "!prof annotations should have at least 1 operand");
		Check!(operands[0] != null, "first operand should not be null");
		Check!(operands[0] is MDString, "expected string with name of the !prof annotation");
		let name = StringOf(operands[0]);
		let expected = CountBranchWeights(inst);
		if (name == "unknown")
		{
			Check!((expected != 0) || (inst.mOpcode == .Invoke),
				"'unknown' !prof should only appear on instructions on which 'branch_weights' would");
			VerifyUnknownProfile(node);
			return;
		}
		Check!(operands.Count >= 2, "!prof annotations should have no less than 2 operands");
		if (name == "branch_weights")
		{
			let first = (StringOf(operands[1]) == "expected") ? 2 : 1;
			let count = operands.Count - first;
			if (inst.mOpcode == .Invoke)
				Check!((count == 1) || (count == 2), "Wrong number of InvokeInst branch_weights operands");
			else
			{
				if (expected == 0)
					Fail("!prof branch_weights are not allowed for this instruction");
				Check!(count == expected, "Wrong number of operands");
			}
			for (int i = first; i < operands.Count; i++)
			{
				Check!(operands[i] != null, "second operand should not be null");
				Check!(GetConstantInt(operands[i]) != null, "!prof brunch_weights operand is not a const int");
			}
		}
		else if (name == "VP")
		{
			Check!(operands.Count >= 5, "invalid value profiling metadata");
			let kind = GetConstantInt(operands[1]);
			Check!(kind != null, "VP !prof missing kind argument");
			Check!(kind.ZExtValue <= 2, "Invalid VP !prof kind");
			Check!(operands.Count % 2 == 1, "VP !prof should have an even number of arguments after 'VP'");
			Check!((kind.ZExtValue == 2) || (inst is CallBase), "VP !prof indirect call or memop size expected to be applied to CallBase instructions only");
		}
		else
			Fail("expected either branch_weights or VP profile name");
	}

	void VisitMMRA(Instruction inst, MDNode node)
	{
		bool IsTag(Metadata metadata)
		{
			let tuple = GetTuple(metadata);
			return (tuple != null) && (tuple.mOperands.Count == 2) && (tuple.mOperands[0] is MDString) && (tuple.mOperands[1] is MDString);
		}
		let call = inst as CallBase;
		Check!((inst is MemoryInst) || ((call != null) && (call.MemoryEffects != 0)), "!mmra metadata attached to unexpected instruction kind", inst);
		if (IsTag(node))
			return;
		Check!(node.mKind == null, "!mmra expected to be a metadata tuple", inst);
		for (let operand in node.mOperands)
			Check!(IsTag(operand), "!mmra metadata tuple operand is not an MMRA tag", inst);
	}

	void VisitCallStack(MDNode node)
	{
		Check!(node.mOperands.Count >= 1, "call stack metadata should have at least 1 operand");
		for (let operand in node.mOperands)
			Check!(GetConstantInt(operand) != null, "call stack metadata operand should be constant integer");
	}

	void VisitMemProf(MDNode node)
	{
		Check!(node.mOperands.Count >= 1, "!memprof annotations should have at least 1 metadata operand (MemInfoBlock)");
		for (let operand in node.mOperands)
		{
			let block = operand as MDNode;
			Check!((block != null) && (block.mOperands.Count >= 2), "Each !memprof MemInfoBlock should have at least 2 operands");
			Check!(block.mOperands[0] != null, "!memprof MemInfoBlock first operand should not be null");
			Check!(block.mOperands[0] is MDNode, "!memprof MemInfoBlock first operand should be an MDNode");
			VisitCallStack((MDNode)block.mOperands[0]);
			Check!(block.mOperands[1] is MDString, "!memprof MemInfoBlock second operand should be an MDString");
			for (int i = 2; i < block.mOperands.Count; i++)
			{
				let pair = block.mOperands[i] as MDNode;
				Check!(pair != null, "Not all !memprof MemInfoBlock operands 2 to N are MDNode");
				Check!(pair.mOperands.Count == 2, "Not all !memprof MemInfoBlock operands 2 to N are MDNode with 2 operands");
				Check!((GetConstantInt(pair.mOperands[0]) != null) && (GetConstantInt(pair.mOperands[1]) != null),
					"Not all !memprof MemInfoBlock operands 2 to N are MDNode with ConstantInt operands");
			}
		}
	}

	void VisitCalleeType(MDNode node)
	{
		for (let operand in node.mOperands)
		{
			let type = operand as MDNode;
			Check!(type != null, "The callee_type metadata must be a list of type metadata nodes");
			Check!(type.mOperands.Count == 2, "Well-formed generalized type metadata must contain exactly two operands");
			let offset = GetConstantInt(type.mOperands[0]);
			Check!((offset != null) && offset.mValue.IsZero, "The first operand of type metadata for functions must be zero");
			Check!(StringOf(type.mOperands[1]).EndsWith(".generalized"), "Only generalized type metadata can be part of the callee_type metadata list");
		}
	}

	void VisitAnnotation(MDNode node)
	{
		Check!(node.mKind == null, "annotation must be a tuple");
		Check!(node.mOperands.Count >= 1, "annotation must have at least one operand");
		for (let operand in node.mOperands)
		{
			let tuple = GetTuple(operand);
			bool isValid = (operand is MDString) || (tuple != null);
			if (tuple != null)
			{
				for (let part in tuple.mOperands)
					isValid &= part is MDString;
			}
			Check!(isValid, "operands must be a string or a tuple of strings");
		}
	}

	void VisitAliasScopeList(MDNode node)
	{
		for (let operand in node.mOperands)
		{
			Check!(operand is MDNode, "scope list must consist of MDNodes");
			VisitAliasScope((MDNode)operand);
		}
	}

	void VisitAliasScope(MDNode node)
	{
		let operands = node.mOperands;
		Check!((operands.Count == 2) || (operands.Count == 3), "scope must have two or three operands");
		Check!((operands[0] == node) || (operands[0] is MDString), "first scope operand must be self-referential or string");
		Check!((operands.Count == 2) || (operands[2] is MDString), "third scope operand must be string (if used)");
		let domain = operands[1] as MDNode;
		Check!(domain != null, "second scope operand must be MDNode");
		Check!((domain.mOperands.Count == 1) || (domain.mOperands.Count == 2), "domain must have one or two operands");
		Check!((domain.mOperands[0] == domain) || (domain.mOperands[0] is MDString), "first domain operand must be self-referential or string");
		Check!((domain.mOperands.Count == 1) || (domain.mOperands[1] is MDString), "second domain operand must be string (if used)");
	}

	/// Checks llvm.experimental.noalias.scope.decl. That declarations do not dominate each other is only checked upstream on request.
	void VerifyScopeDeclarations()
	{
		for (let call in mScopeDeclarations)
		{
			let argument = call.GetOperand(0) as MetadataAsValue;
			Check!(argument != null, "llvm.experimental.noalias.scope.decl must have a MetadataAsValue argument", call);
			let list = argument.mMetadata as MDNode;
			Check!(list != null, "!id.scope.list must point to an MDNode", call);
			Check!(list.mOperands.Count == 1, "!id.scope.list must point to a list with a single scope", call);
			VisitAliasScopeList(list);
		}
	}

	void VisitAccessGroup(MDNode node)
	{
		if (node.mOperands.IsEmpty && node.mDistinct)
			return;
		for (let operand in node.mOperands)
		{
			let group = operand as MDNode;
			Check!(group != null, "Access scope list must consist of MDNodes");
			Check!(group.mOperands.IsEmpty && group.mDistinct, "Access scope list contains invalid access scope");
		}
	}

	void VisitCaptures(Instruction inst, MDNode node)
	{
		Check!(inst.mOpcode == .Store, "!captures metadata can only be applied to store instructions", inst);
		Check!(inst.GetOperand(0).mType.IsPointer, "!captures metadata can only be applied to store with value operand of pointer type", inst);
		Check!(!node.mOperands.IsEmpty, "!captures metadata cannot be empty", inst);
		for (let operand in node.mOperands)
		{
			Check!(operand is MDString, "!captures metadata must be a list of strings", inst);
			Check!(IsOneOf(StringOf(operand), "address_is_null", "address", "read_provenance", "provenance"), "invalid entry in !captures metadata", inst);
		}
	}

	void VerifyFunctionMetadata(IRFunction func)
	{
		if (func.mMetadata == null)
			return;
		for (let attachment in func.mMetadata)
		{
			let operands = attachment.mNode.mOperands;
			switch ((MDKind)attachment.mKind)
			{
			case .Prof:
				Check!(operands.Count >= 2, "!prof annotations should have no less than 2 operands");
				if (StringOf(operands[0]) == "unknown")
				{
					VerifyUnknownProfile(attachment.mNode);
					continue;
				}
				Check!(operands[0] != null, "first operand should not be null");
				Check!(operands[0] is MDString, "expected string with name of the !prof annotation");
				Check!(IsOneOf(StringOf(operands[0]), "function_entry_count", "synthetic_function_entry_count"),
					"first operand should be 'function_entry_count' or 'synthetic_function_entry_count'");
				Check!(operands[1] != null, "second operand should not be null");
				Check!(IsConstantMetadata(operands[1]), "expected integer argument to function_entry_count");
			case .KCFIType:
				Check!(operands.Count == 1, "!kcfi_type must have exactly one operand");
				Check!(operands[0] != null, "!kcfi_type operand must not be null");
				Check!(IsConstantMetadata(operands[0]), "expected a constant operand for !kcfi_type");
				let number = GetConstantInt(operands[0]);
				Check!(number != null, "expected a constant integer operand for !kcfi_type");
				Check!(number.mType.IsIntegerOf(32), "expected a 32-bit integer constant operand for !kcfi_type");
			default:
			}
		}
	}

	// TBAA

	static bool IsTBAARoot(MDNode node) => node.mOperands.Count < 2;

	bool IsTBAAScalar(MDNode node)
	{
		if (mTBAAScalars.TryGetValue(node, let known))
			return known;
		bool result = false;
		let visited = scope HashSet<MDNode>();
		var current = node;
		while (true)
		{
			let operands = current.mOperands;
			if (((operands.Count != 2) && (operands.Count != 3)) || !(operands[0] is MDString))
				break;
			if (operands.Count == 3)
			{
				let offset = GetConstantInt(operands[2]);
				if ((offset == null) || !offset.mValue.IsZero)
					break;
			}
			current = operands[1] as MDNode;
			if ((current == null) || !visited.Add(current))
				break;
			if (IsTBAARoot(current))
			{
				result = true;
				break;
			}
		}
		mTBAAScalars[node] = result;
		return result;
	}

	/// Checks a node used as the type of an accessed object. Returns the width of its offsets, or null when invalid.
	/// Scalars have the width 0, and types of the new format without members the width -1.
	int? VerifyTBAABase(Instruction inst, MDNode node, bool isNewFormat)
	{
		if (IsTBAARoot(node))
		{
			Fail("Base nodes must have at least two operands", inst);
			return null;
		}
		if (mTBAABases.TryGetValue(node, let known))
			return known;
		let result = CheckTBAABase(inst, node, isNewFormat);
		mTBAABases[node] = result;
		return result;
	}

	int? CheckTBAABase(Instruction inst, MDNode node, bool isNewFormat)
	{
		let operands = node.mOperands;
		if (operands.Count == 2)
		{
			if (IsTBAAScalar(node))
				return 0;
			return null;
		}
		StringView problem = "";
		if (isNewFormat)
		{
			if (operands.Count % 3 != 0)
				problem = "Access tag nodes must have the number of operands that is a multiple of 3!";
			else if (GetConstantInt(operands[1]) == null)
				problem = "Type size nodes must be constants!";
		}
		else if (operands.Count % 2 != 1)
			problem = "Struct tag nodes must have an odd number of operands!";
		else if (!(operands[0] is MDString))
			problem = "Struct tag nodes have a string as their first operand";
		if (!problem.IsEmpty)
		{
			Fail(problem, inst);
			return null;
		}
		bool failed = false;
		int width = -1;
		APInt previous = default;
		let first = isNewFormat ? 3 : 1;
		for (int i = first; i < operands.Count; i += isNewFormat ? 3 : 2)
		{
			let offset = GetConstantInt(operands[i + 1]);
			problem = "";
			if (!(operands[i] is MDNode))
				problem = "Incorrect field entry in struct type node!";
			else if (offset == null)
				problem = "Offset entries must be constants!";
			else
			{
				let isFirst = width < 0;
				if (isFirst)
					width = offset.mValue.Width;
				if (offset.mValue.Width != width)
					problem = "Bitwidth between the offsets and struct type entries must match";
				else
				{
					if (!isFirst && !previous.ULe(offset.mValue))
					{
						Fail("Offsets must be increasing!", inst);
						failed = true;
					}
					previous = offset.mValue;
					if (isNewFormat && (GetConstantInt(operands[i + 2]) == null))
						problem = "Member size entries must be constants!";
				}
			}
			if (!problem.IsEmpty)
			{
				Fail(problem, inst);
				failed = true;
			}
		}
		if (failed)
			return null;
		return width;
	}

	/// The member of a checked type at an offset, which becomes relative to the member. Null after an error.
	MDNode GetTBAAMember(Instruction inst, MDNode node, ref APInt offset, bool isNewFormat)
	{
		let operands = node.mOperands;
		if (operands.Count == 2)
			return (MDNode)operands[1];
		let first = isNewFormat ? 3 : 1, step = isNewFormat ? 3 : 2;
		int index = first;
		while ((index < operands.Count) && !GetConstantInt(operands[index + 1]).mValue.UGt(offset))
			index += step;
		if (index == first)
		{
			Fail("Could not find TBAA parent in struct type node", inst);
			return null;
		}
		index -= step;
		offset = offset - GetConstantInt(operands[index + 1]).mValue;
		return (MDNode)operands[index];
	}

	/// Whether every access tag in the module makes sense.
	public static bool HasValidTBAA(Module module)
	{
		let verifier = scope Verifier(module, scope String());
		for (let func in module.mFunctions)
		{
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					let tag = inst.GetMetadata((.)MDKind.TBAA);
					if (tag != null)
						verifier.VisitTBAA(inst, tag);
					if (verifier.mBroken)
						return false;
				}
			}
		}
		return true;
	}

	void VisitTBAA(Instruction inst, MDNode tag)
	{
		let operands = tag.mOperands;
		Check!(!operands.IsEmpty, "TBAA metadata cannot have 0 operands", inst);
		if (inst != null)
		{
			let opcode = inst.mOpcode;
			Check!((opcode == .Load) || (opcode == .Store) || (opcode == .Call) || (opcode == .VAArg) || (opcode == .AtomicRMW) || (opcode == .AtomicCmpXchg),
				"This instruction shall not have a TBAA access tag!", inst);
		}
		Check!((operands[0] is MDNode) && (operands.Count >= 3), "Old-style TBAA is no longer allowed, use struct-path TBAA instead", inst);
		var node = (MDNode)operands[0];
		let access = operands[1] as MDNode;
		let isNewFormat = (access != null) && (access.mOperands.Count >= 3) && (access.mOperands[0] is MDNode);
		if (isNewFormat)
		{
			Check!((operands.Count == 4) || (operands.Count == 5), "Access tag metadata must have either 4 or 5 operands", inst);
			Check!(GetConstantInt(operands[3]) != null, "Access size field must be a constant", inst);
		}
		else
			Check!(operands.Count < 5, "Struct tag metadata must have either 3 or 4 operands", inst);
		let flag = isNewFormat ? 4 : 3;
		if (operands.Count == flag + 1)
		{
			let isImmutable = GetConstantInt(operands[flag]);
			Check!(isImmutable != null, "Immutability tag on struct tag metadata must be a constant", inst);
			Check!(isImmutable.mValue.IsZero || isImmutable.mValue.IsOne, "Immutability part of the struct tag metadata must be either 0 or 1", inst);
		}
		Check!(access != null, "Malformed struct tag metadata: base and access-type should be non-null and point to Metadata nodes", inst);
		if (!isNewFormat)
			Check!(IsTBAAScalar(access), "Access type node must be a valid scalar type", inst);
		let offsetValue = GetConstantInt(operands[2]);
		Check!(offsetValue != null, "Offset must be constant integer", inst);
		var offset = offsetValue.mValue;
		bool sawAccess = false;
		let path = scope HashSet<MDNode>();
		while ((node != null) && !IsTBAARoot(node))
		{
			Check!(path.Add(node), "Cycle detected in struct path", inst);
			let width = VerifyTBAABase(inst, node, isNewFormat);
			if (width == null)
				return;
			sawAccess |= node == access;
			if (IsTBAAScalar(node) || (node == access))
				Check!(offset.IsZero, "Offset not zero at the point of scalar access", inst);
			Check!((width.Value == offset.Width) || ((width.Value == 0) && offset.IsZero) || (isNewFormat && (width.Value == -1)),
				"Access bit-width not the same as description bit-width", inst);
			if (isNewFormat && sawAccess)
				break;
			node = GetTBAAMember(inst, node, ref offset, isNewFormat);
		}
		Check!(sawAccess, "Did not see access type in access path!", inst);
	}
}
