// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of DebugInfoFinder in llvm/lib/IR/DebugInfo.cpp
using System;
using System.Collections;

namespace BeefLLVM.IR;

/// Collects the debug info that a module or a part of it refers to.
class DebugInfoFinder
{
	HashSet<MDNode> mSeen = new .() ~ delete _;
	public List<MDNode> mCompileUnits = new .() ~ delete _;

	static StringView KindOf(MDNode node) => (node?.mKind != null) ? node.mKind.mName : "";
	static bool IsType(MDNode node) => KindOf(node).EndsWith("Type");
	static MDNode GetNode(MDNode node, StringView field) => DebugInfo.GetNode(node, field);

	/// The entries of a tuple in a field.
	static void GetElements(MDNode node, StringView field, List<MDNode> elements)
	{
		let tuple = GetNode(node, field);
		if (tuple == null)
			return;
		for (let element in tuple.mOperands)
		{
			if (let child = element as MDNode)
				elements.Add(child);
		}
	}

	public void ProcessModule(Module module)
	{
		for (let named in module.mNamedMetadata)
		{
			if (named.mName != "llvm.dbg.cu")
				continue;
			for (let unit in named.mOperands)
			{
				if (unit.GetField("emissionKind")?.mText != "NoDebug")
					ProcessCompileUnit(unit);
			}
		}
		for (let func in module.mFunctions)
			ProcessFunction(func);
	}

	/// With subprograms of inlined functions, which only instructions refer to.
	public void ProcessFunction(IRFunction func)
	{
		ProcessSubprogram(func.GetMetadata((.)MDKind.Dbg));
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
				ProcessInstruction(inst);
		}
	}

	public void ProcessInstruction(Instruction inst)
	{
		ProcessLocation(inst.DebugLoc);
		if (inst.mDbgRecords == null)
			return;
		for (let record in inst.mDbgRecords)
		{
			if (!record.IsLabel)
				ProcessVariable(record.Variable);
			ProcessLocation(record.DebugLoc);
		}
	}

	void ProcessLocation(MDNode location)
	{
		for (var current = location; current != null; current = GetNode(current, "inlinedAt"))
			ProcessScope(GetNode(current, "scope"));
	}

	void ProcessCompileUnit(MDNode unit)
	{
		if ((unit == null) || !mSeen.Add(unit))
			return;
		mCompileUnits.Add(unit);
		for (let expression in GetElements(unit, "globals", .. scope .()))
		{
			if (!mSeen.Add(expression))
				continue;
			let variable = GetNode(expression, "var");
			ProcessScope(GetNode(variable, "scope"));
			ProcessType(GetNode(variable, "type"));
		}
		for (let type in GetElements(unit, "enums", .. scope .()))
			ProcessType(type);
		for (let retained in GetElements(unit, "retainedTypes", .. scope .()))
			ProcessTypeOrSubprogram(retained);
		for (let entity in GetElements(unit, "imports", .. scope .()))
			ProcessImportedEntity(entity);
	}

	bool ProcessTypeOrSubprogram(MDNode node)
	{
		if (IsType(node))
			ProcessType(node);
		else if (KindOf(node) == "DISubprogram")
			ProcessSubprogram(node);
		else
			return false;
		return true;
	}

	void ProcessType(MDNode type)
	{
		if ((type == null) || !mSeen.Add(type))
			return;
		ProcessScope(GetNode(type, "scope"));
		switch (KindOf(type))
		{
		case "DISubroutineType":
			for (let part in GetElements(type, "types", .. scope .()))
				ProcessType(part);
		case "DICompositeType":
			ProcessType(GetNode(type, "baseType"));
			for (let element in GetElements(type, "elements", .. scope .()))
				ProcessTypeOrSubprogram(element);
		case "DIDerivedType":
			ProcessType(GetNode(type, "baseType"));
		default:
		}
	}

	void ProcessImportedEntity(MDNode entity)
	{
		let node = GetNode(entity, "entity");
		if (ProcessTypeOrSubprogram(node))
			return;
		if ((KindOf(node) == "DINamespace") || (KindOf(node) == "DIModule"))
			ProcessScope(GetNode(node, "scope"));
	}

	void ProcessScope(MDNode node)
	{
		if ((node == null) || ProcessTypeOrSubprogram(node))
			return;
		if (KindOf(node) == "DICompileUnit")
		{
			// Without a look at what it refers to
			if (mSeen.Add(node))
				mCompileUnits.Add(node);
			return;
		}
		if (!mSeen.Add(node))
			return;
		switch (KindOf(node))
		{
		case "DILexicalBlock", "DILexicalBlockFile", "DINamespace", "DIModule": ProcessScope(GetNode(node, "scope"));
		default:
		}
	}

	public void ProcessSubprogram(MDNode subprogram)
	{
		if ((subprogram == null) || !mSeen.Add(subprogram))
			return;
		ProcessScope(GetNode(subprogram, "scope"));
		ProcessCompileUnit(GetNode(subprogram, "unit"));
		ProcessType(GetNode(subprogram, "type"));
		for (let parameter in GetElements(subprogram, "templateParams", .. scope .()))
			ProcessType(GetNode(parameter, "type"));
		for (let retained in GetElements(subprogram, "retainedNodes", .. scope .()))
		{
			if (KindOf(retained) == "DILocalVariable")
				ProcessVariable(retained);
			else if (KindOf(retained) == "DIImportedEntity")
				ProcessImportedEntity(retained);
		}
	}

	void ProcessVariable(MDNode variable)
	{
		if ((variable == null) || !mSeen.Add(variable))
			return;
		ProcessScope(GetNode(variable, "scope"));
		ProcessType(GetNode(variable, "type"));
	}
}
