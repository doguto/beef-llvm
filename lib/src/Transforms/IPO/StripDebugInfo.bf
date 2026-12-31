// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of stripDeadDebugInfoImpl in llvm/lib/Transforms/IPO/StripSymbols.cpp and of stripNonLineTableDebugInfo in llvm/lib/IR/DebugInfo.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms.IPO;

/// strip-dead-debug-info: removes global variables that no longer exist from their compile units, and units without anything left.
class StripDeadDebugInfoPass : ModulePass
{
	/// The variable's value is all in the expression.
	static bool IsConstant(MDNode expression)
	{
		if (expression == null)
			return false;
		let elements = DIExpr.GetElements(expression, .. scope .());
		if ((elements.Count != 3) && (elements.Count != 6))
			return false;
		return ((elements[0] == DIExpr.cConstu) || (elements[0] == DIExpr.cConsts)) && (elements[2] == DIExpr.cStackValue) &&
			((elements.Count == 3) || (elements[3] == DIExpr.cFragment));
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let live = scope HashSet<MDNode>();
		for (let global in module.mGlobals)
		{
			if (global.mMetadata == null)
				continue;
			for (let attachment in global.mMetadata)
			{
				if (attachment.mKind == (.)MDKind.Dbg)
					live.Add(attachment.mNode);
			}
		}
		let liveFinder = scope DebugInfoFinder();
		for (let func in module.mFunctions)
			liveFinder.ProcessFunction(func);
		let liveUnits = scope HashSet<MDNode>();
		for (let unit in liveFinder.mCompileUnits)
			liveUnits.Add(unit);

		let finder = scope DebugInfoFinder();
		finder.ProcessModule(module);
		let stripsConstants = analyses.HasFlag("strip-global-constants");
		let visited = scope HashSet<MDNode>();
		bool hasDeadUnits = false;
		for (let unit in finder.mCompileUnits)
		{
			let kept = scope List<Metadata>();
			bool changed = false;
			let globals = unit.GetField("globals");
			if (let tuple = globals?.mNode as MDNode)
			{
				for (let operand in tuple.mOperands)
				{
					let variable = (MDNode)operand;
					if (!stripsConstants && IsConstant(DebugInfo.GetNode(variable, "expr")))
						live.Add(variable);
					if (!visited.Add(variable))
						continue;
					if (live.Contains(variable))
						kept.Add(variable);
					else
						changed = true;
				}
			}
			if (!kept.IsEmpty)
				liveUnits.Add(unit);
			else if (!liveUnits.Contains(unit))
				hasDeadUnits = true;
			if (changed)
				globals.mNode = module.mContext.GetTuple(params kept);
		}
		if (hasDeadUnits)
		{
			let units = scope List<MDNode>(liveUnits.GetEnumerator());
			// Upstream orders them by address, which is the order of creation in general.
			units.Sort(scope (a, b) => a.mId <=> b.mId);
			let named = module.GetOrAddNamedMetadata("llvm.dbg.cu");
			named.mOperands.Clear();
			named.mOperands.AddRange(units);
		}
		return .CFG();
	}
}

/// strip-nonlinetable-debuginfo: leaves what -gline-tables-only would have created.
class StripNonLineTableDebugInfoPass : ModulePass
{
	Dictionary<MDNode, MDNode> mReplacements = new .() ~ delete _;
	/// Names of the originals of new subprograms. Those that only become equal by losing them stay apart.
	Dictionary<MDNode, String> mLinkageNames = new .() ~ DeleteDictionaryAndValues!(_);
	MDNode mEmptySubroutineType;

	MDNode Map(Metadata metadata)
	{
		let node = metadata as MDNode;
		if (node == null)
			return null;
		return mReplacements.TryGetValue(node, let replacement) ? replacement : node;
	}

	MDNode MapField(MDNode node, StringView field) => Map(node.GetField(field)?.mNode);

	/// A node with the fields of another for which the delegate returns true. It may change them.
	static MDNode Copy(MDNode node, bool isDistinct, delegate bool(DIField field) change)
	{
		let result = node.mContext.CreateNode();
		result.mKind = node.mKind;
		result.mFields = new .();
		for (let field in node.mFields)
		{
			let copy = new DIField() { mName = field.mName, mNode = field.mNode, mText = (field.mText != null) ? new .(field.mText) : null, mHidden = field.mHidden };
			if (change(copy))
				result.mFields.Add(copy);
			else
				delete copy;
		}
		result.mDistinct = isDistinct;
		return isDistinct ? result : node.mContext.UniqueNode(result);
	}

	MDNode ReplaceSubprogram(MDNode node)
	{
		let hasName = node.GetField("name") != null;
		MDNode Create(bool isDistinct) => Copy(node, isDistinct, scope (field) =>
			{
				switch (field.mName)
				{
				case "scope":
					field.mNode = MapField(node, "file");
				case "linkageName": return !hasName;
				case "file", "type", "unit", "containingType":
					field.mNode = Map(field.mNode);
					return field.mNode != null;
				case "templateParams", "declaration", "retainedNodes", "thrownTypes", "annotations", "targetFuncName", "keyInstructions": return false;
				default:
				}
				return true;
			});
		if (node.mDistinct)
			return Create(true);
		let result = Create(false);
		StringView linkageName = node.GetField("linkageName")?.mText ?? "";
		if (mLinkageNames.TryAdd(result, ?, let known))
			*known = new .(linkageName);
		else if (*known != linkageName)
			return Create(true);
		return result;
	}

	MDNode ReplaceUnit(MDNode node)
	{
		// Skeletons go away.
		if (node.GetField("dwoId") != null)
			return null;
		return Copy(node, true, scope (field) =>
			{
				switch (field.mName)
				{
				case "file": field.mNode = Map(field.mNode);
				case "emissionKind": field.mText.Set("LineTablesOnly");
				case "enums", "retainedTypes", "globals", "imports": return false;
				default:
				}
				return true;
			});
	}

	MDNode ReplaceLocation(MDNode node)
	{
		return Copy(node, node.mDistinct, scope (field) =>
			{
				switch (field.mName)
				{
				case "line", "column": return true;
				case "scope", "inlinedAt":
					field.mNode = Map(field.mNode);
					return (field.mNode != null) || (field.mName == "scope");
				default: return false;
				}
			});
	}

	MDNode Replace(MDNode node)
	{
		switch ((node.mKind != null) ? node.mKind.mName : "")
		{
		case "DISubprogram":
			Remap(DebugInfo.GetNode(node, "unit"));
			return ReplaceSubprogram(node);
		case "DISubroutineType": return mEmptySubroutineType;
		case "DICompileUnit": return ReplaceUnit(node);
		case "DIFile": return node;
		case "DILexicalBlock", "DILexicalBlockFile": return MapField(node, "scope");
		case "DILocation": return ReplaceLocation(node);
		// These are not DINodes.
		case "", "DIExpression", "DIGlobalVariableExpression", "DIAssignID", "DIMacro", "DIMacroFile":
			let references = node.GetReferences(.. scope .());
			let operands = scope List<Metadata>();
			for (let operand in references)
			{
				if (operand == null)
					continue;
				if (operand is MDNode)
					operands.Add(Map(operand));
				else
					operands.Add(operand);
			}
			return node.mContext.GetTuple(params operands);
		default: return null;
		}
	}

	void Remap(MDNode node)
	{
		if ((node == null) || mReplacements.ContainsKey(node))
			return;
		let replacement = Replace(node);
		mReplacements[node] = replacement;
	}

	/// Replaces a node after those it refers to.
	void Traverse(MDNode root)
	{
		if (mReplacements.ContainsKey(root))
			return;
		let toVisit = scope List<MDNode>() { root };
		let opened = scope HashSet<MDNode>();
		let references = scope List<Metadata>();
		while (!toVisit.IsEmpty)
		{
			let node = toVisit.Back;
			if (!opened.Add(node))
			{
				Remap(node);
				toVisit.PopBack();
				continue;
			}
			let retained = DebugInfo.IsKind(node, "DISubprogram") ? DebugInfo.GetNode(node, "retainedNodes") : null;
			node.GetReferences(references..Clear());
			for (let reference in references)
			{
				let child = reference as MDNode;
				if ((child != null) && !opened.Contains(child) && !mReplacements.ContainsKey(child) && (child != retained) &&
					!DebugInfo.IsKind(child, "DICompileUnit"))
					toVisit.Add(child);
			}
		}
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let context = module.mContext;
		for (let global in module.mGlobals)
			global.EraseMetadata((.)MDKind.Dbg);

		let type = context.CreateNode();
		type.mKind = DINodeKind.Find("DISubroutineType");
		type.mFields = new .() { new DIField() { mName = "types", mNode = context.GetTuple() } };
		mEmptySubroutineType = context.UniqueNode(type);

		bool changed = false;
		MDNode MapWhole(MDNode node)
		{
			if (node == null)
				return null;
			Traverse(node);
			let result = Map(node);
			changed |= node != result;
			return result;
		}
		MDNode MapLocation(MDNode location) => DebugInfo.GetLocation(context, DebugInfo.GetNumber(location, "line"), DebugInfo.GetNumber(location, "column"),
			MapWhole(DebugInfo.GetNode(location, "scope")), MapWhole(DebugInfo.GetNode(location, "inlinedAt")));

		// Locations are nested in the metadata for follow-up loops.
		Metadata MapLoopOperand(Metadata metadata)
		{
			let node = metadata as MDNode;
			if (DebugInfo.IsKind(node, "DILocation"))
				return MapLocation(node);
			if ((node == null) || (node.mKind != null) || node.mOperands.IsEmpty || !(node.mOperands[0] is MDString))
				return metadata;
			let operands = scope List<Metadata>();
			bool isUpdated = false;
			for (let operand in node.mOperands)
			{
				let mapped = MapLoopOperand(operand);
				isUpdated |= mapped != operand;
				operands.Add(mapped);
			}
			return isUpdated ? context.GetTuple(params operands) : metadata;
		}

		for (let func in module.mFunctions)
		{
			if (let subprogram = func.GetMetadata((.)MDKind.Dbg))
				func.SetMetadata((.)MDKind.Dbg, MapWhole(subprogram));
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					if (let location = inst.DebugLoc)
						inst.DebugLoc = MapLocation(location);
					if (let loop = inst.GetMetadata((.)MDKind.Loop))
					{
						let copy = context.CreateNode();
						copy.mDistinct = true;
						copy.mOperands.Add(copy);
						for (int i = 1; i < loop.mOperands.Count; i++)
						{
							copy.mOperands.Add(MapLoopOperand(loop.mOperands[i]));
						}
						inst.SetMetadata((.)MDKind.Loop, copy);
					}
					if ((inst.mMetadata != null) && !inst.mMetadata.IsEmpty)
						inst.SetMetadata(context.GetMDKind("heapallocsite"), null);
					if (inst.mDbgRecords != null)
						inst.DropDbgRecords();
				}
			}
		}

		for (let named in module.mNamedMetadata)
		{
			let operands = scope List<MDNode>();
			for (let operand in named.mOperands)
			{
				if (let node = MapWhole(operand))
					operands.Add(node);
			}
			if (changed)
				named.mOperands..Clear().AddRange(operands);
		}
		return .None();
	}
}
