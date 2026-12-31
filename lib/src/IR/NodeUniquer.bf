// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of node uniquing in llvm/lib/IR/Metadata.cpp
using System;
using System.Collections;

namespace BeefLLVM.IR;

/// Merges equal nodes once a module has been read.
static class NodeUniquer
{
	/// Equal keys mean equal nodes, given that their operands are merged already.
	static void AppendKey(MDNode node, String key)
	{
		if (node.mKind != null)
		{
			key.Append(node.mKind.mName);
			// Members of a type with an identifier are the same if they have the same name.
			let scopeField = node.GetField("scope");
			let type = (scopeField != null) ? scopeField.mNode as MDNode : null;
			if ((type != null) && (type.mKind != null) && (type.mKind.mName == "DICompositeType") && (type.GetField("identifier") != null))
			{
				let isMember = (node.mKind.mName == "DIDerivedType") && (node.GetField("tag").mText == "DW_TAG_member");
				let isDeclaration = (node.mKind.mName == "DISubprogram") && !node.GetField("spFlags").mText.Contains("DISPFlagDefinition");
				let name = isMember ? node.GetField("name") : isDeclaration ? node.GetField("linkageName") : null;
				if (name != null)
				{
					let parameters = node.GetField("templateParams");
					key.AppendF($" member {type.mId} {name.mText} {(parameters != null) ? parameters.mNode.mId : 0}");
					return;
				}
			}
		}
		for (let operand in node.mOperands)
			key.AppendF($",{(operand != null) ? operand.mId : 0}");
		if (node.mFields == null)
			return;
		for (let field in node.mFields)
		{
			key.AppendF($"\n{field.mName}:");
			if (field.mText != null)
				key.Append(field.mText);
			else
				key.AppendF($"!{(field.mNode != null) ? field.mNode.mId : 0}");
		}
	}

	/// Makes one distinct node of all types with the same identifier (DICompositeType::buildODRType).
	static void MergeTypes(List<MDNode> nodes, Dictionary<MDNode, MDNode> merged)
	{
		let types = scope Dictionary<StringView, MDNode>();
		for (let node in nodes)
		{
			let identifier = GetTypeIdentifier(node);
			if (identifier.IsEmpty)
				continue;
			if (types.TryAdd(identifier, node))
			{
				node.mDistinct = true;
				continue;
			}
			let type = types[identifier];
			if (type.GetField("tag").mText != node.GetField("tag").mText)
				continue;
			merged[node] = type;
			// A definition takes the place of a declaration.
			if (IsForwardDeclaration(type) && !IsForwardDeclaration(node))
				Swap!(type.mFields, node.mFields);
		}
	}

	static bool IsForwardDeclaration(MDNode type) => type.GetField("flags")?.mText?.Contains("DIFlagFwdDecl") ?? false;

	/// Empty for other nodes than types with an identifier.
	public static StringView GetTypeIdentifier(MDNode node)
	{
		if ((node.mKind == null) || (node.mKind.mName != "DICompositeType"))
			return "";
		let field = node.GetField("identifier");
		return (field != null) ? field.mText : "";
	}

	/// Replaces nodes by their uniqued equals everywhere. All nodes are defined by now. The replacements are added to replaced.
	/// types has the types with identifiers in the order of the source, unless that is the order of nodes.
	public static void Run(Module module, List<MDNode> nodes, Dictionary<MDNode, MDNode> replaced = null, List<MDNode> types = null)
	{
		let order = scope List<MDNode>();
		let state = scope Dictionary<MDNode, bool>();
		bool hasCycle = false;
		// Operands first, without recursion: debug info graphs are deep.
		let stack = scope List<(MDNode mNode, int mNext)>();
		for (let root in nodes)
		{
			if (!state.TryAdd(root, false))
				continue;
			stack.Add((root, 0));
			while (!stack.IsEmpty)
			{
				var top = ref stack.Back;
				let node = top.mNode;
				let index = top.mNext++;
				let fieldCount = (node.mFields != null) ? node.mFields.Count : 0;
				if (index >= node.mOperands.Count + fieldCount)
				{
					state[node] = true;
					order.Add(node);
					stack.PopBack();
					continue;
				}
				let operand = ((index < node.mOperands.Count) ? node.mOperands[index] : node.mFields[index - node.mOperands.Count].mNode) as MDNode;
				if (operand == null)
					continue;
				if (state.TryGetValue(operand, let isDone))
					hasCycle |= !isDone;
				else
				{
					state[operand] = false;
					stack.Add((operand, 0));
				}
			}
		}
		for (let node in order)
		{
			let references = scope List<Metadata>();
			node.GetReferences(references);
			if (references.Contains(node))
				node.mDistinct = true;
		}

		let merged = scope Dictionary<MDNode, MDNode>();
		if (module.mContext.mMergesDebugTypes)
			MergeTypes(types ?? nodes, merged);
		Metadata Resolve(Metadata metadata)
		{
			var node = metadata as MDNode;
			if (node == null)
				return metadata;
			while (merged.TryGetValue(node, let next))
				node = next;
			return node;
		}
		void ResolveOperands(MDNode node)
		{
			for (var operand in ref node.mOperands)
				operand = Resolve(operand);
			if (node.mFields != null)
			{
				for (let field in node.mFields)
					field.mNode = Resolve(field.mNode);
			}
		}

		// Merging inside a cycle or a type can make more nodes equal, so go on until nothing changes.
		bool changed = hasCycle;
		for (let node in order)
			changed |= (node.mKind != null) && (node.GetField("identifier") != null);
		while (changed)
		{
			changed = false;
			let known = scope Dictionary<String, MDNode>();
			defer { for (let entry in known) delete entry.key; }
			for (let node in order)
			{
				if (merged.ContainsKey(node))
					continue;
				ResolveOperands(node);
				if (node.mDistinct)
					continue;
				let key = new String();
				AppendKey(node, key);
				if (known.TryGetValue(key, let equal))
				{
					merged[node] = equal;
					changed = true;
					delete key;
				}
				else
					known[key] = node;
			}
		}
		for (let node in order)
		{
			if (merged.ContainsKey(node))
				continue;
			ResolveOperands(node);
			if (node.mDistinct)
				continue;
			let unique = module.mContext.UniqueNode(node);
			if (unique != node)
				merged[node] = unique;
		}

		if (replaced != null)
		{
			for (let entry in merged)
				replaced[entry.key] = entry.value;
		}

		// Patch everything that refers to nodes.
		void ResolveAttachments(List<MDAttachment> attachments)
		{
			if (attachments == null)
				return;
			for (var attachment in ref attachments)
				attachment.mNode = (MDNode)Resolve(attachment.mNode);
		}
		for (let named in module.mNamedMetadata)
		{
			for (var operand in ref named.mOperands)
				operand = (MDNode)Resolve(operand);
		}
		for (let global in module.mGlobals)
			ResolveAttachments(global.mMetadata);
		for (let ifunc in module.mIFuncs)
			ResolveAttachments(ifunc.mMetadata);
		for (let func in module.mFunctions)
		{
			ResolveAttachments(func.mMetadata);
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					ResolveAttachments(inst.mMetadata);
					if (inst.mDbgRecords != null)
					{
						for (let record in inst.mDbgRecords)
						{
							for (var arg in ref record.mArgs)
								arg = Resolve(arg);
						}
					}
					for (int i < inst.NumOperands)
					{
						if (let value = inst.GetOperand(i) as MetadataAsValue)
						{
							if (value.mMetadata is MDNode)
								inst.SetOperand(i, module.mContext.GetMetadataValue(Resolve(value.mMetadata)));
						}
					}
				}
			}
		}
	}
}
