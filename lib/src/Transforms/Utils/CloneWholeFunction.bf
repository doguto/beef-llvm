// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the mapping of metadata in llvm/lib/Transforms/Utils/ValueMapper.cpp and of CloneFunction in llvm/lib/Transforms/Utils/CloneFunction.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// Copies distinct metadata nodes of a function for a copy of the function, along with the nodes that refer to these.
class MetadataMapper
{
	Dictionary<Metadata, Metadata> mMapped = new .() ~ delete _;
	/// Copies whose operands are still those of the original.
	List<MDNode> mDistinct = new .() ~ delete _;
	/// Uniqued nodes being mapped.
	List<MDNode> mActive = new .() ~ delete _;
	bool mHasCycle;
	/// The one that is copied. Others stay, and so do their scopes and variables.
	MDNode mSubprogram;

	public this(MDNode subprogram)
	{
		mSubprogram = subprogram;
	}

	bool IsKept(MDNode node)
	{
		if (node.mKind == null)
			return false;
		switch (node.mKind.mName)
		{
		case "DICompileUnit", "DIBasicType", "DIFixedPointType", "DIStringType", "DIDerivedType", "DICompositeType", "DISubroutineType", "DISubrangeType":
			return true;
		case "DISubprogram": return node != mSubprogram;
		case "DILexicalBlock", "DILexicalBlockFile": return DebugInfo.GetSubprogram(node) != mSubprogram;
		case "DILocalVariable":
			let subprogram = DebugInfo.GetSubprogram(DebugInfo.GetNode(node, "scope"));
			return (subprogram != null) && (subprogram != mSubprogram);
		default: return false;
		}
	}

	static MDNode Copy(MDNode node)
	{
		let copy = node.mContext.CreateNode();
		copy.mKind = node.mKind;
		copy.mDistinct = node.mDistinct;
		copy.mOperands.AddRange(node.mOperands);
		if (node.mFields != null)
		{
			copy.mFields = new .();
			for (let field in node.mFields)
			{
				copy.mFields.Add(new DIField() { mName = field.mName, mNode = field.mNode, mHidden = field.mHidden,
					mText = (field.mText != null) ? new .(field.mText) : null });
			}
		}
		return copy;
	}

	void MapOperands(MDNode copy)
	{
		for (var operand in ref copy.mOperands)
			operand = MapInner(operand);
		if (copy.mFields == null)
			return;
		for (let field in copy.mFields)
			field.mNode = MapInner(field.mNode);
	}

	Metadata MapInner(Metadata metadata)
	{
		// Constants stay the same within a module.
		let node = metadata as MDNode;
		if (node == null)
			return metadata;
		if (mMapped.TryGetValue(node, let known))
			return known;
		if (IsKept(node))
		{
			mMapped[node] = node;
			return node;
		}
		if (node.mDistinct)
		{
			let copy = Copy(node);
			mMapped[node] = copy;
			mDistinct.Add(copy);
			return copy;
		}
		if (mActive.Contains(node))
		{
			mHasCycle = true;
			return node;
		}
		mActive.Add(node);
		bool changed = false;
		for (let operand in node.mOperands)
			changed |= MapInner(operand) != operand;
		if (node.mFields != null)
		{
			for (let field in node.mFields)
				changed |= MapInner(field.mNode) != field.mNode;
		}
		mActive.PopBack();
		var result = node;
		if (changed)
		{
			if (mHasCycle)
				Runtime.FatalError("cloning a function with metadata that refers to itself is not supported yet");
			let copy = Copy(node);
			MapOperands(copy);
			result = node.mContext.UniqueNode(copy);
		}
		mMapped[node] = result;
		return result;
	}

	public Metadata Map(Metadata metadata)
	{
		mHasCycle = false;
		let result = MapInner(metadata);
		while (!mDistinct.IsEmpty)
		{
			mHasCycle = false;
			MapOperands(mDistinct.PopBack());
		}
		return result;
	}

	public MDNode Map(MDNode node) => (MDNode)Map((Metadata)node);

	/// Everything that an instruction and its records refer to, except for values of the function.
	public void Remap(Instruction inst)
	{
		for (int i < inst.NumOperands)
		{
			let wrapper = inst.GetOperand(i) as MetadataAsValue;
			if (wrapper == null)
				continue;
			let mapped = Map(wrapper.mMetadata);
			if (mapped != wrapper.mMetadata)
				inst.SetOperand(i, inst.Context.GetMetadataValue(mapped));
		}
		if (inst.mMetadata != null)
		{
			let attachments = scope List<MDAttachment>(inst.mMetadata);
			for (let attachment in attachments)
			{
				let mapped = Map(attachment.mNode);
				if (mapped != attachment.mNode)
					inst.SetMetadata(attachment.mKind, mapped);
			}
		}
		if (inst.mDbgRecords == null)
			return;
		for (let record in inst.mDbgRecords)
		{
			for (int i < record.mArgs.Count)
			{
				let mapped = Map(record.mArgs[i]);
				if (mapped != record.mArgs[i])
					record.SetArg(i, mapped);
			}
		}
	}
}

extension CloneFunction
{
	/// Adds a copy of a function to its module, whose name is made unique.
	public static IRFunction Clone(IRFunction func, ValueMap map)
	{
		let module = func.mModule;
		let copy = module.AddFunction(func.Name, func.mValueType, func.mLinkage, func.mType.AddressSpace);
		copy.CopyAttributesFrom(func);
		for (let argument in func.mArgs)
		{
			let other = copy.mArgs[argument.mIndex];
			if (argument.HasName)
				copy.mSymbols.SetName(other, argument.Name);
			map.Set(argument, other);
		}
		if (func.IsDeclaration)
			return copy;
		let metadata = scope MetadataMapper(func.Subprogram);
		if (func.mMetadata != null)
		{
			for (let attachment in func.mMetadata)
				copy.AddMetadata(attachment.mKind, metadata.Map(attachment.mNode));
		}
		for (let block in func.Blocks)
		{
			let clone = new BasicBlock(func.Context);
			copy.Insert(clone, null);
			if (block.HasName)
				clone.SetName(block.Name);
			for (let inst in block.Instructions)
			{
				let other = inst.Clone();
				clone.Insert(other);
				if (inst.HasName)
					other.SetName(inst.Name);
				Cloning.CloneRecords(inst, other);
				map.Set(inst, other);
				map.AddAtom(other.DebugLoc);
			}
			map.Set(block, clone);
			if (!block.HasAddressTaken)
				continue;
			let address = func.Context.GetBlockAddress(func, block);
			for (let use in address.Uses)
			{
				if (use.mUser is Constant)
					Runtime.FatalError(scope $"cloning function '{func.Name}', of which the address of a block is part of a constant, is not supported yet");
			}
			map.Set(address, func.Context.GetBlockAddress(copy, clone));
		}
		for (let block in copy.Blocks)
		{
			for (let inst in block.Instructions)
			{
				map.RemapWithRecords(inst);
				if (let phi = inst as PHINode)
				{
					for (int i < phi.NumIncoming)
						phi.SetIncomingBlock(i, map.Map(phi.GetIncomingBlock(i)));
				}
				metadata.Remap(inst);
			}
		}
		return copy;
	}
}
