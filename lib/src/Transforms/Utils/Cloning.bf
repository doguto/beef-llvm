// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/ValueMapper.cpp and CloneFunction.cpp, as far as copies inside of one function need it
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// What stands for what in a copy of code.
class ValueMap
{
	public Dictionary<Value, Value> mValues = new .() ~ delete _;
	/// Groups of source locations that belong together get a group of their own in every copy.
	Dictionary<MDNode, List<(uint64 from, uint64 to)>> mAtoms = new .() ~ DeleteDictionaryAndValues!(_);
	List<(uint64 from, uint64 to)> mOuterAtoms = new .() ~ delete _;

	public Value Find(Value value) => mValues.TryGetValue(value, let found) ? found : null;
	/// The value itself if it was not copied.
	public Value Map(Value value) => mValues.TryGetValue(value, let found) ? found : value;
	public BasicBlock Map(BasicBlock block) => (BasicBlock)Map((Value)block);
	public virtual void Set(Value from, Value to) => mValues[from] = to;

	public void Remove(Value value) => mValues.Remove(value);

	public void AddAll(ValueMap other)
	{
		for (let entry in other.mValues)
			mValues[entry.key] = entry.value;
	}

	List<(uint64 from, uint64 to)> GetAtoms(MDNode inlinedAt)
	{
		if (inlinedAt == null)
			return mOuterAtoms;
		if (mAtoms.TryAdd(inlinedAt, ?, let list))
			*list = new .();
		return *list;
	}

	/// Gives the group of a location a new number in this copy.
	public void AddAtom(MDNode location)
	{
		if ((location == null) || (location.GetField("atomGroup") == null))
			return;
		let group = DebugInfo.GetNumber(location, "atomGroup");
		let atoms = GetAtoms(DebugInfo.GetNode(location, "inlinedAt"));
		for (let atom in atoms)
		{
			if (atom.from == group)
				return;
		}
		atoms.Add((group, ++location.mContext.mLastAtomGroup));
	}

	public void RemapAtom(Instruction inst)
	{
		let location = inst.DebugLoc;
		if ((location == null) || (location.GetField("atomGroup") == null))
			return;
		let group = DebugInfo.GetNumber(location, "atomGroup");
		let inlinedAt = DebugInfo.GetNode(location, "inlinedAt");
		for (let atom in GetAtoms(inlinedAt))
		{
			if (atom.from != group)
				continue;
			inst.DebugLoc = DebugInfo.GetLocation(inst.Context, DebugInfo.GetNumber(location, "line"), DebugInfo.GetNumber(location, "column"),
				DebugInfo.GetNode(location, "scope"), inlinedAt, location.GetField("isImplicitCode") != null, atom.to, DebugInfo.GetNumber(location, "atomRank"));
			return;
		}
	}

	/// Points a copied instruction at the copies of its operands.
	public void Remap(Instruction inst)
	{
		for (int i < inst.NumOperands)
		{
			if (let value = Find(inst.GetOperand(i)))
				inst.SetOperand(i, value);
		}
		if (let call = inst as CallBase)
		{
			if (call.CalledFunction != null)
				call.SetMetadata((.)MDKind.CalleeType, null);
		}
		RemapAtom(inst);
	}

	public void Remap(DbgRecord record)
	{
		if (record.IsLabel)
			return;
		if (record.IsAssign)
		{
			if (let address = record.Address as ValueAsMetadata)
			{
				if (let value = Find(address.Value))
					record.SetArg(4, value.Context.GetValueMetadata(value));
			}
		}
		let old = record.Location;
		if (let list = old as DIArgList)
		{
			let copy = record.DebugLoc.mContext.CreateArgList();
			for (let arg in list.mArgs)
				copy.mArgs.Add(arg.Value.Context.GetValueMetadata(Map(arg.Value)));
			record.SetArg(0, copy);
		}
		else if (let location = record.LocationValue)
		{
			if (let value = Find(location))
				record.SetArg(0, value.Context.GetValueMetadata(value));
		}
	}

	public void RemapWithRecords(Instruction inst)
	{
		Remap(inst);
		if (inst.mDbgRecords == null)
			return;
		for (let record in inst.mDbgRecords)
			Remap(record);
	}
}

static class Cloning
{
	/// Copies a block with its instructions and debug records to the end of its function. The copies still refer to the
	/// original values; the map gets an entry for each instruction, but not for the block.
	public static BasicBlock CloneBasicBlock(BasicBlock block, ValueMap map, StringView suffix, bool mapAtoms = true, bool nameLast = false)
	{
		let copy = new BasicBlock(block.Context);
		block.mFunc.Insert(copy, null);
		if (block.HasName && !nameLast)
			copy.SetName(scope $"{block.Name}{suffix}");
		for (let inst in block.Instructions)
		{
			let clone = inst.Clone();
			copy.Insert(clone);
			if (inst.HasName)
				clone.SetName(scope $"{inst.Name}{suffix}");
			CloneRecords(inst, clone);
			map.Set(inst, clone);
			if (mapAtoms)
				map.AddAtom(clone.DebugLoc);
		}
		if (block.HasName && nameLast)
			copy.SetName(scope $"{block.Name}{suffix}");
		return copy;
	}

	/// Copies the instructions of a block up to stopAt to a new block on the edge from pred.
	public static BasicBlock DuplicateInSplitEdge(BasicBlock block, BasicBlock pred, Instruction stopAt, ValueMap map)
	{
		for (let phi in block.Phis)
			map.Set(phi, phi.GetValueFor(pred));
		let symbols = block.mFunc.mSymbols;
		let first = block.FirstNonPhi;
		let result = BasicBlockUtils.SplitEdge(pred, block);
		symbols.SetName(result, scope $"{pred.Name}.split");
		let end = result.Terminator;
		for (var inst = first; (inst != stopAt) && (inst != block.Terminator); inst = inst.mNext)
		{
			let copy = inst.Clone();
			copy.InsertBefore(end);
			if (inst.HasName)
				symbols.SetName(copy, scope $"{inst.Name}");
			Cloning.CloneRecords(inst, copy);
			map.Set(inst, copy);
			// Local values only
			for (int i < copy.NumOperands)
			{
				if ((copy.GetOperand(i) is Instruction) && (let value = map.Find(copy.GetOperand(i))))
					copy.SetOperand(i, value);
			}
			if (copy.mDbgRecords != null)
			{
				for (let record in copy.mDbgRecords)
					map.Remap(record);
			}
		}
		return result;
	}

	/// Appends copies of the debug records of an instruction from a position on to those of another one.
	public static void CloneRecords(Instruction from, Instruction to, int start = 0)
	{
		if (from.mDbgRecords == null)
			return;
		for (int i = start; i < from.mDbgRecords.Count; i++)
			to.AddDbgRecord(from.mDbgRecords[i].Clone());
	}

	// Alias scopes that a declaration in copied code opens

	public static bool IsScopeDeclaration(Instruction inst) => (inst as CallBase)?.IntrinsicID == .ExperimentalNoaliasScopeDecl;
	public static MDNode GetScopeList(Instruction declaration) => (MDNode)((MetadataAsValue)declaration.GetOperand(0)).mMetadata;

	/// The lists of the noalias scopes declared in the blocks.
	public static void FindDeclaredScopes(List<BasicBlock> blocks, List<MDNode> result)
	{
		for (let block in blocks)
		{
			for (let inst in block.Instructions)
			{
				if (IsScopeDeclaration(inst))
					result.Add(GetScopeList(inst));
			}
		}
	}

	/// Makes a new scope for each one in the lists.
	public static void CloneScopes(Span<MDNode> lists, StringView suffix, Dictionary<Metadata, MDNode> scopes)
	{
		for (let list in lists)
		{
			for (let operand in list.mOperands)
			{
				let old = operand as MDNode;
				if ((old == null) || scopes.ContainsKey(old))
					continue;
				let context = list.mContext;
				let name = (old.mOperands.Count > 2) ? old.mOperands[2] as MDString : null;
				let node = context.CreateNode();
				node.mDistinct = true;
				node.mOperands.Add(node);
				node.mOperands.Add(old.mOperands[1]);
				node.mOperands.Add(context.GetMDString((name != null) ? scope:: $"{name.mString}:{suffix}" : suffix));
				scopes[old] = node;
			}
		}
	}

	public static void AdaptScopes(Instruction inst, Dictionary<Metadata, MDNode> scopes)
	{
		MDNode Replace(MDNode list)
		{
			if (list == null)
				return null;
			bool changed = false;
			let operands = scope List<Metadata>();
			for (let operand in list.mOperands)
			{
				if (scopes.TryGetValue(operand, let node))
				{
					operands.Add(node);
					changed = true;
				}
				else if (operand is MDNode)
					operands.Add(operand);
			}
			return changed ? list.mContext.GetTuple(params operands) : null;
		}

		if (IsScopeDeclaration(inst))
		{
			if (let list = Replace(GetScopeList(inst)))
				inst.SetOperand(0, inst.Context.GetMetadataValue(list));
		}
		for (let kind in MDKind[?](.NoAlias, .AliasScope))
		{
			if (let list = Replace(inst.GetMetadata((.)kind)))
				inst.SetMetadata((.)kind, list);
		}
	}

	public static void CloneAndAdaptScopes(Span<MDNode> lists, Span<BasicBlock> blocks, StringView suffix)
	{
		if (lists.IsEmpty)
			return;
		let scopes = scope Dictionary<Metadata, MDNode>();
		CloneScopes(lists, suffix, scopes);
		for (let block in blocks)
		{
			for (let inst in block.Instructions)
				AdaptScopes(inst, scopes);
		}
	}
}
