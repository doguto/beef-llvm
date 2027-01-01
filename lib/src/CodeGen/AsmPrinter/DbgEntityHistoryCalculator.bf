// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DbgEntityHistoryCalculator.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Numbers instructions to compare their positions. Those that emit nothing have the number of the one before.
class InstructionOrdering
{
	Dictionary<MachineInstr, int> mNumbers = new .() ~ delete _;

	public void Initialize(MachineFunction func)
	{
		mNumbers.Clear();
		int position = 0;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
				mNumbers[inst] = inst.IsMetaInstruction ? position : ++position;
		}
	}

	public void Clear() => mNumbers.Clear();
	public bool IsBefore(MachineInstr a, MachineInstr b) => mNumbers[a] < mNumbers[b];
}

/// For each variable the debug values and the instructions that end them.
class DbgValueHistoryMap
{
	public const int cNoEntry = -1;

	public struct Entry
	{
		public MachineInstr mInst;
		public bool mIsClobber;
		/// The entry that ends this value, or cNoEntry.
		public int mEndIndex;

		public this(MachineInstr inst, bool isClobber)
		{
			mInst = inst;
			mIsClobber = isClobber;
			mEndIndex = cNoEntry;
		}

		public bool IsDbgValue => !mIsClobber;
		public bool IsClosed => mEndIndex != cNoEntry;
	}

	public class Variable
	{
		public InlinedEntity mEntity;
		public List<Entry> mEntries = new .() ~ delete _;
		/// While the history is built: values that have not ended.
		public List<int> mLive = new .() ~ delete _;

		/// Whether any value is one.
		public bool HasNonEmptyLocation
		{
			get
			{
				for (let entry in mEntries)
				{
					if (entry.IsDbgValue && !entry.mInst.IsUndefDebugValue)
						return true;
				}
				return false;
			}
		}

		public int StartClobber(MachineInstr inst)
		{
			if (!mEntries.Back.mIsClobber || (mEntries.Back.mInst != inst))
				mEntries.Add(.(inst, true));
			return mEntries.Count - 1;
		}
	}

	/// In the order of their first values.
	public List<Variable> mVariables = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<InlinedEntity, Variable> mByEntity = new .() ~ delete _;
	/// The last label of each DILabel.
	public List<(InlinedEntity mEntity, MachineInstr mInst)> mLabels = new .() ~ delete _;

	// While the history is built: the variables that a register describes
	Dictionary<uint32, List<Variable>> mByRegister = new .() ~ DeleteDictionaryAndValues!(_);

	public void Clear()
	{
		ClearAndDeleteItems!(mVariables);
		mByEntity.Clear();
		mLabels.Clear();
		ClearRegisters();
	}

	void ClearRegisters()
	{
		for (let variables in mByRegister.Values)
			delete variables;
		mByRegister.Clear();
	}

	static void GetRegisters(MachineInstr inst, List<uint32> registers)
	{
		let (first, end) = inst.DebugOperandRange;
		for (int i = first; i < end; i++)
		{
			if (inst[i].IsReg && inst[i].Reg.IsValid && !registers.Contains(inst[i].Reg.mID))
				registers.Add(inst[i].Reg.mID);
		}
	}

	void DropRegister(uint32 register, Variable variable)
	{
		if (!mByRegister.TryGetValue(register, let variables))
			return;
		variables.Remove(variable);
		if (variables.IsEmpty)
		{
			mByRegister.Remove(register);
			delete variables;
		}
	}

	void AddRegister(uint32 register, Variable variable)
	{
		if (mByRegister.TryAdd(register, ?, var variables))
			*variables = new .();
		(*variables).Add(variable);
	}

	void HandleDebugValue(MachineInstr inst)
	{
		let entity = InlinedEntity((MDNode)inst.DebugVariable.Metadata, inst.mDebugLoc.GetNode("inlinedAt"));
		if (!mByEntity.TryGetValue(entity, var variable))
		{
			variable = new .() { mEntity = entity };
			mVariables.Add(variable);
			mByEntity[entity] = variable;
		}
		let entries = variable.mEntries;
		// The same value again
		if (!entries.IsEmpty && entries.Back.IsDbgValue && !entries.Back.IsClosed && entries.Back.mInst.IsEquivalentDbgInstr(inst))
			return;
		entries.Add(.(inst, false));
		let newIndex = entries.Count - 1;
		let expression = (MDNode)inst.DebugExpression.Metadata;
		// Registers of live values, and whether they still describe the variable
		let tracked = scope Dictionary<uint32, bool>();
		let kept = scope List<int>();
		for (let index in variable.mLive)
		{
			let old = entries[index].mInst;
			let overlaps = DIExpr.FragmentsOverlap(expression, (MDNode)old.DebugExpression.Metadata);
			if (overlaps)
				entries[index].mEndIndex = newIndex;
			else
				kept.Add(index);
			if (old.IsDebugEntryValue)
				continue;
			let registers = scope List<uint32>();
			GetRegisters(old, registers);
			for (let register in registers)
			{
				if (tracked.TryAdd(register, ?, var isKept))
					*isKept = false;
				*isKept |= !overlaps;
			}
		}
		if (!inst.IsDebugEntryValue)
		{
			let registers = scope List<uint32>();
			GetRegisters(inst, registers);
			for (let register in registers)
			{
				if (!tracked.ContainsKey(register))
					AddRegister(register, variable);
				tracked[register] = true;
			}
		}
		for (let (register, isKept) in tracked)
		{
			if (!isKept)
				DropRegister(register, variable);
		}
		variable.mLive.Clear();
		variable.mLive.AddRange(kept);
		variable.mLive.Add(newIndex);
	}

	/// Ends all values in a register that inst changes.
	void ClobberRegister(uint32 register, MachineInstr inst)
	{
		if (!(mByRegister.GetAndRemove(register) case .Ok(let pair)))
			return;
		let variables = pair.value;
		for (let variable in variables)
		{
			let clobber = variable.StartClobber(inst);
			let kept = scope List<int>();
			let removedRegisters = scope List<uint32>();
			let keptRegisters = scope List<uint32>();
			for (let index in variable.mLive)
			{
				let value = variable.mEntries[index].mInst;
				if (!value.IsDebugEntryValue && value.HasDebugOperandForReg(.(register)))
				{
					variable.mEntries[index].mEndIndex = clobber;
					GetRegisters(value, removedRegisters);
					continue;
				}
				kept.Add(index);
				if (!value.IsDebugEntryValue)
					GetRegisters(value, keptRegisters);
			}
			variable.mLive.Clear();
			variable.mLive.AddRange(kept);
			// The other registers of values that ended
			for (let other in removedRegisters)
			{
				if ((other != register) && !keptRegisters.Contains(other))
					DropRegister(other, variable);
			}
		}
		delete variables;
	}

	public void Calculate(MachineFunction func)
	{
		let registerInfo = func.mRegisterInfo;
		let stackPointer = func.mFrameLowering.InitialCFARegister;
		let framePointer = registerInfo.GetFrameRegister(func);
		let blocks = func.Blocks;
		for (let block in blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.IsDebugValue)
					HandleDebugValue(inst);
				else if (inst.IsDebugLabel)
					AddLabel(inst);
				if (inst.IsMetaInstruction || mByRegister.IsEmpty)
					continue;
				for (int i < inst.NumOperands)
				{
					let operand = inst[i];
					if (operand.IsReg && operand.IsDef && operand.Reg.IsValid)
					{
						if (operand.Reg.IsVirtual)
						{
							ClobberRegister(operand.Reg.mID, inst);
							continue;
						}
						let register = operand.Reg.Physical;
						// Calls leave the stack pointer as it was.
						if (inst.IsCall && (register == stackPointer))
							continue;
						if ((register == framePointer) && ((inst.mFlags & (.FrameDestroy | .FrameSetup)) != .None))
							continue;
						ClobberRegister(register, inst);
						for (let alias in registerInfo.Aliases(register))
							ClobberRegister(alias, inst);
					}
					else if (operand.IsRegMask)
					{
						let clobbered = scope List<uint32>();
						for (let register in mByRegister.Keys)
						{
							let value = Register(register);
							if (value.IsPhysical && (value.Physical != stackPointer) && operand.Clobbers(value.Physical))
								clobbered.Add(register);
						}
						for (let register in clobbered)
							ClobberRegister(register, inst);
					}
				}
			}
			// Values hold up to the end of their block, but in the last block to the end of the function.
			if (block.IsEmpty || (block == func.LastBlock))
				continue;
			for (let variable in mVariables)
			{
				if (variable.mLive.IsEmpty)
					continue;
				let clobber = variable.StartClobber(block.mLast);
				for (let index in variable.mLive)
					variable.mEntries[index].mEndIndex = clobber;
				variable.mLive.Clear();
			}
			ClearRegisters();
		}
	}

	void AddLabel(MachineInstr inst)
	{
		let entity = InlinedEntity((MDNode)inst[0].Metadata, inst.mDebugLoc.GetNode("inlinedAt"));
		for (int i < mLabels.Count)
		{
			if (mLabels[i].mEntity == entity)
			{
				mLabels[i].mInst = inst;
				return;
			}
		}
		mLabels.Add((entity, inst));
	}

	/// The first range from start on that has common instructions with the value, or -1.
	static int FindIntersection(MachineInstr first, MachineInstr end, List<LexicalScope.InsnRange> ranges, int start, InstructionOrdering ordering)
	{
		for (int i = start; i < ranges.Count; i++)
		{
			if ((end != null) && ordering.IsBefore(end, ranges[i].mFirst))
				return -1;
			if ((end != null) && !ordering.IsBefore(ranges[i].mLast, end))
				return i;
			if (ordering.IsBefore(first, ranges[i].mLast))
				return i;
		}
		return -1;
	}

	/// Removes values that no instruction in the scope of their variable can see.
	public void TrimLocationRanges(LexicalScopes scopes, InstructionOrdering ordering)
	{
		for (let variable in mVariables)
		{
			let entries = variable.mEntries;
			if (entries.IsEmpty)
				continue;
			let node = variable.mEntity.mNode.ScopeNode;
			LexicalScope lexicalScope;
			if (variable.mEntity.mInlinedAt != null)
				lexicalScope = scopes.FindInlinedScope(node, variable.mEntity.mInlinedAt);
			else
			{
				lexicalScope = scopes.FindRegularScope(node);
				// Variables of the function itself are visible everywhere.
				if ((lexicalScope != null) && lexicalScope.mNode.Is("DISubprogram"))
					continue;
			}
			if (lexicalScope == null)
				continue;
			let isRemoved = scope bool[entries.Count];
			let references = scope int[entries.Count];
			int range = 0;
			bool removesAny = false;
			for (int i < entries.Count)
			{
				let entry = entries[i];
				if (!entry.IsDbgValue)
					continue;
				if (entry.IsClosed)
					references[entry.mEndIndex]++;
				// Values that end others stay.
				if (references[i] > 0)
					continue;
				let end = entry.IsClosed ? entries[entry.mEndIndex].mInst : null;
				let found = FindIntersection(entry.mInst, end, lexicalScope.mRanges, range, ordering);
				if (found >= 0)
				{
					range = found;
					continue;
				}
				isRemoved[i] = true;
				removesAny = true;
				if (entry.IsClosed)
					references[entry.mEndIndex]--;
			}
			if (!removesAny)
				continue;
			let newIndices = scope int[entries.Count];
			int count = 0;
			for (int i < entries.Count)
			{
				if ((references[i] <= 0) && entries[i].mIsClobber)
					isRemoved[i] = true;
				newIndices[i] = count;
				if (!isRemoved[i])
					count++;
			}
			int next = 0;
			for (int i < entries.Count)
			{
				if (isRemoved[i])
					continue;
				var entry = entries[i];
				if (entry.IsClosed)
					entry.mEndIndex = newIndices[entry.mEndIndex];
				entries[next++] = entry;
			}
			entries.Count = next;
		}
	}
}
