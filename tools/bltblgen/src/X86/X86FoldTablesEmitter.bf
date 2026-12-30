// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/X86FoldTablesEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes tables from x86 instructions on registers to those that take one of the operands from memory.
class X86FoldTablesEmitter
{
	struct Entry
	{
		public CodeGenInstruction mRegister;
		public CodeGenInstruction mMemory;
		public bool mNoReverse;
		public bool mNoForward;
		public bool mFoldsLoad;
		public bool mFoldsStore;
		public int mAlignment;
		/// The suffix of the type of the element that is broadcast, or empty.
		public StringView mBroadcast;

		public this(CodeGenInstruction register, CodeGenInstruction memory)
		{
			this = default;
			mAlignment = 1;
			mRegister = register;
			mMemory = memory;
		}
	}

	class FoldTable
	{
		public StringView mName;
		public Dictionary<CodeGenInstruction, Entry> mEntries = new .() ~ delete _;

		public this(StringView name)
		{
			mName = name;
		}

		public void Emit(String os)
		{
			os.AppendF($"static const X86FoldTableEntry {mName}[] = {{\n");
			let entries = scope List<Entry>(mEntries.Values);
			entries.Sort(scope (a, b) => a.mRegister.mEnumValue <=> b.mRegister.mEnumValue);
			for (let entry in entries)
			{
				os.AppendF($"  {{X86::{entry.mRegister.Name}, X86::{entry.mMemory.Name}, ");
				bool isFirst = true;
				void AddFlag(StringView flag)
				{
					if (!isFirst)
						os.Append('|');
					os.Append(flag);
					isFirst = false;
				}
				if (entry.mFoldsLoad)
					AddFlag("TB_FOLDED_LOAD");
				if (entry.mFoldsStore)
					AddFlag("TB_FOLDED_STORE");
				if (entry.mNoReverse)
					AddFlag("TB_NO_REVERSE");
				if (entry.mNoForward)
					AddFlag("TB_NO_FORWARD");
				if (entry.mAlignment != 1)
					AddFlag(scope $"TB_ALIGN_{entry.mAlignment}");
				if (!entry.mBroadcast.IsEmpty)
					AddFlag(scope $"TB_BCAST_{entry.mBroadcast}");
				if (isFirst)
					os.Append('0');
				os.Append("},\n");
			}
			os.Append("};\n\n");
		}
	}

	RecordKeeper mRecords;
	CodeGenTarget mTarget ~ delete _;
	int mVariant;
	/// Instructions whose form with memory loads and stores.
	FoldTable mTable2Addr = new .("Table2Addr") ~ delete _;
	/// Instructions whose form with memory loads or stores, by the operand.
	FoldTable[5] mTables = .(new .("Table0"), new .("Table1"), new .("Table2"), new .("Table3"), new .("Table4")) ~ { for (let table in _) delete table; };
	/// Instructions whose form with memory loads an element for all places of a vector, by the operand. There are none for the first one.
	FoldTable[5] mBroadcastTables = .(null, new .("BroadcastTable1"), new .("BroadcastTable2"), new .("BroadcastTable3"), new .("BroadcastTable4")) ~
		{ for (let table in _) delete table; };

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
		mVariant = mTarget.AsmWriter.GetInt("Variant");
	}

	static bool ContainsAny(StringView name, params StringView[] parts)
	{
		for (let part in parts)
		{
			if (name.Contains(part))
				return true;
		}
		return false;
	}

	/// The form with memory of a form with a register, or null if operands cannot be folded.
	static X86Form? GetMemoryForm(X86Form form)
	{
		switch (form)
		{
		case .MRMXr: return .MRMXm;
		case .MRMXrCC: return .MRMXmCC;
		case .MRMDestReg: return .MRMDestMem;
		case .MRMSrcReg: return .MRMSrcMem;
		case .MRMSrcReg4VOp3: return .MRMSrcMem4VOp3;
		case .MRMSrcRegOp4: return .MRMSrcMemOp4;
		case .MRMSrcRegCC: return .MRMSrcMemCC;
		default:
			if ((form >= .MRM0r) && (form <= .MRM7r))
				return (X86Form)((int)form - (int)X86Form.MRM0r + (int)X86Form.MRM0m);
			return null;
		}
	}

	static bool IsMemoryForm(X86Form form)
	{
		switch (form)
		{
		case .MRMXm, .MRMXmCC, .MRMDestMem, .MRMSrcMem, .MRMSrcMem4VOp3, .MRMSrcMemOp4, .MRMSrcMemCC: return true;
		default: return (form >= .MRM0m) && (form <= .MRM7m);
		}
	}

	/// The number of outputs and inputs in the record.
	static (int outs, int ins) CountOperands(CodeGenInstruction instruction) =>
		(instruction.mDef.GetDag("OutOperandList").Count, instruction.mDef.GetDag("InOperandList").Count);

	/// Whether an instruction with registers does the same as one with memory.
	bool IsMatch(X86InstructionInfo register, X86InstructionInfo memory, bool isBroadcast)
	{
		// The bit stands for a broadcast with memory, for rounding with registers, and for a new destination in MAP4.
		if (isBroadcast)
		{
			if (register.mHasEvexB || !memory.mHasEvexB)
				return false;
		}
		else if ((register.mHasEvexB || memory.mHasEvexB) && (register.mMap != X86InstructionInfo.cMap4))
			return false;
		if (GetMemoryForm(register.mForm) != memory.mForm)
			return false;

		let a = register, b = memory;
		if ((a.mEncoding != b.mEncoding) || (a.mOpcode != b.mOpcode) || (a.mPrefix != b.mPrefix) || (a.mMap != b.mMap) || (a.mOpSize != b.mOpSize) ||
			(a.mAdSize != b.mAdSize) || (a.mHasRexW != b.mHasRexW) || (a.mHasVex4V != b.mHasVex4V) || (a.mHasVexL != b.mHasVexL) ||
			(a.mIgnoresVexL != b.mIgnoresVexL) || (a.mIgnoresW != b.mIgnoresW) || (a.mHasEvexK != b.mHasEvexK) || (a.mHasEvexKZ != b.mHasEvexKZ) ||
			(a.mHasEvexL2 != b.mHasEvexL2) || (a.mHasEvexNF != b.mHasEvexNF))
			return false;
		for (let field in StringView[3]("hasEVEX_RC", "hasLockPrefix", "hasNoTrackPrefix"))
		{
			if (a.Def.GetBit(field) != b.Def.GetBit(field))
				return false;
		}
		// Unrelated instructions can have a similar encoding.
		if (X86InstructionInfo.GetMnemonic(a.mInstruction, mVariant, .. scope .()) != X86InstructionInfo.GetMnemonic(b.mInstruction, mVariant, .. scope .()))
			return false;

		// If memory is written, it is an input and the output disappears.
		let registerCounts = CountOperands(a.mInstruction), memoryCounts = CountOperands(b.mInstruction);
		let start = ((memoryCounts.outs + 1 == registerCounts.outs) && (memoryCounts.ins == registerCounts.ins)) ? 1 : 0;
		let registerOperands = a.mInstruction.mOperands.mItems, memoryOperands = b.mInstruction.mOperands.mItems;
		if (memoryOperands.Count + start > registerOperands.Count)
			return false;
		bool hasFolded = false;
		for (int i < memoryOperands.Count)
		{
			let registerDef = registerOperands[i + start].mDef, memoryDef = memoryOperands[i].mDef;
			if (registerDef == memoryDef)
				continue;
			if (!X86InstructionInfo.AreCompatible(registerDef, memoryDef))
				return false;
			if (X86InstructionInfo.IsRegister(registerDef) && X86InstructionInfo.IsRegister(memoryDef) &&
				(registerDef.Name.Contains("_NOREX") != memoryDef.Name.Contains("_NOREX")))
				return false;
			if (hasFolded)
				return false;
			hasFolded = true;
		}
		return hasFolded;
	}

	void AddEntry(FoldTable table, Entry entry, int operand, bool isManual)
	{
		var entry;
		let register = entry.mRegister;
		if (isManual)
		{
			table.mEntries[register] = entry;
			return;
		}
		if (table.mEntries.ContainsKey(register))
			mRecords.mDiag.Fatal(register.mDef, scope $"'{register.Name}' has two entries in {table.mName}");

		// Without the folding, a load has the size of the register. It must not become larger.
		let registerSize = X86InstructionInfo.GetRegisterSize(register.mOperands[operand].mDef);
		let memorySize = X86InstructionInfo.GetMemorySize(entry.mMemory.mOperands[operand].mDef);
		if (registerSize > memorySize)
			entry.mNoReverse = true;

		// A masked load must not become a load of everything, and simple stores are not taken apart.
		let name = register.Name;
		let maskLength = name.EndsWith("rkz") ? 2 : (name.EndsWith("rk") ? 1 : 0);
		let baseDef = (maskLength == 0) ? null : mRecords.GetDef(name.Substring(0, name.Length - maskLength));
		if ((baseDef ?? register.mDef).GetBit("isMoveReg") && ((baseDef != null) || entry.mFoldsStore))
			entry.mNoReverse = true;

		int GetByte(StringView field)
		{
			if (register.mDef.GetBits(field).ToInt() case .Ok(let value))
				return (uint8)value;
			mRecords.mDiag.Fatal(register.mDef, scope $"'{name}': field '{field}' is not a constant byte");
		}
		if (ContainsAny(name, "MOVDQA", "MOVAPS", "MOVAPD", "MOVNTPS", "MOVNTPD", "MOVNTDQ", "MOVNTDQA"))
			entry.mAlignment = GetByte("VectSize");
		else if ((GetByte("OpEncBits") == 0) && (memorySize > 64) &&
			!ContainsAny(name, "MOVDQU", "MOVUPS", "MOVUPD", "PCMPESTRM", "PCMPESTRI", "PCMPISTRM", "PCMPISTRI"))
			entry.mAlignment = 16;
		// It is not known whether an expansion comes from an intrinsic that loads fewer elements.
		if (name.Contains("EXPAND"))
			entry.mNoReverse = true;
		table.mEntries[register] = entry;
	}

	void AddBroadcast(FoldTable table, Entry entry)
	{
		var entry;
		let register = entry.mRegister;
		if ((table == null) || table.mEntries.ContainsKey(register))
			mRecords.mDiag.Fatal(register.mDef, scope $"no place for the broadcast entry of '{register.Name}'");
		for (let arg in entry.mMemory.mDef.GetDag("InOperandList").Args)
		{
			switch (arg.ToString(.. scope .()))
			{
			case "i16mem": entry.mBroadcast = "W";
			case "i32mem": entry.mBroadcast = "D";
			case "i64mem": entry.mBroadcast = "Q";
			case "f16mem": entry.mBroadcast = "SH";
			case "f32mem": entry.mBroadcast = "SS";
			case "f64mem": entry.mBroadcast = "SD";
			}
			if (!entry.mBroadcast.IsEmpty)
				break;
		}
		if (entry.mBroadcast.IsEmpty)
			mRecords.mDiag.Fatal(entry.mMemory.mDef, scope $"unknown memory operand for the broadcast in '{entry.mMemory.Name}'");
		table.mEntries[register] = entry;
	}

	/// Finds the table for a pair of instructions and adds the entry to it.
	void Add(Entry entry, bool isManual, bool isBroadcast)
	{
		var entry;
		let register = entry.mRegister, memory = entry.mMemory;
		for (let field in StringView[2]("Uses", "Defs"))
		{
			let registerDefs = register.mDef.GetListOfDefs(field, .. scope .()), memoryDefs = memory.mDef.GetListOfDefs(field, .. scope .());
			bool isSame = registerDefs.Count == memoryDefs.Count;
			for (int i = 0; isSame && (i < registerDefs.Count); i++)
				isSame = registerDefs[i] == memoryDefs[i];
			if (!isSame)
				mRecords.mDiag.Fatal(register.mDef, scope $"Uses/Defs couldn't be changed after folding {register.Name} to {memory.Name}");
		}

		let (registerOuts, registerIns) = CountOperands(register);
		let (memoryOuts, memoryIns) = CountOperands(memory);
		let registerOperands = register.mOperands.mItems, memoryOperands = memory.mOperands.mItems;
		if ((memoryOuts == 0) && (registerOuts == 1) && (memoryIns == registerIns))
		{
			// Instructions that load and store are not taken apart.
			entry.mNoReverse = true;
			AddEntry(mTable2Addr, entry, 0, isManual);
		}
		else if ((memoryIns == registerIns) && (memoryOuts == registerOuts))
		{
			for (int i = registerOuts; i < registerOperands.Count; i++)
			{
				let registerDef = registerOperands[i].mDef;
				if ((!X86InstructionInfo.IsRegister(registerDef) && !registerDef.IsSubClassOf("RegClassByHwMode")) ||
					!X86InstructionInfo.IsMemory(memoryOperands[i].mDef) || (i >= mTables.Count))
					continue;
				if (isBroadcast)
					AddBroadcast(mBroadcastTables[i], entry);
				else
				{
					entry.mFoldsLoad |= i == 0;
					AddEntry(mTables[i], entry, i, isManual);
				}
				return;
			}
		}
		else if ((memoryIns == registerIns + 1) && (memoryOuts + 1 == registerOuts))
		{
			let registerDef = registerOperands[registerOuts - 1].mDef, memoryDef = memoryOperands[registerOuts - 1].mDef;
			if (X86InstructionInfo.IsRegister(registerDef) && X86InstructionInfo.IsMemory(memoryDef) &&
				(X86InstructionInfo.GetRegisterSize(registerDef) == X86InstructionInfo.GetMemorySize(memoryDef)))
			{
				entry.mFoldsStore = true;
				AddEntry(mTables[0], entry, 0, isManual);
			}
		}
	}

	/// Takes the first instruction with registers that does the same as one with memory out of a list and adds an entry.
	void Match(List<X86InstructionInfo> registers, X86InstructionInfo memory, bool isBroadcast)
	{
		for (let info in registers)
		{
			if (!IsMatch(info, memory, isBroadcast))
				continue;
			var register = info.mInstruction;
			let name = register.Name;
			if (name.EndsWith("_REV") || name.EndsWith("_alt"))
			{
				let def = mRecords.GetDef(name.Substring(0, name.Length - 4));
				if (def != null)
					register = mTarget.GetInstruction(def);
			}
			registers.RemoveAt(@info.Index);
			Add(.(register, memory.mInstruction), false, isBroadcast);
			return;
		}
	}

	public void Run(String os)
	{
		let excluded = scope HashSet<StringView>();
		for (let name in X86ManualTables.cNotFoldable.Split('\n'))
			excluded.Add(name);

		let infos = scope List<X86InstructionInfo>();
		let memoryInstructions = scope List<X86InstructionInfo>();
		// By the opcode. An instruction can have one entry with a broadcast and one without.
		let registerInstructions = scope List<X86InstructionInfo>[256], broadcastInstructions = scope List<X86InstructionInfo>[256];
		for (int i < 256)
		{
			registerInstructions[i] = new .();
			broadcastInstructions[i] = new .();
		}
		defer
		{
			for (int i < 256)
			{
				delete registerInstructions[i];
				delete broadcastInstructions[i];
			}
			ClearAndDeleteItems!(infos);
		}
		for (let instruction in mTarget.Instructions)
		{
			let def = instruction.mDef;
			if (!def.IsSubClassOf("X86Inst") || def.GetBit("isAsmParserOnly") || excluded.Contains(instruction.Name))
				continue;
			// Registers of the x87 stack cannot be folded, and ptr_rc_tailcall has no known size.
			bool hasSpecial = false;
			for (let operand in instruction.mOperands.mItems)
			{
				let name = operand.mDef.Name;
				hasSpecial |= (name == "RST") || (name == "RSTi") || (name == "ptr_rc_tailcall");
			}
			if (hasSpecial)
				continue;
			let info = new X86InstructionInfo(instruction);
			infos.Add(info);
			if (info.mIsPromoted)
				continue;
			if (IsMemoryForm(info.mForm))
				memoryInstructions.Add(info);
			else if (GetMemoryForm(info.mForm).HasValue)
			{
				registerInstructions[info.mOpcode].Add(info);
				broadcastInstructions[info.mOpcode].Add(info);
			}
		}

		for (let memory in memoryInstructions)
		{
			Match(registerInstructions[memory.mOpcode], memory, false);
			let name = memory.mInstruction.Name;
			if (name.Contains("mb") || name.Contains("mib"))
				Match(broadcastInstructions[memory.mOpcode], memory, true);
		}

		for (let line in X86ManualTables.cFoldable.Split('\n'))
		{
			Entry entry = .(null, null);
			for (let word in line.Split(' '))
			{
				switch (word)
				{
				case "NoReverse": entry.mNoReverse = true;
				case "NoForward": entry.mNoForward = true;
				case "Load": entry.mFoldsLoad = true;
				case "Store": entry.mFoldsStore = true;
				default:
					let def = mRecords.GetDef(word);
					if (def == null)
						mRecords.mDiag.Fatal(scope $"the instruction '{word}' to fold does not exist");
					let instruction = mTarget.GetInstruction(def);
					if (entry.mRegister == null)
						entry.mRegister = instruction;
					else
						entry.mMemory = instruction;
				}
			}
			Add(entry, true, false);
		}

		mTable2Addr.Emit(os);
		for (let table in mTables)
			table.Emit(os);
		for (let table in mBroadcastTables)
			table?.Emit(os);
	}
}
