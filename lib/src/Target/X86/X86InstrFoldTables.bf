// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86InstrFoldTables.cpp and llvm/include/llvm/Support/X86FoldTablesUtils.h
using System;
using System.Collections;

namespace BeefLLVM.Target;

/// How an instruction accesses memory in place of a register.
struct X86FoldTableEntry
{
	/// What it is looked up by.
	public int32 mKey;
	/// The other instruction.
	public int32 mOpcode;
	public uint16 mFlags;

	/// The operand that is the register or starts the address, known in tables for unfolding.
	public int Index => mFlags & 7;
	public bool FoldsLoad => (mFlags & X86FoldTables.cFoldedLoad) != 0;
	public bool FoldsStore => (mFlags & X86FoldTables.cFoldedStore) != 0;
	public uint64 MinAlign => (uint64)1 << ((mFlags >> 7) & 7);
	public bool IsBroadcast => (mFlags & X86FoldTables.cBroadcastMask) != 0;
	public int BroadcastBits
	{
		get
		{
			switch (mFlags & X86FoldTables.cBroadcastMask)
			{
			case X86FoldTables.cBroadcastW, X86FoldTables.cBroadcastSH:
				return 16;
			case X86FoldTables.cBroadcastD, X86FoldTables.cBroadcastSS:
				return 32;
			case X86FoldTables.cBroadcastQ, X86FoldTables.cBroadcastSD:
				return 64;
			default:
				return 0;
			}
		}
	}
}

/// Which instructions differ only in that one has a register where the other has memory.
static class X86FoldTables
{
	const String cData = Compiler.ReadText("data/x86-fold-tables.txt");

	public const uint16 cNoReverse = 1 << 3;
	public const uint16 cNoForward = 1 << 4;
	public const uint16 cFoldedLoad = 1 << 5;
	public const uint16 cFoldedStore = 1 << 6;
	public const uint16 cBroadcastMask = 7 << 10;
	public const uint16 cBroadcastW = 1 << 10;
	public const uint16 cBroadcastD = 2 << 10;
	public const uint16 cBroadcastQ = 3 << 10;
	public const uint16 cBroadcastSS = 4 << 10;
	public const uint16 cBroadcastSD = 5 << 10;
	public const uint16 cBroadcastSH = 6 << 10;

	typealias Table = Dictionary<int32, X86FoldTableEntry>;

	/// For instructions that also write the register, for operands 0 to 4, and for operands 1 to 4 that become broadcasts.
	static Table sTwoAddress = new .() ~ delete _;
	static Table[5] sOperands ~ { for (let table in _) delete table; };
	static Table[5] sBroadcasts ~ { for (let table in _) delete table; };
	/// By the instruction with memory.
	static Table sUnfold = new .() ~ delete _;
	/// By the instruction with memory, for those that can load one element instead.
	static Dictionary<int32, List<X86FoldTableEntry>> sBroadcastBySize = new .() ~ DeleteDictionaryAndValues!(_);

	static this()
	{
		for (int i < 5)
		{
			sOperands[i] = new .();
			sBroadcasts[i] = new .();
		}
		for (let line in cData.Split('\n', .RemoveEmptyEntries))
		{
			var numbers = line.Split(' ');
			let name = numbers.GetNext().Value;
			let digit = name[name.Length - 1] - '0';
			let isSize = name.StartsWith("BroadcastSize");
			let isBroadcast = !isSize && name.StartsWith("Broadcast");
			let isTwoAddress = name == "2Addr";
			let table = isTwoAddress ? sTwoAddress : isBroadcast ? sBroadcasts[digit] : sOperands[digit];
			X86FoldTableEntry entry = default;
			while (numbers.GetNext() case .Ok(let key))
			{
				entry.mKey += int32.Parse(key);
				entry.mOpcode += int32.Parse(numbers.GetNext());
				entry.mFlags = (.)int32.Parse(numbers.GetNext());
				if (!isSize)
				{
					table[entry.mKey] = entry;
					if ((entry.mFlags & cNoReverse) == 0)
					{
						let extra = isTwoAddress ? cFoldedLoad | cFoldedStore : (digit == 0) ? 0 : (uint16)digit | cFoldedLoad;
						sUnfold[entry.mOpcode] = .() { mKey = entry.mOpcode, mOpcode = entry.mKey, mFlags = (.)(entry.mFlags | extra) };
					}
				}
				// The tables for whole operands come before those for broadcasts.
				if ((isSize || isBroadcast) && (digit >= 2) && Find(sOperands[digit], entry.mKey, let whole))
				{
					if (!sBroadcastBySize.TryGetValue(whole.mOpcode, var list))
						sBroadcastBySize[whole.mOpcode] = list = new .();
					list.Add(.() { mKey = whole.mOpcode, mOpcode = entry.mOpcode, mFlags = whole.mFlags | entry.mFlags | (uint16)digit | cFoldedLoad });
				}
			}
		}
	}

	static bool Find(Table table, int opcode, out X86FoldTableEntry entry) => table.TryGetValue((.)opcode, out entry) && ((entry.mFlags & cNoForward) == 0);

	/// For an instruction with registers whose first two operands are the same memory after that.
	public static bool FindTwoAddress(int opcode, out X86FoldTableEntry entry) => Find(sTwoAddress, opcode, out entry);

	/// For an instruction with registers, one operand of which becomes memory.
	public static bool FindOperand(int opcode, int operand, out X86FoldTableEntry entry)
	{
		entry = default;
		return (operand < 5) && Find(sOperands[operand], opcode, out entry);
	}

	/// For an instruction with registers, one operand of which becomes a broadcast from memory.
	public static bool FindBroadcast(int opcode, int operand, out X86FoldTableEntry entry)
	{
		entry = default;
		return (operand >= 1) && (operand < 5) && Find(sBroadcasts[operand], opcode, out entry);
	}

	/// For an instruction with memory.
	public static bool FindUnfolded(int opcode, out X86FoldTableEntry entry) => sUnfold.TryGetValue((.)opcode, out entry);

	/// For an instruction with memory, the one that loads a single element of a number of bits.
	public static bool FindBroadcastBySize(int opcode, int bits, out X86FoldTableEntry entry)
	{
		entry = default;
		if (!sBroadcastBySize.TryGetValue((.)opcode, let list))
			return false;
		for (let candidate in list)
		{
			if (candidate.BroadcastBits == bits)
			{
				entry = candidate;
				return true;
			}
		}
		return false;
	}
}
