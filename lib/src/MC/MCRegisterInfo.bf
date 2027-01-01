// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/MC/MCRegisterInfo.h
using System;
using System.Collections;

namespace BeefLLVM.MC;

/// Number of a physical register, 0 for none.
typealias MCRegister = uint16;

class MCRegisterClass
{
	public uint16 mID;
	public StringView mName;
	/// Sizes and alignment in bits.
	public int32 mRegSize;
	public int32 mSpillSize;
	public int32 mSpillAlignment;
	public int8 mCopyCost;
	public bool mAllocatable;
	/// Names of the value types that fit, for example "i64" or "v4f32".
	public Span<StringView> mTypes;
	/// In allocation order.
	public Span<MCRegister> mRegisters;
	uint8[] mMembers ~ delete _;

	public this(int numRegisters)
	{
		mMembers = new .[(numRegisters + 7) / 8];
	}

	public void SetRegisters(Span<MCRegister> registers)
	{
		mRegisters = registers;
		for (let register in registers)
			mMembers[register >> 3] |= (uint8)(1 << (register & 7));
	}

	public bool Contains(MCRegister register) => (mMembers[register >> 3] & (1 << (register & 7))) != 0;
}

/// The registers of a target, read from the text a generator in scripts/gen wrote.
class MCRegisterInfo
{
	public struct SubReg
	{
		public uint8 mIndex;
		public MCRegister mRegister;
	}

	public struct SubRegIndex
	{
		public StringView mName;
		/// In bits, -1 if the parts are not contiguous or have no fixed place.
		public int16 mOffset;
		public int16 mSize;
	}

	struct Register
	{
		public StringView mName;
		public StringView mAsmName;
		public uint16 mEncoding;
		public int16 mDwarfNumber;
		public Span<SubReg> mSubRegs;
		public Span<MCRegister> mSuperRegs;
	}

	BumpAllocator mAlloc = new .() ~ delete _;
	List<Register> mRegisters = new .() ~ delete _;
	List<SubRegIndex> mSubRegIndices = new .() ~ delete _;
	List<MCRegisterClass> mClasses = new .() ~ delete _;
	/// The register of every DWARF number.
	List<MCRegister> mDwarfToRegister = new .() ~ delete _;
	/// The return address register, a pseudo register number of the unwind tables.
	MCRegister mRARegister;

	/// dwarfFlavour chooses among the DWARF numbers of a register.
	public this(StringView text, MCRegister raRegister, int dwarfFlavour = 0)
	{
		mRARegister = raRegister;
		mSubRegIndices.Add(.());
		let fields = scope List<StringView>();
		let classLines = scope List<StringView>();
		for (let line in text.Split('\n', .RemoveEmptyEntries))
		{
			fields.Clear();
			for (let field in line.Split(' '))
				fields.Add(field);
			switch (fields[0])
			{
			case "I": mSubRegIndices.Add(.() { mName = fields[1], mOffset = (.)ParseInt(fields[2]), mSize = (.)ParseInt(fields[3]) });
			case "R":
				let subRegs = scope List<SubReg>();
				if (fields[5] != "-")
				{
					for (let pair in fields[5].Split(','))
					{
						let colon = pair.IndexOf(':');
						subRegs.Add(.() { mIndex = (.)ParseInt(pair.Substring(0, colon)), mRegister = (.)ParseInt(pair.Substring(colon + 1)) });
					}
				}
				var dwarfText = fields[4];
				for (int i < dwarfFlavour)
					dwarfText.RemoveFromStart(dwarfText.IndexOf(',') + 1);
				if (dwarfText.IndexOf(',') >= 0)
					dwarfText.RemoveToEnd(dwarfText.IndexOf(','));
				let dwarf = ParseInt(dwarfText);
				if (dwarf >= 0)
				{
					while (mDwarfToRegister.Count <= dwarf)
						mDwarfToRegister.Add(0);
					if (mDwarfToRegister[dwarf] == 0)
						mDwarfToRegister[dwarf] = (.)mRegisters.Count;
				}
				mRegisters.Add(.() { mName = fields[1], mAsmName = (fields[2] == "-") ? "" : fields[2], mEncoding = (.)ParseInt(fields[3]),
					mDwarfNumber = (.)dwarf, mSubRegs = Copy(subRegs) });
			case "C": classLines.Add(line);
			default: Runtime.FatalError("malformed register table");
			}
		}
		for (let line in classLines)
			ReadClass(line);
		SetSuperRegs();
	}

	static int ParseInt(StringView text) => (int)int32.Parse(text).Get();

	Span<T> Copy<T>(List<T> list) where T : struct
	{
		if (list.IsEmpty)
			return .();
		let result = new:mAlloc T[list.Count]*;
		list.CopyTo(.(result, list.Count));
		return .(result, list.Count);
	}

	void ReadClass(StringView line)
	{
		let fields = scope List<StringView>();
		for (let field in line.Split(' '))
			fields.Add(field);
		let types = scope List<StringView>();
		if (fields[7] != "-")
		{
			for (let type in fields[7].Split(','))
				types.Add(type);
		}
		let registers = scope List<MCRegister>();
		for (let register in fields[8].Split(','))
			registers.Add((.)ParseInt(register));
		let regClass = new:mAlloc MCRegisterClass(mRegisters.Count);
		regClass.mID = (.)mClasses.Count;
		regClass.mName = fields[1];
		regClass.mRegSize = (.)ParseInt(fields[2]);
		regClass.mSpillSize = (.)ParseInt(fields[3]);
		regClass.mSpillAlignment = (.)ParseInt(fields[4]);
		regClass.mCopyCost = (.)ParseInt(fields[5]);
		regClass.mAllocatable = fields[6] == "1";
		regClass.mTypes = Copy(types);
		regClass.SetRegisters(Copy(registers));
		mClasses.Add(regClass);
	}

	void SetSuperRegs()
	{
		let supers = scope List<MCRegister>();
		let counts = scope int32[mRegisters.Count];
		for (let register in mRegisters)
		{
			for (let sub in register.mSubRegs)
				counts[sub.mRegister]++;
		}
		for (int i < mRegisters.Count)
		{
			supers.Clear();
			if (counts[i] != 0)
			{
				for (int candidate < mRegisters.Count)
				{
					for (let sub in mRegisters[candidate].mSubRegs)
					{
						if (sub.mRegister == i)
							supers.Add((.)candidate);
					}
				}
			}
			mRegisters[i].mSuperRegs = Copy(supers);
		}
	}

	public int NumRegisters => mRegisters.Count;
	public int NumRegClasses => mClasses.Count;
	public MCRegister RARegister => mRARegister;

	/// The upstream name, for example "RAX".
	public StringView GetName(MCRegister register) => mRegisters[register].mName;
	/// The name in assembly, without '%'.
	public StringView GetAsmName(MCRegister register) => mRegisters[register].mAsmName;
	/// The number in machine code.
	public uint16 GetEncodingValue(MCRegister register) => mRegisters[register].mEncoding;
	/// The number in .eh_frame, negative if there is none.
	public int GetDwarfRegNum(MCRegister register) => mRegisters[register].mDwarfNumber;
	/// The register with a number in .eh_frame, or 0.
	public MCRegister GetRegisterFromDwarf(int64 number) => ((number >= 0) && (number < mDwarfToRegister.Count)) ? mDwarfToRegister[(.)number] : 0;

	/// All registers contained in register, itself excluded, with their indices.
	public Span<SubReg> GetSubRegs(MCRegister register) => mRegisters[register].mSubRegs;
	/// All registers that contain register, itself excluded.
	public Span<MCRegister> GetSuperRegs(MCRegister register) => mRegisters[register].mSuperRegs;
	/// The part of register an index names, or 0.
	public MCRegister GetSubReg(MCRegister register, int index)
	{
		for (let sub in mRegisters[register].mSubRegs)
		{
			if (sub.mIndex == index)
				return sub.mRegister;
		}
		return 0;
	}

	/// The index with which part is contained in register, or 0.
	public int GetSubRegIndex(MCRegister register, MCRegister part)
	{
		for (let sub in mRegisters[register].mSubRegs)
		{
			if (sub.mRegister == part)
				return sub.mIndex;
		}
		return 0;
	}

	/// The register of regClass of which register is the part with this index, or 0.
	public MCRegister GetMatchingSuperReg(MCRegister register, int index, MCRegisterClass regClass)
	{
		for (let candidate in mRegisters[register].mSuperRegs)
		{
			if (regClass.Contains(candidate) && (GetSubReg(candidate, index) == register))
				return candidate;
		}
		return 0;
	}

	/// Whether the registers share any bit.
	public bool RegsOverlap(MCRegister a, MCRegister b)
	{
		if ((a == b) || (GetSubRegIndex(a, b) != 0) || (GetSubRegIndex(b, a) != 0))
			return a != 0;
		for (let subA in mRegisters[a].mSubRegs)
		{
			if (GetSubRegIndex(b, subA.mRegister) != 0)
				return true;
		}
		return false;
	}

	public SubRegIndex GetSubRegIndexInfo(int index) => mSubRegIndices[index];
	public MCRegisterClass GetRegClass(int id) => mClasses[id];
}
