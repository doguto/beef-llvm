// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86InstrInfo.cpp and llvm/lib/Target/X86/X86ReplaceableInstrs.def
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Instructions that do the same in the domains of floats (1), doubles (2) and integers (3).
static class X86ExecutionDomains
{
	/// Written by scripts/gen/x86_execution_domains.py.
	const String cData = Compiler.ReadText("data/x86-execution-domains.txt");

	public class Table
	{
		/// The instructions of one row for each domain. The last one, for integers of 64 bits, is 0 if there are none.
		public List<int32[4]> mRows = new .() ~ delete _;
		/// The number of the first row that has an instruction (shifted by 2) in a domain.
		public Dictionary<int, int32> mPlaces = new .() ~ delete _;

		public int32[4]? Find(int opcode, int domain) => mPlaces.TryGetValue((opcode << 2) | domain, let place) ? mRows[place] : null;
	}

	static Dictionary<StringView, Table> sTables = new .() ~ DeleteDictionaryAndValues!(_);
	public static readonly Table sAll, sAVX2, sFP, sInsertExtract, sBlend, sBlendAVX2, sAVX512, sDQ, sDQMasked, sCustomLogic;

	static this()
	{
		for (let line in cData.Split('\n'))
		{
			if (line.IsEmpty)
				continue;
			var parts = line.Split(' ');
			let table = new Table();
			sTables[parts.GetNext()] = table;
			for (let row in parts)
			{
				int32[4] opcodes = default;
				for (let part in row.Split(','))
					opcodes[@part.MatchIndex] = int32.Parse(part);
				for (int i < 4)
				{
					if (opcodes[i] != 0)
						table.mPlaces.TryAdd((opcodes[i] << 2) | Math.Min(i + 1, 3), (.)table.mRows.Count);
				}
				table.mRows.Add(opcodes);
			}
		}
		sAll = sTables["Instrs"];
		sAVX2 = sTables["InstrsAVX2"];
		sFP = sTables["InstrsFP"];
		sInsertExtract = sTables["InstrsAVX2InsertExtract"];
		sBlend = sTables["BlendInstrs"];
		sBlendAVX2 = sTables["BlendAVX2Instrs"];
		sAVX512 = sTables["InstrsAVX512"];
		sDQ = sTables["InstrsAVX512DQ"];
		sDQMasked = sTables["InstrsAVX512DQMasked"];
		sCustomLogic = sTables["CustomAVX512LogicInstrs"];
	}
}

extension X86InstrInfo
{
	/// Bit masks of domains.
	const uint32 cFloats = 6;
	const uint32 cAllDomains = 14;

	static int GetDomain(MachineInstr inst) => (int)(inst.mDesc.mTSFlags >> X86II.SSEDomainShift) & 3;

	/// The elements that the immediate of a blend chooses from, and whether it has 256 bits. No elements if this is not a blend.
	static (int, bool) GetBlendShape(int opcode)
	{
		switch (opcode)
		{
		case X86.BLENDPDrmi, X86.BLENDPDrri, X86.VBLENDPDrmi, X86.VBLENDPDrri: return (2, false);
		case X86.VBLENDPDYrmi, X86.VBLENDPDYrri: return (4, true);
		case X86.BLENDPSrmi, X86.BLENDPSrri, X86.VBLENDPSrmi, X86.VBLENDPSrri, X86.VPBLENDDrmi, X86.VPBLENDDrri: return (4, false);
		case X86.VBLENDPSYrmi, X86.VBLENDPSYrri, X86.VPBLENDDYrmi, X86.VPBLENDDYrri: return (8, true);
		case X86.PBLENDWrmi, X86.PBLENDWrri, X86.VPBLENDWrmi, X86.VPBLENDWrri: return (8, false);
		// The same for both halves.
		case X86.VPBLENDWYrmi, X86.VPBLENDWYrri: return (16, true);
		default: return (0, false);
		}
	}

	/// Changes a mask with a bit for each element into one for elements of another size. Returns false if that is not possible.
	static bool AdjustBlendMask(uint32 mask, int count, int newCount, out uint32 result)
	{
		result = 0;
		if ((count % newCount) == 0)
		{
			let scale = count / newCount;
			let whole = (uint32)(((uint32)1 << scale) - 1);
			for (int i < newCount)
			{
				let part = (mask >> (i * scale)) & whole;
				if (part == whole)
					result |= (uint32)1 << i;
				else if (part != 0)
					return false;
			}
			return true;
		}
		let scale = newCount / count;
		let whole = (uint32)(((uint32)1 << scale) - 1);
		for (int i < count)
		{
			if ((mask & ((uint32)1 << i)) != 0)
				result |= whole << (i * scale);
		}
		return true;
	}

	/// Bitwise operations on 32-bit or 64-bit elements that need AVX512DQ for floats.
	static bool IsCustomLogic(int opcode)
	{
		switch (opcode)
		{
		case X86.VPANDDZ128rr, X86.VPANDDZ128rm, X86.VPANDDZ256rr, X86.VPANDDZ256rm, X86.VPANDQZ128rr, X86.VPANDQZ128rm, X86.VPANDQZ256rr, X86.VPANDQZ256rm,
			X86.VPANDNDZ128rr, X86.VPANDNDZ128rm, X86.VPANDNDZ256rr, X86.VPANDNDZ256rm, X86.VPANDNQZ128rr, X86.VPANDNQZ128rm, X86.VPANDNQZ256rr,
			X86.VPANDNQZ256rm, X86.VPORDZ128rr, X86.VPORDZ128rm, X86.VPORDZ256rr, X86.VPORDZ256rm, X86.VPORQZ128rr, X86.VPORQZ128rm, X86.VPORQZ256rr,
			X86.VPORQZ256rm, X86.VPXORDZ128rr, X86.VPXORDZ128rm, X86.VPXORDZ256rr, X86.VPXORDZ256rm, X86.VPXORQZ128rr, X86.VPXORQZ128rm, X86.VPXORQZ256rr,
			X86.VPXORQZ256rm:
			return true;
		default: return false;
		}
	}

	static bool HasSameSources(MachineInstr inst) =>
		(inst[1].Reg == inst[2].Reg) && (inst[0].SubReg == 0) && (inst[1].SubReg == 0) && (inst[2].SubReg == 0);

	/// The domains that depend on more than the opcode.
	uint32 GetCustomDomains(MachineInstr inst)
	{
		let count = inst.mDesc.NumOperands;
		let (elements, is256) = GetBlendShape(inst.Opcode);
		if (elements != 0)
		{
			if (!inst[count - 1].IsImm)
				return 0;
			let mask = (uint32)inst[count - 1].Imm;
			// The halves of a word blend share the mask.
			let maskSize = Math.Min(elements, 8);
			uint32 result = 0;
			if (AdjustBlendMask(mask, maskSize, is256 ? 8 : 4, ?))
				result |= 2;
			if (AdjustBlendMask(mask, maskSize, is256 ? 4 : 2, ?))
				result |= 4;
			if (!is256 || mSubtarget.HasAVX2)
				result |= 8;
			return result;
		}
		if (IsCustomLogic(inst.Opcode))
		{
			// They can use the VEX encoding if there are no high registers.
			if (mSubtarget.HasDQI || NeedsEvex(inst[0].Reg) || NeedsEvex(inst[1].Reg) || ((count == 3) && NeedsEvex(inst[2].Reg)))
				return 0;
			return cAllDomains;
		}
		switch (inst.Opcode)
		{
		case X86.MOVHLPSrr: return HasSameSources(inst) ? cFloats : 0;
		case X86.SHUFPDrri: return cFloats;
		default: return 0;
		}
	}

	void SetBlendDomain(MachineInstr inst, int domain, int elements, bool is256)
	{
		let index = inst.mDesc.NumOperands - 1;
		if (!inst[index].IsImm)
			return;
		var mask = (uint32)inst[index].Imm & 255;
		if (elements == 16)
			mask |= mask << 8;
		var result = mask;
		let current = GetDomain(inst);
		var row = X86ExecutionDomains.sBlend.Find(inst.Opcode, current) ?? X86ExecutionDomains.sBlendAVX2.Find(inst.Opcode, current).Value;
		if (domain == 1)
			AdjustBlendMask(mask, elements, is256 ? 8 : 4, out result);
		else if (domain == 2)
			AdjustBlendMask(mask, elements, is256 ? 4 : 2, out result);
		else if (!mSubtarget.HasAVX2)
			AdjustBlendMask(mask, elements, 8, out result);
		else if (elements / (is256 ? 2 : 1) != 8)
		{
			// Blends of 32-bit elements are faster than those of words.
			row = X86ExecutionDomains.sBlendAVX2.Find(inst.Opcode, current).Value;
			AdjustBlendMask(mask, elements, is256 ? 8 : 4, out result);
		}
		inst.mDesc = Get(row[domain - 1]);
		inst[index].Imm = result & 255;
	}

	/// Returns false if only the opcode has to be changed.
	bool SetCustomDomain(MachineInstr inst, int domain)
	{
		let current = GetDomain(inst);
		let (elements, is256) = GetBlendShape(inst.Opcode);
		if (elements != 0)
		{
			SetBlendDomain(inst, domain, elements, is256);
			return true;
		}
		if (IsCustomLogic(inst.Opcode))
		{
			if (mSubtarget.HasDQI)
				return false;
			let row = X86ExecutionDomains.sCustomLogic.Find(inst.Opcode, current).Value;
			inst.mDesc = Get(row[((domain == 3) && ((current == 1) || (row[3] == inst.Opcode))) ? 3 : domain - 1]);
			return true;
		}
		switch (inst.Opcode)
		{
		case X86.UNPCKHPDrr, X86.MOVHLPSrr:
			if ((domain != current) && (domain != 3) && HasSameSources(inst))
			{
				// Each is the other one with exchanged operands.
				Commute(inst);
				return true;
			}
			return inst.Opcode == X86.MOVHLPSrr;
		case X86.SHUFPDrri:
			if (domain == 1)
			{
				let mask = inst[3].Imm;
				inst[3].Imm = 0x44 | (((mask & 1) != 0) ? 0x0A : 0) | (((mask & 2) != 0) ? 0xA0 : 0);
				inst.mDesc = Get(X86.SHUFPSrri);
			}
			return true;
		default: return false;
		}
	}

	public override (int, uint32) GetExecutionDomain(MachineInstr inst)
	{
		let domain = GetDomain(inst);
		if (domain == 0)
			return (0, 0);
		let opcode = inst.Opcode;
		let custom = GetCustomDomains(inst);
		if (custom != 0)
			return (domain, custom);
		if (X86ExecutionDomains.sAll.Find(opcode, domain) != null)
			return (domain, cAllDomains);
		if (X86ExecutionDomains.sAVX2.Find(opcode, domain) != null)
			return (domain, mSubtarget.HasAVX2 ? cAllDomains : cFloats);
		if (X86ExecutionDomains.sFP.Find(opcode, domain) != null)
			return (domain, cFloats);
		// Without AVX2 there is only one instruction, which then does not have a domain.
		if (X86ExecutionDomains.sInsertExtract.Find(opcode, domain) != null)
			return mSubtarget.HasAVX2 ? (domain, cAllDomains) : (0, 0);
		if (X86ExecutionDomains.sAVX512.Find(opcode, domain) != null)
			return (domain, cAllDomains);
		if (mSubtarget.HasDQI)
		{
			if (X86ExecutionDomains.sDQ.Find(opcode, domain) != null)
				return (domain, cAllDomains);
			// The mask must be for elements of the same size.
			if (let row = X86ExecutionDomains.sDQMasked.Find(opcode, domain))
				return (domain, ((domain == 1) || ((domain == 3) && (row[3] == opcode))) ? 10 : 12);
		}
		return (domain, 0);
	}

	public override void SetExecutionDomain(MachineInstr inst, int domain)
	{
		if (SetCustomDomain(inst, domain))
			return;
		let current = GetDomain(inst);
		let opcode = inst.Opcode;
		int column = domain - 1;
		var row = X86ExecutionDomains.sAll.Find(opcode, current) ?? X86ExecutionDomains.sAVX2.Find(opcode, current) ??
			X86ExecutionDomains.sFP.Find(opcode, current) ?? X86ExecutionDomains.sInsertExtract.Find(opcode, current);
		if (row == null)
		{
			// Integers of 64 bits stay such.
			row = X86ExecutionDomains.sAVX512.Find(opcode, current);
			if ((row != null) && (domain == 3) && (row.Value[3] == opcode))
				column = 3;
		}
		if (row == null)
		{
			row = X86ExecutionDomains.sDQ.Find(opcode, current) ?? X86ExecutionDomains.sDQMasked.Find(opcode, current);
			if ((domain == 3) && ((current == 1) || (row.Value[3] == opcode)))
				column = 3;
		}
		inst.mDesc = Get(row.Value[column]);
	}

	/// The first operand of the address, or -1.
	public static int GetFirstAddressOperand(MachineInstr inst)
	{
		let desc = inst.mDesc;
		if (!X86II.IsPseudo(desc.mTSFlags))
		{
			let index = X86II.GetMemoryOperandNo(desc.mTSFlags);
			return (index >= 0) ? index + X86II.GetOperandBias(desc) : -1;
		}
		for (int i < desc.NumOperands - X86.AddrNumOperands)
		{
			if (desc.mOperands[i].mType == .Memory)
				return i;
		}
		return -1;
	}

	/// Whether the instruction works on the x87 register stack. Calls and inline assembler are not counted, although they may name these registers.
	public static bool IsX87(MachineInstr inst)
	{
		if (inst.IsCall || inst.IsInlineAsm)
			return false;
		for (let operand in ref inst.mOperands)
		{
			let register = operand.IsReg ? operand.Reg.PhysicalOrNone : 0;
			if ((register == X86.FPCW) || (register == X86.FPSW) || ((register >= X86.ST0) && (register <= X86.ST7)))
				return true;
		}
		return false;
	}

	// False dependencies

	public override int GetUndefRegClearance(MachineInstr inst, int operand) =>
		(inst[operand].Reg.IsPhysical && HasUndefRegUpdate(inst.Opcode, operand)) ? cUndefRegClearance : 0;

	public override int GetPartialRegUpdateClearance(MachineInstr inst, int operand)
	{
		if ((operand != 0) || !inst[0].IsReg)
			return 0;
		let register = inst[0].Reg;
		// Instructions with a new destination write the whole register, unless they are replaced by shorter ones later.
		let isPartialNDD = X86II.HasNewDataDest(inst.mDesc.mTSFlags) && register.IsPhysical &&
			(mRegisterInfo.GetRegClass(X86RegClass.GR8).Contains(register.Physical) || mRegisterInfo.GetRegClass(X86RegClass.GR16).Contains(register.Physical));
		if (!isPartialNDD && !HasPartialRegUpdate(inst.Opcode, mSubtarget))
			return 0;
		let isRead = register.IsVirtual ? inst[0].ReadsReg || inst.ReadsVirtual(register) : inst.ReadsRegister(register, mRegisterInfo);
		return (isRead == isPartialNDD) ? cPartialRegUpdateClearance : 0;
	}

	public override void BreakPartialRegDependency(MachineInstr inst, int operand)
	{
		let register = inst[operand].Reg;
		// It has been cleared for another operand already.
		if (inst.KillsRegister(register, mRegisterInfo))
			return;
		let func = inst.Func;
		bool IsIn(int regClass) => mRegisterInfo.GetRegClass(regClass).Contains(register.Physical);
		void Clear(int opcode, int subReg)
		{
			let part = (subReg == 0) ? register.Physical : mRegisterInfo.GetSubReg(register.Physical, subReg);
			let zero = func.Build(inst.mParent, inst, opcode, inst.mDebugLoc).Def(part).Use(part, .Undef).Use(part, .Undef);
			if (subReg != 0)
				zero.ImplicitDef(register);
			inst.AddRegisterKilled(register, mRegisterInfo, true);
		}
		if (IsIn(X86RegClass.VR128))
			Clear(mSubtarget.HasAVX ? X86.VXORPSrr : X86.XORPSrr, 0);
		else if (IsIn(X86RegClass.VR256))
			Clear(X86.VXORPSrr, X86.sub_xmm);
		else if (IsIn(X86RegClass.VR128X))
		{
			// Without VLX the instruction would need 512 bits.
			if (mSubtarget.HasVLX)
				Clear(X86.VPXORDZ128rr, 0);
		}
		else if (IsIn(X86RegClass.VR256X) || IsIn(X86RegClass.VR512))
		{
			if (mSubtarget.HasVLX)
				Clear(X86.VPXORDZ128rr, X86.sub_xmm);
		}
		else if (IsIn(X86RegClass.GR64))
			Clear(X86.XOR32rr, X86.sub_32bit);
		else if (IsIn(X86RegClass.GR32))
			Clear(X86.XOR32rr, 0);
		else if ((IsIn(X86RegClass.GR16) || IsIn(X86RegClass.GR8)) && X86II.HasNewDataDest(inst.mDesc.mTSFlags))
		{
			// Keeps the instruction from being replaced by one that writes only a part.
			let whole = X86Operand.GetSubSuperRegister(register.Physical, 64);
			if (!inst.DefinesRegister(whole, null))
				inst.ImplicitDef(whole);
		}
	}
}
