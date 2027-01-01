// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/X86MCCodeEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Encodes instructions of 64-bit code. 16-bit addressing is an error.
class X86MCCodeEmitter : MCCodeEmitter
{
	enum PrefixKind : uint8
	{
		case None, REX, REX2, XOP, VEX2, VEX3, EVEX;
	}

	/// Collects the fields of the REX, REX2, VEX, XOP and EVEX prefixes. Encodings of registers have five bits.
	struct Prefix
	{
		public PrefixKind mKind;
		/// The bits of the encodings the ModRM and SIB bytes have no room for: R of reg, X of index, B of base or rm.
		public uint8 mW, mR, mX, mB, mR2, mX2, mB2;
		/// REX2: the opcode is in map 0F.
		public uint8 mM;
		public uint8 mVVVV, mL, mPP, mMap;
		public uint8 mZ, mL2, mEvexB, mV2, mAAA;
		MCInst mInst;
		MCRegisterInfo mRegisterInfo;

		public this(MCInst inst, MCRegisterInfo registerInfo)
		{
			this = default;
			mInst = inst;
			mRegisterInfo = registerInfo;
		}

		int GetEncoding(int op) => mRegisterInfo.GetEncodingValue(mInst[op].Reg);
		bool IsExtendedGPR(int op) => X86.IsApxExtendedReg(mInst[op].Reg);

		public void SetR(int op) mut => mR = (.)(GetEncoding(op) >> 3 & 1);

		public void SetRR2(int op) mut
		{
			SetR(op);
			mR2 = (.)(GetEncoding(op) >> 4 & 1);
			Runtime.Assert((mR2 == 0) || (mKind <= .REX2) || (mKind == .EVEX), "the register needs EVEX");
		}

		public void SetB(int op) mut => mB = (.)(GetEncoding(op) >> 3 & 1);

		/// The bit of an rm register that EVEX puts into X.
		public void SetXFromRM(int op) mut
		{
			if (!IsExtendedGPR(op))
				mX = (.)(GetEncoding(op) >> 4 & 1);
		}

		public void SetXX2(int op) mut
		{
			mX = (.)(GetEncoding(op) >> 3 & 1);
			if ((mKind <= .REX2) || IsExtendedGPR(op))
			{
				Runtime.Assert((mKind <= .REX2) || (mKind == .EVEX), "the register needs EVEX");
				mX2 = (.)(GetEncoding(op) >> 4 & 1);
			}
		}

		public void SetBB2(int op) mut
		{
			mB = (.)(GetEncoding(op) >> 3 & 1);
			if ((mKind <= .REX2) || IsExtendedGPR(op))
			{
				Runtime.Assert((mKind <= .REX2) || (mKind == .EVEX), "the register needs EVEX");
				mB2 = (.)(GetEncoding(op) >> 4 & 1);
			}
		}

		public void Set4V(int op) mut => mVVVV = (.)(GetEncoding(op) & 0xF);
		public void Set4VImm(int op) mut => mVVVV = (.)(~mInst[op].Imm & 0xF);

		public void Set4VV2(int op) mut
		{
			Set4V(op);
			mV2 = (.)(GetEncoding(op) >> 4 & 1);
		}

		/// The high bit of a vector index register.
		public void SetV2(int op, bool hasVEX4V) mut
		{
			if (!hasVEX4V && !IsExtendedGPR(op))
				mV2 = (.)(GetEncoding(op) >> 4 & 1);
		}

		public void SetAAA(int op) mut => mAAA = (.)GetEncoding(op);

		/// The source condition of CCMP and CTEST.
		public void SetSC(int op) mut
		{
			let condition = mInst[op].Imm;
			mV2 = (.)(~(condition >> 3) & 1);
			mAAA = (.)(condition & 7);
		}

		public PrefixKind DetermineOptimalKind() mut
		{
			switch (mKind)
			{
			case .None:
				if ((mR2 | mX2 | mB2) != 0)
					mKind = .REX2;
				else if ((mW | mR | mX | mB) != 0)
					mKind = .REX;
			case .REX:
				if ((mR2 | mX2 | mB2) != 0)
					mKind = .REX2;
			case .VEX2:
				if (((mW | mX | mB) != 0) || (mMap != 1))
					mKind = .VEX3;
			default:
			}
			return mKind;
		}

		public void Emit(List<uint8> bytes)
		{
			let firstPayload = (uint8)((mR ^ 1) << 7 | (mX ^ 1) << 6 | (mB ^ 1) << 5);
			let lastPayload = (uint8)((~mVVVV & 0xF) << 3 | mL << 2 | mPP);
			switch (mKind)
			{
			case .None:
			case .REX:
				bytes.Add((.)(0x40 | mW << 3 | mR << 2 | mX << 1 | mB));
			case .REX2:
				bytes.Add(0xD5);
				bytes.Add((.)(mM << 7 | mR2 << 6 | mX2 << 5 | mB2 << 4 | mW << 3 | mR << 2 | mX << 1 | mB));
			case .VEX2:
				bytes.Add(0xC5);
				bytes.Add((.)((mR ^ 1) << 7 | lastPayload));
			case .VEX3, .XOP:
				bytes.Add((mKind == .VEX3) ? 0xC4 : 0x8F);
				bytes.Add(firstPayload | mMap);
				bytes.Add((.)(mW << 7 | lastPayload));
			case .EVEX:
				Runtime.Assert((mMap != 0) && ((mMap & 8) == 0), "invalid opcode map for EVEX");
				bytes.Add(0x62);
				bytes.Add((.)(firstPayload | (mR2 ^ 1) << 4 | mB2 << 3 | mMap));
				bytes.Add((.)(mW << 7 | (~mVVVV & 0xF) << 3 | (mX2 ^ 1) << 2 | mPP));
				bytes.Add((.)(mZ << 7 | mL2 << 6 | mL << 5 | mEvexB << 4 | (mV2 ^ 1) << 3 | mAAA));
			}
		}
	}

	MCInstrInfo mInstrInfo;
	MCRegisterInfo mRegisterInfo;
	MCContext mContext;

	public this(MCInstrInfo instrInfo, MCContext context)
	{
		mInstrInfo = instrInfo;
		mContext = context;
		mRegisterInfo = context.mRegisterInfo;
	}

	int GetRegNum(MCOperand operand) => mRegisterInfo.GetEncodingValue(operand.Reg) & 7;

	static void EmitModRM(int mod, int reg, int rm, List<uint8> bytes) => bytes.Add((.)(rm | reg << 3 | mod << 6));

	void EmitRegModRM(MCOperand rm, int reg, List<uint8> bytes) => EmitModRM(3, reg, GetRegNum(rm), bytes);

	static void EmitConstant(int64 value, int size, List<uint8> bytes)
	{
		for (int i < size)
			bytes.Add((uint8)(value >> (i * 8)));
	}

	/// Whether value fits a displacement byte. EVEX scales it by the size of the memory operand; then immOffset is the difference to add.
	static bool IsDispOrCDisp8(uint64 tsFlags, int64 value, out int64 immOffset)
	{
		immOffset = 0;
		let scaleLog = (int)((tsFlags & X86II.CD8_Scale_Mask) >> (int)X86II.CD8_Scale_Shift);
		if (((tsFlags & X86II.EncodingMask) != X86II.EVEX) || (scaleLog == 0))
			return MathExtras.IsIntN(8, value);
		let scale = 1L << (scaleLog - 1);
		if ((value & (scale - 1)) != 0)
			return false;
		let scaled = value / scale;
		if (!MathExtras.IsIntN(8, scaled))
			return false;
		immOffset = scaled - value;
		return true;
	}

	static MCFixupKind GetImmFixupKind(uint64 tsFlags)
	{
		if (X86II.IsImmSigned(tsFlags))
			return X86.reloc_signed_4byte;
		return FixupKind.GetDataKindForSize(X86II.GetSizeOfImm(tsFlags));
	}

	enum GOTExprKind
	{
		case None, Normal, SymDiff;
	}

	static GOTExprKind StartsWithGlobalOffsetTable(MCExpr expr)
	{
		let binary = expr as MCBinaryExpr;
		let symbolRef = ((binary != null) ? binary.mLHS : expr) as MCSymbolRefExpr;
		if ((symbolRef == null) || (symbolRef.mSymbol.mName != "_GLOBAL_OFFSET_TABLE_"))
			return .None;
		return ((binary != null) && (binary.mRHS is MCSymbolRefExpr)) ? .SymDiff : .Normal;
	}

	static bool IsPCRel32Branch(MCInst inst, MCInstrDesc desc)
	{
		switch (inst.mOpcode)
		{
		case X86.CALL64pcrel32, X86.JMP_4, X86.JCC_4:
			let operand = inst[X86II.GetOperandBias(desc)];
			if (!operand.IsExpr)
				return false;
			let symbolRef = operand.Expr as MCSymbolRefExpr;
			return (symbolRef != null) && (symbolRef.mSpecifier == X86.S_None);
		default:
			return false;
		}
	}

	void EmitImmediate(MCOperand operand, MCFixupKind fixupKind, bool pcRel, int start, List<uint8> bytes, List<MCFixup> fixups, int64 immOffset = 0)
	{
		var kind = fixupKind;
		var offset = immOffset;
		int size = 4;
		switch (kind)
		{
		case FixupKind.FK_Data_1: size = 1;
		case FixupKind.FK_Data_2: size = 2;
		case FixupKind.FK_Data_8: size = 8;
		}

		MCExpr expr;
		if (operand.IsImm)
		{
			if (!pcRel || ((kind != FixupKind.FK_Data_1) && (kind != FixupKind.FK_Data_2) && (kind != FixupKind.FK_Data_4)))
			{
				EmitConstant(operand.Imm + offset, size, bytes);
				return;
			}
			expr = MCConstantExpr.Create(operand.Imm, mContext);
		}
		else
			expr = operand.Expr;

		if ((kind == FixupKind.FK_Data_4) || (kind == FixupKind.FK_Data_8) || (kind == X86.reloc_signed_4byte))
		{
			let gotKind = StartsWithGlobalOffsetTable(expr);
			if (gotKind != .None)
			{
				kind = (size == 8) ? (MCFixupKind)(FixupKind.FirstLiteralRelocationKind + ELF.R_X86_64_GOTPC64) : X86.reloc_global_offset_table;
				if (gotKind == .Normal)
					offset = bytes.Count - start;
			}
		}

		if (offset != 0)
		{
			let location = expr.mLocation;
			expr = MCBinaryExpr.CreateAdd(expr, MCConstantExpr.Create(offset, mContext), mContext);
			expr.mLocation = location;
		}
		fixups.Add(.(bytes.Count - start, expr, kind, pcRel));
		EmitConstant(0, size, bytes);
	}

	static MCFixupKind GetRipFixupKind(int opcode, MCOperand disp, PrefixKind kind)
	{
		if (!(disp.IsExpr && (disp.Expr is MCSymbolRefExpr)))
			return X86.reloc_riprel_4byte;
		switch (opcode)
		{
		case X86.MOV64rm:
			return (kind == .REX2) ? X86.reloc_riprel_4byte_movq_load_rex2 : X86.reloc_riprel_4byte_movq_load;
		case X86.ADC32rm, X86.ADD32rm, X86.AND32rm, X86.CMP32rm, X86.MOV32rm, X86.OR32rm, X86.SBB32rm, X86.SUB32rm, X86.TEST32mr, X86.XOR32rm,
			X86.CALL64m, X86.JMP64m, X86.TAILJMPm64, X86.TEST64mr, X86.ADC64rm, X86.ADD64rm, X86.AND64rm, X86.CMP64rm, X86.OR64rm, X86.SBB64rm,
			X86.SUB64rm, X86.XOR64rm, X86.LEA64r:
			if (kind == .REX2)
				return X86.reloc_riprel_4byte_relax_rex2;
			return (kind == .REX) ? X86.reloc_riprel_4byte_relax_rex : X86.reloc_riprel_4byte_relax;
		case X86.ADD64rm_NF, X86.ADD64rm_ND, X86.ADD64mr_ND, X86.ADD64mr_NF_ND, X86.ADD64rm_NF_ND:
			return X86.reloc_riprel_4byte_relax_evex;
		default:
			return X86.reloc_riprel_4byte;
		}
	}

	/// An address with 16 bits, for which the registers of the rm field are different.
	void EmitMemModRM16(MCInst inst, int op, int regField, int start, List<uint8> bytes, List<MCFixup> fixups)
	{
		// The field for each base register, 0 if it cannot be one. The fields 0 to 3 are for BX or BP with an index.
		const int[8] cFields = .(0, 0, 0, 7, 0, 6, 4, 5);
		let disp = inst[op + X86.AddrDisp];
		if (inst[op + X86.AddrBaseReg].Reg == 0)
		{
			Runtime.Assert(inst[op + X86.AddrIndexReg].Reg == 0, "a 16-bit address needs a base for the index");
			EmitModRM(0, regField, 6, bytes);
			EmitImmediate(disp, FixupKind.FK_Data_2, false, start, bytes, fixups);
			return;
		}
		var field = cFields[GetRegNum(inst[op + X86.AddrBaseReg])];
		Runtime.Assert(field != 0, "invalid 16-bit base register");
		if (inst[op + X86.AddrIndexReg].Reg != 0)
		{
			let index = cFields[GetRegNum(inst[op + X86.AddrIndexReg])];
			Runtime.Assert((index != 0) && (((index ^ field) & 2) != 0) && (inst[op + X86.AddrScaleAmt].Imm == 1), "invalid 16-bit address");
			// Allow base/index to appear in either order (although GAS doesn't).
			field = ((index & 2) != 0) ? ((field & 1) | (7 - index) << 1) : ((index & 1) | (7 - field) << 1);
		}
		if (disp.IsImm && MathExtras.IsIntN(8, disp.Imm))
		{
			if ((disp.Imm == 0) && (field != 6))
			{
				EmitModRM(0, regField, field, bytes);
				return;
			}
			EmitModRM(1, regField, field, bytes);
			EmitImmediate(disp, FixupKind.FK_Data_1, false, start, bytes, fixups);
			return;
		}
		EmitModRM(2, regField, field, bytes);
		EmitImmediate(disp, FixupKind.FK_Data_2, false, start, bytes, fixups);
	}

	void EmitMemModRM(MCInst inst, int op, int regField, uint64 tsFlags, PrefixKind kind, int start, List<uint8> bytes, List<MCFixup> fixups,
		bool forceSIB = false)
	{
		const int cEBP = 5;
		let disp = inst[op + X86.AddrDisp];
		let baseReg = inst[op + X86.AddrBaseReg].Reg;
		let indexReg = inst[op + X86.AddrIndexReg].Reg;

		if ((baseReg == X86.RIP) || (baseReg == X86.EIP))
		{
			if (inst.mMode != X86Mode.Is64Bit)
				Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)}: rip relative addresses need 64-bit mode");
			if ((indexReg != 0) || forceSIB)
				Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)}: a rip relative address cannot have an index");
			EmitModRM(0, regField, 5, bytes);
			// The offset counts from the end of the instruction, which an immediate may follow.
			let immSize = (!disp.IsImm && X86II.HasImm(tsFlags)) ? X86II.GetSizeOfImm(tsFlags) : 0;
			EmitImmediate(disp, GetRipFixupKind(inst.mOpcode, disp, kind), true, start, bytes, fixups, -immSize);
			return;
		}

		if (((inst.mMode == X86Mode.Is32Bit) && ((tsFlags & X86II.AdSizeMask) == X86II.AdSize16)) || X86MCTargetDesc.Is16BitMemOperand(inst, op))
		{
			EmitMemModRM16(inst, op, regField, start, bytes, fixups);
			return;
		}

		var baseNum = (baseReg != 0) ? GetRegNum(inst[op + X86.AddrBaseReg]) : 5;
		let useDisp8 = (inst.mFlags & X86.IP_USE_DISP8) != 0;
		let useDisp32 = (inst.mFlags & X86.IP_USE_DISP32) != 0;
		let allowNoDisp = !useDisp8 && !useDisp32;
		int64 immOffset = 0;

		if (!forceSIB && !X86II.NeedSIB(baseReg, indexReg, inst.mMode == X86Mode.Is64Bit))
		{
			if (baseReg == 0)
			{
				EmitModRM(0, regField, 5, bytes);
				EmitImmediate(disp, FixupKind.FK_Data_4, false, start, bytes, fixups);
				return;
			}
			// [reg] with mod 0 and EBP or R13 means [rip+disp32].
			if (baseNum != cEBP)
			{
				if (disp.IsImm && (disp.Imm == 0) && allowNoDisp)
				{
					EmitModRM(0, regField, baseNum, bytes);
					return;
				}
				if (disp.IsExpr)
				{
					let symbolRef = disp.Expr as MCSymbolRefExpr;
					if ((symbolRef != null) && (symbolRef.mSpecifier == X86.S_TLSCALL))
					{
						fixups.Add(.(0, symbolRef, FixupKind.FK_NONE));
						EmitModRM(0, regField, baseNum, bytes);
						return;
					}
				}
			}
			if (disp.IsImm && !useDisp32 && IsDispOrCDisp8(tsFlags, disp.Imm, out immOffset))
			{
				EmitModRM(1, regField, baseNum, bytes);
				EmitImmediate(disp, FixupKind.FK_Data_1, false, start, bytes, fixups, immOffset);
				return;
			}
			EmitModRM(2, regField, baseNum, bytes);
			EmitImmediate(disp, (inst.mOpcode == X86.MOV32rm) ? X86.reloc_signed_4byte_relax : X86.reloc_signed_4byte, false, start, bytes, fixups);
			return;
		}

		if ((indexReg == X86.ESP) || (indexReg == X86.RSP))
			Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)}: the stack pointer cannot be an index");
		int dispSize = 0;
		if (baseReg == 0)
		{
			EmitModRM(0, regField, 4, bytes);
			dispSize = 4;
		}
		else if (disp.IsImm && (disp.Imm == 0) && allowNoDisp && (baseNum != cEBP))
			EmitModRM(0, regField, 4, bytes);
		else if (disp.IsImm && !useDisp32 && IsDispOrCDisp8(tsFlags, disp.Imm, out immOffset))
		{
			EmitModRM(1, regField, 4, bytes);
			dispSize = 1;
		}
		else
		{
			EmitModRM(2, regField, 4, bytes);
			dispSize = 4;
		}

		int scaleLog;
		let scale = inst[op + X86.AddrScaleAmt].Imm;
		switch (scale)
		{
		case 1: scaleLog = 0;
		case 2: scaleLog = 1;
		case 4: scaleLog = 2;
		case 8: scaleLog = 3;
		default: Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)}: invalid scale {scale}");
		}
		EmitModRM(scaleLog, (indexReg != 0) ? GetRegNum(inst[op + X86.AddrIndexReg]) : 4, baseNum, bytes);
		if (dispSize == 1)
			EmitImmediate(disp, FixupKind.FK_Data_1, false, start, bytes, fixups, immOffset);
		else if (dispSize == 4)
			EmitImmediate(disp, X86.reloc_signed_4byte, false, start, bytes, fixups);
	}

	static void EmitSegmentOverride(int op, MCInst inst, List<uint8> bytes)
	{
		let reg = inst[op].Reg;
		if (reg != 0)
			bytes.Add(X86.GetSegmentOverridePrefixForReg(reg));
	}

	/// The bytes of inst before its opcode.
	public void GetPrefixes(MCInst inst, List<uint8> bytes)
	{
		let desc = mInstrInfo.Get(inst.mOpcode);
		if (X86II.IsPseudo(desc.mTSFlags))
			return;
		var op = X86II.GetOperandBias(desc);
		EmitPrefix(ref op, inst, desc, bytes);
	}

	/// Emits everything before the opcode byte and moves op past operands that are only encoded there.
	PrefixKind EmitPrefix(ref int op, MCInst inst, MCInstrDesc desc, List<uint8> bytes)
	{
		let tsFlags = desc.mTSFlags;
		var memOperand = X86II.GetMemoryOperandNo(tsFlags);
		if (memOperand != -1)
		{
			memOperand += op;
			EmitSegmentOverride(memOperand + X86.AddrSegmentReg, inst, bytes);
		}
		if (((tsFlags & X86II.REP) != 0) || ((inst.mFlags & X86.IP_HAS_REPEAT) != 0))
			bytes.Add(0xF3);
		if ((inst.mFlags & X86.IP_HAS_REPEAT_NE) != 0)
			bytes.Add(0xF2);
		if (X86MCTargetDesc.NeedsAddressSizeOverride(inst, memOperand, tsFlags) || ((inst.mFlags & X86.IP_HAS_AD_SIZE) != 0))
			bytes.Add(0x67);

		switch (tsFlags & X86II.FormMask)
		{
		case X86II.RawFrmDstSrc:
			if (inst[2].Reg != X86.DS)
				EmitSegmentOverride(2, inst, bytes);
			op += 3;
		case X86II.RawFrmSrc:
			if (inst[1].Reg != X86.DS)
				EmitSegmentOverride(1, inst, bytes);
			op += 2;
		case X86II.RawFrmDst:
			op++;
		case X86II.RawFrmMemOffs:
			EmitSegmentOverride(1, inst, bytes);
		}
		return ((tsFlags & X86II.EncodingMask) != 0) ? EmitVEXOpcodePrefix(memOperand, inst, desc, bytes) :
			EmitOpcodePrefix(memOperand, inst, desc, bytes);
	}

	PrefixKind EmitVEXOpcodePrefix(int memOperand, MCInst inst, MCInstrDesc desc, List<uint8> bytes)
	{
		let tsFlags = desc.mTSFlags;
		mixin Bit(uint64 mask)
		{
			(uint8)(((tsFlags & mask) != 0) ? 1 : 0)
		}

		var op = X86II.GetOperandBias(desc);
		for (int i = op; i < inst.NumOperands; i++)
		{
			if (inst[i].IsReg && X86.IsHighByteReg(inst[i].Reg))
				Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)}: cannot encode a high byte register with a VEX or EVEX prefix");
		}

		var prefix = Prefix(inst, mRegisterInfo);
		switch (tsFlags & X86II.EncodingMask)
		{
		case X86II.XOP: prefix.mKind = .XOP;
		case X86II.VEX: prefix.mKind = ((inst.mFlags & X86.IP_USE_VEX3) != 0) ? .VEX3 : .VEX2;
		default: prefix.mKind = .EVEX;
		}
		prefix.mW = Bit!(X86II.REX_W);
		prefix.mAAA = (.)(Bit!(X86II.EVEX_NF) << 2);
		let hasK = (tsFlags & X86II.EVEX_K) != 0;
		let has4V = (tsFlags & X86II.VEX_4V) != 0;
		let isND = X86II.HasNewDataDest(tsFlags);
		let hasTwoConditions = (tsFlags & X86II.TwoConditionalOps) != 0;

		switch (tsFlags & X86II.OpMapMask)
		{
		case X86II.TB: prefix.mMap = 1;
		case X86II.T8: prefix.mMap = 2;
		case X86II.TA: prefix.mMap = 3;
		case X86II.XOP8: prefix.mMap = 8;
		case X86II.XOP9: prefix.mMap = 9;
		case X86II.XOPA: prefix.mMap = 10;
		case X86II.T_MAP4: prefix.mMap = 4;
		case X86II.T_MAP5: prefix.mMap = 5;
		case X86II.T_MAP6: prefix.mMap = 6;
		case X86II.T_MAP7: prefix.mMap = 7;
		default: Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)}: invalid opcode map for a VEX prefix");
		}
		prefix.mL = Bit!(X86II.VEX_L);
		prefix.mL2 = Bit!(X86II.EVEX_L2);
		prefix.mPP = (.)((tsFlags & X86II.OpPrefixMask) >> (int)X86II.OpPrefixShift);
		prefix.mZ = hasK ? Bit!(X86II.EVEX_Z) : 0;
		prefix.mEvexB = Bit!(X86II.EVEX_B);
		prefix.mX2 = Bit!(X86II.EVEX_U);

		var encodeRC = false;
		uint8 rc = 0;
		switch (tsFlags & X86II.FormMask)
		{
		case X86II.MRMDestMem4VOp3CC:
			prefix.SetRR2(op++);
			prefix.SetBB2(memOperand + X86.AddrBaseReg);
			prefix.SetXX2(memOperand + X86.AddrIndexReg);
			op += X86.AddrNumOperands;
			prefix.Set4VV2(op++);
		case X86II.MRM_C0, X86II.RawFrm:
		case X86II.MRMDestMemCC, X86II.MRMDestMemFSIB, X86II.MRMDestMem:
			prefix.SetBB2(memOperand + X86.AddrBaseReg);
			prefix.SetXX2(memOperand + X86.AddrIndexReg);
			prefix.SetV2(memOperand + X86.AddrIndexReg, has4V);
			if (isND)
				prefix.Set4VV2(op++);
			op += X86.AddrNumOperands;
			if (hasK)
				prefix.SetAAA(op++);
			if (!isND && has4V)
				prefix.Set4VV2(op++);
			prefix.SetRR2(op++);
			if (hasTwoConditions)
			{
				prefix.Set4VImm(op++);
				prefix.SetSC(op++);
			}
		case X86II.MRMSrcMemCC, X86II.MRMSrcMemFSIB, X86II.MRMSrcMem:
			if (isND)
				prefix.Set4VV2(op++);
			prefix.SetRR2(op++);
			if (hasK)
				prefix.SetAAA(op++);
			if (!isND && has4V)
				prefix.Set4VV2(op++);
			prefix.SetBB2(memOperand + X86.AddrBaseReg);
			prefix.SetXX2(memOperand + X86.AddrIndexReg);
			prefix.SetV2(memOperand + X86.AddrIndexReg, has4V);
			op += X86.AddrNumOperands;
			if (hasTwoConditions)
			{
				prefix.Set4VImm(op++);
				prefix.SetSC(op++);
			}
		case X86II.MRMSrcMem4VOp3:
			prefix.SetRR2(op++);
			prefix.SetBB2(memOperand + X86.AddrBaseReg);
			prefix.SetXX2(memOperand + X86.AddrIndexReg);
			prefix.Set4VV2(op + X86.AddrNumOperands);
		case X86II.MRMSrcMemOp4:
			prefix.SetR(op++);
			prefix.Set4V(op++);
			prefix.SetBB2(memOperand + X86.AddrBaseReg);
			prefix.SetXX2(memOperand + X86.AddrIndexReg);
		case X86II.MRMXmCC, X86II.MRM0m, X86II.MRM1m, X86II.MRM2m, X86II.MRM3m, X86II.MRM4m, X86II.MRM5m, X86II.MRM6m, X86II.MRM7m:
			if (has4V)
				prefix.Set4VV2(op++);
			if (hasK)
				prefix.SetAAA(op++);
			prefix.SetBB2(memOperand + X86.AddrBaseReg);
			prefix.SetXX2(memOperand + X86.AddrIndexReg);
			prefix.SetV2(memOperand + X86.AddrIndexReg, has4V);
			// The operand after the address is the immediate.
			op += X86.AddrNumOperands + 1;
			if (hasTwoConditions)
			{
				prefix.Set4VImm(op++);
				prefix.SetSC(op++);
			}
		case X86II.MRMSrcRegCC, X86II.MRMSrcReg:
			if (isND)
				prefix.Set4VV2(op++);
			prefix.SetRR2(op++);
			if (hasK)
				prefix.SetAAA(op++);
			if (!isND && has4V)
				prefix.Set4VV2(op++);
			prefix.SetBB2(op);
			prefix.SetXFromRM(op);
			op++;
			if (hasTwoConditions)
			{
				prefix.Set4VImm(op++);
				prefix.SetSC(op++);
			}
			if ((tsFlags & X86II.EVEX_B) != 0)
			{
				if ((tsFlags & X86II.EVEX_RC) != 0)
				{
					let rounding = inst[desc.NumOperands - 1].Imm;
					if ((rounding < 0) || (rounding > 3))
						Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)}: invalid rounding control {rounding}");
					rc = (.)rounding;
				}
				encodeRC = true;
			}
		case X86II.MRMSrcReg4VOp3:
			prefix.SetRR2(op++);
			prefix.SetBB2(op++);
			prefix.Set4VV2(op++);
		case X86II.MRMSrcRegOp4:
			prefix.SetR(op++);
			prefix.Set4V(op++);
			op++;
			prefix.SetB(op);
			prefix.SetXFromRM(op);
		case X86II.MRMDestRegCC, X86II.MRMDestReg:
			if (isND)
				prefix.Set4VV2(op++);
			prefix.SetBB2(op);
			prefix.SetXFromRM(op);
			op++;
			if (hasK)
				prefix.SetAAA(op++);
			if (!isND && has4V)
				prefix.Set4VV2(op++);
			prefix.SetRR2(op++);
			if (hasTwoConditions)
			{
				prefix.Set4VImm(op++);
				prefix.SetSC(op++);
			}
			if ((tsFlags & X86II.EVEX_B) != 0)
				encodeRC = true;
		case X86II.MRMr0:
			prefix.SetRR2(op++);
		case X86II.MRMXrCC, X86II.MRM0r, X86II.MRM1r, X86II.MRM2r, X86II.MRM3r, X86II.MRM4r, X86II.MRM5r, X86II.MRM6r, X86II.MRM7r:
			if (has4V)
				prefix.Set4VV2(op++);
			if (hasK)
				prefix.SetAAA(op++);
			prefix.SetBB2(op);
			prefix.SetXFromRM(op);
			op++;
			if (hasTwoConditions)
			{
				// The operand after the register is the immediate.
				prefix.Set4VImm(++op);
				prefix.SetSC(++op);
			}
		default:
			Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)}: unexpected form with a VEX prefix");
		}
		if (encodeRC)
		{
			prefix.mL = rc & 1;
			prefix.mL2 = (rc >> 1) & 1;
		}
		let kind = prefix.DetermineOptimalKind();
		prefix.Emit(bytes);
		return kind;
	}

	PrefixKind EmitREXPrefix(int memOperand, MCInst inst, MCInstrDesc desc, List<uint8> bytes)
	{
		let tsFlags = desc.mTSFlags;
		var prefix = Prefix(inst, mRegisterInfo);
		prefix.mW = ((tsFlags & X86II.REX_W) != 0) ? 1 : 0;
		var usesHighByteReg = false;
		let numOps = inst.NumOperands;
		var op = (numOps != 0) ? X86II.GetOperandBias(desc) : 0;
		for (int i = op; i < numOps; i++)
		{
			if (!inst[i].IsReg)
				continue;
			let reg = inst[i].Reg;
			if (X86.IsHighByteReg(reg))
				usesHighByteReg = true;
			if (X86.IsX86_64NonExtLowByteReg(reg))
				prefix.mKind = .REX;
		}
		if ((inst.mFlags & X86.IP_USE_REX) != 0)
			prefix.mKind = .REX;
		if (((tsFlags & X86II.ExplicitOpPrefixMask) == X86II.ExplicitREX2Prefix) || ((inst.mFlags & X86.IP_USE_REX2) != 0))
			prefix.mKind = .REX2;

		switch (tsFlags & X86II.FormMask)
		{
		case X86II.AddRegFrm:
			prefix.SetBB2(op);
		case X86II.MRMSrcReg, X86II.MRMSrcRegCC:
			prefix.SetRR2(op);
			prefix.SetBB2(op + 1);
		case X86II.MRMSrcMem, X86II.MRMSrcMemCC:
			prefix.SetRR2(op);
			prefix.SetBB2(memOperand + X86.AddrBaseReg);
			prefix.SetXX2(memOperand + X86.AddrIndexReg);
		case X86II.MRMDestReg:
			prefix.SetBB2(op);
			prefix.SetRR2(op + 1);
		case X86II.MRMDestMem:
			prefix.SetBB2(memOperand + X86.AddrBaseReg);
			prefix.SetXX2(memOperand + X86.AddrIndexReg);
			prefix.SetRR2(op + X86.AddrNumOperands);
		case X86II.MRMXmCC, X86II.MRMXm, X86II.MRM0m, X86II.MRM1m, X86II.MRM2m, X86II.MRM3m, X86II.MRM4m, X86II.MRM5m, X86II.MRM6m, X86II.MRM7m:
			prefix.SetBB2(memOperand + X86.AddrBaseReg);
			prefix.SetXX2(memOperand + X86.AddrIndexReg);
		case X86II.MRMXrCC, X86II.MRMXr, X86II.MRM0r, X86II.MRM1r, X86II.MRM2r, X86II.MRM3r, X86II.MRM4r, X86II.MRM5r, X86II.MRM6r, X86II.MRM7r:
			prefix.SetBB2(op);
		}
		prefix.mM = ((tsFlags & X86II.OpMapMask) == X86II.TB) ? 1 : 0;
		let kind = prefix.DetermineOptimalKind();
		if ((kind != .None) && usesHighByteReg)
			Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)}: cannot encode a high byte register with a REX prefix");
		prefix.Emit(bytes);
		return kind;
	}

	PrefixKind EmitOpcodePrefix(int memOperand, MCInst inst, MCInstrDesc desc, List<uint8> bytes)
	{
		let tsFlags = desc.mTSFlags;
		if ((tsFlags & X86II.OpSizeMask) == ((inst.mMode == X86Mode.Is16Bit) ? X86II.OpSize32 : X86II.OpSize16))
			bytes.Add(0x66);
		if (((tsFlags & X86II.LOCK) != 0) || ((inst.mFlags & X86.IP_HAS_LOCK) != 0))
			bytes.Add(0xF0);
		if (((tsFlags & X86II.NOTRACK) != 0) || ((inst.mFlags & X86.IP_HAS_NOTRACK) != 0))
			bytes.Add(0x3E);
		switch (tsFlags & X86II.OpPrefixMask)
		{
		case X86II.PD: bytes.Add(0x66);
		case X86II.XS: bytes.Add(0xF3);
		case X86II.XD: bytes.Add(0xF2);
		}
		let is64Bit = inst.mMode == X86Mode.Is64Bit;
		if (!is64Bit && ((tsFlags & X86II.REX_W) != 0))
			Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)} needs 64-bit mode");
		let kind = is64Bit ? EmitREXPrefix(memOperand, inst, desc, bytes) : PrefixKind.None;
		switch (tsFlags & X86II.OpMapMask)
		{
		case X86II.TB:
			// REX2 has a bit for this map.
			if (kind != .REX2)
				bytes.Add(0x0F);
		case X86II.T8:
			bytes.Add(0x0F);
			bytes.Add(0x38);
		case X86II.TA:
			bytes.Add(0x0F);
			bytes.Add(0x3A);
		case X86II.ThreeDNow:
			bytes.Add(0x0F);
		}
		return kind;
	}

	public override void EncodeInstruction(MCInst inst, List<uint8> bytes, List<MCFixup> fixups)
	{
		let desc = mInstrInfo.Get(inst.mOpcode);
		let tsFlags = desc.mTSFlags;
		// These are comments in assembly.
		if (X86II.IsPseudo(tsFlags))
			return;
		// The return of a catch funclet also names the register with the address to continue at.
		let isCatchReturn = ((inst.mOpcode == X86.RET64) || (inst.mOpcode == X86.RET32)) && (inst.NumOperands == 1);
		if ((inst.NumOperands != desc.NumOperands) && !isCatchReturn)
			Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)} has {inst.NumOperands} operands instead of {desc.NumOperands}");

		var numOps = desc.NumOperands;
		var op = X86II.GetOperandBias(desc);
		let start = bytes.Count;
		let kind = EmitPrefix(ref op, inst, desc, bytes);

		let has4V = ((tsFlags & X86II.VEX_4V) != 0) ? 1 : 0;
		let hasK = ((tsFlags & X86II.EVEX_K) != 0) ? 1 : 0;
		let hasI8Reg = (tsFlags & X86II.ImmMask) == X86II.Imm8Reg;
		let isND = X86II.HasNewDataDest(tsFlags) ? 1 : 0;
		int i8RegNum = 0;
		var baseOpcode = X86II.GetBaseOpcodeFor(tsFlags);
		let is3DNow = (tsFlags & X86II.OpMapMask) == X86II.ThreeDNow;
		if (is3DNow)
			baseOpcode = 0x0F;

		mixin EmitImm(int index)
		{
			EmitImmediate(inst[index], GetImmFixupKind(tsFlags), X86II.IsImmPCRel(tsFlags), start, bytes, fixups);
		}

		let form = tsFlags & X86II.FormMask;
		switch (form)
		{
		case X86II.RawFrmDstSrc, X86II.RawFrmSrc, X86II.RawFrmDst, X86II.PrefixByte:
			bytes.Add(baseOpcode);
		case X86II.AddCCFrm, X86II.RawFrm:
			uint8 condition = 0;
			if (form == X86II.AddCCFrm)
				condition = (.)inst[--numOps].Imm;
			bytes.Add(baseOpcode + condition);
			if ((inst.mMode == X86Mode.Is64Bit) && IsPCRel32Branch(inst, desc))
				EmitImmediate(inst[op++], X86.reloc_branch_4byte_pcrel, true, start, bytes, fixups);
		case X86II.RawFrmMemOffs:
			bytes.Add(baseOpcode);
			EmitImm!(op);
			op += 2;
		case X86II.RawFrmImm8, X86II.RawFrmImm16:
			bytes.Add(baseOpcode);
			EmitImm!(op++);
			EmitImmediate(inst[op++], (form == X86II.RawFrmImm8) ? FixupKind.FK_Data_1 : FixupKind.FK_Data_2, false, start, bytes, fixups);
		case X86II.AddRegFrm:
			bytes.Add((.)(baseOpcode + GetRegNum(inst[op++])));
		case X86II.MRMDestReg:
			bytes.Add(baseOpcode);
			let srcReg = op + 1 + hasK + has4V;
			EmitRegModRM(inst[op + isND], GetRegNum(inst[srcReg]), bytes);
			op = srcReg + 1;
		case X86II.MRMDestRegCC:
			bytes.Add((.)(baseOpcode + inst[op + 2].Imm));
			EmitRegModRM(inst[op], GetRegNum(inst[op + 1]), bytes);
			op += 3;
		case X86II.MRMDestMem4VOp3CC:
			bytes.Add((.)(baseOpcode + inst[8].Imm));
			EmitMemModRM(inst, op + 1, GetRegNum(inst[0]), tsFlags, kind, start, bytes, fixups);
			op += X86.AddrNumOperands + 3;
		case X86II.MRMDestMemFSIB, X86II.MRMDestMem:
			bytes.Add(baseOpcode);
			let srcReg = op + X86.AddrNumOperands + hasK + has4V;
			EmitMemModRM(inst, op + isND, GetRegNum(inst[srcReg]), tsFlags, kind, start, bytes, fixups, form == X86II.MRMDestMemFSIB);
			op = srcReg + 1;
		case X86II.MRMDestMemCC:
			bytes.Add((.)(baseOpcode + inst[op + X86.AddrNumOperands + 1].Imm));
			EmitMemModRM(inst, op, GetRegNum(inst[op + X86.AddrNumOperands]), tsFlags, kind, start, bytes, fixups);
			op += X86.AddrNumOperands + 2;
		case X86II.MRMSrcReg:
			bytes.Add(baseOpcode);
			let srcReg = op + 1 + hasK + has4V;
			EmitRegModRM(inst[srcReg], GetRegNum(inst[op + isND]), bytes);
			op = srcReg + 1;
			if (hasI8Reg)
				i8RegNum = mRegisterInfo.GetEncodingValue(inst[op++].Reg);
			// The rounding control is in the prefix.
			if ((tsFlags & X86II.EVEX_RC) != 0)
				numOps--;
		case X86II.MRMSrcReg4VOp3:
			bytes.Add(baseOpcode);
			EmitRegModRM(inst[op + 1], GetRegNum(inst[op]), bytes);
			op += 3;
		case X86II.MRMSrcRegOp4:
			bytes.Add(baseOpcode);
			i8RegNum = mRegisterInfo.GetEncodingValue(inst[op + 2].Reg);
			EmitRegModRM(inst[op + 3], GetRegNum(inst[op]), bytes);
			op += 4;
		case X86II.MRMSrcRegCC:
			op += isND;
			bytes.Add((.)(baseOpcode + inst[op + 2].Imm));
			EmitRegModRM(inst[op + 1], GetRegNum(inst[op]), bytes);
			op += 3;
		case X86II.MRMSrcMemFSIB, X86II.MRMSrcMem:
			bytes.Add(baseOpcode);
			let memOp = op + 1 + hasK + has4V;
			EmitMemModRM(inst, memOp, GetRegNum(inst[op + isND]), tsFlags, kind, start, bytes, fixups, form == X86II.MRMSrcMemFSIB);
			op = memOp + X86.AddrNumOperands;
			if (hasI8Reg)
				i8RegNum = mRegisterInfo.GetEncodingValue(inst[op++].Reg);
		case X86II.MRMSrcMem4VOp3:
			bytes.Add(baseOpcode);
			EmitMemModRM(inst, op + 1, GetRegNum(inst[op]), tsFlags, kind, start, bytes, fixups);
			op += X86.AddrNumOperands + 2;
		case X86II.MRMSrcMemOp4:
			bytes.Add(baseOpcode);
			i8RegNum = mRegisterInfo.GetEncodingValue(inst[op + 2].Reg);
			EmitMemModRM(inst, op + 3, GetRegNum(inst[op]), tsFlags, kind, start, bytes, fixups);
			op += X86.AddrNumOperands + 3;
		case X86II.MRMSrcMemCC:
			op += isND;
			bytes.Add((.)(baseOpcode + inst[op + 1 + X86.AddrNumOperands].Imm));
			EmitMemModRM(inst, op + 1, GetRegNum(inst[op]), tsFlags, kind, start, bytes, fixups);
			op += X86.AddrNumOperands + 2;
		case X86II.MRMXrCC:
			bytes.Add((.)(baseOpcode + inst[op + 1].Imm));
			EmitRegModRM(inst[op], 0, bytes);
			op += 2;
		case X86II.MRMXr, X86II.MRM0r, X86II.MRM1r, X86II.MRM2r, X86II.MRM3r, X86II.MRM4r, X86II.MRM5r, X86II.MRM6r, X86II.MRM7r:
			op += has4V + hasK;
			bytes.Add(baseOpcode);
			EmitRegModRM(inst[op++], (form == X86II.MRMXr) ? 0 : (int)(form - X86II.MRM0r), bytes);
		case X86II.MRMr0:
			bytes.Add(baseOpcode);
			EmitModRM(3, GetRegNum(inst[op++]), 0, bytes);
		case X86II.MRMXmCC:
			bytes.Add((.)(baseOpcode + inst[op + X86.AddrNumOperands].Imm));
			EmitMemModRM(inst, op, 0, tsFlags, kind, start, bytes, fixups);
			op += X86.AddrNumOperands + 1;
		case X86II.MRMXm, X86II.MRM0m, X86II.MRM1m, X86II.MRM2m, X86II.MRM3m, X86II.MRM4m, X86II.MRM5m, X86II.MRM6m, X86II.MRM7m:
			op += has4V + hasK;
			bytes.Add(baseOpcode);
			EmitMemModRM(inst, op, (form == X86II.MRMXm) ? 0 : (int)(form - X86II.MRM0m), tsFlags, kind, start, bytes, fixups);
			op += X86.AddrNumOperands;
		default:
			if ((form >= X86II.MRM0X) && (form <= X86II.MRM7X))
			{
				bytes.Add(baseOpcode);
				bytes.Add((.)(0xC0 + ((form - X86II.MRM0X) << 3)));
			}
			else if (form >= X86II.MRM_C0)
			{
				bytes.Add(baseOpcode);
				bytes.Add((.)(0xC0 + form - X86II.MRM_C0));
			}
			else
				Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)}: unknown form {form}");
		}

		if (hasI8Reg)
		{
			// The high half of the immediate is a register, the low half may be an operand.
			Runtime.Assert(i8RegNum < 16, "register encoding out of range");
			i8RegNum <<= 4;
			if (op != numOps)
			{
				let low = inst[op++].Imm;
				if ((low < 0) || (low > 15))
					Runtime.FatalError(scope $"{mInstrInfo.GetName(inst.mOpcode)}: immediate {low} does not fit in 4 bits");
				i8RegNum |= low;
			}
			EmitConstant(i8RegNum, 1, bytes);
		}
		else
		{
			let conditionOps = ((tsFlags & X86II.TwoConditionalOps) != 0) ? 2 : 0;
			while (op < numOps - conditionOps)
				EmitImm!(op++);
			op += conditionOps;
		}
		if (is3DNow)
			bytes.Add(X86II.GetBaseOpcodeFor(tsFlags));
		if (op != numOps)
			Runtime.FatalError(scope $"cannot encode all operands of {mInstrInfo.GetName(inst.mOpcode)}");
		if (bytes.Count - start > 15)
			mContext.ReportError(scope $"{mInstrInfo.GetName(inst.mOpcode)}: instruction length exceeds the limit of 15");
	}
}
