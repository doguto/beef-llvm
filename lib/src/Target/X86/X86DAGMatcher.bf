// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the C++ code of the patterns in llvm/lib/Target/X86/*.td, by scripts/port/cpp2beef.py
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86DAGToDAGISel
{
	/// The table of the patterns in base64, see scripts/gen/x86_dag.py.
	const String cMatcherTable = Compiler.ReadText("data/x86-dag-isel.txt");

	static uint8[] LoadMatcherTable() => DecodeTable(cMatcherTable);

	/// Decodes base64.
	public static uint8[] DecodeTable(StringView encoded)
	{
		static int Digit(char8 c)
		{
			if (c.IsUpper)
				return c - 'A';
			if (c.IsLower)
				return c - 'a' + 26;
			return c.IsDigit ? c - '0' + 52 : (c == '+') ? 62 : 63;
		}

		var text = encoded;
		text.TrimEnd();
		let padding = text.EndsWith("==") ? 2 : text.EndsWith('=') ? 1 : 0;
		let table = new uint8[text.Length / 4 * 3 - padding];
		uint32 bits = 0;
		int position = 0;
		for (int i < text.Length - padding)
		{
			bits = (bits << 6) | (uint32)Digit(text[i]);
			// Four digits are three bytes.
			if (i % 4 != 0)
				table[position++] = (uint8)(bits >> (6 - 2 * (i % 4)));
		}
		return table;
	}

	protected override bool CheckNodePredicate(SDValue op, int predNo)
	{
		switch (predNo)
		{
		case 0:
			// Predicate_X86selects_mask
			// Predicate_vselect_mask
			let n = op.mNode;
			return IsProfitableToFormMaskedOp(n);
		case 1:
			// Predicate_load
			let n = op.mNode;
			if (((LoadSDNode)n).ExtensionType != LoadExtType.NonExtLoad)
				return false;
			return true;
		case 2:
			// Predicate_unindexedload
			let n = op.mNode;
			if (((LoadSDNode)n).AddressingMode != MemIndexedMode.Unindexed)
				return false;
			return true;
		case 3:
			// Predicate_X86VBroadcastld32
			// Predicate_X86vzload32
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT.StoreSize == 4;
		case 4:
			// Predicate_X86VBroadcastld64
			// Predicate_X86vextractstore64
			// Predicate_X86vzload64
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT.StoreSize == 8;
		case 5:
			// Predicate_X86VBroadcastld16
			// Predicate_X86vzload16
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT.StoreSize == 2;
		case 6:
			// Predicate_unindexedstore
			let n = op.mNode;
			if (((StoreSDNode)n).AddressingMode != MemIndexedMode.Unindexed)
				return false;
			return true;
		case 7:
			// Predicate_store
			let n = op.mNode;
			if (((StoreSDNode)n).IsTruncatingStore)
				return false;
			return true;
		case 8:
			// Predicate_X86Vfpclass_su
			// Predicate_X86Vfpclasss_su
			// Predicate_X86Vpshufbitqmb_su
			// Predicate_X86cmpm_su
			// Predicate_X86cmpmsSAE_su
			// Predicate_X86cmpms_su
			// Predicate_X86vpmaddwd_su
			// Predicate_add_su
			// Predicate_and_su
			// Predicate_ineg_su
			// Predicate_srl_su
			// Predicate_trunc_su
			let n = op.mNode;
			return n.HasOneUse;
		case 9:
			// Predicate_i16relocImmSExt8_su
			// Predicate_i32relocImmSExt8_su
			// Predicate_i64relocImmSExt32_su
			// Predicate_i64relocImmSExt8_su
			// Predicate_relocImm16_su
			// Predicate_relocImm32_su
			// Predicate_relocImm8_su
			let n = op.mNode;
			return !ShouldAvoidImmediateInstFormsForSize(n);
		case 10:
			// Predicate_loadi32
			let n = op.mNode;
			let ld = (LoadSDNode)n;
			let extType = ld.ExtensionType;
			if (extType == LoadExtType.NonExtLoad)
				return true;
			if ((extType == LoadExtType.ExtLoad) && CodeGenTuning.sX86PromotesAnyextLoads)
				return (ld.Align >= 4) && ld.IsSimple;
			return false;
		case 11:
			// Predicate_memop
			let n = op.mNode;
			let ld = (LoadSDNode)n;
			return mSubtarget.HasSSEUnalignedMem || (ld.Align >= ((uint64)ld.mMemoryVT.StoreSize));
		case 12:
			// Predicate_fp128imm0
			// Predicate_fp16imm0
			// Predicate_fp32imm0
			// Predicate_fp64imm0
			let n = (ConstantFPSDNode)op.mNode;
			return n.IsExactlyValue(+0.0);
		case 13:
			// Predicate_loadi16
			let n = op.mNode;
			let ld = (LoadSDNode)n;
			let extType = ld.ExtensionType;
			if (extType == LoadExtType.NonExtLoad)
				return true;
			if ((extType == LoadExtType.ExtLoad) && CodeGenTuning.sX86PromotesAnyextLoads)
				return (ld.Align >= 2) && ld.IsSimple;
			return false;
		case 14:
			// Predicate_X86pcmpm_su
			let n = op.mNode;
			let cc = ((CondCodeSDNode)n[2].mNode).mCondition;
			return n.HasOneUse && !cc.IsUnsignedInt;
		case 15:
			// Predicate_X86pcmpum_su
			let n = op.mNode;
			let cc = ((CondCodeSDNode)n[2].mNode).mCondition;
			return n.HasOneUse && cc.IsUnsignedInt;
		case 16:
			// Predicate_vextract128_extract
			// Predicate_vextract256_extract
			let n = op.mNode;
			// Index 0 can be handled via extract_subreg.
			return !SDPattern.IsNullConstant(n[1]);
		case 17:
			// Predicate_X86fild16
			// Predicate_X86fp_to_i16mem
			// Predicate_atomic_load_add_i16
			// Predicate_atomic_load_nonext_16
			// Predicate_atomic_store_16
			// Predicate_atomic_swap_i16
			// Predicate_extloadi16
			// Predicate_sextloadi16
			// Predicate_zextloadi16
			let n = op.mNode;
			if (((MemSDNode)n).mMemoryVT != MVT.i16)
				return false;
			return true;
		case 18:
			// Predicate_X86fild32
			// Predicate_X86fp_to_i32mem
			// Predicate_atomic_load_add_i32
			// Predicate_atomic_load_nonext_32
			// Predicate_atomic_store_32
			// Predicate_atomic_swap_i32
			// Predicate_sextloadi32
			// Predicate_zextloadi32
			let n = op.mNode;
			if (((MemSDNode)n).mMemoryVT != MVT.i32)
				return false;
			return true;
		case 19:
			// Predicate_loadi8
			let n = op.mNode;
			let ld = (LoadSDNode)n;
			let extType = ld.ExtensionType;
			return (extType == LoadExtType.NonExtLoad) || (extType == LoadExtType.ExtLoad) || (extType == LoadExtType.ZExtLoad);
		case 20:
			// Predicate_i64immSExt32_su
			// Predicate_imm_su
			let n = (ConstantSDNode)op.mNode;
			return !ShouldAvoidImmediateInstFormsForSize(n);
		case 21:
			// Predicate_simple_load
			let n = op.mNode;
			return ((LoadSDNode)n).IsSimple;
		case 22:
			// Predicate_alignedload
			let n = op.mNode;
			let ld = (LoadSDNode)n;
			return ld.Align >= ((uint64)ld.mMemoryVT.StoreSize);
		case 23:
			// Predicate_masked_load
			let n = op.mNode;
			return !(((MaskedLoadSDNode)n).IsExpandingLoad) && (((MaskedLoadSDNode)n).ExtensionType == LoadExtType.NonExtLoad) && ((MaskedLoadSDNode)n).IsUnindexed;
		case 24:
			// Predicate_i64immSExt32
			// Predicate_i64timmSExt32
			let imm = ((ConstantSDNode)op.mNode).SExtValue;
			return MathExtras.IsIntN(32, imm);
		case 25:
			// Predicate_X86pcmpm
			let n = op.mNode;
			let cc = ((CondCodeSDNode)n[2].mNode).mCondition;
			return !cc.IsUnsignedInt;
		case 26:
			// Predicate_X86pcmpum
			let n = op.mNode;
			let cc = ((CondCodeSDNode)n[2].mNode).mCondition;
			return cc.IsUnsignedInt;
		case 27:
			// Predicate_shiftMask32
			let n = op.mNode;
			return IsUnneededShiftMask(n, 5);
		case 28:
			// Predicate_X86fild64
			// Predicate_X86fp_to_i64mem
			// Predicate_atomic_load_add_i64
			// Predicate_atomic_load_nonext_64
			// Predicate_atomic_store_64
			// Predicate_atomic_swap_i64
			let n = op.mNode;
			if (((MemSDNode)n).mMemoryVT != MVT.i64)
				return false;
			return true;
		case 29:
			// Predicate_i64relocImmSExt32
			let n = op.mNode;
			return IsSExtAbsoluteSymbolRef(32, n);
		case 30:
			// Predicate_atomic_load_add_i8
			// Predicate_atomic_load_nonext_8
			// Predicate_atomic_store_8
			// Predicate_atomic_swap_i8
			// Predicate_extloadi8
			// Predicate_sextloadi8
			// Predicate_zextloadi8
			let n = op.mNode;
			if (((MemSDNode)n).mMemoryVT != MVT.i8)
				return false;
			return true;
		case 31:
			// Predicate_alignedstore
			let n = op.mNode;
			let st = (StoreSDNode)n;
			return st.Align >= ((uint64)st.mMemoryVT.StoreSize);
		case 32:
			// Predicate_extload
			let n = op.mNode;
			if (((LoadSDNode)n).ExtensionType != LoadExtType.ExtLoad)
				return false;
			return true;
		case 33:
			// Predicate_shiftMask64
			let n = op.mNode;
			return IsUnneededShiftMask(n, 6);
		case 34:
			// Predicate_masked_store
			let n = op.mNode;
			return !(((MaskedStoreSDNode)n).IsTruncatingStore) && !(((MaskedStoreSDNode)n).IsCompressingStore) && ((MaskedStoreSDNode)n).IsUnindexed;
		case 35:
			// Predicate_masked_truncstore_s_vi8
			// Predicate_masked_truncstore_us_vi8
			// Predicate_truncstore_s_vi8
			// Predicate_truncstore_us_vi8
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT.Scalar == MVT.i8;
		case 36:
			// Predicate_X86add_flag_nocf
			// Predicate_and_flag_nocf
			// Predicate_or_flag_nocf
			// Predicate_xor_flag_nocf
			let n = op.mNode;
			return HasNoCarryFlagUses(SDValue(n, 1));
		case 37:
			// Predicate_X86mExpandingLoad
			let n = op.mNode;
			return ((MaskedLoadSDNode)n).IsExpandingLoad && ((MaskedLoadSDNode)n).IsUnindexed;
		case 38:
			// Predicate_sextloadvi8
			// Predicate_zextloadvi8
			let n = op.mNode;
			if (((LoadSDNode)n).mMemoryVT.Scalar != MVT.i8)
				return false;
			return true;
		case 39:
			// Predicate_X86SubVBroadcastld128
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT.StoreSize == 16;
		case 40:
			// Predicate_nontemporalstore
			let n = op.mNode;
			return ((StoreSDNode)n).IsNonTemporal;
		case 41:
			// Predicate_extloadf32
			// Predicate_truncstoref32
			let n = op.mNode;
			if (((MemSDNode)n).mMemoryVT != MVT.f32)
				return false;
			return true;
		case 42:
			// Predicate_sextloadvi16
			// Predicate_zextloadvi16
			let n = op.mNode;
			if (((LoadSDNode)n).mMemoryVT.Scalar != MVT.i16)
				return false;
			return true;
		case 43:
			// Predicate_masked_truncstore_s_vi16
			// Predicate_masked_truncstore_us_vi16
			// Predicate_truncstore_s_vi16
			// Predicate_truncstore_us_vi16
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT.Scalar == MVT.i16;
		case 44:
			// Predicate_masked_load_aligned
			let n = op.mNode;
			// Use the node type to determine the size the alignment needs to match.
			// We can't use memory VT because type widening changes the node VT, but
			// not the memory VT.
			let ld = (MaskedLoadSDNode)n;
			return ld.Align >= ((uint64)ld.GetType(0).StoreSize);
		case 45:
			// Predicate_zextload
			let n = op.mNode;
			if (((LoadSDNode)n).ExtensionType != LoadExtType.ZExtLoad)
				return false;
			return true;
		case 46:
			// Predicate_alignedloadf128
			// Predicate_alignednontemporalload
			let n = op.mNode;
			let ld = (LoadSDNode)n;
			return ld.Align >= ((uint64)ld.mMemoryVT.StoreSize);
		case 47:
			// Predicate_alignednontemporalstore
			let n = op.mNode;
			let st = (StoreSDNode)n;
			return st.Align >= ((uint64)st.mMemoryVT.StoreSize);
		case 48:
			// Predicate_nontemporalload
			let n = op.mNode;
			return ((LoadSDNode)n).IsNonTemporal;
		case 49:
			// Predicate_sextloadvi32
			// Predicate_zextloadvi32
			let n = op.mNode;
			if (((LoadSDNode)n).mMemoryVT.Scalar != MVT.i32)
				return false;
			return true;
		case 50:
			// Predicate_X86SubVBroadcastld256
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT.StoreSize == 32;
		case 51:
			// Predicate_extloadf64
			// Predicate_truncstoref64
			let n = op.mNode;
			if (((MemSDNode)n).mMemoryVT != MVT.f64)
				return false;
			return true;
		case 52:
			// Predicate_X86mCompressingStore
			let n = op.mNode;
			return ((MaskedStoreSDNode)n).IsCompressingStore && ((MaskedStoreSDNode)n).IsUnindexed;
		case 53:
			// Predicate_atomic_load_nonext
			let n = op.mNode;
			if (((AtomicSDNode)n).ExtensionType != LoadExtType.NonExtLoad)
				return false;
			return true;
		case 54:
			// Predicate_i16immSExt8
			// Predicate_i32immSExt8
			// Predicate_i64immSExt8
			let imm = ((ConstantSDNode)op.mNode).SExtValue;
			return MathExtras.IsIntN(8, imm);
		case 55:
			// Predicate_sextload
			let n = op.mNode;
			if (((LoadSDNode)n).ExtensionType != LoadExtType.SExtLoad)
				return false;
			return true;
		case 56:
			// Predicate_shiftMask16
			let n = op.mNode;
			return IsUnneededShiftMask(n, 4);
		case 57:
			// Predicate_masked_store_aligned
			let n = op.mNode;
			// Use the node type to determine the size the alignment needs to match.
			// We can't use memory VT because type widening changes the node VT, but
			// not the memory VT.
			let st = (MaskedStoreSDNode)n;
			return st.Align >= ((uint64)st[1].Type.StoreSize);
		case 58:
			// Predicate_masked_truncstore_s_vi32
			// Predicate_masked_truncstore_us_vi32
			// Predicate_truncstore_s_vi32
			// Predicate_truncstore_us_vi32
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT.Scalar == MVT.i32;
		case 59:
			// Predicate_truncstore
			let n = op.mNode;
			if (!(((StoreSDNode)n).IsTruncatingStore))
				return false;
			return true;
		case 60:
			// Predicate_truncstorevi8
			let n = op.mNode;
			if (((StoreSDNode)n).mMemoryVT.Scalar != MVT.i8)
				return false;
			return true;
		case 61:
			// Predicate_X86mtruncstore
			let n = op.mNode;
			return ((MaskedStoreSDNode)n).IsTruncatingStore && ((MaskedStoreSDNode)n).IsUnindexed;
		case 62:
			// Predicate_masked_truncstorevi8
			let n = op.mNode;
			return ((MaskedStoreSDNode)n).mMemoryVT.Scalar == MVT.i8;
		case 63:
			// Predicate_extloadvf16
			let n = op.mNode;
			if (((LoadSDNode)n).mMemoryVT.Scalar != MVT.f16)
				return false;
			return true;
		case 64:
			// Predicate_shiftMask8
			let n = op.mNode;
			return IsUnneededShiftMask(n, 3);
		case 65:
			// Predicate_X86lock_add_nocf
			// Predicate_X86lock_sub_nocf
			let n = op.mNode;
			return HasNoCarryFlagUses(SDValue(n, 0));
		case 66:
			// Predicate_extloadvf32
			let n = op.mNode;
			if (((LoadSDNode)n).mMemoryVT.Scalar != MVT.f32)
				return false;
			return true;
		case 67:
			// Predicate_X86ptest_commutable
			// Predicate_X86testp_commutable
			let n = op.mNode;
			return OnlyUsesZeroFlag(SDValue(n, 0));
		case 68:
			// Predicate_X86VBroadcastld8
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT.StoreSize == 1;
		case 69:
			// Predicate_i16relocImmSExt8
			// Predicate_i32relocImmSExt8
			// Predicate_i64relocImmSExt8
			let n = op.mNode;
			return IsSExtAbsoluteSymbolRef(8, n);
		case 70:
			// Predicate_simple_store
			let n = op.mNode;
			return ((StoreSDNode)n).IsSimple;
		case 71:
			// Predicate_truncstorevi16
			let n = op.mNode;
			if (((StoreSDNode)n).mMemoryVT.Scalar != MVT.i16)
				return false;
			return true;
		case 72:
			// Predicate_masked_truncstorevi16
			let n = op.mNode;
			return ((MaskedStoreSDNode)n).mMemoryVT.Scalar == MVT.i16;
		case 73:
			// Predicate_and_du
			let n = op.mNode;
			return n.HasNUsesOfValue(2, 0);
		case 74:
			// Predicate_memopf128
			let n = op.mNode;
			let ld = (LoadSDNode)n;
			return mSubtarget.HasSSEUnalignedMem || (ld.Align >= ((uint64)ld.mMemoryVT.StoreSize));
		case 75:
			// Predicate_maskzeroupperv16i1
			// Predicate_maskzeroupperv1i1
			// Predicate_maskzeroupperv2i1
			// Predicate_maskzeroupperv32i1
			// Predicate_maskzeroupperv4i1
			// Predicate_maskzeroupperv8i1
			let n = op.mNode;
			return IsMaskZeroExtended(n);
		case 76:
			// Predicate_extloadi1
			// Predicate_zextloadi1
			let n = op.mNode;
			if (((MemSDNode)n).mMemoryVT != MVT.i1)
				return false;
			return true;
		case 77:
			// Predicate_X86fldf32
			// Predicate_X86fstf32
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT == MVT.f32;
		case 78:
			// Predicate_CommutableCMPCC
			let n = (ConstantSDNode)op.mNode;
			uint64 imm = n.ZExtValue & 0x7;
			return (imm == 0x00) || (imm == 0x03) || (imm == 0x04) || (imm == 0x07);
		case 79:
			// Predicate_or_is_add
			let n = op.mNode;
			if (let cn = n[1].mNode as ConstantSDNode)
				return mDAG.MaskedValueIsZero(n[0], cn.APIntValue);
			let known0 = mDAG.ComputeKnownBits(n[0], 0);
			let known1 = mDAG.ComputeKnownBits(n[1], 0);
			return (~known0.mZero & ~known1.mZero).IsZero;
		case 80:
			// Predicate_AndMask64
			let imm = ((ConstantSDNode)op.mNode).SExtValue;
			return MathExtras.IsMask((uint64)imm) && !MathExtras.IsUIntN(32, ((uint64)imm));
		case 81:
			// Predicate_X86fldf64
			// Predicate_X86fstf64
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT == MVT.f64;
		case 82:
			// Predicate_truncstorevi32
			let n = op.mNode;
			if (((StoreSDNode)n).mMemoryVT.Scalar != MVT.i32)
				return false;
			return true;
		case 83:
			// Predicate_masked_truncstorevi32
			let n = op.mNode;
			return ((MaskedStoreSDNode)n).mMemoryVT.Scalar == MVT.i32;
		case 84:
			// Predicate_X86fist32
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT == MVT.i32;
		case 85:
			// Predicate_X86fist64
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT == MVT.i64;
		case 86:
			// Predicate_fpimm0
			let imm = ((ConstantFPSDNode)op.mNode).APFValue;
			return imm.IsExactlyValue(+0.0);
		case 87:
			// Predicate_fpimm1
			let imm = ((ConstantFPSDNode)op.mNode).APFValue;
			return imm.IsExactlyValue(+1.0);
		case 88:
			// Predicate_fpimmneg0
			let imm = ((ConstantFPSDNode)op.mNode).APFValue;
			return imm.IsExactlyValue(-0.0);
		case 89:
			// Predicate_fpimmneg1
			let imm = ((ConstantFPSDNode)op.mNode).APFValue;
			return imm.IsExactlyValue(-1.0);
		case 90:
			// Predicate_BTCBTSMask64
			let imm = ((ConstantSDNode)op.mNode).SExtValue;
			return !MathExtras.IsIntN(32, imm) && MathExtras.IsPowerOf2((uint64)imm);
		case 91:
			// Predicate_def32
			let n = op.mNode;
			return (n.mOpcode != ISD.TRUNCATE) && (n.mOpcode != TargetOpcode.EXTRACT_SUBREG) && (n.mOpcode != ISD.CopyFromReg) && (n.mOpcode != ISD.AssertSext) &&
				(n.mOpcode != ISD.AssertZext) && (n.mOpcode != ISD.AssertAlign) && (n.mOpcode != ISD.FREEZE) &&
				!(((n.mOpcode == X86ISD.BSF) || (n.mOpcode == X86ISD.BSR)) && (!n[0].IsUndef && !(n[0].mNode is ConstantSDNode)));
		case 92:
			// Predicate_i64immZExt32
			let imm = ((ConstantSDNode)op.mNode).SExtValue;
			return MathExtras.IsUIntN(32, ((uint64)imm));
		case 93:
			// Predicate_X86sub_flag_nocf
			let n = op.mNode;
			// Only use DEC if the result is used.
			return !(SDValue(n, 0).UseEmpty) && HasNoCarryFlagUses(SDValue(n, 1));
		case 94:
			// Predicate_X86fldf80
			// Predicate_X86fstf80
			let n = op.mNode;
			return ((MemIntrinsicSDNode)n).mMemoryVT == MVT.f80;
		case 95:
			// Predicate_PrefetchWLevel
			let n = (ConstantSDNode)op.mNode;
			return n.SExtValue <= 3;
		case 96:
			// Predicate_immff00_ffff
			let imm = ((ConstantSDNode)op.mNode).SExtValue;
			return (imm >= 0xff00) && (imm <= 0xffff);
		case 97:
			// Predicate_BTRMask64
			let imm = ((ConstantSDNode)op.mNode).SExtValue;
			return !MathExtras.IsUIntN(32, ((uint64)imm)) && !MathExtras.IsIntN(32, imm) && MathExtras.IsPowerOf2((uint64)~imm);
		case 98:
			// Predicate_X86tcret_1reg
			let n = op.mNode;
			// X86tcret args: (*chain, ptr, imm, regs..., glue)
			int numRegs = 1;
			let basePtr = ((LoadSDNode)n[1].mNode).BasePtr;
			if (basePtr.mNode is FrameIndexSDNode)
				numRegs = 3;
			else if ((basePtr.mNode.NumOperands != 0) && (basePtr.mNode[0].mNode is GlobalAddressSDNode))
				numRegs = 3;
			for (int i = 3; i < n.NumOperands; i++)
			{
				if ((n[i].mNode is RegisterSDNode) && (numRegs-- == 0))
					return false;
			}
			return true;
		case 99:
			// Predicate_X86tcret_6regs
			let n = op.mNode;
			// X86tcret args: (*chain, ptr, imm, regs..., glue)
			int numRegs = 0;
			for (int i = 3; i < n.NumOperands; i++)
			{
				if ((n[i].mNode is RegisterSDNode) && (++numRegs > 6))
					return false;
			}
			return true;
		case 100:
			// Predicate_extloadi64i32
			let n = op.mNode;
			let ld = (LoadSDNode)n;
			let extType = ld.ExtensionType;
			if (extType != LoadExtType.ExtLoad)
				return false;
			if (ld.mMemoryVT == MVT.i32)
				return true;
			return (ld.Align >= 4) && ld.IsSimple;
		case 101:
			// Predicate_anyext_sdiv
			let n = op.mNode;
			return (n[0].Opcode == ISD.SDIVREM) && (n[0].mResNo == 1);
		case 102:
			// Predicate_globalAddrNoAbsSym
			let n = (GlobalAddressSDNode)op.mNode;
			let ga = (GlobalAddressSDNode)n;
			return !ga.mGlobal.AbsoluteSymbolRange.HasValue;
		default:
			Runtime.FatalError("Invalid predicate in table?");
		}
	}

	protected override bool CheckComplexPattern(SDNode root, SDNode parent, SDValue n, int patternNo, List<(SDValue, SDNode)> result)
	{
		let nextRes = result.Count;
		switch (patternNo)
		{
		case 0:
			result.Resize(nextRes + 5);
			return SelectAddr(parent, n, ref result[nextRes + 0].0, ref result[nextRes + 1].0, ref result[nextRes + 2].0, ref result[nextRes + 3].0, ref result[nextRes + 4].0);
		case 1:
			result.Resize(nextRes + 1);
			return SelectRelocImm(n, ref result[nextRes + 0].0);
		case 2:
			result.Resize(nextRes + 5);
			return SelectLEA64Addr(n, ref result[nextRes + 0].0, ref result[nextRes + 1].0, ref result[nextRes + 2].0, ref result[nextRes + 3].0, ref result[nextRes + 4].0);
		case 3:
			result.Resize(nextRes + 5);
			return SelectLEAAddr(n, ref result[nextRes + 0].0, ref result[nextRes + 1].0, ref result[nextRes + 2].0, ref result[nextRes + 3].0, ref result[nextRes + 4].0);
		case 4:
			result.Resize(nextRes + 5);
			return SelectLEAAddr(n, ref result[nextRes + 0].0, ref result[nextRes + 1].0, ref result[nextRes + 2].0, ref result[nextRes + 3].0, ref result[nextRes + 4].0);
		case 5:
			result.Resize(nextRes + 5);
			return SelectTLSADDRAddr(n, ref result[nextRes + 0].0, ref result[nextRes + 1].0, ref result[nextRes + 2].0, ref result[nextRes + 3].0, ref result[nextRes + 4].0);
		case 6:
			result.Resize(nextRes + 5);
			return SelectTLSADDRAddr(n, ref result[nextRes + 0].0, ref result[nextRes + 1].0, ref result[nextRes + 2].0, ref result[nextRes + 3].0, ref result[nextRes + 4].0);
		case 7:
			result.Resize(nextRes + 5);
			return SelectTLSADDRAddr(n, ref result[nextRes + 0].0, ref result[nextRes + 1].0, ref result[nextRes + 2].0, ref result[nextRes + 3].0, ref result[nextRes + 4].0);
		case 8:
			result.Resize(nextRes + 5);
			return SelectTLSADDRAddr(n, ref result[nextRes + 0].0, ref result[nextRes + 1].0, ref result[nextRes + 2].0, ref result[nextRes + 3].0, ref result[nextRes + 4].0);
		case 9:
			result.Resize(nextRes + 1);
			return SelectMOV64Imm32(n, ref result[nextRes + 0].0);
		default:
			Runtime.FatalError("Invalid pattern # in table?");
		}
	}

	protected override SDValue RunSDNodeXForm(SDValue v, int xFormNo)
	{
		switch (xFormNo)
		{
		case 0:
			// EXTRACT_get_vextract128_imm
			let n = v.mNode;
			return GetExtractVEXTRACTImmediate(n, 128, n);
		case 1:
			// EXTRACT_get_vextract256_imm
			let n = v.mNode;
			return GetExtractVEXTRACTImmediate(n, 256, n);
		case 2:
			// PCLMULCommuteImm
			let n = (ConstantSDNode)v.mNode;
			uint8 imm = (uint8)n.ZExtValue;
			return GetI8Imm((uint8)((imm >> 4) | ((int)imm << 4)), n);
		case 3:
			// BTCBTSXForm
			let n = (ConstantSDNode)v.mNode;
			// Transformation function: Find the lowest 1.
			return GetI64Imm((uint8)n.APIntValue.CountTrailingZeros(), n);
		case 4:
			// ROT32L2R_imm8
			let n = (ConstantSDNode)v.mNode;
			// Convert a ROTL shamt to a ROTR shamt on 32-bit integer.
			return GetI8Imm((int)(32 - n.ZExtValue), n);
		case 5:
			// ROT64L2R_imm8
			let n = (ConstantSDNode)v.mNode;
			// Convert a ROTL shamt to a ROTR shamt on 64-bit integer.
			return GetI8Imm((int)(64 - n.ZExtValue), n);
		case 6:
			// BEXTRMaskXForm
			let n = (ConstantSDNode)v.mNode;
			let length = MathExtras.CountTrailingOnes(n.ZExtValue);
			return GetI32Imm(length << 8, n);
		case 7:
			// CountTrailingOnes
			let n = (ConstantSDNode)v.mNode;
			// Count the trailing ones in the immediate.
			return GetI8Imm(MathExtras.CountTrailingOnes(n.ZExtValue), n);
		case 8:
			// BTRXForm
			let n = (ConstantSDNode)v.mNode;
			// Transformation function: Find the lowest 0.
			return GetI64Imm((uint8)n.APIntValue.CountTrailingOnes(), n);
		case 9:
			// GetLo32XForm
			let n = (ConstantSDNode)v.mNode;
			// Transformation function: get the low 32 bits.
			return GetI32Imm((uint32)n.ZExtValue, n);
		case 10:
			// X86cmpm_imm_commute
			let n = (ConstantSDNode)v.mNode;
			uint8 imm = (uint8)X86ISelHelpers.GetSwappedVCMPImm((uint8)(n.ZExtValue & 0x1f));
			return GetI8Imm(imm, n);
		case 11:
			// X86pcmpm_imm
			let n = v.mNode;
			let cc = ((CondCodeSDNode)n[2].mNode).mCondition;
			uint8 ssecc = (uint8)X86ISelHelpers.GetVPCMPImmForCond(cc);
			return GetI8Imm(ssecc, n);
		case 12:
			// X86pcmpm_imm_commute
			let n = v.mNode;
			let cc = ((CondCodeSDNode)n[2].mNode).mCondition;
			uint8 ssecc = (uint8)X86ISelHelpers.GetVPCMPImmForCond(cc);
			ssecc = (uint8)X86ISelHelpers.GetSwappedVPCMPImm(ssecc);
			return GetI8Imm(ssecc, n);
		case 13:
			// inv_cond_XFORM
			let n = (ConstantSDNode)v.mNode;
			let cc = (int)n.ZExtValue;
			return mDAG.GetTargetConstant((uint64)(uint64)X86InstrInfo.GetOppositeCondition(cc), n, MVT.i8);
		case 14:
			// ValignqImm32XForm
			let n = (ConstantSDNode)v.mNode;
			return GetI8Imm((int)(n.ZExtValue * 2), n);
		case 15:
			// INSERT_get_vinsert128_imm
			let n = v.mNode;
			return GetInsertVINSERTImmediate(n, 128, n);
		case 16:
			// INSERT_get_vinsert256_imm
			let n = v.mNode;
			return GetInsertVINSERTImmediate(n, 256, n);
		case 17:
			// ValignqImm8XForm
			let n = (ConstantSDNode)v.mNode;
			return GetI8Imm((int)(n.ZExtValue * 8), n);
		case 18:
			// ValigndImm8XForm
			let n = (ConstantSDNode)v.mNode;
			return GetI8Imm((int)(n.ZExtValue * 4), n);
		case 19:
			// VPTERNLOG321_imm8
			let n = (ConstantSDNode)v.mNode;
			// Convert a VPTERNLOG immediate by swapping operand 0 and operand 2.
			uint8 imm = (uint8)n.ZExtValue;
			// Swap bits 1/4 and 3/6.
			uint8 newImm = imm & 0xa5;
			if ((imm & 0x02) != 0)
				newImm |= 0x10;
			if ((imm & 0x10) != 0)
				newImm |= 0x02;
			if ((imm & 0x08) != 0)
				newImm |= 0x40;
			if ((imm & 0x40) != 0)
				newImm |= 0x08;
			return GetI8Imm(newImm, n);
		case 20:
			// VPTERNLOG132_imm8
			let n = (ConstantSDNode)v.mNode;
			// Convert a VPTERNLOG immediate by swapping operand 1 and operand 2.
			uint8 imm = (uint8)n.ZExtValue;
			// Swap bits 1/2 and 5/6.
			uint8 newImm = imm & 0x99;
			if ((imm & 0x02) != 0)
				newImm |= 0x04;
			if ((imm & 0x04) != 0)
				newImm |= 0x02;
			if ((imm & 0x20) != 0)
				newImm |= 0x40;
			if ((imm & 0x40) != 0)
				newImm |= 0x20;
			return GetI8Imm(newImm, n);
		case 21:
			// VPTERNLOG213_imm8
			let n = (ConstantSDNode)v.mNode;
			// Convert a VPTERNLOG immediate by swapping operand 1 and operand 2.
			uint8 imm = (uint8)n.ZExtValue;
			// Swap bits 2/4 and 3/5.
			uint8 newImm = imm & 0xc3;
			if ((imm & 0x04) != 0)
				newImm |= 0x10;
			if ((imm & 0x10) != 0)
				newImm |= 0x04;
			if ((imm & 0x08) != 0)
				newImm |= 0x20;
			if ((imm & 0x20) != 0)
				newImm |= 0x08;
			return GetI8Imm(newImm, n);
		case 22:
			// VPTERNLOG231_imm8
			let n = (ConstantSDNode)v.mNode;
			// Convert a VPTERNLOG immediate by moving operand 1 to the end.
			uint8 imm = (uint8)n.ZExtValue;
			// Move bits 1->2, 2->4, 3->6, 4->1, 5->3, 6->5
			uint8 newImm = imm & 0x81;
			if ((imm & 0x02) != 0)
				newImm |= 0x04;
			if ((imm & 0x04) != 0)
				newImm |= 0x10;
			if ((imm & 0x08) != 0)
				newImm |= 0x40;
			if ((imm & 0x10) != 0)
				newImm |= 0x02;
			if ((imm & 0x20) != 0)
				newImm |= 0x08;
			if ((imm & 0x40) != 0)
				newImm |= 0x20;
			return GetI8Imm(newImm, n);
		case 23:
			// VPTERNLOG312_imm8
			let n = (ConstantSDNode)v.mNode;
			// Convert a VPTERNLOG immediate by moving operand 2 to the beginning.
			uint8 imm = (uint8)n.ZExtValue;
			// Move bits 1->4, 2->1, 3->5, 4->2, 5->6, 6->3
			uint8 newImm = imm & 0x81;
			if ((imm & 0x02) != 0)
				newImm |= 0x10;
			if ((imm & 0x04) != 0)
				newImm |= 0x02;
			if ((imm & 0x08) != 0)
				newImm |= 0x20;
			if ((imm & 0x10) != 0)
				newImm |= 0x04;
			if ((imm & 0x20) != 0)
				newImm |= 0x40;
			if ((imm & 0x40) != 0)
				newImm |= 0x08;
			return GetI8Imm(newImm, n);
		case 24:
			// INSERT_get_vperm2x128_commutedimm
			let n = v.mNode;
			return GetPermuteVINSERTCommutedImmediate(n, 128, n);
		case 25:
			// CommuteVPCOMCC
			let n = (ConstantSDNode)v.mNode;
			uint8 imm = (uint8)(n.ZExtValue & 0x7);
			imm = (uint8)X86ISelHelpers.GetSwappedVPCOMImm(imm);
			return GetI8Imm(imm, n);
		case 26:
			// BlendCommuteImm8
			let n = (ConstantSDNode)v.mNode;
			uint8 imm = (uint8)(n.ZExtValue & 0xff);
			return GetI8Imm(imm ^ 0xff, n);
		case 27:
			// BlendCommuteImm4
			let n = (ConstantSDNode)v.mNode;
			uint8 imm = (uint8)(n.ZExtValue & 0x0f);
			return GetI8Imm(imm ^ 0x0f, n);
		case 28:
			// BlendScaleImm2
			let n = (ConstantSDNode)v.mNode;
			uint8 imm = (uint8)n.ZExtValue;
			uint8 newImm = 0;
			for (int i < 2)
			{
				if ((imm & (1 << i)) != 0)
					newImm |= (uint8)(0xf << (i * 4));
			}
			return GetI8Imm(newImm, n);
		case 29:
			// BlendScaleCommuteImm2
			let n = (ConstantSDNode)v.mNode;
			uint8 imm = (uint8)n.ZExtValue;
			uint8 newImm = 0;
			for (int i < 2)
			{
				if ((imm & (1 << i)) != 0)
					newImm |= (uint8)(0xf << (i * 4));
			}
			return GetI8Imm(newImm ^ 0xff, n);
		case 30:
			// BlendScaleImm4
			let n = (ConstantSDNode)v.mNode;
			uint8 imm = (uint8)n.ZExtValue;
			uint8 newImm = 0;
			for (int i < 4)
			{
				if ((imm & (1 << i)) != 0)
					newImm |= (uint8)(0x3 << (i * 2));
			}
			return GetI8Imm(newImm, n);
		case 31:
			// BlendScaleCommuteImm4
			let n = (ConstantSDNode)v.mNode;
			uint8 imm = (uint8)n.ZExtValue;
			uint8 newImm = 0;
			for (int i < 4)
			{
				if ((imm & (1 << i)) != 0)
					newImm |= (uint8)(0x3 << (i * 2));
			}
			return GetI8Imm(newImm ^ 0xff, n);
		case 32:
			// BlendScaleImm2to4
			let n = (ConstantSDNode)v.mNode;
			uint8 imm = (uint8)n.ZExtValue;
			uint8 newImm = 0;
			for (int i < 2)
			{
				if ((imm & (1 << i)) != 0)
					newImm |= (uint8)(0x3 << (i * 2));
			}
			return GetI8Imm(newImm, n);
		case 33:
			// BlendScaleCommuteImm2to4
			let n = (ConstantSDNode)v.mNode;
			uint8 imm = (uint8)n.ZExtValue;
			uint8 newImm = 0;
			for (int i < 2)
			{
				if ((imm & (1 << i)) != 0)
					newImm |= (uint8)(0x3 << (i * 2));
			}
			return GetI8Imm(newImm ^ 0xf, n);
		case 34:
			// BlendCommuteImm2
			let n = (ConstantSDNode)v.mNode;
			uint8 imm = (uint8)(n.ZExtValue & 0x03);
			return GetI8Imm(imm ^ 0x03, n);
		case 35:
			// Perm2XCommuteImm
			let n = (ConstantSDNode)v.mNode;
			return GetI8Imm((int)(n.ZExtValue ^ 0x22), n);
		default:
			Runtime.FatalError("Invalid xform # in table?");
		}
	}
}
