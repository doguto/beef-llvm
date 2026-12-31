// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	/// Return true if its cheap to bitcast this to a vector type.
	static bool MayFoldIntoVector(SDValue op, X86Subtarget subtarget, bool assumeSingleUse = false)
	{
		if (SDPattern.PeekThroughBitcasts(op).Type.IsVector)
			return true;
		if ((op.mNode is ConstantSDNode) || (op.mNode is ConstantFPSDNode))
			return true;
		return X86ISelHelpers.MayFoldLoad(op, subtarget, assumeSingleUse, true);
	}

	static bool IsLogicOp(int32 opcode) => (opcode == ISD.AND) || (opcode == ISD.OR) || (opcode == ISD.XOR) || (opcode == X86ISD.ANDNP);

	static bool IsTargetShuffle(int32 opcode)
	{
		switch (opcode)
		{
		case X86ISD.BLENDI, X86ISD.PSHUFB, X86ISD.PSHUFD, X86ISD.PSHUFHW, X86ISD.PSHUFLW, X86ISD.SHUFP, X86ISD.INSERTPS, X86ISD.EXTRQI, X86ISD.INSERTQI,
			X86ISD.VALIGN, X86ISD.PALIGNR, X86ISD.VSHLDQ, X86ISD.VSRLDQ, X86ISD.MOVLHPS, X86ISD.MOVHLPS, X86ISD.MOVSHDUP, X86ISD.MOVSLDUP, X86ISD.MOVDDUP,
			X86ISD.MOVSS, X86ISD.MOVSD, X86ISD.MOVSH, X86ISD.UNPCKL, X86ISD.UNPCKH, X86ISD.VBROADCAST, X86ISD.VPERMILPI, X86ISD.VPERMILPV, X86ISD.VPERM2X128,
			X86ISD.SHUF128, X86ISD.VPERMIL2, X86ISD.VPERMI, X86ISD.VPPERM, X86ISD.VPERMV, X86ISD.VPERMV3, X86ISD.VZEXT_MOVL, X86ISD.COMPRESS, X86ISD.EXPAND:
			return true;
		default:
			return false;
		}
	}

	/// Generate a GFNI gf2p8affine bitmask for vXi8 bitreverse/shift/rotate.
	static SDValue GetGFNICtrlMask(int32 opcode, SelectionDAG dag, SDLoc loc, MVT type, int amt = 0)
	{
		let imm = GetGFNICtrlImm(opcode, (.)amt);
		let maskBits = scope List<SDValue>();
		int e = type.Bits;
		for (int i = 0; i != e; i += 8)
		{
			uint64 bits = (imm >> (i % 64)) & 255;
			maskBits.Add(dag.GetConstant(bits, loc, MVT.i8));
		}
		return dag.GetBuildVector(type, loc, maskBits);
	}

	/// Turns an ISD::CondCode into a value suitable for SSE floating-point mask
	/// CMPs.
	static int TranslateX86FSETCC(CondCode setCCOpcode, ref SDValue op0, ref SDValue op1, ref bool isAlwaysSignaling)
	{
		int ssecc = 0;
		var swap = false;
		// SSE Condition code mapping:
		//  0 - EQ
		//  1 - LT
		//  2 - LE
		//  3 - UNORD
		//  4 - NEQ
		//  5 - NLT
		//  6 - NLE
		//  7 - ORD
		switch (setCCOpcode)
		{
		case CondCode.SETOEQ, CondCode.SETEQ:
			ssecc = 0;
		case CondCode.SETOGT, CondCode.SETGT:
			swap = true;
			fallthrough;
		case CondCode.SETLT, CondCode.SETOLT:
			ssecc = 1;
		case CondCode.SETOGE, CondCode.SETGE:
			swap = true;
			fallthrough;
		case CondCode.SETLE, CondCode.SETOLE:
			ssecc = 2;
		case CondCode.SETUO:
			ssecc = 3;
		case CondCode.SETUNE, CondCode.SETNE:
			ssecc = 4;
		case CondCode.SETULE:
			swap = true;
			fallthrough;
		case CondCode.SETUGE:
			ssecc = 5;
		case CondCode.SETULT:
			swap = true;
			fallthrough;
		case CondCode.SETUGT:
			ssecc = 6;
		case CondCode.SETO:
			ssecc = 7;
		case CondCode.SETUEQ:
			ssecc = 8;
		case CondCode.SETONE:
			ssecc = 12;
		// clang-format off
		default:
			Runtime.FatalError("Unexpected SETCC condition");
		// clang-format on
		}
		if (swap)
			Swap!(op0, op1);
		switch (setCCOpcode)
		{
		case CondCode.SETEQ, CondCode.SETOEQ, CondCode.SETUEQ, CondCode.SETNE, CondCode.SETONE, CondCode.SETUNE, CondCode.SETO, CondCode.SETUO:
			isAlwaysSignaling = false;
		default:
			isAlwaysSignaling = true;
		}
		return ssecc;
	}

	/// Get the expanded blend mask from a BLENDI node.
	/// For v16i16 nodes, this will splat the repeated i8 mask.
	static APInt GetBLENDIBlendMask(SDValue v)
	{
		let numElts = v.SimpleType.Count;
		var mask = v.GetConstantOperandAPInt(2);
		if (mask.Width > numElts)
			mask = mask.Trunc(numElts);
		if (numElts == 16)
			mask = APInt.Splat(16, mask);
		return mask;
	}

	static bool IsTargetShuffleVariableMask(int32 opcode)
	{
		switch (opcode)
		{
		// Target Shuffles.
		case X86ISD.PSHUFB, X86ISD.VPERMILPV, X86ISD.VPERMIL2, X86ISD.VPPERM, X86ISD.VPERMV, X86ISD.VPERMV3:
			return true;
		// 'Faux' Target Shuffles.
		case ISD.OR, ISD.AND, X86ISD.ANDNP:
			return true;
		default:
			return false;
		}
	}

	/// Horizontal vector math instructions may be slower than normal math with
	/// shuffles. Limit horizontal op codegen based on size/speed trade-offs, uarch
	/// implementation, and likely shuffle complexity of the alternate sequence.
	static bool ShouldUseHorizontalOp(bool isSingleSource, SelectionDAG dag, X86Subtarget subtarget)
	{
		let isOptimizingSize = dag.ShouldOptForSize;
		let hasFastHOps = subtarget.HasFastHorizontalOps;
		return !isSingleSource || isOptimizingSize || hasFastHOps;
	}

	static bool MayFoldLoadIntoBroadcastFromMem(SDValue op, MVT eltVT, X86Subtarget subtarget, bool assumeSingleUse = false)
	{
		if (!X86ISelHelpers.MayFoldLoad(op, subtarget, assumeSingleUse))
			return false;
		// We can not replace a wide volatile load with a broadcast-from-memory,
		// because that would narrow the load, which isn't legal for volatiles.
		let ld = (LoadSDNode)op.mNode;
		return !ld.IsVolatile || (ld.GetType(0).Bits == eltVT.ScalarBits);
	}

	static bool MayFoldIntoStore(SDValue op)
	{
		if (!op.HasOneUse)
			return false;
		// Peek through (oneuse) bitcast users
		var user = op.mNode.FirstUser;
		while (user.mOpcode == ISD.BITCAST)
		{
			if (!user.HasOneUse)
				return false;
			user = user.FirstUser;
		}
		return SDPattern.IsNormalStore(user);
	}

	static bool MayFoldIntoZeroExtend(SDValue op)
	{
		if (op.HasOneUse)
		{
			int32 opcode = op.mNode.FirstUser.mOpcode;
			return ISD.ZERO_EXTEND == opcode;
		}
		return false;
	}

	/// Return Mask with the necessary casting or extending
	/// for \p Mask according to \p MaskVT when lowering masking intrinsics
	static SDValue GetMaskNode(SDValue mask, MVT maskVT, X86Subtarget subtarget, SelectionDAG dag, SDLoc loc)
	{
		if (SDPattern.IsAllOnesConstant(mask))
			return dag.GetConstant(1, loc, maskVT);
		if (IsZeroNode(mask))
			return dag.GetConstant(0, loc, maskVT);
		if ((mask.SimpleType == MVT.i64) && subtarget.Is32Bit)
		{
			// In case 32bit mode, bitcast i64 is illegal, extend/split it.
			SDValue lo = default;
			SDValue hi = default;
			(lo, hi) = dag.SplitScalar(mask, loc, MVT.i32, MVT.i32);
			lo = dag.GetBitcast(MVT.v32i1, lo);
			hi = dag.GetBitcast(MVT.v32i1, hi);
			return dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v64i1, lo, hi);
		}
		else
		{
			let bitcastVT = MVT.Vector(MVT.i1, mask.SimpleType.Bits);
			// In case when MaskVT equals v2i1 or v4i1, low 2 or 4 elements
			// are extracted by EXTRACT_SUBVECTOR.
			return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, maskVT, dag.GetBitcast(bitcastVT, mask), dag.GetVectorIdxConstant(0, loc));
		}
	}

	/// Return (and \p Op, \p Mask) for compare instructions or
	/// (vselect \p Mask, \p Op, \p PreservedSrc) for others along with the
	/// necessary casting or extending for \p Mask when lowering masking intrinsics
	static SDValue GetVectorMaskingNode(SDValue op, SDValue mask, SDValue preservedSrc, X86Subtarget subtarget, SelectionDAG dag)
	{
		var preservedSrc;
		let type = op.SimpleType;
		let maskVT = MVT.Vector(MVT.i1, type.Count);
		int32 opcodeSelect = ISD.VSELECT;
		SDLoc loc = op;
		if (SDPattern.IsAllOnesConstant(mask))
			return op;
		let vMask = GetMaskNode(mask, maskVT, subtarget, dag, loc);
		if (preservedSrc.IsUndef)
			preservedSrc = GetZeroVector(type, subtarget, dag, loc);
		return dag.GetNode(opcodeSelect, loc, type, vMask, op, preservedSrc);
	}

	/// Generate a GFNI gf2p8affine bitmask for vXi8 bitreverse/shift/rotate.
	static uint64 GetGFNICtrlImm(int32 opcode, int32 amt = 0)
	{
		switch (opcode)
		{
		case ISD.BITREVERSE:
			return 0x8040201008040201UL;
		case ISD.SHL:
			return (0x0102040810204080UL >> amt) & (0x0101010101010101UL &* (0xFFUL >> amt));
		case ISD.SRL:
			return (0x0102040810204080UL << amt) & (0x0101010101010101UL &* ((0xFFUL << amt) & 0xFF));
		case ISD.SRA:
			// Upstream shifts by 64 for amounts of 0, which has no defined result and gives a wrong matrix on x86.
			return GetGFNICtrlImm(ISD.SRL, amt) | ((amt == 0) ? 0 : (0x8080808080808080UL >> (64 - (8 * amt))));
		case ISD.ROTL:
			return GetGFNICtrlImm(ISD.SRL, 8 - amt) | GetGFNICtrlImm(ISD.SHL, amt);
		case ISD.ROTR:
			return GetGFNICtrlImm(ISD.SHL, 8 - amt) | GetGFNICtrlImm(ISD.SRL, amt);
		}
		Runtime.FatalError("Unsupported GFNI opcode");
	}

	/// Canonicalize the combined shuffle mask chain with horizontal ops.
	/// NOTE: This may update the Ops and Mask.
	static SDValue CanonicalizeShuffleMaskWithHorizOp(Span<SDValue> ops, Span<int32> mask, int rootSizeInBits, SDLoc loc, SelectionDAG dag,
		X86Subtarget subtarget)
	{
		var ops;
		if (mask.IsEmpty || ops.IsEmpty)
			return default;
		let bc = scope List<SDValue>();
		for (let op in ops)
			bc.Add(SDPattern.PeekThroughBitcasts(op));
		// All ops must be the same horizop + type.
		var bc0 = bc[0];
		let vt0 = bc0.Type;
		int32 opcode0 = bc0.Opcode;
		if ((vt0.Bits != rootSizeInBits) || AnyOf(bc, scope (v) => (v.Opcode != opcode0) || (v.Type != vt0)))
			return default;
		let isHoriz = (opcode0 == X86ISD.FHADD) || (opcode0 == X86ISD.FHSUB) || (opcode0 == X86ISD.HADD) || (opcode0 == X86ISD.HSUB) ||
			(opcode0 == X86ISD.HADDS) || (opcode0 == X86ISD.HSUBS);
		let isPack = (opcode0 == X86ISD.PACKSS) || (opcode0 == X86ISD.PACKUS);
		if (!isHoriz && !isPack)
			return default;
		// Do all ops have a single use?
		let oneUseOps = AllOf(ops, scope (op) => op.HasOneUse && (SDPattern.PeekThroughBitcasts(op) == SDPattern.PeekThroughOneUseBitcasts(op)));
		let numElts = vt0.Count;
		int numLanes = vt0.Bits / 128;
		int numEltsPerLane = numElts / numLanes;
		int numHalfEltsPerLane = numEltsPerLane / 2;
		let srcVT = bc0[0].SimpleType;
		int eltSizeInBits = rootSizeInBits / mask.Count;
		if ((numEltsPerLane >= 4) && (isPack || ShouldUseHorizontalOp(ops.Count == 1, dag, subtarget)))
		{
			let laneMask = scope List<int32>();
			let scaledMask = scope List<int32>();
			if (IsRepeatedTargetShuffleMask(128, eltSizeInBits, mask, laneMask) && ScaleShuffleElements(laneMask, 4, scaledMask))
			{
				// See if we can remove the shuffle by resorting the HOP chain so that
				// the HOP args are pre-shuffled.
				// TODO: Generalize to any sized/depth chain.
				// TODO: Add support for PACKSS/PACKUS.
				if (isHoriz)
				{
					// Attempt to find a HOP(HOP(X,Y),HOP(Z,W)) source operand.
					SDValue GetHOpSrc(int m)
					{
						if (m == cSentinelUndef)
							return dag.GetUndef(vt0);
						if (m == cSentinelZero)
							return GetZeroVector(vt0.Simple, subtarget, dag, loc);
						let src0 = bc[m / 4];
						let src1 = src0[((m % 4) >= 2) ? 1 : 0];
						if ((src1.Opcode == opcode0) && src0.mNode.IsOnlyUserOf(src1.mNode))
							return src1[m % 2];
						return default;
					}
					let m0 = GetHOpSrc(scaledMask[0]);
					let m1 = GetHOpSrc(scaledMask[1]);
					let m2 = GetHOpSrc(scaledMask[2]);
					let m3 = GetHOpSrc(scaledMask[3]);
					if (m0.IsValid && m1.IsValid && m2.IsValid && m3.IsValid)
					{
						let lhs = dag.GetNode(opcode0, loc, srcVT, m0, m1);
						let rhs = dag.GetNode(opcode0, loc, srcVT, m2, m3);
						return dag.GetNode(opcode0, loc, vt0, lhs, rhs);
					}
				}
				// shuffle(hop(x,y),hop(z,w)) -> permute(hop(x,z)) etc.
				if (ops.Count >= 2)
				{
					SDValue lhs = default;
					SDValue rhs = default;
					bool GetHOpSrc(int m, ref int32 outM, ref SDValue lhs, ref SDValue rhs)
					{
						// TODO: Support cSentinelZero
						if (m < 0)
							return m == cSentinelUndef;
						let src = bc[m / 4][((m % 4) >= 2) ? 1 : 0];
						if (!lhs.IsValid || (lhs == src))
						{
							lhs = src;
							outM = (.)(m % 2);
							return true;
						}
						if (!rhs.IsValid || (rhs == src))
						{
							rhs = src;
							outM = (.)((m % 2) + 2);
							return true;
						}
						return false;
					}
					int32[?] postMask = .(-1, -1, -1, -1);
					if (GetHOpSrc(scaledMask[0], ref postMask[0], ref lhs, ref rhs) && GetHOpSrc(scaledMask[1], ref postMask[1], ref lhs, ref rhs) && GetHOpSrc(scaledMask[2], ref postMask[2], ref lhs, ref rhs) &&
						GetHOpSrc(scaledMask[3], ref postMask[3], ref lhs, ref rhs))
					{
						lhs = dag.GetBitcast(srcVT, lhs);
						rhs = dag.GetBitcast(srcVT, rhs.IsValid ? rhs : lhs);
						var res = dag.GetNode(opcode0, loc, vt0, lhs, rhs);
						// Use SHUFPS for the permute so this will work on SSE2 targets,
						// shuffle combining and domain handling will simplify this later on.
						let shuffleVT = MVT.Vector(MVT.f32, rootSizeInBits / 32);
						res = dag.GetBitcast(shuffleVT, res);
						return dag.GetNode(X86ISD.SHUFP, loc, shuffleVT, res, res, GetV4X86ShuffleImm8ForMask(postMask, loc, dag));
					}
				}
			}
		}
		if (2 < ops.Count)
			return default;
		var bc1 = bc[bc.Count - 1];
		if (mask.Count == vt0.Count)
		{
			// Canonicalize binary shuffles of horizontal ops that use the
			// same sources to an unary shuffle.
			// TODO: Try to perform this fold even if the shuffle remains.
			if (ops.Count == 2)
			{
				bool ContainsOps(SDValue hOp, SDValue op) => (op == hOp[0]) || (op == hOp[1]);
				// Commute if all BC0's ops are contained in BC1.
				if (ContainsOps(bc1, bc0[0]) && ContainsOps(bc1, bc0[1]))
				{
					ShuffleVectorSDNode.CommuteMask(mask);
					Swap!(ops[0], ops[1]);
					Swap!(bc0, bc1);
				}
				// If BC1 can be represented by BC0, then convert to unary shuffle.
				if (ContainsOps(bc0, bc1[0]) && ContainsOps(bc0, bc1[1]))
				{
					for (var m in ref mask)
					{
						if (m < numElts)
							continue;
						int subLane = ((m % numEltsPerLane) >= numHalfEltsPerLane) ? 1 : 0;
						m -= (.)(numElts + (subLane * numHalfEltsPerLane));
						if (bc1[subLane] != bc0[0])
							m += (.)numHalfEltsPerLane;
					}
				}
			}
			// Canonicalize unary horizontal ops to only refer to lower halves.
			for (int i = 0; i != numElts; i++)
			{
				var m = ref mask[i];
				if (IsUndefOrZero(m))
					continue;
				if ((m < numElts) && (bc0[0] == bc0[1]) && ((m % numEltsPerLane) >= numHalfEltsPerLane))
					m -= (.)numHalfEltsPerLane;
				if ((numElts <= m) && (bc1[0] == bc1[1]) && ((m % numEltsPerLane) >= numHalfEltsPerLane))
					m -= (.)numHalfEltsPerLane;
			}
		}
		// Combine binary shuffle of 2 similar 'Horizontal' instructions into a
		// single instruction. Attempt to match a v2X64 repeating shuffle pattern that
		// represents the LHS/RHS inputs for the lower/upper halves.
		let targetMask128 = scope List<int32>();
		let wideMask128 = scope List<int32>();
		if (IsRepeatedTargetShuffleMask(128, eltSizeInBits, mask, targetMask128) && ScaleShuffleElements(targetMask128, 2, wideMask128))
		{
			let singleOp = ops.Count == 1;
			if (isPack || oneUseOps || ShouldUseHorizontalOp(singleOp, dag, subtarget))
			{
				var lo = IsInRange(wideMask128[0], 0, 2) ? bc0 : bc1;
				var hi = IsInRange(wideMask128[1], 0, 2) ? bc0 : bc1;
				lo = lo[wideMask128[0] & 1];
				hi = hi[wideMask128[1] & 1];
				if (singleOp)
				{
					let undef = dag.GetUndef(srcVT);
					let zero = GetZeroVector(srcVT, subtarget, dag, loc);
					lo = (wideMask128[0] == cSentinelZero) ? zero : lo;
					hi = (wideMask128[1] == cSentinelZero) ? zero : hi;
					lo = (wideMask128[0] == cSentinelUndef) ? undef : lo;
					hi = (wideMask128[1] == cSentinelUndef) ? undef : hi;
				}
				return dag.GetNode(opcode0, loc, vt0, lo, hi);
			}
		}
		// If we are post-shuffling a 256-bit hop and not requiring the upper
		// elements, then try to narrow to a 128-bit hop directly.
		let wideMask64 = scope List<int32>();
		if ((ops.Count == 1) && (numLanes == 2) && ScaleShuffleElements(mask, 4, wideMask64) && IsUndefInRange(wideMask64, 2, 2))
		{
			let m0 = wideMask64[0];
			let m1 = wideMask64[1];
			if (IsInRange(m0, 0, 4) && IsInRange(m1, 0, 4))
			{
				let halfVT = vt0.Simple.HalfCount;
				int idx0 = ((m0 & 2) != 0) ? (srcVT.Count / 2) : 0;
				int idx1 = ((m1 & 2) != 0) ? (srcVT.Count / 2) : 0;
				let v0 = Extract128BitVector(bc[0][m0 & 1], idx0, dag, loc);
				let v1 = Extract128BitVector(bc[0][m1 & 1], idx1, dag, loc);
				let res = dag.GetNode(opcode0, loc, halfVT, v0, v1);
				return WidenSubVector(res, false, subtarget, dag, loc, 256);
			}
		}
		return default;
	}

	static bool IsIntOrFPConstant(SDValue value) => (value.mNode is ConstantSDNode) || (value.mNode is ConstantFPSDNode);

	/// Returns a vector_shuffle mask for an movs{s|d}, movd operation of specified width.
	static SDValue GetMOVL(SelectionDAG dag, SDLoc loc, MVT type, SDValue v1, SDValue v2)
	{
		let mask = scope List<int32>();
		mask.Add((.)type.Count);
		for (int i = 1; i < type.Count; i++)
			mask.Add((.)i);
		return dag.GetVectorShuffle(type, loc, v1, v2, mask);
	}
}
