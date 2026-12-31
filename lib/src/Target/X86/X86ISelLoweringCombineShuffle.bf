// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (combines of shuffles)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	static SDValue CombineX86ShufflesRecursively(SDValue op, SelectionDAG dag, X86Subtarget subtarget) => CombineX86ShufflesRecursively(SDValue[?](op), 0,
		op.Opcode, op.SimpleType, int32[?](0), Span<SDNode>(), 0, cMaxShuffleCombineDepth, true, true, IsMaskableNode(op, subtarget), dag, op, subtarget);

	/// Get the PSHUF-style mask from PSHUF node.
	/// This is a very minor wrapper around getTargetShuffleMask to easy forming v4
	/// PSHUF-style masks that can be reused with such instructions.
	static void GetPSHUFShuffleMask(SDValue n, List<int32> mask)
	{
		let type = n.SimpleType;
		let ops = scope List<SDValue>();
		let haveMask = GetTargetShuffleMask(n, false, ops, mask);
		// If we have more than 128-bits, only the low 128-bits of shuffle mask
		// matter. Check that the upper masks are repeats and remove them.
		if (type.Bits > 128)
		{
			int laneElts = 128 / type.ScalarBits;
			mask.Resize(laneElts);
		}
		switch (n.Opcode)
		{
		case X86ISD.PSHUFD:
			return;
		case X86ISD.PSHUFLW:
			mask.Resize(4);
			return;
		case X86ISD.PSHUFHW:
			mask.RemoveRange(0, 4);
			for (var m in ref mask)
				m -= 4;
			return;
		default:
			Runtime.FatalError("No valid shuffle instruction found!");
		}
	}

	/// Search for a combinable shuffle across a chain ending in pshufd.
	/// We walk up the chain and look for a combinable shuffle, skipping over
	/// shuffles that we could hoist this shuffle's transformation past without
	/// altering anything.
	static SDValue CombineRedundantDWordShuffle(SDValue n, Span<int32> mask, SDLoc loc, SelectionDAG dag)
	{
		// Walk up a single-use chain looking for a combinable shuffle. Keep a stack
		// of the shuffles in the chain so that we can form a fresh chain to replace
		// this one.
		let chain = scope List<SDValue>();
		var v = n[0];
		for (; v.HasOneUse; v = v[0])
		{
			switch (v.Opcode)
			{
			// Nothing combined!
			case ISD.BITCAST:
				continue;
			case X86ISD.PSHUFD:
				break;
			case X86ISD.PSHUFLW:
				if ((mask[0] != 0) || (mask[1] != 1) || !((mask[2] >= 2) && (mask[2] < 4) && (mask[3] >= 2) && (mask[3] < 4)))
					return default;
				chain.Add(v);
				continue;
			case X86ISD.PSHUFHW:
				if ((mask[2] != 2) || (mask[3] != 3) || !((mask[0] >= 0) && (mask[0] < 2) && (mask[1] >= 0) && (mask[1] < 2)))
					return default;
				chain.Add(v);
				continue;
			case X86ISD.UNPCKL, X86ISD.UNPCKH:
				if ((v.SimpleType.Scalar != MVT.i8) && (v.SimpleType.Scalar != MVT.i16))
					return default;
				// Search for a half-shuffle which we can combine with.
				int combineOp = (v.Opcode == X86ISD.UNPCKL) ? X86ISD.PSHUFLW : X86ISD.PSHUFHW;
				if ((v[0] != v[1]) || !v.mNode.IsOnlyUserOf(v[0].mNode))
					return default;
				chain.Add(v);
				v = v[0];
				repeat
				{
					switch (v.Opcode)
					{
					// Nothing to combine.
					case X86ISD.PSHUFLW, X86ISD.PSHUFHW:
						if (v.Opcode == combineOp)
							break;
						chain.Add(v);
						fallthrough;
					case ISD.BITCAST:
						v = v[0];
						continue;
					default:
						return default;
					}
					break;
				}
				while (v.HasOneUse);
			default:
				return default;
			}
			// Break out of the loop if we break out of the switch.
			break;
		}
		if (!v.HasOneUse)
			return default;
		// Merge this node's mask and our incoming mask.
		let vMask = GetPSHUFShuffleMask(v, .. scope List<int32>());
		for (var m in ref mask)
			m = vMask[m];
		v = dag.GetNode(v.Opcode, loc, v.Type, v[0], GetV4X86ShuffleImm8ForMask(mask, loc, dag));
		// Rebuild the chain around this new shuffle.
		while (!chain.IsEmpty)
		{
			let w = chain.PopBack();
			if (v.Type != w[0].Type)
				v = dag.GetBitcast(w[0].Type, v);
			switch (w.Opcode)
			{
			case X86ISD.UNPCKL, X86ISD.UNPCKH:
				v = dag.GetNode(w.Opcode, loc, w.Type, v, v);
			case X86ISD.PSHUFD, X86ISD.PSHUFLW, X86ISD.PSHUFHW:
				v = dag.GetNode(w.Opcode, loc, w.Type, v, w[1]);
			default:
				Runtime.FatalError("Only PSHUF and UNPCK instructions get here!");
			}
		}
		if (v.Type != n.Type)
			v = dag.GetBitcast(n.Type, v);
		// Return the new chain to replace N.
		return v;
	}

	/// Attempt to commute shufps LHS loads:
	/// permilps(shufps(load(),x)) --> permilps(shufps(x,load()))
	static SDValue CombineCommutableSHUFP(SDValue n, MVT type, SDLoc loc, SelectionDAG dag)
	{
		// TODO: Add vXf64 support.
		if ((type != MVT.v4f32) && (type != MVT.v8f32) && (type != MVT.v16f32))
			return default;
		// SHUFP(LHS, RHS) -> SHUFP(RHS, LHS) iff LHS is foldable + RHS is not.
		SDValue CommuteSHUFP(SDValue parent, SDValue v)
		{
			if ((v.Opcode != X86ISD.SHUFP) || !parent.mNode.IsOnlyUserOf(v.mNode))
				return default;
			let n0 = v[0];
			let n1 = v[1];
			int imm = (int)v.GetConstantOperand(2);
			let subtarget = ((X86TargetLowering)dag.mTLI).mSubtarget;
			if (!X86ISelHelpers.MayFoldLoad(SDPattern.PeekThroughOneUseBitcasts(n0), subtarget) ||
				X86ISelHelpers.MayFoldLoad(SDPattern.PeekThroughOneUseBitcasts(n1), subtarget))
				return default;
			imm = ((imm & 15) << 4) | ((imm >> 4) & 15);
			return dag.GetNode(X86ISD.SHUFP, loc, type, n1, n0, dag.GetTargetConstant((uint64)imm, loc, MVT.i8));
		}
		switch (n.Opcode)
		{
		case X86ISD.VPERMILPI:
			let newSHUFP = CommuteSHUFP(n, n[0]);
			if (newSHUFP.IsValid)
			{
				int imm = (int)n.GetConstantOperand(1);
				return dag.GetNode(X86ISD.VPERMILPI, loc, type, newSHUFP, dag.GetTargetConstant((uint64)(imm ^ 0xAA), loc, MVT.i8));
			}
		case X86ISD.SHUFP:
			let n0 = n[0];
			let n1 = n[1];
			int imm = (int)n.GetConstantOperand(2);
			if (n0 == n1)
			{
				let newSHUFP = CommuteSHUFP(n, n0);
				if (newSHUFP.IsValid)
					return dag.GetNode(X86ISD.SHUFP, loc, type, newSHUFP, newSHUFP, dag.GetTargetConstant((uint64)(imm ^ 0xAA), loc, MVT.i8));
			}
			else
			{
				let newSHUFP = CommuteSHUFP(n, n0);
				if (newSHUFP.IsValid)
					return dag.GetNode(X86ISD.SHUFP, loc, type, newSHUFP, n1, dag.GetTargetConstant((uint64)(imm ^ 0x0A), loc, MVT.i8));
				else
				{
					let newSHUFP = CommuteSHUFP(n, n1);
					if (newSHUFP.IsValid)
						return dag.GetNode(X86ISD.SHUFP, loc, type, n0, newSHUFP, dag.GetTargetConstant((uint64)(imm ^ 0xA0), loc, MVT.i8));
				}
			}
		}
		return default;
	}

	/// Attempt to fold BLEND(PERMUTE(X),PERMUTE(Y)) -> PERMUTE(BLEND(X,Y))
	/// iff we don't demand the same element index for both X and Y.
	static SDValue CombineBlendOfPermutes(MVT type, SDValue n0, SDValue n1, Span<int32> blendMask, APInt demandedElts, SelectionDAG dag,
		X86Subtarget subtarget, SDLoc loc)
	{
		if (!n0.HasOneUse || !n1.HasOneUse)
			return default;
		let numElts = type.Count;
		let bc0 = SDPattern.PeekThroughOneUseBitcasts(n0);
		let bc1 = SDPattern.PeekThroughOneUseBitcasts(n1);
		// See if both operands are shuffles, and that we can scale the shuffle masks
		// to the same width as the blend mask.
		// TODO: Support cSentinelZero?
		let ops0 = scope List<SDValue>();
		let ops1 = scope List<SDValue>();
		let mask0 = scope List<int32>();
		let mask1 = scope List<int32>();
		let scaledMask0 = scope List<int32>();
		let scaledMask1 = scope List<int32>();
		if (!GetTargetShuffleMask(bc0, false, ops0, mask0) || !GetTargetShuffleMask(bc1, false, ops1, mask1) ||
			!ScaleShuffleElements(mask0, numElts, scaledMask0) || !ScaleShuffleElements(mask1, numElts, scaledMask1))
			return default;
		// Determine the demanded elts from both permutes.
		APInt demanded0 = default;
		APInt demandedLHS0 = default;
		APInt demandedRHS0 = default;
		APInt demanded1 = default;
		APInt demandedLHS1 = default;
		APInt demandedRHS1 = default;
		if (!VectorUtils.GetShuffleDemandedElts(numElts, blendMask, demandedElts, ref demanded0, ref demanded1, true) ||
			!VectorUtils.GetShuffleDemandedElts(numElts, scaledMask0, demanded0, ref demandedLHS0, ref demandedRHS0, true) ||
			!VectorUtils.GetShuffleDemandedElts(numElts, scaledMask1, demanded1, ref demandedLHS1, ref demandedRHS1, true))
			return default;
		// Confirm that we only use a single operand from both permutes and that we
		// don't demand the same index from both.
		if (!demandedRHS0.IsZero || !demandedRHS1.IsZero || demandedLHS0.Intersects(demandedLHS1))
			return default;
		// Use the permute demanded elts masks as the new blend mask.
		// Create the new permute mask as a blend of the 2 original permute masks.
		let newBlendMask = scope List<int32>()..Resize(numElts, cSentinelUndef);
		let newPermuteMask = scope List<int32>()..Resize(numElts, cSentinelUndef);
		for (int i = 0; i != numElts; ++i)
		{
			if (demanded0[i])
			{
				let m = scaledMask0[i];
				if (0 <= m)
				{
					newBlendMask[m] = m;
					newPermuteMask[i] = m;
				}
			}
			else if (demanded1[i])
			{
				let m = scaledMask1[i];
				if (0 <= m)
				{
					newBlendMask[m] = (int32)(m + numElts);
					newPermuteMask[i] = m;
				}
			}
		}
		// v16i16 shuffles can explode in complexity very easily, only accept them if
		// the blend mask is the same in the 128-bit subvectors (or can widen to
		// v8i32) and the permute can be widened as well.
		if (type == MVT.v16i16)
		{
			if (!Is128BitLaneRepeatedShuffleMask(type, newBlendMask) && !CanWidenShuffleElements(newBlendMask))
				return default;
			if (!CanWidenShuffleElements(newPermuteMask))
				return default;
		}
		// Don't introduce lane-crossing permutes without AVX2, unless it can be
		// widened to a lane permute (vperm2f128).
		if (type.Is256BitVector && !subtarget.HasAVX2 && IsLaneCrossingShuffleMask(128, type.ScalarBits, newPermuteMask) &&
			!CanScaleShuffleElements(newPermuteMask, 2))
			return default;
		let newBlend = dag.GetVectorShuffle(type, loc, dag.GetBitcast(type, ops0[0]), dag.GetBitcast(type, ops1[0]), newBlendMask);
		return dag.GetVectorShuffle(type, loc, newBlend, dag.GetUndef(type), newPermuteMask);
	}

	/// TODO - move this to TLI like isBinOp?
	static bool IsUnaryOp(int32 opcode)
	{
		switch (opcode)
		{
		case ISD.CTLZ, ISD.CTTZ, ISD.CTPOP:
			return true;
		}
		return false;
	}

	/// Canonicalize SHUFFLE(UNARYOP(X)) -> UNARYOP(SHUFFLE(X)).
	/// Canonicalize SHUFFLE(BINOP(X,Y)) -> BINOP(SHUFFLE(X),SHUFFLE(Y)).
	static SDValue CanonicalizeShuffleWithOp(SDValue n, SelectionDAG dag, SDLoc loc)
	{
		let tli = dag.mTLI;
		let shuffleVT = n.Type;
		int32 opc = n.Opcode;
		bool IsMergeableWithShuffle(SDValue op, bool foldShuf = true) => SDPattern.IsBuildVectorAllOnes(op.mNode) ||
			SDPattern.IsBuildVectorAllZeros(op.mNode) || SDPattern.IsBuildVectorOfConstants(op.mNode) || SDPattern.IsBuildVectorOfConstantFPs(op.mNode) ||
			(GetTargetConstantFromNode(op.mNode as LoadSDNode) != null) || ((op.Opcode == opc) && op.mNode.HasOneUse) || ((op.Opcode == ISD.INSERT_SUBVECTOR) &&
			op.mNode.HasOneUse) || ((op.Opcode == ISD.CONCAT_VECTORS) && op.mNode.HasOneUse) || (foldShuf && IsTargetShuffle(op.Opcode) &&
			op.mNode.HasOneUse) || dag.IsSplatValue(op, false);
		bool IsSafeToMoveShuffle(SDValue op, int32 binOp) => IsLogicOp(binOp) || (op.ScalarBits <= shuffleVT.ScalarBits);
		switch (opc)
		{
		// Unary and Unary+Permute Shuffles.
		case X86ISD.PSHUFB:
			// Don't merge PSHUFB if it contains zero'd elements.
			let mask = scope List<int32>();
			let ops = scope List<SDValue>();
			if (!GetTargetShuffleMask(n, false, ops, mask))
				break;
			fallthrough;
		case X86ISD.VBROADCAST, X86ISD.MOVDDUP, X86ISD.PSHUFD, X86ISD.PSHUFHW, X86ISD.PSHUFLW, X86ISD.VPERMV, X86ISD.VPERMI, X86ISD.VPERMILPI:
			int srcIdx = (opc == X86ISD.VPERMV) ? 1 : 0;
			if ((n[srcIdx].Type == shuffleVT) && n.mNode.IsOnlyUserOf(n[srcIdx].mNode))
			{
				let n0 = SDPattern.PeekThroughOneUseBitcasts(n[srcIdx]);
				int32 srcOpcode = n0.Opcode;
				let opVT = n0.Type;
				if (tli.IsBinOp(srcOpcode) && IsSafeToMoveShuffle(n0, srcOpcode))
				{
					var op00 = SDPattern.PeekThroughOneUseBitcasts(n0[0]);
					var op01 = SDPattern.PeekThroughOneUseBitcasts(n0[1]);
					let foldShuf = (opc != X86ISD.VPERMI) && (opc != X86ISD.VPERMV);
					if (IsMergeableWithShuffle(op00, foldShuf) || IsMergeableWithShuffle(op01, foldShuf))
					{
						SDValue lhs = default;
						SDValue rhs = default;
						op00 = dag.GetBitcast(shuffleVT, op00);
						op01 = dag.GetBitcast(shuffleVT, op01);
						if (opc == X86ISD.VPERMV)
						{
							lhs = dag.GetNode(opc, loc, shuffleVT, n[0], op00);
							rhs = dag.GetNode(opc, loc, shuffleVT, n[0], op01);
						}
						else if (n.NumOperands == 2)
						{
							lhs = dag.GetNode(opc, loc, shuffleVT, op00, n[1]);
							rhs = dag.GetNode(opc, loc, shuffleVT, op01, n[1]);
						}
						else
						{
							lhs = dag.GetNode(opc, loc, shuffleVT, op00);
							rhs = dag.GetNode(opc, loc, shuffleVT, op01);
						}
						return dag.GetBitcast(shuffleVT, dag.GetNode(srcOpcode, loc, opVT, dag.GetBitcast(opVT, lhs), dag.GetBitcast(opVT, rhs)));
					}
				}
				if ((srcOpcode == ISD.SINT_TO_FP) && IsSafeToMoveShuffle(n0, srcOpcode) && (opVT.ScalarBits == n0[0].ScalarBits))
				{
					var res = dag.GetBitcast(shuffleVT, n0[0]);
					if (opc == X86ISD.VPERMV)
						res = dag.GetNode(opc, loc, shuffleVT, n[0], res);
					else if (n.NumOperands == 2)
						res = dag.GetNode(opc, loc, shuffleVT, res, n[1]);
					else
						res = dag.GetNode(opc, loc, shuffleVT, res);
					res = dag.GetBitcast(n0[0].Type, res);
					return dag.GetBitcast(shuffleVT, dag.GetNode(srcOpcode, loc, opVT, res));
				}
			}
		// Binary and Binary+Permute Shuffles.
		case X86ISD.INSERTPS:
			// Don't merge INSERTPS if it contains zero'd elements.
			int insertPSMask = (int)n.GetConstantOperand(2);
			int zeroMask = insertPSMask & 0xF;
			if (zeroMask != 0)
				break;
			fallthrough;
		case X86ISD.MOVSD, X86ISD.MOVSS, X86ISD.BLENDI, X86ISD.SHUFP, X86ISD.UNPCKH, X86ISD.UNPCKL:
			if (n.mNode.IsOnlyUserOf(n[0].mNode) && n.mNode.IsOnlyUserOf(n[1].mNode))
			{
				let n0 = SDPattern.PeekThroughOneUseBitcasts(n[0]);
				let n1 = SDPattern.PeekThroughOneUseBitcasts(n[1]);
				int32 srcOpcode = n0.Opcode;
				if (tli.IsBinOp(srcOpcode) && (n1.Opcode == srcOpcode) && (n0.Type == n1.Type) && IsSafeToMoveShuffle(n0, srcOpcode) &&
					IsSafeToMoveShuffle(n1, srcOpcode))
				{
					var op00 = SDPattern.PeekThroughOneUseBitcasts(n0[0]);
					var op10 = SDPattern.PeekThroughOneUseBitcasts(n1[0]);
					var op01 = SDPattern.PeekThroughOneUseBitcasts(n0[1]);
					var op11 = SDPattern.PeekThroughOneUseBitcasts(n1[1]);
					// Ensure the total number of shuffles doesn't increase by folding this
					// shuffle through to the source ops.
					if ((IsMergeableWithShuffle(op00) && IsMergeableWithShuffle(op10)) || (IsMergeableWithShuffle(op01) &&
						IsMergeableWithShuffle(op11)) || ((IsMergeableWithShuffle(op00) || IsMergeableWithShuffle(op10)) &&
						(IsMergeableWithShuffle(op01) || IsMergeableWithShuffle(op11))))
					{
						SDValue lhs = default;
						SDValue rhs = default;
						op00 = dag.GetBitcast(shuffleVT, op00);
						op10 = dag.GetBitcast(shuffleVT, op10);
						op01 = dag.GetBitcast(shuffleVT, op01);
						op11 = dag.GetBitcast(shuffleVT, op11);
						if (n.NumOperands == 3)
						{
							lhs = dag.GetNode(opc, loc, shuffleVT, op00, op10, n[2]);
							rhs = dag.GetNode(opc, loc, shuffleVT, op01, op11, n[2]);
						}
						else
						{
							lhs = dag.GetNode(opc, loc, shuffleVT, op00, op10);
							rhs = dag.GetNode(opc, loc, shuffleVT, op01, op11);
						}
						let opVT = n0.Type;
						return dag.GetBitcast(shuffleVT, dag.GetNode(srcOpcode, loc, opVT, dag.GetBitcast(opVT, lhs), dag.GetBitcast(opVT, rhs)));
					}
				}
				if (IsUnaryOp(srcOpcode) && (n1.Opcode == srcOpcode) && (n0.Type == n1.Type) && IsSafeToMoveShuffle(n0, srcOpcode) &&
					IsSafeToMoveShuffle(n1, srcOpcode))
				{
					var op00 = SDPattern.PeekThroughOneUseBitcasts(n0[0]);
					var op10 = SDPattern.PeekThroughOneUseBitcasts(n1[0]);
					SDValue res = default;
					op00 = dag.GetBitcast(shuffleVT, op00);
					op10 = dag.GetBitcast(shuffleVT, op10);
					if (n.NumOperands == 3)
						res = dag.GetNode(opc, loc, shuffleVT, op00, op10, n[2]);
					else
						res = dag.GetNode(opc, loc, shuffleVT, op00, op10);
					let opVT = n0.Type;
					return dag.GetBitcast(shuffleVT, dag.GetNode(srcOpcode, loc, opVT, dag.GetBitcast(opVT, res)));
				}
				// TODO: We can generalize this for other shuffles/conversions.
				if ((opc == X86ISD.UNPCKL) && (srcOpcode == X86ISD.CVTPH2PS) && (n1.Opcode == srcOpcode) && (n0.Type == n1.Type) && (n0[0].Type == n1[0].Type) &&
					(shuffleVT.ScalarBits == n0.ScalarBits) && IsSafeToMoveShuffle(n0, srcOpcode) && IsSafeToMoveShuffle(n1, srcOpcode))
				{
					let opSrcVT = n0[0].Type;
					let opDstVT = n0.Type;
					let res = dag.GetNode(opc, loc, opSrcVT, n0[0], n1[0]);
					return dag.GetBitcast(shuffleVT, dag.GetNode(srcOpcode, loc, opDstVT, res));
				}
			}
		}
		return default;
	}

	/// Attempt to fold vpermf128(op(),op()) -> op(vpermf128(),vpermf128()).
	static SDValue CanonicalizeLaneShuffleWithRepeatedOps(SDValue v, SelectionDAG dag, SDLoc loc)
	{
		let type = v.SimpleType;
		let src0 = SDPattern.PeekThroughBitcasts(v[0]);
		let src1 = SDPattern.PeekThroughBitcasts(v[1]);
		int32 srcOpc0 = src0.Opcode;
		int32 srcOpc1 = src1.Opcode;
		let srcVT0 = src0.Type;
		let srcVT1 = src1.Type;
		if (!src1.IsUndef && ((srcVT0 != srcVT1) || (srcOpc0 != srcOpc1)))
			return default;
		switch (srcOpc0)
		{
		case X86ISD.MOVDDUP:
			let lhs = src0[0];
			let rhs = src1.IsUndef ? src1 : src1[0];
			var res = dag.GetNode(X86ISD.VPERM2X128, loc, srcVT0, lhs, rhs, v[2]);
			res = dag.GetNode(srcOpc0, loc, srcVT0, res);
			return dag.GetBitcast(type, res);
		case X86ISD.VPERMILPI:
			if (srcVT0 == MVT.v4f64)
			{
				let mask = src0.GetConstantOperand(1);
				if ((mask & 0x3) != ((mask >> 2) & 0x3))
					break;
			}
			fallthrough;
		case X86ISD.VSHLI, X86ISD.VSRLI, X86ISD.VSRAI, X86ISD.PSHUFD:
			if (src1.IsUndef || (src0[1] == src1[1]))
			{
				let lhs = src0[0];
				let rhs = src1.IsUndef ? src1 : src1[0];
				var res = dag.GetNode(X86ISD.VPERM2X128, loc, srcVT0, lhs, rhs, v[2]);
				res = dag.GetNode(srcOpc0, loc, srcVT0, res, src0[1]);
				return dag.GetBitcast(type, res);
			}
		}
		return default;
	}

	/// Try to combine x86 target specific shuffles.
	static SDValue CombineTargetShuffle(SDValue n, SDLoc loc, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let type = n.SimpleType;
		let numElts = type.Count;
		let mask = scope List<int32>();
		int32 opcode = n.Opcode;
		let tli = dag.mTLI;
		let r = CombineCommutableSHUFP(n, type, loc, dag);
		if (r.IsValid)
			return r;
		// Handle specific target shuffles.
		switch (opcode)
		{
		case X86ISD.MOVDDUP:
			var src = n[0];
			// Turn a 128-bit MOVDDUP of a full vector load into movddup+vzload.
			if ((type == MVT.v2f64) && src.HasOneUse && SDPattern.IsNormalLoad(src.mNode))
			{
				let ln = (LoadSDNode)src.mNode;
				let vzLoad = NarrowLoadToVZLoad(ln, MVT.f64, MVT.v2f64, dag);
				if (vzLoad.IsValid)
				{
					let movddup = dag.GetNode(X86ISD.MOVDDUP, loc, MVT.v2f64, vzLoad);
					dci.CombineTo(n.mNode, movddup);
					dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), vzLoad.GetValue(1));
					dci.RecursivelyDeleteUnusedNodes(ln);
					return n;
					// Return N so it doesn't get rechecked!
				}
			}
			return default;
		case X86ISD.VBROADCAST:
			var src = n[0];
			let bc = SDPattern.PeekThroughBitcasts(src);
			let srcVT = src.Type;
			let bcvt = bc.Type;
			// If broadcasting from another shuffle, attempt to simplify it.
			// TODO - we really need a general SimplifyDemandedVectorElts mechanism.
			if (IsTargetShuffle(bc.Opcode) && ((type.ScalarBits % bcvt.ScalarBits) == 0))
			{
				int scale = type.ScalarBits / bcvt.ScalarBits;
				let demandedMask = scope List<int32>()..Resize(bcvt.Count, cSentinelUndef);
				for (int i = 0; i != scale; ++i)
					demandedMask[i] = (int32)(i);
				let res = CombineX86ShufflesRecursively(SDValue[?](bc), 0, bc.Opcode, bc.SimpleType, demandedMask, Span<SDNode>(), 0, cMaxShuffleCombineDepth, true,
					true, false, dag, loc, subtarget);
				if (res.IsValid)
					return dag.GetNode(X86ISD.VBROADCAST, loc, type, dag.GetBitcast(srcVT, res));
			}
			// broadcast(bitcast(src)) -> bitcast(broadcast(src))
			// 32-bit targets have to bitcast i64 to f64, so better to bitcast upward.
			if ((src.Opcode == ISD.BITCAST) && (srcVT.ScalarBits == bcvt.ScalarBits) && tli.IsTypeLegal(bcvt) &&
				bcvt.Scalar.GetType(dag.mContext).IsValidVectorElement)
			{
				let newVT = EVT.Vector(bcvt.Scalar, type.Count);
				return dag.GetBitcast(type, dag.GetNode(X86ISD.VBROADCAST, loc, newVT, bc));
			}
			// vbroadcast(bitcast(vbroadcast(src))) -> bitcast(vbroadcast(src))
			// If we're re-broadcasting a smaller type then broadcast with that type and
			// bitcast.
			// TODO: Do this for any splat?
			if ((src.Opcode == ISD.BITCAST) && ((bc.Opcode == X86ISD.VBROADCAST) || (bc.Opcode == X86ISD.VBROADCAST_LOAD)) &&
				((type.ScalarBits % bcvt.ScalarBits) == 0) && ((type.Bits % bcvt.Bits) == 0))
			{
				let newVT = MVT.Vector(bcvt.Simple.Scalar, type.Bits / bcvt.ScalarBits);
				return dag.GetBitcast(type, dag.GetNode(X86ISD.VBROADCAST, loc, newVT, bc));
			}
			// Reduce broadcast source vector to lowest 128-bits.
			if (srcVT.Bits > 128)
				return dag.GetNode(X86ISD.VBROADCAST, loc, type, Extract128BitVector(src, 0, dag, loc));
			// broadcast(scalar_to_vector(x)) -> broadcast(x).
			if ((src.Opcode == ISD.SCALAR_TO_VECTOR) && (src.Type.Scalar == src[0].Type))
				return dag.GetNode(X86ISD.VBROADCAST, loc, type, src[0]);
			// broadcast(extract_vector_elt(x, 0)) -> broadcast(x).
			if ((src.Opcode == ISD.EXTRACT_VECTOR_ELT) && SDPattern.IsNullConstant(src[1]) && (src.Type == src[0].Type.Scalar) && tli.IsTypeLegal(src[0].Type))
				return dag.GetNode(X86ISD.VBROADCAST, loc, type, src[0]);
			// Share broadcast with the longest vector and extract low subvector (free).
			// Ensure the same SDValue from the SDNode use is being used.
			for (let user in src.mNode.Users)
			{
				if ((user != n.mNode) && (user.mOpcode == X86ISD.VBROADCAST) && (src == user[0]) && (user.GetType(0).Bits > type.Bits))
					return ExtractSubVector(SDValue(user, 0), 0, dag, loc, type.Bits);
			}
			// vbroadcast(scalarload X) -> vbroadcast_load X
			// For float loads, extract other uses of the scalar from the broadcast.
			if (!srcVT.IsVector && (src.HasOneUse || type.IsFloatingPoint) && SDPattern.IsNormalLoad(src.mNode))
			{
				let ln = (LoadSDNode)src.mNode;
				let tys = dag.GetVTList(type, MVT.Other);
				SDValue[?] ops = .(ln.Chain, ln.BasePtr);
				let bcastLd = dag.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, tys, ops, ln.mMemoryVT, ln.mMMO);
				// If the load value is used only by N, replace it via CombineTo N.
				let noReplaceExtract = src.HasOneUse;
				dci.CombineTo(n.mNode, bcastLd);
				if (noReplaceExtract)
				{
					dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), bcastLd.GetValue(1));
					dci.RecursivelyDeleteUnusedNodes(ln);
				}
				else
				{
					let scl = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, srcVT, bcastLd, dag.GetVectorIdxConstant(0, loc));
					dci.CombineTo(ln, scl, bcastLd.GetValue(1));
				}
				return n;
				// Return N so it doesn't get rechecked!
			}
			// Due to isTypeDesirableForOp, we won't always shrink a load truncated to
			// i16. So shrink it ourselves if we can make a broadcast_load.
			if ((srcVT == MVT.i16) && (src.Opcode == ISD.TRUNCATE) && src.HasOneUse && src[0].HasOneUse)
			{
				var truncIn = src[0];
				// If this is a truncate of a non extending load we can just narrow it to
				// use a broadcast_load.
				if (SDPattern.IsNormalLoad(truncIn.mNode))
				{
					let ln = (LoadSDNode)truncIn.mNode;
					// Unless its volatile or atomic.
					if (ln.IsSimple)
					{
						let tys = dag.GetVTList(type, MVT.Other);
						SDValue[?] ops = .(ln.Chain, ln.BasePtr);
						let bcastLd = dag.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, tys, ops, MVT.i16, ln.PointerInfo, ln.BaseAlign, ln.mMMO.mFlags);
						dci.CombineTo(n.mNode, bcastLd);
						dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), bcastLd.GetValue(1));
						dci.RecursivelyDeleteUnusedNodes(src.mNode);
						return n;
						// Return N so it doesn't get rechecked!
					}
				}
				// If this is a truncate of an i16 extload, we can directly replace it.
				if (SDPattern.IsUnindexedLoad(src[0].mNode) && SDPattern.IsExtLoad(src[0].mNode))
				{
					let ln = (LoadSDNode)src[0].mNode;
					if (ln.mMemoryVT.Bits == 16)
					{
						let tys = dag.GetVTList(type, MVT.Other);
						SDValue[?] ops = .(ln.Chain, ln.BasePtr);
						let bcastLd = dag.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, tys, ops, ln.mMemoryVT, ln.mMMO);
						dci.CombineTo(n.mNode, bcastLd);
						dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), bcastLd.GetValue(1));
						dci.RecursivelyDeleteUnusedNodes(src.mNode);
						return n;
						// Return N so it doesn't get rechecked!
					}
				}
				// If this is a truncate of load that has been shifted right, we can
				// offset the pointer and use a narrower load.
				if ((truncIn.Opcode == ISD.SRL) && truncIn[0].HasOneUse && (truncIn[1].mNode is ConstantSDNode) && SDPattern.IsNormalLoad(truncIn[0].mNode))
				{
					let ln = (LoadSDNode)truncIn[0].mNode;
					int shiftAmt = (int)truncIn.GetConstantOperand(1);
					// Make sure the shift amount and the load size are divisible by 16.
					// Don't do this if the load is volatile or atomic.
					if (((shiftAmt % 16) == 0) && ((truncIn.Bits % 16) == 0) && ln.IsSimple)
					{
						int offset = shiftAmt / 8;
						let tys = dag.GetVTList(type, MVT.Other);
						let ptr = dag.GetMemBasePlusOffset(ln.BasePtr, (uint64)offset, loc);
						SDValue[?] ops = .(ln.Chain, ptr);
						let bcastLd = dag.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, tys, ops, MVT.i16, ln.PointerInfo.WithOffset(offset), ln.BaseAlign, ln.mMMO.mFlags);
						dci.CombineTo(n.mNode, bcastLd);
						dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), bcastLd.GetValue(1));
						dci.RecursivelyDeleteUnusedNodes(src.mNode);
						return n;
						// Return N so it doesn't get rechecked!
					}
				}
			}
			// vbroadcast(vzload X) -> vbroadcast_load X
			if ((src.Opcode == X86ISD.VZEXT_LOAD) && src.HasOneUse)
			{
				let ln = (MemIntrinsicSDNode)src.mNode;
				if (ln.mMemoryVT.Bits == type.ScalarBits)
				{
					let tys = dag.GetVTList(type, MVT.Other);
					SDValue[?] ops = .(ln.Chain, ln.BasePtr);
					let bcastLd = dag.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, tys, ops, ln.mMemoryVT, ln.mMMO);
					dci.CombineTo(n.mNode, bcastLd);
					dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), bcastLd.GetValue(1));
					dci.RecursivelyDeleteUnusedNodes(ln);
					return n;
					// Return N so it doesn't get rechecked!
				}
			}
			// vbroadcast(vector load X) -> vbroadcast_load
			if (src.HasOneUse && SDPattern.IsNormalLoad(src.mNode))
			{
				let ln = (LoadSDNode)src.mNode;
				// Unless the load is volatile or atomic.
				if (ln.IsSimple)
				{
					let tys = dag.GetVTList(type, MVT.Other);
					SDValue[?] ops = .(ln.Chain, ln.BasePtr);
					let bcastLd = dag.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, tys, ops, srcVT.Scalar, ln.PointerInfo, ln.BaseAlign, ln.mMMO.mFlags);
					dci.CombineTo(n.mNode, bcastLd);
					dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), bcastLd.GetValue(1));
					dci.RecursivelyDeleteUnusedNodes(ln);
					return n;
					// Return N so it doesn't get rechecked!
				}
			}
			return default;
		case X86ISD.VZEXT_MOVL:
			var n0 = n[0];
			// Fold (vzmovl (shift x, y)) -> (shift (vzmovl x), y)
			// Zeroing out the upper elements means we're just shifting a zero value.
			// TODO: Try harder to move vzmovl upward towards SCALAR_TO_VECTOR nodes.
			// TODO: Move this to canonicalizeShuffleWithOp once we add zero handling.
			if ((n0.Opcode == X86ISD.VSHL) || (n0.Opcode == X86ISD.VSHLI) || (n0.Opcode == X86ISD.VSRL) || (n0.Opcode == X86ISD.VSRLI) ||
				(n0.Opcode == X86ISD.VSRA) || (n0.Opcode == X86ISD.VSRAI))
			{
				if (n0.HasOneUse)
					return dag.GetNode(n0.Opcode, loc, type, dag.GetNode(X86ISD.VZEXT_MOVL, loc, type, n0[0]), n0[1]);
			}
			// If this a vzmovl of a full vector load, replace it with a vzload, unless
			// the load is volatile.
			if (n0.HasOneUse && SDPattern.IsNormalLoad(n0.mNode))
			{
				let ln = (LoadSDNode)n0.mNode;
				let vzLoad = NarrowLoadToVZLoad(ln, type.Scalar, type, dag);
				if (vzLoad.IsValid)
				{
					dci.CombineTo(n.mNode, vzLoad);
					dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), vzLoad.GetValue(1));
					dci.RecursivelyDeleteUnusedNodes(ln);
					return n;
				}
			}
			// If this a VZEXT_MOVL of a VBROADCAST_LOAD, we don't need the broadcast
			// and can just use a VZEXT_LOAD.
			// FIXME: Is there some way to do this with SimplifyDemandedVectorElts?
			if (n0.HasOneUse && (n0.Opcode == X86ISD.VBROADCAST_LOAD))
			{
				let ln = (MemSDNode)n0.mNode;
				if (type.ScalarBits == ln.mMemoryVT.Bits)
				{
					let tys = dag.GetVTList(type, MVT.Other);
					SDValue[?] ops = .(ln.Chain, ln.BasePtr);
					let vzLoad = dag.GetMemIntrinsicNode(X86ISD.VZEXT_LOAD, loc, tys, ops, ln.mMemoryVT, ln.mMMO);
					dci.CombineTo(n.mNode, vzLoad);
					dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), vzLoad.GetValue(1));
					dci.RecursivelyDeleteUnusedNodes(ln);
					return n;
				}
			}
			// Turn (v2i64 (vzext_movl (scalar_to_vector (i64 X)))) into
			// (v2i64 (bitcast (v4i32 (vzext_movl (scalar_to_vector (i32 (trunc X)))))))
			// if the upper bits of the i64 are zero.
			if (n0.HasOneUse && (n0.Opcode == ISD.SCALAR_TO_VECTOR) && n0[0].HasOneUse && (n0[0].Type == MVT.i64))
			{
				let inValue = n0[0];
				let mask = APInt.HighBitsSet(64, 32);
				if (dag.MaskedValueIsZero(inValue, mask))
				{
					let trunc = dag.GetNode(ISD.TRUNCATE, loc, MVT.i32, inValue);
					let vecVT = MVT.Vector(MVT.i32, numElts * 2);
					let sclVec = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, trunc);
					let movl = dag.GetNode(X86ISD.VZEXT_MOVL, loc, vecVT, sclVec);
					return dag.GetBitcast(type, movl);
				}
			}
			// Load a scalar integer constant directly to XMM instead of transferring an
			// immediate value from GPR.
			// vzext_movl (scalar_to_vector C) --> load [C,0...]
			if (n0.Opcode == ISD.SCALAR_TO_VECTOR)
			{
				if (let c = n0[0].mNode as ConstantSDNode)
				{
					// Create a vector constant - scalar constant followed by zeros.
					let scalarVT = n0[0].Type;
					let scalarTy = scalarVT.GetType(dag.mContext);
					let zero = Constant.NullValue(scalarTy);
					let constantVec = scope List<Constant>()..Resize(numElts, zero);
					constantVec[0] = c.mValue;
					// Load the vector constant from constant pool.
					let pvt = tli.GetPointerTy(dag.mDataLayout);
					var cp = dag.GetConstantPool(ConstantAggregate.Get((Span<Constant>)constantVec), pvt);
					let mpi = MachinePointerInfo.ConstantPool(dag.mMF);
					let alignment = ((ConstantPoolSDNode)cp.mNode).mAlign;
					return dag.GetLoad(type, loc, dag.EntryNode, cp, mpi, alignment, .Load);
				}
			}
			// Pull subvector inserts into undef through VZEXT_MOVL by making it an
			// insert into a zero vector. This helps get VZEXT_MOVL closer to
			// scalar_to_vectors where 256/512 are canonicalized to an insert and a
			// 128-bit scalar_to_vector. This reduces the number of isel patterns.
			if (!dci.IsBeforeLegalizeOps && n0.HasOneUse)
			{
				let v = SDPattern.PeekThroughOneUseBitcasts(n0);
				if ((v.Opcode == ISD.INSERT_SUBVECTOR) && v[0].IsUndef && SDPattern.IsNullConstant(v[2]))
				{
					var inValue = v[1];
					let subVT = MVT.Vector(type.Scalar, inValue.Bits / type.ScalarBits);
					inValue = dag.GetBitcast(subVT, inValue);
					let movl = dag.GetNode(X86ISD.VZEXT_MOVL, loc, subVT, inValue);
					return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, type, GetZeroVector(type, subtarget, dag, loc), movl, v[2]);
				}
			}
			return default;
		case X86ISD.BLENDI:
			let n0 = n[0];
			let n1 = n[1];
			int eltBits = type.ScalarBits;
			if ((n0.Opcode == ISD.BITCAST) && (n1.Opcode == ISD.BITCAST))
			{
				// blend(bitcast(x),bitcast(y)) -> bitcast(blend(x,y)) to narrower types.
				// TODO: Handle MVT::v16i16 repeated blend mask.
				if (n0[0].Type == n1[0].Type)
				{
					let srcVT = n0[0].SimpleType;
					int srcBits = srcVT.ScalarBits;
					if (((eltBits % srcBits) == 0) && (srcBits >= 32))
					{
						let newSize = srcVT.Count;
						let blendMask = GetBLENDIBlendMask(n);
						let newBlendMask = APInt.ScaleBitMask(blendMask, newSize);
						return dag.GetBitcast(type, dag.GetNode(X86ISD.BLENDI, loc, srcVT, n0[0], n1[0], dag.GetTargetConstant(newBlendMask.ZExtValue, loc, MVT.i8)));
					}
				}
				// Share PSHUFB masks:
				// blend(pshufb(x,m1),pshufb(y,m2))
				// --> m3 = blend(m1,m2)
				//     blend(pshufb(x,m3),pshufb(y,m3))
				if (n0.HasOneUse && n1.HasOneUse)
				{
					let mask = scope List<int32>();
					let byteMask = scope List<int32>();
					let ops = scope List<SDValue>();
					let lhs = SDPattern.PeekThroughOneUseBitcasts(n0);
					let rhs = SDPattern.PeekThroughOneUseBitcasts(n1);
					if ((lhs.Opcode == X86ISD.PSHUFB) && (rhs.Opcode == X86ISD.PSHUFB) && (lhs[1] != rhs[1]) && lhs[1].HasOneUse && rhs[1].HasOneUse &&
						GetTargetShuffleMask(n, false, ops, mask))
					{
						let shufVT = lhs.SimpleType;
						let maskLHS = lhs[1];
						let maskRHS = rhs[1];
						VectorUtils.NarrowShuffleMaskElts(eltBits / 8, mask, byteMask);
						let newMask = CombineX86ShufflesConstants(shufVT, SDValue[?](maskLHS, maskRHS), byteMask, SDNode[?](lhs.mNode, rhs.mNode), dag, loc, subtarget);
						if (newMask.IsValid)
						{
							let newLHS = dag.GetNode(X86ISD.PSHUFB, loc, shufVT, lhs[0], newMask);
							let newRHS = dag.GetNode(X86ISD.PSHUFB, loc, shufVT, rhs[0], newMask);
							return dag.GetNode(X86ISD.BLENDI, loc, type, dag.GetBitcast(type, newLHS), dag.GetBitcast(type, newRHS), n[2]);
						}
					}
				}
			}
			return default;
		case X86ISD.SHUFP:
			// Fold shufps(shuffle(x),shuffle(y)) -> shufps(x,y).
			// This is a more relaxed shuffle combiner that can ignore oneuse limits.
			// TODO: Support types other than v4f32.
			if (type == MVT.v4f32)
			{
				var updated = false;
				let mask = scope List<int32>();
				let ops = scope List<SDValue>();
				if (GetTargetShuffleMask(n, false, ops, mask) && (ops.Count == 2))
				{
					for (int i = 0; i != 2; ++i)
					{
						let subOps = scope List<SDValue>();
						let subMask = scope List<int32>();
						let subScaledMask = scope List<int32>();
						let sub = SDPattern.PeekThroughBitcasts(ops[i]);
						// TODO: Scaling might be easier if we specify the demanded elts.
						if (GetTargetShuffleInputs(sub, subOps, subMask, dag, 0, false) && ScaleShuffleElements(subMask, 4, subScaledMask) && (subOps.Count == 1) &&
							IsUndefOrInRange(subScaledMask, 0, 4))
						{
							int ofs = i * 2;
							mask[ofs + 0] = (int32)(subScaledMask[(mask[ofs + 0] % 4)] + (i * 4));
							mask[ofs + 1] = (int32)(subScaledMask[(mask[ofs + 1] % 4)] + (i * 4));
							ops[i] = dag.GetBitcast(type, subOps[0]);
							updated = true;
						}
					}
				}
				if (updated)
				{
					for (var m in ref mask)
						m %= 4;
					ops.Add(GetV4X86ShuffleImm8ForMask(mask, loc, dag));
					return dag.GetNode(X86ISD.SHUFP, loc, type, ops);
				}
			}
			return default;
		case X86ISD.VPERMI:
			// vpermi(bitcast(x)) -> bitcast(vpermi(x)) for same number of elements.
			// TODO: Remove when we have preferred domains in combineX86ShuffleChain.
			let n0 = n[0];
			let n1 = n[1];
			int eltSizeInBits = type.ScalarBits;
			if ((n0.Opcode == ISD.BITCAST) && (n0[0].ScalarBits == eltSizeInBits))
			{
				let src = n0[0];
				let srcVT = src.Type;
				let res = dag.GetNode(X86ISD.VPERMI, loc, srcVT, src, n1);
				return dag.GetBitcast(type, res);
			}
			return default;
		case X86ISD.SHUF128:
			// If we're permuting the upper 256-bits subvectors of a concatenation, then
			// see if we can peek through and access the subvector directly.
			if (type.Is512BitVector)
			{
				// 512-bit mask uses 4 x i2 indices - if the msb is always set then only
				// the upper subvector is used.
				let lhs = SDPattern.PeekThroughBitcasts(n.mNode[0]);
				let rhs = SDPattern.PeekThroughBitcasts(n.mNode[1]);
				var mask = n.mNode.GetConstantOperand(2);
				let lhsOps = scope List<SDValue>();
				let rhsOps = scope List<SDValue>();
				SDValue newLHS = default;
				SDValue newRHS = default;
				if (((mask & 0x0A) == 0x0A) && CollectConcatOps(lhs.mNode, lhsOps, dag) && (lhsOps.Count == 2))
				{
					newLHS = WidenSubVector(lhsOps[1], false, subtarget, dag, loc, 512);
					mask &= ~(uint64)0x0A;
				}
				if (((mask & 0xA0) == 0xA0) && CollectConcatOps(rhs.mNode, rhsOps, dag) && (rhsOps.Count == 2))
				{
					newRHS = WidenSubVector(rhsOps[1], false, subtarget, dag, loc, 512);
					mask &= ~(uint64)0xA0;
				}
				if (newLHS.IsValid || newRHS.IsValid)
				{
					return dag.GetNode(X86ISD.SHUF128, loc, type, dag.GetBitcast(type, newLHS.IsValid ? newLHS : lhs), dag.GetBitcast(type, newRHS.IsValid ?
						newRHS : rhs), dag.GetTargetConstant(mask, loc, MVT.i8));
				}
			}
			return default;
		case X86ISD.VPERM2X128:
			var lhs = n.mNode[0];
			let rhs = n.mNode[1];
			int imm = (int32)(n.GetConstantOperand(2) & 255);
			// Canonicalize unary/repeated operands to LHS.
			if (lhs.IsUndef && !rhs.IsUndef)
				return dag.GetNode(X86ISD.VPERM2X128, loc, type, rhs, lhs, dag.GetTargetConstant((uint64)(imm ^ 0x22), loc, MVT.i8));
			if (lhs == rhs)
				return dag.GetNode(X86ISD.VPERM2X128, loc, type, lhs, dag.GetUndef(type), dag.GetTargetConstant((uint64)(imm & ~0x22), loc, MVT.i8));
			// Fold vperm2x128(bitcast(x),bitcast(y),c) -> bitcast(vperm2x128(x,y,c)).
			if ((lhs.Opcode == ISD.BITCAST) && ((rhs.Opcode == ISD.BITCAST) || rhs.IsUndef))
			{
				let srcVT = lhs[0].Type;
				if (rhs.IsUndef || (srcVT == rhs[0].Type))
					return dag.GetBitcast(type, dag.GetNode(X86ISD.VPERM2X128, loc, srcVT, dag.GetBitcast(srcVT, lhs), dag.GetBitcast(srcVT, rhs), n.mNode[2]));
			}
			// Fold vperm2x128(op(),op()) -> op(vperm2x128(),vperm2x128()).
			let res = CanonicalizeLaneShuffleWithRepeatedOps(n, dag, loc);
			if (res.IsValid)
				return res;
			// Fold vperm2x128 subvector shuffle with an inner concat pattern.
			// vperm2x128(concat(X,Y),concat(Z,W)) --> concat X,Y etc.
			SDValue FindSubVector128(int idx)
			{
				if (idx > 3)
					return default;
				let src = SDPattern.PeekThroughBitcasts(n[(idx < 2) ? 0 : 1]);
				let subOps = scope List<SDValue>();
				if (CollectConcatOps(src.mNode, subOps, dag) && (subOps.Count == 2))
					return subOps[idx & 1];
				let numElts = src.Type.Count;
				if (((idx & 1) == 1) && (src.Opcode == ISD.INSERT_SUBVECTOR) && (src[1].Bits == 128) && (src.GetConstantOperandAPInt(2) == ((uint64)(numElts / 2))))
					return src[1];
				return default;
			}
			var subLo = FindSubVector128(imm & 0x0F);
			if (subLo.IsValid)
			{
				var subHi = FindSubVector128((imm & 0xF0) >> 4);
				if (subHi.IsValid)
				{
					let subVT = type.HalfCount;
					subLo = dag.GetBitcast(subVT, subLo);
					subHi = dag.GetBitcast(subVT, subHi);
					return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, subLo, subHi);
				}
			}
			// Attempt to match VBROADCAST*128 subvector broadcast load.
			if (rhs.IsUndef)
			{
				let mask = scope List<int32>();
				X86ShuffleDecode.DecodeVPERM2X128Mask(4, imm, mask);
				if (IsUndefOrInRange(mask, 0, 4))
				{
					let splatLo = IsShuffleEquivalent(mask, int32[?](0, 1, 0, 1), lhs);
					let splatHi = IsShuffleEquivalent(mask, int32[?](2, 3, 2, 3), lhs);
					if ((splatLo || splatHi) && !subtarget.HasAVX512 && X86ISelHelpers.MayFoldLoad(lhs, subtarget, true))
					{
						let memVT = type.HalfCount;
						int ofs = splatLo ? 0 : EVT(memVT).StoreSize;
						return GetBROADCASTLOAD(X86ISD.SUBV_BROADCAST_LOAD, loc, type, memVT, (LoadSDNode)lhs.mNode, ofs, dag);
					}
				}
			}
			return default;
		case X86ISD.PSHUFD, X86ISD.PSHUFLW, X86ISD.PSHUFHW:
			let n0 = n[0];
			let n1 = n[1];
			if (n0.mNode.HasOneUse)
			{
				let v = SDPattern.PeekThroughOneUseBitcasts(n0);
				switch (v.Opcode)
				{
				case X86ISD.VSHL, X86ISD.VSRL, X86ISD.VSRA, X86ISD.VSHLI, X86ISD.VSRLI, X86ISD.VSRAI, X86ISD.VROTLI, X86ISD.VROTRI:
					let innerVT = v.SimpleType;
					if (innerVT.ScalarBits <= type.ScalarBits)
					{
						var res = dag.GetNode(opcode, loc, type, dag.GetBitcast(type, v[0]), n1);
						res = dag.GetBitcast(innerVT, res);
						res = dag.GetNode(v.Opcode, loc, innerVT, res, v[1]);
						return dag.GetBitcast(type, res);
					}
				}
			}
			GetPSHUFShuffleMask(n, mask..Clear());
		case X86ISD.MOVSD, X86ISD.MOVSH, X86ISD.MOVSS:
			let n0 = n[0];
			let n1 = n[1];
			// Canonicalize scalar FPOps:
			// MOVS*(N0, OP(N0, N1)) --> MOVS*(N0, SCALAR_TO_VECTOR(OP(N0[0], N1[0])))
			// If commutable, allow OP(N1[0], N0[0]).
			int32 opcode1 = n1.Opcode;
			if ((opcode1 == ISD.FADD) || (opcode1 == ISD.FMUL) || (opcode1 == ISD.FSUB) || (opcode1 == ISD.FDIV))
			{
				var n10 = n1[0];
				var n11 = n1[1];
				if ((n10 == n0) || ((n11 == n0) && ((opcode1 == ISD.FADD) || (opcode1 == ISD.FMUL))))
				{
					if (n10 != n0)
						Swap!(ref n10, ref n11);
					let svt = type.Scalar;
					let zeroIdx = dag.GetVectorIdxConstant(0, loc);
					n10 = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, svt, n10, zeroIdx);
					n11 = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, svt, n11, zeroIdx);
					let scl = dag.GetNode(opcode1, loc, svt, n10, n11);
					let sclVec = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, scl);
					return dag.GetNode(opcode, loc, type, n0, sclVec);
				}
			}
			return default;
		case X86ISD.INSERTPS:
			var op0 = n[0];
			var op1 = n[1];
			int insertPSMask = (int)n.GetConstantOperand(2);
			int srcIdx = (insertPSMask >> 6) & 0x3;
			int dstIdx = (insertPSMask >> 4) & 0x3;
			int zeroMask = insertPSMask & 0xF;
			// If we zero out all elements from Op0 then we don't need to reference it.
			if (((zeroMask | (1 << dstIdx)) == 0xF) && !op0.IsUndef)
				return dag.GetNode(X86ISD.INSERTPS, loc, type, dag.GetUndef(type), op1, dag.GetTargetConstant((uint64)insertPSMask, loc, MVT.i8));
			// If we zero out the element from Op1 then we don't need to reference it.
			if (((zeroMask & (1 << dstIdx)) != 0) && !op1.IsUndef)
				return dag.GetNode(X86ISD.INSERTPS, loc, type, op0, dag.GetUndef(type), dag.GetTargetConstant((uint64)insertPSMask, loc, MVT.i8));
			// Attempt to merge insertps Op1 with an inner target shuffle node.
			let targetMask1 = scope List<int32>();
			let ops1 = scope List<SDValue>();
			APInt knownUndef1 = default;
			APInt knownZero1 = default;
			if (GetTargetShuffleAndZeroables(op1, targetMask1, ops1, ref knownUndef1, ref knownZero1))
			{
				if (knownUndef1[srcIdx] || knownZero1[srcIdx])
				{
					// Zero/UNDEF insertion - zero out element and remove dependency.
					insertPSMask |= 1 << dstIdx;
					return dag.GetNode(X86ISD.INSERTPS, loc, type, op0, dag.GetUndef(type), dag.GetTargetConstant((uint64)insertPSMask, loc, MVT.i8));
				}
				// Update insertps mask srcidx and reference the source input directly.
				let m = targetMask1[srcIdx];
				insertPSMask = (insertPSMask & 0x3f) | ((m & 0x3) << 6);
				op1 = ops1[(m < 4) ? 0 : 1];
				return dag.GetNode(X86ISD.INSERTPS, loc, type, op0, op1, dag.GetTargetConstant((uint64)insertPSMask, loc, MVT.i8));
			}
			// Attempt to merge insertps Op0 with an inner target shuffle node.
			let targetMask0 = scope List<int32>();
			let ops0 = scope List<SDValue>();
			APInt knownUndef0 = default;
			APInt knownZero0 = default;
			if (GetTargetShuffleAndZeroables(op0, targetMask0, ops0, ref knownUndef0, ref knownZero0))
			{
				var updated = false;
				var useInput00 = false;
				var useInput01 = false;
				for (int i = 0; i != 4; ++i)
				{
					if (((insertPSMask & (1 << i)) != 0) || (i == dstIdx))
					{
						// No change if element is already zero or the inserted element.
						continue;
					}
					if (knownUndef0[i] || knownZero0[i])
					{
						// If the target mask is undef/zero then we must zero the element.
						insertPSMask |= 1 << i;
						updated = true;
						continue;
					}
					// The input vector element must be inline.
					let m = targetMask0[i];
					if ((m != i) && (m != (i + 4)))
						return default;
					// Determine which inputs of the target shuffle we're using.
					useInput00 |= (0 <= m) && (m < 4);
					useInput01 |= 4 <= m;
				}
				// If we're not using both inputs of the target shuffle then use the
				// referenced input directly.
				if (useInput00 && !useInput01)
				{
					updated = true;
					op0 = ops0[0];
				}
				else if (!useInput00 && useInput01)
				{
					updated = true;
					op0 = ops0[1];
				}
				if (updated)
					return dag.GetNode(X86ISD.INSERTPS, loc, type, op0, op1, dag.GetTargetConstant((uint64)insertPSMask, loc, MVT.i8));
			}
			// If we're inserting an element from a vbroadcast load, fold the
			// load into the X86insertps instruction. We need to convert the scalar
			// load to a vector and clear the source lane of the INSERTPS control.
			if ((op1.Opcode == X86ISD.VBROADCAST_LOAD) && op1.HasOneUse)
			{
				let memIntr = (MemIntrinsicSDNode)op1.mNode;
				if (memIntr.mMemoryVT.ScalarBits == 32)
				{
					let load = dag.GetLoad(MVT.f32, loc, memIntr.Chain, memIntr.BasePtr, memIntr.mMMO);
					let insert = dag.GetNode(X86ISD.INSERTPS, loc, type, op0, dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, load),
						dag.GetTargetConstant((uint64)(insertPSMask & 0x3f), loc, MVT.i8));
					dag.ReplaceAllUsesOfValueWith(SDValue(memIntr, 1), load.GetValue(1));
					return insert;
				}
			}
			return default;
		case X86ISD.VPERMV:
			// Combine VPERMV to VPERMV3 if the source operand can be freely split.
			let mask = scope List<int32>();
			let srcOps = scope List<SDValue>();
			let subOps = scope List<SDValue>();
			let src = SDPattern.PeekThroughBitcasts(n[1]);
			if ((subtarget.HasVLX || type.Is512BitVector) && GetTargetShuffleMask(n, false, srcOps, mask) && CollectConcatOps(src.mNode, subOps, dag))
			{
				// Bail if we were permuting a widened vector.
				if (subOps[1].IsUndef && ((subOps.Count == 2) || (subOps[2].IsUndef && subOps[3].IsUndef)))
					return default;
				// Bail if any subops would have folded into the concat.
				if (AnyOf(subOps, scope => IsShuffleFoldableLoad))
					return default;
				// Concat 4x128 back to 2x256.
				if (subOps.Count == 4)
				{
					subOps[0] = ConcatSubVectors(subOps[0], subOps[1], dag, loc);
					subOps[1] = ConcatSubVectors(subOps[2], subOps[3], dag, loc);
				}
				// Convert mask to 2 operand shuffle.
				int halfElts = numElts / 2;
				for (var m in ref mask)
					m += (int32)((m >= halfElts) ? halfElts : 0);
				let lo = WidenSubVector(subOps[0], false, subtarget, dag, loc, type.Bits);
				let hi = WidenSubVector(subOps[1], false, subtarget, dag, loc, type.Bits);
				return LowerShuffleWithPERMV(loc, type, mask, dag.GetBitcast(type, lo), dag.GetBitcast(type, hi), subtarget, dag);
			}
			return default;
		case X86ISD.VPERMV3:
			let wideVT = type.DoubleCount;
			let canConcat = type.Is128BitVector || (type.Is256BitVector && subtarget.UseAVX512Regs);
			let srcOps = scope List<SDValue>();
			let mask = scope List<int32>();
			if (GetTargetShuffleMask(n, false, srcOps, mask))
			{
				let v1 = SDPattern.PeekThroughBitcasts(n[0]);
				let v2 = SDPattern.PeekThroughBitcasts(n[2]);
				// Canonicalize to VPERMV if both sources are the same.
				if (v1 == v2)
				{
					for (var m in ref mask)
						m = (int32)((m < 0) ? m : (m & (numElts - 1)));
					return LowerShuffleWithPERMV(loc, type, mask, n[0], dag.GetUndef(type), subtarget, dag);
				}
				// If sources are half width, then concat and use VPERMV with adjusted
				// mask.
				SDValue[2] ops = ?;
				let halfVT = type.HalfCount;
				if (SDMatch(v1, m_InsertSubvector(m_Undef(), m_Value(ref ops[0]), m_Zero())) &&
					SDMatch(v2, m_InsertSubvector(m_Undef(), m_Value(ref ops[1]), m_Zero())) && (ops[0].Type == halfVT) && (ops[1].Type == halfVT))
				{
					let concatSrc = CombineConcatVectorOps(loc, type, ops, dag, subtarget);
					if (concatSrc.IsValid)
					{
						for (var m in ref mask)
							m = (int32)((m < numElts) ? m : (m - (numElts / 2)));
						return LowerShuffleWithPERMV(loc, type, mask, concatSrc, dag.GetUndef(type), subtarget, dag);
					}
				}
				// Commute foldable source to the RHS.
				if (IsShuffleFoldableLoad(n[0]) && !IsShuffleFoldableLoad(n[2]))
				{
					ShuffleVectorSDNode.CommuteMask(mask);
					return LowerShuffleWithPERMV(loc, type, mask, n[2], n[0], subtarget, dag);
				}
				// Combine VPERMV3 to widened VPERMV if the two source operands can be
				// freely concatenated, with a commuted shuffle mask.
				if (canConcat)
				{
					let concatSrc = CombineConcatVectorOps(loc, wideVT, SDValue[?](n[2], n[0]), dag, subtarget);
					if (concatSrc.IsValid)
					{
						ShuffleVectorSDNode.CommuteMask(mask);
						mask.Resize(mask.Count + (numElts), (.)(cSentinelUndef));
						let perm = LowerShuffleWithPERMV(loc, wideVT, mask, concatSrc, dag.GetUndef(wideVT), subtarget, dag);
						return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, perm, dag.GetVectorIdxConstant(0, loc));
					}
				}
			}
			// Combine VPERMV3 to widened VPERMV if the two source operands can be
			// freely concatenated.
			if (canConcat)
			{
				let concatSrc = CombineConcatVectorOps(loc, wideVT, SDValue[?](n[0], n[2]), dag, subtarget);
				if (concatSrc.IsValid)
				{
					let mask = WidenSubVector(n[1], false, subtarget, dag, loc, wideVT.Bits);
					let perm = dag.GetNode(X86ISD.VPERMV, loc, wideVT, mask, concatSrc);
					return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, perm, dag.GetVectorIdxConstant(0, loc));
				}
			}
			return default;
		default:
			return default;
		}
		// Nuke no-op shuffles that show up after combining.
		if (IsNoopShuffleMask(mask))
			return n[0];
		// Look for simplifications involving one or two shuffle instructions.
		var v = n[0];
		switch (n.Opcode)
		{
		case X86ISD.PSHUFLW, X86ISD.PSHUFHW:
			// See if this reduces to a PSHUFD which is no more expensive and can
			// combine with more operations. Note that it has to at least flip the
			// dwords as otherwise it would have been removed as a no-op.
			if (((Span<int32>)mask).SequenceEqual(int32[?](2, 3, 0, 1)))
			{
				int32[?] dMask = .(0, 1, 2, 3);
				int dOffset = (n.Opcode == X86ISD.PSHUFLW) ? 0 : 2;
				dMask[dOffset + 0] = (int32)(dOffset + 1);
				dMask[dOffset + 1] = (int32)(dOffset + 0);
				let dvt = MVT.Vector(MVT.i32, numElts / 2);
				v = dag.GetBitcast(dvt, v);
				v = dag.GetNode(X86ISD.PSHUFD, loc, dvt, v, GetV4X86ShuffleImm8ForMask(dMask, loc, dag));
				return dag.GetBitcast(type, v);
			}
			// Look for shuffle patterns which can be implemented as a single unpack.
			// FIXME: This doesn't handle the location of the PSHUFD generically, and
			// only works when we have a PSHUFD followed by two half-shuffles.
			if ((mask[0] == mask[1]) && (mask[2] == mask[3]) && ((v.Opcode == X86ISD.PSHUFLW) || (v.Opcode == X86ISD.PSHUFHW)) && (v.Opcode != n.Opcode) &&
				v.HasOneUse && v[0].HasOneUse)
			{
				let d = SDPattern.PeekThroughOneUseBitcasts(v[0]);
				if (d.Opcode == X86ISD.PSHUFD)
				{
					let vMask = GetPSHUFShuffleMask(v, .. scope List<int32>());
					let dMask = GetPSHUFShuffleMask(d, .. scope List<int32>());
					int nOffset = (n.Opcode == X86ISD.PSHUFLW) ? 0 : 4;
					int vOffset = (v.Opcode == X86ISD.PSHUFLW) ? 0 : 4;
					int32[8] wordMask = ?;
					for (int i = 0; i < 4; ++i)
					{
						wordMask[i + nOffset] = (int32)(mask[i] + nOffset);
						wordMask[i + vOffset] = (int32)(vMask[i] + vOffset);
					}
					// Map the word mask through the DWord mask.
					int32[8] mappedMask = ?;
					for (int i = 0; i < 8; ++i)
						mappedMask[i] = (int32)((2 * dMask[(wordMask[i] / 2)]) + (wordMask[i] % 2));
					if (((Span<int32>)mappedMask).SequenceEqual(int32[?](0, 0, 1, 1, 2, 2, 3, 3)) || ((Span<int32>)mappedMask).SequenceEqual(int32[?](4, 4, 5, 5, 6, 6, 7, 7)))
					{
						// We can replace all three shuffles with an unpack.
						v = dag.GetBitcast(type, d[0]);
						return dag.GetNode((mappedMask[0] == 0) ? X86ISD.UNPCKL : X86ISD.UNPCKH, loc, type, v, v);
					}
				}
			}
		case X86ISD.PSHUFD:
			let newN = CombineRedundantDWordShuffle(n, mask, loc, dag);
			if (newN.IsValid)
				return newN;
		default:
			break;
		}
		return default;
	}

	static bool IsAddSubOrSubAddMask(Span<int32> mask, ref bool op0Even)
	{
		int32[?] paritySrc = .(-1, -1);
		let size = mask.Count;
		for (int i = 0; i != size; ++i)
		{
			let m = mask[i];
			if (m < 0)
				continue;
			// Make sure we are using the matching element from the input.
			if ((m % size) != i)
				return false;
			// Make sure we use the same input for all elements of the same parity.
			int src = m / size;
			if ((paritySrc[i % 2] >= 0) && (paritySrc[i % 2] != src))
				return false;
			paritySrc[i % 2] = (int32)src;
		}
		// Make sure each input is used.
		if ((paritySrc[0] < 0) || (paritySrc[1] < 0) || (paritySrc[0] == paritySrc[1]))
			return false;
		op0Even = paritySrc[0] == 0;
		return true;
	}

	/// Returns true iff the shuffle node \p N can be replaced with ADDSUB(SUBADD)
	/// operation. If true is returned then the operands of ADDSUB(SUBADD) operation
	/// are written to the parameters \p Opnd0 and \p Opnd1.
	/// We combine shuffle to ADDSUB(SUBADD) directly on the abstract vector shuffle nodes
	/// so it is easier to generically match. We also insert dummy vector shuffle
	/// nodes for the operands which explicitly discard the lanes which are unused
	/// by this operation to try to flow through the rest of the combiner
	/// the fact that they're unused.
	static bool IsAddSubOrSubAdd(SDNode n, X86Subtarget subtarget, SelectionDAG dag, ref SDValue opnd0, ref SDValue opnd1, ref bool isSubAdd,
		ref bool hasAllowContract)
	{
		let type = n.GetType(0);
		let tli = dag.mTLI;
		if (!subtarget.HasSSE3 || !tli.IsTypeLegal(type) || !type.Simple.IsFloatingPoint)
			return false;
		// We only handle target-independent shuffles.
		// FIXME: It would be easy and harmless to use the target shuffle mask
		// extraction tool to support more.
		if (n.mOpcode != ISD.VECTOR_SHUFFLE)
			return false;
		let v1 = n[0];
		let v2 = n[1];
		// Make sure we have an FADD and an FSUB.
		if (((v1.Opcode != ISD.FADD) && (v1.Opcode != ISD.FSUB)) || ((v2.Opcode != ISD.FADD) && (v2.Opcode != ISD.FSUB)) || (v1.Opcode == v2.Opcode))
			return false;
		// If there are other uses of these operations we can't fold them.
		if (!v1.mNode.HasOneUse || !v2.mNode.HasOneUse)
			return false;
		// Ensure that both operations have the same operands. Note that we can
		// commute the FADD operands.
		SDValue lhs = default;
		SDValue rhs = default;
		if (v1.Opcode == ISD.FSUB)
		{
			lhs = v1.mNode[0];
			rhs = v1.mNode[1];
			if (((v2.mNode[0] != lhs) || (v2.mNode[1] != rhs)) && ((v2.mNode[0] != rhs) || (v2.mNode[1] != lhs)))
				return false;
		}
		else
		{
			lhs = v2.mNode[0];
			rhs = v2.mNode[1];
			if (((v1.mNode[0] != lhs) || (v1.mNode[1] != rhs)) && ((v1.mNode[0] != rhs) || (v1.mNode[1] != lhs)))
				return false;
		}
		let mask = ((ShuffleVectorSDNode)n).Mask;
		bool op0Even = false;
		if (!IsAddSubOrSubAddMask(mask, ref op0Even))
			return false;
		// It's a subadd if the vector in the even parity is an FADD.
		isSubAdd = op0Even ? (v1.mNode.mOpcode == ISD.FADD) : (v2.mNode.mOpcode == ISD.FADD);
		hasAllowContract = v1.mNode.mFlags.Has(.AllowContract) && v2.mNode.mFlags.Has(.AllowContract);
		opnd0 = lhs;
		opnd1 = rhs;
		return true;
	}

	/// Combine shuffle of two fma nodes into FMAddSub or FMSubAdd.
	static SDValue CombineShuffleToFMAddSub(SDNode n, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		// We only handle target-independent shuffles.
		// FIXME: It would be easy and harmless to use the target shuffle mask
		// extraction tool to support more.
		if (n.mOpcode != ISD.VECTOR_SHUFFLE)
			return default;
		let type = n.GetSimpleType(0);
		let tli = dag.mTLI;
		if (!subtarget.HasAnyFMA || !tli.IsTypeLegal(type))
			return default;
		// We're trying to match (shuffle fma(a, b, c), X86Fmsub(a, b, c).
		let op0 = n[0];
		let op1 = n[1];
		var fmAdd = op0;
		var fmSub = op1;
		if (fmSub.Opcode != X86ISD.FMSUB)
			Swap!(ref fmAdd, ref fmSub);
		if ((fmAdd.Opcode != ISD.FMA) || (fmSub.Opcode != X86ISD.FMSUB) || (fmAdd[0] != fmSub[0]) || !fmAdd.HasOneUse || (fmAdd[1] != fmSub[1]) ||
			!fmSub.HasOneUse || (fmAdd[2] != fmSub[2]))
			return default;
		// Check for correct shuffle mask.
		let mask = ((ShuffleVectorSDNode)n).Mask;
		bool op0Even = false;
		if (!IsAddSubOrSubAddMask(mask, ref op0Even))
			return default;
		// FMAddSub takes zeroth operand from FMSub node.
		let isSubAdd = op0Even ? (op0 == fmAdd) : (op1 == fmAdd);
		int32 opcode = isSubAdd ? X86ISD.FMSUBADD : X86ISD.FMADDSUB;
		return dag.GetNode(opcode, loc, type, fmAdd[0], fmAdd[1], fmAdd[2]);
	}

	/// Try to combine a shuffle into a target-specific add-sub or
	/// mul-add-sub node.
	static SDValue CombineShuffleToAddSubOrFMAddSub(SDNode n, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		let v = CombineShuffleToFMAddSub(n, loc, subtarget, dag);
		if (v.IsValid)
			return v;
		SDValue opnd0 = default;
		SDValue opnd1 = default;
		bool isSubAdd = false;
		bool hasAllowContract = false;
		if (!IsAddSubOrSubAdd(n, subtarget, dag, ref opnd0, ref opnd1, ref isSubAdd, ref hasAllowContract))
			return default;
		let type = n.GetSimpleType(0);
		// Try to generate X86ISD::FMADDSUB node here.
		SDValue opnd2 = default;
		if (IsFMAddSubOrFMSubAdd(subtarget, dag, ref opnd0, ref opnd1, ref opnd2, 2, hasAllowContract))
		{
			int32 opc = isSubAdd ? X86ISD.FMSUBADD : X86ISD.FMADDSUB;
			return dag.GetNode(opc, loc, type, opnd0, opnd1, opnd2);
		}
		if (isSubAdd)
			return default;
		// Do not generate X86ISD::ADDSUB node for 512-bit types even though
		// the ADDSUB idiom has been successfully recognized. There are no known
		// X86 targets with 512-bit ADDSUB instructions!
		if (type.Is512BitVector)
			return default;
		// Do not generate X86ISD::ADDSUB node for FP16's vector types even though
		// the ADDSUB idiom has been successfully recognized. There are no known
		// X86 targets with FP16 ADDSUB instructions!
		if (type.Scalar == MVT.f16)
			return default;
		return dag.GetNode(X86ISD.ADDSUB, loc, type, opnd0, opnd1);
	}

	/// If we have a shuffle of AVX/AVX512 (256/512 bit) vectors that only uses the
	/// low half of each source vector and does not set any high half elements in
	/// the destination vector, narrow the shuffle to half its original size.
	static SDValue NarrowShuffle(ShuffleVectorSDNode shuf, SelectionDAG dag)
	{
		let type = shuf.GetType(0);
		if (!dag.mTLI.IsTypeLegal(shuf.GetType(0)))
			return default;
		if (!type.Is256BitVector && !type.Is512BitVector)
			return default;
		// See if we can ignore all of the high elements of the shuffle.
		let mask = shuf.Mask;
		if (!IsUndefUpperHalf(mask))
			return default;
		// Check if the shuffle mask accesses only the low half of each input vector
		// (half-index output is 0 or 2).
		int halfIdx1 = 0;
		int halfIdx2 = 0;
		let halfMask = scope List<int32>()..Resize(mask.Count / 2);
		if (!GetHalfShuffleMask(mask, halfMask, ref halfIdx1, ref halfIdx2) || ((halfIdx1 % 2) == 1) || ((halfIdx2 % 2) == 1))
			return default;
		// Create a half-width shuffle to replace the unnecessarily wide shuffle.
		// The trick is knowing that all of the insert/extract are actually free
		// subregister (zmm<->ymm or ymm<->xmm) ops. That leaves us with a shuffle
		// of narrow inputs into a narrow output, and that is always cheaper than
		// the wide shuffle that we started with.
		return GetShuffleHalfVectors(shuf, shuf[0], shuf[1], halfMask, halfIdx1, halfIdx2, false, dag, true);
	}

	static SDValue CombineShuffle(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		if (let shuf = n as ShuffleVectorSDNode)
		{
			let v = NarrowShuffle(shuf, dag);
			if (v.IsValid)
				return v;
		}
		// If we have legalized the vector types, look for blends of FADD and FSUB
		// nodes that we can fuse into an ADDSUB, FMADDSUB, or FMSUBADD node.
		SDLoc loc = n;
		let type = n.GetType(0);
		let tli = dag.mTLI;
		if (tli.IsTypeLegal(type) && !IsSoftF16(type, subtarget))
		{
			let addSub = CombineShuffleToAddSubOrFMAddSub(n, loc, subtarget, dag);
			if (addSub.IsValid)
				return addSub;
		}
		// Attempt to combine into a vector load/broadcast.
		let ld = CombineToConsecutiveLoads(type, SDValue(n, 0), loc, dag, subtarget, true);
		if (ld.IsValid)
			return ld;
		if (IsTargetShuffle(n.mOpcode))
		{
			let op = SDValue(n, 0);
			let shuffle = CombineTargetShuffle(op, loc, dag, dci, subtarget);
			if (shuffle.IsValid)
				return shuffle;
			// Try recursively combining arbitrary sequences of x86 shuffle
			// instructions into higher-order shuffles. We do this after combining
			// specific PSHUF instruction sequences into their minimal form so that we
			// can evaluate how many specialized shuffle instructions are involved in
			// a particular chain.
			let res = CombineX86ShufflesRecursively(op, dag, subtarget);
			if (res.IsValid)
				return res;
			// Simplify source operands based on shuffle mask.
			// TODO - merge this into combineX86ShufflesRecursively.
			let demandedElts = APInt.AllOnes(type.Count);
			if (tli.SimplifyDemandedVectorElts(op, demandedElts, dci))
				return SDValue(n, 0);
			// Canonicalize SHUFFLE(UNARYOP(X)) -> UNARYOP(SHUFFLE(X)).
			// Canonicalize SHUFFLE(BINOP(X,Y)) -> BINOP(SHUFFLE(X),SHUFFLE(Y)).
			// Perform this after other shuffle combines to allow inner shuffles to be
			// combined away first.
			let binOp = CanonicalizeShuffleWithOp(op, dag, loc);
			if (binOp.IsValid)
				return binOp;
		}
		return default;
	}
}
