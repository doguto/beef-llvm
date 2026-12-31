// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (demanded bits and elements of nodes of X86)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	bool SimplifyDemandedVectorEltsForTargetShuffle(SDValue op, APInt demandedElts, int maskIndex, ref TargetLoweringOpt tlo, int depth)
	{
		// If we're demanding all elements don't bother trying to simplify the mask.
		let numElts = demandedElts.Width;
		if (demandedElts.IsAllOnes)
			return false;
		let mask = op[maskIndex];
		if (!mask.HasOneUse)
			return false;
		// Attempt to generically simplify the variable shuffle mask.
		APInt maskUndef = default;
		APInt maskZero = default;
		if (SimplifyDemandedVectorElts(mask, demandedElts, ref maskUndef, ref maskZero, ref tlo, depth + 1))
			return true;
		// Attempt to extract+simplify a (constant pool load) shuffle mask.
		// TODO: Support other types from getTargetShuffleMaskIndices?
		var bc = SDPattern.PeekThroughOneUseBitcasts(mask);
		let bcvt = bc.Type;
		let load = bc.mNode as LoadSDNode;
		if ((load == null) || !load.BasePtr.HasOneUse)
			return false;
		let c = GetTargetConstantFromNode(load);
		if (c == null)
			return false;
		let cTy = c.mType;
		if (!cTy.IsVector || (cTy.PrimitiveSizeInBits != mask.Bits))
			return false;
		// Handle scaling for i64 elements on 32-bit targets.
		let numCstElts = (int)cTy.NumElements;
		if ((numCstElts != numElts) && (numCstElts != (numElts * 2)))
			return false;
		int scale = numCstElts / numElts;
		// Simplify mask if we have an undemanded element that is not undef.
		var simplified = false;
		let constVecOps = scope List<Constant>();
		for (int i = 0; i != numCstElts; ++i)
		{
			let elt = c.GetAggregateElement(i);
			if (!(demandedElts[i / scale]) && !(elt is UndefValue))
			{
				constVecOps.Add(UndefValue.Get(elt.mType));
				simplified = true;
				continue;
			}
			constVecOps.Add(elt);
		}
		if (!simplified)
			return false;
		// Generate new constant pool entry + legalize immediately for the load.
		SDLoc loc = op;
		let cv = tlo.mDAG.GetConstantPool(ConstantAggregate.Get((Span<Constant>)constVecOps), bcvt);
		let legalCV = LowerConstantPool(cv, tlo.mDAG);
		let newMask = tlo.mDAG.GetLoad(bcvt, loc, tlo.mDAG.EntryNode, legalCV, MachinePointerInfo.ConstantPool(tlo.mDAG.mMF), load.Align);
		return tlo.CombineTo(mask, tlo.mDAG.GetBitcast(mask.Type, newMask));
	}

	public override bool SimplifyDemandedVectorEltsForTargetNode(SDValue op, APInt demandedElts, ref APInt knownUndef, ref APInt knownZero,
		ref TargetLoweringOpt tlo, int depth)
	{
		var op;
		let numElts = demandedElts.Width;
		int32 opc = op.Opcode;
		let type = op.Type;
		// Handle special case opcodes.
		switch (opc)
		{
		case X86ISD.PMULDQ, X86ISD.PMULUDQ:
			APInt lhsUndef = default;
			APInt lhsZero = default;
			APInt rhsUndef = default;
			APInt rhsZero = default;
			let lhs = op[0];
			let rhs = op[1];
			if (SimplifyDemandedVectorElts(lhs, demandedElts, ref lhsUndef, ref lhsZero, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedVectorElts(rhs, demandedElts, ref rhsUndef, ref rhsZero, ref tlo, depth + 1))
				return true;
			// Multiply by zero.
			knownZero = lhsZero | rhsZero;
		case X86ISD.VPMADDUBSW, X86ISD.VPMADDWD:
			APInt lhsUndef = default;
			APInt lhsZero = default;
			APInt rhsUndef = default;
			APInt rhsZero = default;
			let lhs = op[0];
			let rhs = op[1];
			let demandedSrcElts = APInt.ScaleBitMask(demandedElts, 2 * numElts);
			if (SimplifyDemandedVectorElts(lhs, demandedSrcElts, ref lhsUndef, ref lhsZero, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedVectorElts(rhs, demandedSrcElts, ref rhsUndef, ref rhsZero, ref tlo, depth + 1))
				return true;
			// TODO: Multiply by zero.
			// If RHS/LHS elements are known zero then we don't need the LHS/RHS equivalent.
			let demandedLHSElts = demandedSrcElts & ~rhsZero;
			if (SimplifyDemandedVectorElts(lhs, demandedLHSElts, ref lhsUndef, ref lhsZero, ref tlo, depth + 1))
				return true;
			let demandedRHSElts = demandedSrcElts & ~lhsZero;
			if (SimplifyDemandedVectorElts(rhs, demandedRHSElts, ref rhsUndef, ref rhsZero, ref tlo, depth + 1))
				return true;
		case X86ISD.PSADBW:
			let lhs = op[0];
			let rhs = op[1];
			// Aggressively peek through ops to get at the demanded elts.
			if (!demandedElts.IsAllOnes)
			{
				let numSrcElts = lhs.Type.Count;
				let demandedSrcElts = APInt.ScaleBitMask(demandedElts, numSrcElts);
				var newLHS = SimplifyMultipleUseDemandedVectorElts(lhs, demandedSrcElts, tlo.mDAG, depth + 1);
				var newRHS = SimplifyMultipleUseDemandedVectorElts(rhs, demandedSrcElts, tlo.mDAG, depth + 1);
				if (newLHS.IsValid || newRHS.IsValid)
				{
					newLHS = newLHS.IsValid ? newLHS : lhs;
					newRHS = newRHS.IsValid ? newRHS : rhs;
					return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, op, type, newLHS, newRHS));
				}
			}
		case X86ISD.VSHL, X86ISD.VSRL, X86ISD.VSRA:
			// We only need the bottom 64-bits of the (128-bit) shift amount.
			let amt = op[1];
			let amtVT = amt.SimpleType;
			// If we reuse the shift amount just for sse shift amounts then we know that
			// only the bottom 64-bits are only ever used.
			let assumeSingleUse = AllOf(amt.mNode.Users, scope (use) =>
			{
				int32 useOpc = use.mOpcode;
				return ((useOpc == X86ISD.VSHL) || (useOpc == X86ISD.VSRL) || (useOpc == X86ISD.VSRA)) && (use[0] != amt);
			});
			APInt amtUndef = default;
			APInt amtZero = default;
			let numAmtElts = amtVT.Count;
			let amtElts = APInt.LowBitsSet(numAmtElts, numAmtElts / 2);
			if (SimplifyDemandedVectorElts(amt, amtElts, ref amtUndef, ref amtZero, ref tlo, depth + 1, assumeSingleUse))
				return true;
			fallthrough;
		case X86ISD.VSHLI, X86ISD.VSRLI, X86ISD.VSRAI:
			let src = op[0];
			APInt srcUndef = default;
			if (SimplifyDemandedVectorElts(src, demandedElts, ref srcUndef, ref knownZero, ref tlo, depth + 1))
				return true;
			// Fold shift(0,x) -> 0
			if (demandedElts.IsSubsetOf(knownZero))
				return tlo.CombineTo(op, GetZeroVector(type.Simple, mSubtarget, tlo.mDAG, op));
			// Aggressively peek through ops to get at the demanded elts.
			if (!demandedElts.IsAllOnes)
			{
				let newSrc = SimplifyMultipleUseDemandedVectorElts(src, demandedElts, tlo.mDAG, depth + 1);
				if (newSrc.IsValid)
					return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, op, type, newSrc, op[1]));
			}
		case X86ISD.VPSHA, X86ISD.VPSHL, X86ISD.VSHLV, X86ISD.VSRLV, X86ISD.VSRAV:
			APInt lhsUndef = default;
			APInt lhsZero = default;
			APInt rhsUndef = default;
			APInt rhsZero = default;
			let lhs = op[0];
			let rhs = op[1];
			if (SimplifyDemandedVectorElts(lhs, demandedElts, ref lhsUndef, ref lhsZero, ref tlo, depth + 1))
				return true;
			// Fold shift(0,x) -> 0
			if (demandedElts.IsSubsetOf(lhsZero))
				return tlo.CombineTo(op, GetZeroVector(type.Simple, mSubtarget, tlo.mDAG, op));
			if (SimplifyDemandedVectorElts(rhs, demandedElts, ref rhsUndef, ref rhsZero, ref tlo, depth + 1))
				return true;
			knownZero = lhsZero;
		case X86ISD.CMPM, X86ISD.CMPP:
			// Scalarize packed fp comparison if we only require element 0.
			if (demandedElts == 1)
			{
				SDLoc loc = op;
				let type = op.SimpleType;
				let opSVT = op[0].SimpleType.Scalar;
				let lhs = tlo.mDAG.GetExtractVectorElt(loc, opSVT, op[0], 0);
				let rhs = tlo.mDAG.GetExtractVectorElt(loc, opSVT, op[1], 0);
				let cc = op[2];
				if (opc == X86ISD.CMPM)
				{
					let cmp = tlo.mDAG.GetNode(X86ISD.FSETCCM, loc, MVT.v1i1, lhs, rhs, cc);
					return tlo.CombineTo(op, tlo.mDAG.GetInsertSubvector(loc, tlo.mDAG.GetUndef(type), cmp, 0));
				}
				let cmp = tlo.mDAG.GetNode(X86ISD.FSETCC, loc, opSVT, lhs, rhs, cc);
				return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, cmp));
			}
		case X86ISD.PCMPEQ, X86ISD.PCMPGT:
			APInt lhsUndef = default;
			APInt lhsZero = default;
			APInt rhsUndef = default;
			APInt rhsZero = default;
			let lhs = op[0];
			let rhs = op[1];
			if (SimplifyDemandedVectorElts(lhs, demandedElts, ref lhsUndef, ref lhsZero, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedVectorElts(rhs, demandedElts, ref rhsUndef, ref rhsZero, ref tlo, depth + 1))
				return true;
		case X86ISD.KSHIFTL:
			let src = op[0];
			let amt = (ConstantSDNode)op[1].mNode;
			int shiftAmt = (int)amt.ZExtValue;
			if (shiftAmt == 0)
				return tlo.CombineTo(op, src);
			// If this is ((X >>u C1) << ShAmt), see if we can simplify this into a
			// single shift.  We can do this if the bottom bits (which are shifted
			// out) are never demanded.
			if (src.Opcode == X86ISD.KSHIFTR)
			{
				if (!demandedElts.Intersects(APInt.LowBitsSet(numElts, shiftAmt)))
				{
					int c1 = (int)src.GetConstantOperand(1);
					int32 newOpc = X86ISD.KSHIFTL;
					int diff = shiftAmt - c1;
					if (diff < 0)
					{
						diff = -diff;
						newOpc = X86ISD.KSHIFTR;
					}
					SDLoc loc = op;
					let newSA = tlo.mDAG.GetTargetConstant((uint64)diff, loc, MVT.i8);
					return tlo.CombineTo(op, tlo.mDAG.GetNode(newOpc, loc, type, src[0], newSA));
				}
			}
			let demandedSrc = demandedElts.LShr(shiftAmt);
			if (SimplifyDemandedVectorElts(src, demandedSrc, ref knownUndef, ref knownZero, ref tlo, depth + 1))
				return true;
			knownUndef <<= shiftAmt;
			knownZero <<= shiftAmt;
			knownZero.SetLowBits(shiftAmt);
		case X86ISD.KSHIFTR:
			let src = op[0];
			let amt = (ConstantSDNode)op[1].mNode;
			int shiftAmt = (int)amt.ZExtValue;
			if (shiftAmt == 0)
				return tlo.CombineTo(op, src);
			// If this is ((X << C1) >>u ShAmt), see if we can simplify this into a
			// single shift.  We can do this if the top bits (which are shifted
			// out) are never demanded.
			if (src.Opcode == X86ISD.KSHIFTL)
			{
				if (!demandedElts.Intersects(APInt.HighBitsSet(numElts, shiftAmt)))
				{
					int c1 = (int)src.GetConstantOperand(1);
					int32 newOpc = X86ISD.KSHIFTR;
					int diff = shiftAmt - c1;
					if (diff < 0)
					{
						diff = -diff;
						newOpc = X86ISD.KSHIFTL;
					}
					SDLoc loc = op;
					let newSA = tlo.mDAG.GetTargetConstant((uint64)diff, loc, MVT.i8);
					return tlo.CombineTo(op, tlo.mDAG.GetNode(newOpc, loc, type, src[0], newSA));
				}
			}
			let demandedSrc = demandedElts.Shl(shiftAmt);
			if (SimplifyDemandedVectorElts(src, demandedSrc, ref knownUndef, ref knownZero, ref tlo, depth + 1))
				return true;
			knownUndef.LshrInPlace(shiftAmt);
			knownZero.LshrInPlace(shiftAmt);
			knownZero.SetHighBits(shiftAmt);
		case X86ISD.ANDNP:
			// ANDNP = (~LHS & RHS);
			let lhs = op[0];
			let rhs = op[1];
			(APInt, APInt) GetDemandedMasks(SDValue op, bool invert = false)
			{
				APInt undefElts = default;
				let eltBits = scope List<APInt>();
				let numElts = type.Count;
				int eltSizeInBits = type.ScalarBits;
				var opBits = APInt.AllOnes(eltSizeInBits);
				var opElts = demandedElts;
				if (GetTargetConstantBitsFromNode(op, eltSizeInBits, ref undefElts, eltBits))
				{
					opBits.ClearAllBits();
					opElts.ClearAllBits();
					for (int i = 0; i != numElts; ++i)
					{
						if (!demandedElts[i])
							continue;
						if (undefElts[i])
						{
							// We can't assume an undef src element gives an undef dst - the
							// other src might be zero.
							opBits.SetAllBits();
							opElts.SetBit(i);
						}
						else if ((invert && !(eltBits[i].IsAllOnes)) || (!invert && !(eltBits[i].IsZero)))
						{
							opBits |= (invert ? ~eltBits[i] : eltBits[i]);
							opElts.SetBit(i);
						}
					}
				}
				return (opBits, opElts);
			}
			APInt bitsLHS = default;
			APInt eltsLHS = default;
			APInt bitsRHS = default;
			APInt eltsRHS = default;
			(bitsLHS, eltsLHS) = GetDemandedMasks(rhs);
			(bitsRHS, eltsRHS) = GetDemandedMasks(lhs, true);
			APInt lhsUndef = default;
			APInt lhsZero = default;
			APInt rhsUndef = default;
			APInt rhsZero = default;
			if (SimplifyDemandedVectorElts(lhs, eltsLHS, ref lhsUndef, ref lhsZero, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedVectorElts(rhs, eltsRHS, ref rhsUndef, ref rhsZero, ref tlo, depth + 1))
				return true;
			if (!demandedElts.IsAllOnes)
			{
				var newLHS = SimplifyMultipleUseDemandedBits(lhs, bitsLHS, eltsLHS, tlo.mDAG, depth + 1);
				var newRHS = SimplifyMultipleUseDemandedBits(rhs, bitsRHS, eltsRHS, tlo.mDAG, depth + 1);
				if (newLHS.IsValid || newRHS.IsValid)
				{
					newLHS = newLHS.IsValid ? newLHS : lhs;
					newRHS = newRHS.IsValid ? newRHS : rhs;
					return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, op, type, newLHS, newRHS));
				}
			}
		case X86ISD.CVTSI2P, X86ISD.CVTUI2P, X86ISD.CVTPH2PS, X86ISD.CVTPS2PH:
			let src = op[0];
			let srcVT = src.Type;
			APInt srcUndef = default;
			APInt srcZero = default;
			let srcElts = demandedElts.ZExtOrTrunc(srcVT.Count);
			if (SimplifyDemandedVectorElts(src, srcElts, ref srcUndef, ref srcZero, ref tlo, depth + 1))
				return true;
		case X86ISD.PACKSS, X86ISD.PACKUS:
			let n0 = op[0];
			let n1 = op[1];
			APInt demandedLHS = default;
			APInt demandedRHS = default;
			GetPackDemandedElts(type, demandedElts, ref demandedLHS, ref demandedRHS);
			APInt lhsUndef = default;
			APInt lhsZero = default;
			if (SimplifyDemandedVectorElts(n0, demandedLHS, ref lhsUndef, ref lhsZero, ref tlo, depth + 1))
				return true;
			APInt rhsUndef = default;
			APInt rhsZero = default;
			if (SimplifyDemandedVectorElts(n1, demandedRHS, ref rhsUndef, ref rhsZero, ref tlo, depth + 1))
				return true;
			// TODO - pass on known zero/undef.
			// Aggressively peek through ops to get at the demanded elts.
			// TODO - we should do this for all target/faux shuffles ops.
			if (!demandedElts.IsAllOnes)
			{
				var newN0 = SimplifyMultipleUseDemandedVectorElts(n0, demandedLHS, tlo.mDAG, depth + 1);
				var newN1 = SimplifyMultipleUseDemandedVectorElts(n1, demandedRHS, tlo.mDAG, depth + 1);
				if (newN0.IsValid || newN1.IsValid)
				{
					newN0 = newN0.IsValid ? newN0 : n0;
					newN1 = newN1.IsValid ? newN1 : n1;
					return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, op, type, newN0, newN1));
				}
			}
		case X86ISD.HADD, X86ISD.HSUB, X86ISD.FHADD, X86ISD.FHSUB:
			let n0 = op[0];
			let n1 = op[1];
			APInt demandedLHS = default;
			APInt demandedRHS = default;
			GetHorizDemandedElts(type, demandedElts, ref demandedLHS, ref demandedRHS);
			APInt lhsUndef = default;
			APInt lhsZero = default;
			if (SimplifyDemandedVectorElts(n0, demandedLHS, ref lhsUndef, ref lhsZero, ref tlo, depth + 1))
				return true;
			APInt rhsUndef = default;
			APInt rhsZero = default;
			if (SimplifyDemandedVectorElts(n1, demandedRHS, ref rhsUndef, ref rhsZero, ref tlo, depth + 1))
				return true;
			// TODO - pass on known zero/undef.
			// Aggressively peek through ops to get at the demanded elts.
			// TODO: Handle repeated operands.
			if ((n0 != n1) && !demandedElts.IsAllOnes)
			{
				var newN0 = SimplifyMultipleUseDemandedVectorElts(n0, demandedLHS, tlo.mDAG, depth + 1);
				var newN1 = SimplifyMultipleUseDemandedVectorElts(n1, demandedRHS, tlo.mDAG, depth + 1);
				if (newN0.IsValid || newN1.IsValid)
				{
					newN0 = newN0.IsValid ? newN0 : n0;
					newN1 = newN1.IsValid ? newN1 : n1;
					return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, op, type, newN0, newN1));
				}
			}
		case X86ISD.VTRUNC, X86ISD.VTRUNCS, X86ISD.VTRUNCUS:
			let src = op[0];
			let srcVT = src.SimpleType;
			let demandedSrc = demandedElts.ZExtOrTrunc(srcVT.Count);
			APInt srcUndef = default;
			APInt srcZero = default;
			if (SimplifyDemandedVectorElts(src, demandedSrc, ref srcUndef, ref srcZero, ref tlo, depth + 1))
				return true;
			knownZero = srcZero.ZExtOrTrunc(numElts);
			knownUndef = srcUndef.ZExtOrTrunc(numElts);
		case X86ISD.BLENDI:
			let blendMask = scope List<int32>();
			X86ShuffleDecode.DecodeBLENDMask(numElts, (int)op.GetConstantOperand(2), blendMask);
			let r = CombineBlendOfPermutes(type.Simple, op[0], op[1], blendMask, demandedElts, tlo.mDAG, mSubtarget, op);
			if (r.IsValid)
				return tlo.CombineTo(op, r);
		case X86ISD.BLENDV:
			APInt selUndef = default;
			APInt selZero = default;
			if (SimplifyDemandedVectorElts(op[0], demandedElts, ref selUndef, ref selZero, ref tlo, depth + 1))
				return true;
			// TODO: Use SelZero to adjust LHS/RHS DemandedElts.
			APInt lhsUndef = default;
			APInt lhsZero = default;
			if (SimplifyDemandedVectorElts(op[1], demandedElts, ref lhsUndef, ref lhsZero, ref tlo, depth + 1))
				return true;
			APInt rhsUndef = default;
			APInt rhsZero = default;
			if (SimplifyDemandedVectorElts(op[2], demandedElts, ref rhsUndef, ref rhsZero, ref tlo, depth + 1))
				return true;
			knownZero = lhsZero & rhsZero;
			knownUndef = lhsUndef & rhsUndef;
		case X86ISD.VZEXT_MOVL:
			// If upper demanded elements are already zero then we have nothing to do.
			let src = op[0];
			var demandedUpperElts = demandedElts;
			demandedUpperElts.ClearLowBits(1);
			if (tlo.mDAG.MaskedVectorIsZero(src, demandedUpperElts, depth + 1))
				return tlo.CombineTo(op, src);
		case X86ISD.VZEXT_LOAD:
			// If upper demanded elements are not demanded then simplify to a
			// scalar_to_vector(load()).
			let svt = type.Simple.Scalar;
			if ((demandedElts == 1) && op.GetValue(1).UseEmpty && IsTypeLegal(svt))
			{
				SDLoc loc = op;
				let mem = (MemSDNode)op.mNode;
				let elt = tlo.mDAG.GetLoad(svt, loc, mem.Chain, mem.BasePtr, mem.mMMO);
				let vec = tlo.mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, elt);
				return tlo.CombineTo(op, tlo.mDAG.GetBitcast(type, vec));
			}
		case X86ISD.VBROADCAST:
			var src = op[0];
			let srcVT = src.SimpleType;
			// Don't bother broadcasting if we just need the 0'th element.
			if (demandedElts == 1)
			{
				if (!srcVT.IsVector)
					src = tlo.mDAG.GetNode(ISD.SCALAR_TO_VECTOR, op, type, src);
				else if (src.Type != type)
					src = WidenSubVector(type.Simple, src, false, mSubtarget, tlo.mDAG, op);
				return tlo.CombineTo(op, src);
			}
			if (!srcVT.IsVector)
				break;
			APInt srcUndef = default;
			APInt srcZero = default;
			let srcElts = APInt.OneBit(srcVT.Count, 0);
			if (SimplifyDemandedVectorElts(src, srcElts, ref srcUndef, ref srcZero, ref tlo, depth + 1))
				return true;
			// Aggressively peek through src to get at the demanded elt.
			// TODO - we should do this for all target/faux shuffles ops.
			let newSrc = SimplifyMultipleUseDemandedVectorElts(src, srcElts, tlo.mDAG, depth + 1);
			if (newSrc.IsValid)
				return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, op, type, newSrc));
		case X86ISD.VPERMV:
			if (SimplifyDemandedVectorEltsForTargetShuffle(op, demandedElts, 0, ref tlo, depth))
				return true;
		case X86ISD.PSHUFB, X86ISD.VPERMV3, X86ISD.VPERMILPV:
			if (SimplifyDemandedVectorEltsForTargetShuffle(op, demandedElts, 1, ref tlo, depth))
				return true;
		case X86ISD.VPPERM, X86ISD.VPERMIL2:
			if (SimplifyDemandedVectorEltsForTargetShuffle(op, demandedElts, 2, ref tlo, depth))
				return true;
		}
		// For 256/512-bit ops that are 128/256-bit ops glued together, if we do not
		// demand any of the high elements, then narrow the op to 128/256-bits: e.g.
		// (op ymm0, ymm1) --> insert undef, (op xmm0, xmm1), 0
		if ((type.Is256BitVector || type.Is512BitVector) && (demandedElts.LShr(numElts / 2) == 0))
		{
			int sizeInBits = type.Bits;
			int extSizeInBits = sizeInBits / 2;
			// See if 512-bit ops only use the bottom 128-bits.
			if (type.Is512BitVector && (demandedElts.LShr(numElts / 4) == 0))
				extSizeInBits = sizeInBits / 4;
			switch (opc)
			{
			// Scalar broadcast.
			case X86ISD.VBROADCAST:
				SDLoc loc = op;
				var src = op[0];
				if (src.Bits > extSizeInBits)
					src = ExtractSubVector(src, 0, tlo.mDAG, loc, extSizeInBits);
				let bcstVT = EVT.Vector(type.Scalar, extSizeInBits / type.ScalarBits);
				let bcst = tlo.mDAG.GetNode(X86ISD.VBROADCAST, loc, bcstVT, src);
				return tlo.CombineTo(op, InsertSubVector(tlo.mDAG.GetUndef(type), bcst, 0, tlo.mDAG, loc, extSizeInBits));
			case X86ISD.VBROADCAST_LOAD:
				SDLoc loc = op;
				let memIntr = (MemIntrinsicSDNode)op.mNode;
				let bcstVT = EVT.Vector(type.Scalar, extSizeInBits / type.ScalarBits);
				let tys = tlo.mDAG.GetVTList(bcstVT, MVT.Other);
				SDValue[?] ops = .(memIntr[0], memIntr[1]);
				let bcst = tlo.mDAG.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, tys, ops, memIntr.mMemoryVT, memIntr.mMMO);
				tlo.mDAG.MakeEquivalentMemoryOrdering(SDValue(memIntr, 1), bcst.GetValue(1));
				return tlo.CombineTo(op, InsertSubVector(tlo.mDAG.GetUndef(type), bcst, 0, tlo.mDAG, loc, extSizeInBits));
			// Subvector broadcast.
			case X86ISD.SUBV_BROADCAST_LOAD:
				let memIntr = (MemIntrinsicSDNode)op.mNode;
				let memVT = memIntr.mMemoryVT;
				if (extSizeInBits == memVT.StoreSizeInBits)
				{
					SDLoc loc = op;
					let ld = tlo.mDAG.GetLoad(memVT, loc, memIntr.Chain, memIntr.BasePtr, memIntr.mMMO);
					tlo.mDAG.MakeEquivalentMemoryOrdering(SDValue(memIntr, 1), ld.GetValue(1));
					return tlo.CombineTo(op, InsertSubVector(tlo.mDAG.GetUndef(type), ld, 0, tlo.mDAG, loc, extSizeInBits));
				}
				else if ((extSizeInBits % memVT.StoreSizeInBits) == 0)
				{
					SDLoc loc = op;
					let bcstVT = EVT.Vector(type.Scalar, extSizeInBits / type.ScalarBits);
					let bcstLd = GetBROADCASTLOAD(opc, loc, bcstVT, memVT, memIntr, 0, tlo.mDAG);
					if (bcstLd.IsValid)
						return tlo.CombineTo(op, InsertSubVector(tlo.mDAG.GetUndef(type), bcstLd, 0, tlo.mDAG, loc, extSizeInBits));
				}
			// Byte shifts by immediate.
			case X86ISD.VSHLDQ, X86ISD.VSRLDQ, X86ISD.VSHL, X86ISD.VSRL, X86ISD.VSRA, X86ISD.VSHLI, X86ISD.VSRLI, X86ISD.VSRAI:
				SDLoc loc = op;
				let ext0 = ExtractSubVector(op[0], 0, tlo.mDAG, loc, extSizeInBits);
				let extOp = tlo.mDAG.GetNode(opc, loc, ext0.Type, ext0, op[1]);
				let undefVec = tlo.mDAG.GetUndef(type);
				let insert = InsertSubVector(undefVec, extOp, 0, tlo.mDAG, loc, extSizeInBits);
				return tlo.CombineTo(op, insert);
			case X86ISD.VPERMI:
				// Simplify 256-bit PERMPD/PERMQ to extract_subvector.
				// TODO: This should be done in shuffle combining.
				if ((type == MVT.v4f64) || (type == MVT.v4i64))
				{
					let mask = scope List<int32>();
					X86ShuffleDecode.DecodeVPERMMask(numElts, (int)op.GetConstantOperand(1), mask);
					if (IsUndefOrEqual(mask[0], 2) && IsUndefOrEqual(mask[1], 3))
					{
						SDLoc loc = op;
						let ext = ExtractSubVector(op[0], 2, tlo.mDAG, loc, 128);
						let undefVec = tlo.mDAG.GetUndef(type);
						let insert = InsertSubVector(undefVec, ext, 0, tlo.mDAG, loc, 128);
						return tlo.CombineTo(op, insert);
					}
				}
				// Simplify 512-bit PERMPD/PERMQ to 256-bit variant on lower half.
				if ((type == MVT.v8f64) || (type == MVT.v8i64))
				{
					SDLoc loc = op;
					let ext0 = ExtractSubVector(op[0], 0, tlo.mDAG, loc, 256);
					let extOp = tlo.mDAG.GetNode(opc, loc, ext0.Type, ext0, op[1]);
					let undefVec = tlo.mDAG.GetUndef(type);
					let insert = InsertSubVector(undefVec, extOp, 0, tlo.mDAG, loc, 256);
					return tlo.CombineTo(op, insert);
				}
			case X86ISD.VPERMV:
				let mask = scope List<int32>();
				let ops = scope List<SDValue>();
				// We can always split v16i32/v16f32 AVX512 to v8i32/v8f32 AVX2 variants.
				if ((type.Is256BitVector || mSubtarget.HasVLX || (type == MVT.v16i32) || (type == MVT.v16f32)) && GetTargetShuffleMask(op, false, ops, mask))
				{
					// For lane-crossing shuffles, only split in half in case we're still
					// referencing higher elements.
					int halfElts = numElts / 2;
					int halfSize = sizeInBits / 2;
					mask.Resize(halfElts);
					if (AllOf(mask, scope (m) => IsUndefOrInRange(m, 0, halfElts)))
					{
						let halfVT = type.Simple.HalfCount;
						SDLoc loc = op;
						SDValue ext = default;
						let m = ExtractSubVector(op[0], 0, tlo.mDAG, loc, halfSize);
						let v = ExtractSubVector(op[1], 0, tlo.mDAG, loc, halfSize);
						// For 128-bit v2X64/v4X32 instructions, use VPERMILPD/VPERMILPS.
						if (type.Is512BitVector || (type.ScalarBits <= 16))
							ext = tlo.mDAG.GetNode(opc, loc, halfVT, m, v);
						else
						{
							let shufSVT = MVT.FloatingPoint(type.ScalarBits);
							let shufVT = MVT.Vector(shufSVT, halfVT.Count);
							ext = tlo.mDAG.GetNode(X86ISD.VPERMILPV, loc, shufVT, tlo.mDAG.GetBitcast(shufVT, v), m);
							ext = tlo.mDAG.GetBitcast(halfVT, ext);
						}
						let insert = WidenSubVector(ext, false, mSubtarget, tlo.mDAG, loc, sizeInBits);
						return tlo.CombineTo(op, insert);
					}
				}
			case X86ISD.VPERMV3:
				let mask = scope List<int32>();
				let ops = scope List<SDValue>();
				if (mSubtarget.HasVLX && GetTargetShuffleMask(op, false, ops, mask))
				{
					// For lane-crossing shuffles, only split in half in case we're still
					// referencing higher elements.
					int halfElts = numElts / 2;
					int halfSize = sizeInBits / 2;
					mask.Resize(halfElts);
					if (AllOf(mask, scope (m) => IsUndefOrInRange(m, 0, halfElts) || IsUndefOrInRange(m, numElts, numElts + halfElts)))
					{
						// Adjust mask elements for 2nd operand to point to half width.
						for (var m in ref mask)
							m = (int32)((m < numElts) ? m : (m - halfElts));
						let halfVT = type.Simple.HalfCount;
						let halfIntVT = halfVT.ChangeTypeToInteger();
						SDLoc loc = op;
						let ext = tlo.mDAG.GetNode(opc, loc, halfVT, ExtractSubVector(op[0], 0, tlo.mDAG, loc, halfSize), GetConstVector(mask, halfIntVT, tlo.mDAG, loc, true),
							ExtractSubVector(op[2], 0, tlo.mDAG, loc, halfSize));
						let insert = WidenSubVector(ext, false, mSubtarget, tlo.mDAG, loc, sizeInBits);
						return tlo.CombineTo(op, insert);
					}
				}
			case X86ISD.VPERM2X128:
				// Simplify VPERM2F128/VPERM2I128 to extract_subvector.
				SDLoc loc = op;
				int loMask = (int)(op.GetConstantOperand(2) & 0xF);
				if ((loMask & 0x8) != 0)
					return tlo.CombineTo(op, GetZeroVector(type.Simple, mSubtarget, tlo.mDAG, loc));
				int eltIdx = (loMask & 0x1) * (numElts / 2);
				int srcIdx = (loMask & 0x2) >> 1;
				let extOp = ExtractSubVector(op[srcIdx], eltIdx, tlo.mDAG, loc, 128);
				let undefVec = tlo.mDAG.GetUndef(type);
				let insert = InsertSubVector(undefVec, extOp, 0, tlo.mDAG, loc, extSizeInBits);
				return tlo.CombineTo(op, insert);
			// Conversions.
			// TODO: Add more CVT opcodes when we have test coverage.
			case X86ISD.CVTTP2UI:
				if (!mSubtarget.HasVLX)
					break;
				fallthrough;
			case X86ISD.CVTTP2SI:
				if ((op[0].Type.Scalar == MVT.f16) && !mSubtarget.HasVLX)
					break;
				fallthrough;
			case X86ISD.CVTPH2PS:
				SDLoc loc = op;
				int scale = sizeInBits / extSizeInBits;
				let srcOp = op[0];
				let srcVT = srcOp.SimpleType;
				let srcExtSize = Math.Max(srcVT.Bits / scale, 128);
				let extVT = MVT.Vector(type.Simple.Scalar, extSizeInBits / type.ScalarBits);
				let extOp = tlo.mDAG.GetNode(opc, loc, extVT, ExtractSubVector(srcOp, 0, tlo.mDAG, loc, srcExtSize));
				let undefVec = tlo.mDAG.GetUndef(type);
				let insert = InsertSubVector(undefVec, extOp, 0, tlo.mDAG, loc, extSizeInBits);
				return tlo.CombineTo(op, insert);
			// Zero upper elements.
			case X86ISD.VZEXT_MOVL, X86ISD.BLENDV, X86ISD.MOVDDUP, X86ISD.PSHUFD, X86ISD.PSHUFLW, X86ISD.PSHUFHW, X86ISD.VPERMILPI, X86ISD.VPERMILPV,
				X86ISD.VPERMIL2, X86ISD.PSHUFB, X86ISD.UNPCKL, X86ISD.UNPCKH, X86ISD.BLENDI, X86ISD.PACKSS, X86ISD.PACKUS, X86ISD.PCMPEQ, X86ISD.PCMPGT,
				X86ISD.PMULUDQ, X86ISD.PMULDQ, X86ISD.VSHLV, X86ISD.VSRLV, X86ISD.VSRAV, X86ISD.FMAX, X86ISD.FMIN, X86ISD.FMAXC, X86ISD.FMINC, X86ISD.FRSQRT,
				X86ISD.FRCP, X86ISD.HADD, X86ISD.HSUB, X86ISD.FHADD, X86ISD.FHSUB:
				SDLoc loc = op;
				let ops = scope List<SDValue>();
				let e = op.NumOperands;
				for (int i = 0; i != e; ++i)
				{
					let srcOp = op[i];
					let srcVT = srcOp.Type;
					ops.Add(srcVT.IsVector ? ExtractSubVector(srcOp, 0, tlo.mDAG, loc, extSizeInBits) : srcOp);
				}
				var extVT = type.Simple;
				extVT = MVT.Vector(extVT.Scalar, extSizeInBits / extVT.ScalarBits);
				let extOp = tlo.mDAG.GetNode(opc, loc, extVT, ops);
				let undefVec = tlo.mDAG.GetUndef(type);
				let insert = InsertSubVector(undefVec, extOp, 0, tlo.mDAG, loc, extSizeInBits);
				return tlo.CombineTo(op, insert);
			}
		}
		// For splats, unless we *only* demand the 0'th element,
		// stop attempts at simplification here, we aren't going to improve things,
		// this is better than any potential shuffle.
		if (!demandedElts.IsOne && tlo.mDAG.IsSplatValue(op, false))
			return false;
		// Get target/faux shuffle mask.
		APInt opUndef = default;
		APInt opZero = default;
		let opMask = scope List<int32>();
		let opInputs = scope List<SDValue>();
		if (!GetTargetShuffleInputs(op, demandedElts, opInputs, opMask, ref opUndef, ref opZero, tlo.mDAG, depth, false))
			return false;
		// Shuffle inputs must be the same size as the result.
		if ((opMask.Count != numElts) || AnyOf(opInputs, scope (v) => (type.Bits != v.Bits) || !v.Type.IsVector))
			return false;
		knownZero = opZero;
		knownUndef = opUndef;
		// Check if shuffle mask can be simplified to undef/zero/identity.
		let numSrcs = opInputs.Count;
		for (int i = 0; i != numElts; ++i)
		{
			if (!demandedElts[i])
				opMask[i] = cSentinelUndef;
		}
		if (IsUndefInRange(opMask, 0, numElts))
		{
			knownUndef.SetAllBits();
			return tlo.CombineTo(op, tlo.mDAG.GetUndef(type));
		}
		if (IsUndefOrZeroInRange(opMask, 0, numElts))
		{
			knownZero.SetAllBits();
			return tlo.CombineTo(op, GetZeroVector(type.Simple, mSubtarget, tlo.mDAG, op));
		}
		for (int src = 0; src != numSrcs; ++src)
		{
			if (IsSequentialOrUndefInRange(opMask, 0, numElts, src * numElts))
				return tlo.CombineTo(op, tlo.mDAG.GetBitcast(type, opInputs[src]));
		}
		// Attempt to simplify inputs.
		for (int src = 0; src != numSrcs; ++src)
		{
			// TODO: Support inputs of different types.
			if (opInputs[src].Type != type)
				continue;
			int lo = src * numElts;
			var srcElts = APInt.Zero(numElts);
			for (int i = 0; i != numElts; ++i)
			{
				if (demandedElts[i])
				{
					int m = opMask[i] - lo;
					if ((0 <= m) && (m < numElts))
						srcElts.SetBit(m);
				}
			}
			// TODO - Propagate input undef/zero elts.
			APInt srcUndef = default;
			APInt srcZero = default;
			if (SimplifyDemandedVectorElts(opInputs[src], srcElts, ref srcUndef, ref srcZero, ref tlo, depth + 1))
				return true;
		}
		// If we don't demand all elements, then attempt to combine to a simpler
		// shuffle.
		// We need to convert the depth to something combineX86ShufflesRecursively
		// can handle - so pretend its Depth == 0 again, and reduce the max depth
		// to match. This prevents combineX86ShuffleChain from returning a
		// combined shuffle that's the same as the original root, causing an
		// infinite loop.
		if (!demandedElts.IsAllOnes)
		{
			let demandedMask = scope List<int32>()..Resize(numElts, cSentinelUndef);
			for (int i = 0; i != numElts; ++i)
			{
				if (demandedElts[i])
					demandedMask[i] = (int32)(i);
			}
			let newShuffle = CombineX86ShufflesRecursively(SDValue[?](op), 0, op.Opcode, op.SimpleType, demandedMask, Span<SDNode>(), 0,
				cMaxShuffleCombineDepth - depth, true, true, IsMaskableNode(op, mSubtarget), tlo.mDAG, op, mSubtarget);
			if (newShuffle.IsValid)
				return tlo.CombineTo(op, newShuffle);
		}
		return false;
	}

	public override bool SimplifyDemandedBitsForTargetNode(SDValue op, APInt originalDemandedBits, APInt originalDemandedElts, ref KnownBits known,
		ref TargetLoweringOpt tlo, int depth)
	{
		let type = op.Type;
		let bitWidth = originalDemandedBits.Width;
		int32 opc = op.Opcode;
		switch (opc)
		{
		case X86ISD.VTRUNC:
			KnownBits knownOp = default;
			let src = op[0];
			let srcVT = src.SimpleType;
			// Simplify the input, using demanded bit information.
			let truncMask = originalDemandedBits.ZExt(srcVT.ScalarBits);
			let demandedElts = originalDemandedElts.Trunc(srcVT.Count);
			if (SimplifyDemandedBits(src, truncMask, demandedElts, ref knownOp, ref tlo, depth + 1))
				return true;
		case X86ISD.PMULDQ, X86ISD.PMULUDQ:
			// PMULDQ/PMULUDQ only uses lower 32 bits from each vector element.
			KnownBits knownLHS = default;
			KnownBits knownRHS = default;
			let lhs = op[0];
			let rhs = op[1];
			// Don't mask bits on 32-bit AVX512 targets which might lose a broadcast.
			// FIXME: Can we bound this better?
			let demandedMask = APInt.LowBitsSet(64, 32);
			var demandedMaskLHS = APInt.AllOnes(64);
			var demandedMaskRHS = APInt.AllOnes(64);
			let is32BitAVX512 = !mSubtarget.Is64Bit && mSubtarget.HasAVX512;
			if (!is32BitAVX512 || !tlo.mDAG.IsSplatValue(lhs))
				demandedMaskLHS = demandedMask;
			if (!is32BitAVX512 || !tlo.mDAG.IsSplatValue(rhs))
				demandedMaskRHS = demandedMask;
			if (SimplifyDemandedBits(lhs, demandedMaskLHS, originalDemandedElts, ref knownLHS, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedBits(rhs, demandedMaskRHS, originalDemandedElts, ref knownRHS, ref tlo, depth + 1))
				return true;
			// PMULUDQ(X,1) -> AND(X,(1<<32)-1) 'getZeroExtendInReg'.
			knownRHS = knownRHS.Trunc(32);
			if ((opc == X86ISD.PMULUDQ) && knownRHS.IsConstant && knownRHS.Constant.IsOne)
			{
				SDLoc loc = op;
				let mask = tlo.mDAG.GetConstant(demandedMask, loc, type);
				return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.AND, loc, type, lhs, mask));
			}
			// Aggressively peek through ops to get at the demanded low bits.
			var demandedLHS = SimplifyMultipleUseDemandedBits(lhs, demandedMaskLHS, originalDemandedElts, tlo.mDAG, depth + 1);
			var demandedRHS = SimplifyMultipleUseDemandedBits(rhs, demandedMaskRHS, originalDemandedElts, tlo.mDAG, depth + 1);
			if (demandedLHS.IsValid || demandedRHS.IsValid)
			{
				demandedLHS = demandedLHS.IsValid ? demandedLHS : lhs;
				demandedRHS = demandedRHS.IsValid ? demandedRHS : rhs;
				return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, op, type, demandedLHS, demandedRHS));
			}
		case X86ISD.ANDNP:
			KnownBits known2 = default;
			let op0 = op[0];
			let op1 = op[1];
			if (SimplifyDemandedBits(op1, originalDemandedBits, originalDemandedElts, ref known, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedBits(op0, ~known.mZero & originalDemandedBits, originalDemandedElts, ref known2, ref tlo, depth + 1))
				return true;
			// If the RHS is a constant, see if we can simplify it.
			if (ShrinkDemandedConstant(op, ~known2.mOne & originalDemandedBits, originalDemandedElts, ref tlo))
				return true;
			// ANDNP = (~Op0 & Op1);
			known.mOne &= known2.mZero;
			known.mZero |= known2.mOne;
		case X86ISD.VSHLI:
			let op0 = op[0];
			let op1 = op[1];
			int shAmt = (int)op1.mNode.AsZExtValue;
			if (shAmt >= bitWidth)
				break;
			let demandedMask = originalDemandedBits.LShr(shAmt);
			// If this is ((X >>u C1) << ShAmt), see if we can simplify this into a
			// single shift.  We can do this if the bottom bits (which are shifted
			// out) are never demanded.
			if ((op0.Opcode == X86ISD.VSRLI) && (originalDemandedBits.CountTrailingZeros() >= shAmt))
			{
				int shift2Amt = (int)op0.GetConstantOperand(1);
				if (shift2Amt < bitWidth)
				{
					int diff = shAmt - shift2Amt;
					if (diff == 0)
						return tlo.CombineTo(op, op0[0]);
					int32 newOpc = (diff < 0) ? X86ISD.VSRLI : X86ISD.VSHLI;
					let newShift = tlo.mDAG.GetNode(newOpc, op, type, op0[0], tlo.mDAG.GetTargetConstant((uint64)Math.Abs(diff), op, MVT.i8));
					return tlo.CombineTo(op, newShift);
				}
			}
			// If we are only demanding sign bits then we can use the shift source directly.
			let numSignBits = tlo.mDAG.ComputeNumSignBits(op0, originalDemandedElts, depth + 1);
			int upperDemandedBits = bitWidth - originalDemandedBits.CountTrailingZeros();
			if ((numSignBits > shAmt) && ((numSignBits - shAmt) >= upperDemandedBits))
				return tlo.CombineTo(op, op0);
			if (SimplifyDemandedBits(op0, demandedMask, originalDemandedElts, ref known, ref tlo, depth + 1))
				return true;
			known <<= shAmt;
			// Low bits known zero.
			known.mZero.SetLowBits(shAmt);
			if (!originalDemandedBits.IsSubsetOf(known.mZero | known.mOne))
			{
				// Attempt to avoid multi-use ops if we don't need anything from them.
				let demandedOp0 = SimplifyMultipleUseDemandedBits(op0, demandedMask, originalDemandedElts, tlo.mDAG, depth + 1);
				if (demandedOp0.IsValid)
				{
					let newOp = tlo.mDAG.GetNode(op.Opcode, op, type, demandedOp0, op1);
					return tlo.CombineTo(op, newOp);
				}
			}
			return false;
		case X86ISD.VSRLI:
			let op0 = op[0];
			let op1 = op[1];
			int shAmt = (int)op1.mNode.AsZExtValue;
			if (shAmt >= bitWidth)
				break;
			let demandedMask = originalDemandedBits << shAmt;
			if (SimplifyDemandedBits(op0, demandedMask, originalDemandedElts, ref known, ref tlo, depth + 1))
				return true;
			known >>= shAmt;
			// High bits known zero.
			known.mZero.SetHighBits(shAmt);
			if (!originalDemandedBits.IsSubsetOf(known.mZero | known.mOne))
			{
				// Attempt to avoid multi-use ops if we don't need anything from them.
				let demandedOp0 = SimplifyMultipleUseDemandedBits(op0, demandedMask, originalDemandedElts, tlo.mDAG, depth + 1);
				if (demandedOp0.IsValid)
				{
					let newOp = tlo.mDAG.GetNode(op.Opcode, op, type, demandedOp0, op1);
					return tlo.CombineTo(op, newOp);
				}
			}
			return false;
		case X86ISD.VSRAI:
			let op0 = op[0];
			let op1 = op[1];
			int shAmt = (int)op1.mNode.AsZExtValue;
			if (shAmt >= bitWidth)
				break;
			var demandedMask = originalDemandedBits << shAmt;
			// If we only want bits that already match the signbit then we don't need
			// to shift.
			int numHiDemandedBits = bitWidth - originalDemandedBits.CountTrailingZeros();
			if (tlo.mDAG.ComputeNumSignBits(op0, originalDemandedElts, depth + 1) >= numHiDemandedBits)
				return tlo.CombineTo(op, op0);
			// fold (VSRAI (VSHLI X, C1), C1) --> X iff NumSignBits(X) > C1
			if ((op0.Opcode == X86ISD.VSHLI) && (op1 == op0[1]))
			{
				let op00 = op0[0];
				let numSignBits = tlo.mDAG.ComputeNumSignBits(op00, originalDemandedElts);
				if (shAmt < numSignBits)
					return tlo.CombineTo(op, op00);
			}
			// If any of the demanded bits are produced by the sign extension, we also
			// demand the input sign bit.
			if (originalDemandedBits.CountLeadingZeros() < shAmt)
				demandedMask.SetSignBit();
			if (SimplifyDemandedBits(op0, demandedMask, originalDemandedElts, ref known, ref tlo, depth + 1))
				return true;
			known >>= shAmt;
			// If the input sign bit is known to be zero, or if none of the top bits
			// are demanded, turn this into an unsigned shift right.
			if (known.mZero[(bitWidth - shAmt) - 1] || (originalDemandedBits.CountLeadingZeros() >= shAmt))
				return tlo.CombineTo(op, tlo.mDAG.GetNode(X86ISD.VSRLI, op, type, op0, op1));
			// High bits are known one.
			if (known.mOne[(bitWidth - shAmt) - 1])
				known.mOne.SetHighBits(shAmt);
			if (!originalDemandedBits.IsSubsetOf(known.mZero | known.mOne))
			{
				// Attempt to avoid multi-use ops if we don't need anything from them.
				let demandedOp0 = SimplifyMultipleUseDemandedBits(op0, demandedMask, originalDemandedElts, tlo.mDAG, depth + 1);
				if (demandedOp0.IsValid)
				{
					let newOp = tlo.mDAG.GetNode(op.Opcode, op, type, demandedOp0, op1);
					return tlo.CombineTo(op, newOp);
				}
			}
			return false;
		case X86ISD.BLENDI:
			let lhs = op[0];
			let rhs = op[1];
			let mask = GetBLENDIBlendMask(op);
			let demandedEltsLHS = originalDemandedElts & ~mask;
			if (SimplifyDemandedBits(lhs, originalDemandedBits, demandedEltsLHS, ref known, ref tlo, depth + 1))
				return true;
			let demandedEltsRHS = originalDemandedElts & mask;
			if (SimplifyDemandedBits(rhs, originalDemandedBits, demandedEltsRHS, ref known, ref tlo, depth + 1))
				return true;
			// Attempt to avoid multi-use ops if we don't need anything from them.
			var newLHS = SimplifyMultipleUseDemandedBits(lhs, originalDemandedBits, demandedEltsLHS, tlo.mDAG, depth + 1);
			var newRHS = SimplifyMultipleUseDemandedBits(rhs, originalDemandedBits, demandedEltsRHS, tlo.mDAG, depth + 1);
			if (newLHS.IsValid || newRHS.IsValid)
			{
				newLHS = newLHS.IsValid ? newLHS : lhs;
				newRHS = newRHS.IsValid ? newRHS : rhs;
				return tlo.CombineTo(op, tlo.mDAG.GetNode(op.Opcode, op, type, newLHS, newRHS, op[2]));
			}
		case X86ISD.BLENDV:
			let sel = op[0];
			let lhs = op[1];
			let rhs = op[2];
			let signMask = APInt.SignedMin(bitWidth);
			var newSel = SimplifyMultipleUseDemandedBits(sel, signMask, originalDemandedElts, tlo.mDAG, depth + 1);
			var newLHS = SimplifyMultipleUseDemandedBits(lhs, originalDemandedBits, originalDemandedElts, tlo.mDAG, depth + 1);
			var newRHS = SimplifyMultipleUseDemandedBits(rhs, originalDemandedBits, originalDemandedElts, tlo.mDAG, depth + 1);
			if (newSel.IsValid || newLHS.IsValid || newRHS.IsValid)
			{
				newSel = newSel.IsValid ? newSel : sel;
				newLHS = newLHS.IsValid ? newLHS : lhs;
				newRHS = newRHS.IsValid ? newRHS : rhs;
				return tlo.CombineTo(op, tlo.mDAG.GetNode(X86ISD.BLENDV, op, type, newSel, newLHS, newRHS));
			}
		case X86ISD.PEXTRB, X86ISD.PEXTRW:
			let vec = op[0];
			let cIdx = op[1].mNode as ConstantSDNode;
			let vecVT = vec.SimpleType;
			let numVecElts = vecVT.Count;
			if ((cIdx != null) && cIdx.APIntValue.ULt((uint64)numVecElts))
			{
				int idx = (int)cIdx.ZExtValue;
				int vecBitWidth = vecVT.ScalarBits;
				// If we demand no bits from the vector then we must have demanded
				// bits from the implict zext - simplify to zero.
				let demandedVecBits = originalDemandedBits.Trunc(vecBitWidth);
				if (demandedVecBits == 0)
					return tlo.CombineTo(op, tlo.mDAG.GetConstant(0, op, type));
				APInt knownUndef = default;
				APInt knownZero = default;
				let demandedVecElts = APInt.OneBit(numVecElts, idx);
				if (SimplifyDemandedVectorElts(vec, demandedVecElts, ref knownUndef, ref knownZero, ref tlo, depth + 1))
					return true;
				KnownBits knownVec = default;
				if (SimplifyDemandedBits(vec, demandedVecBits, demandedVecElts, ref knownVec, ref tlo, depth + 1))
					return true;
				let v = SimplifyMultipleUseDemandedBits(vec, demandedVecBits, demandedVecElts, tlo.mDAG, depth + 1);
				if (v.IsValid)
					return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, op, type, v, op[1]));
				known = knownVec.ZExt(bitWidth);
				return false;
			}
		case X86ISD.PINSRB, X86ISD.PINSRW:
			let vec = op[0];
			let scl = op[1];
			let cIdx = op[2].mNode as ConstantSDNode;
			let vecVT = vec.SimpleType;
			if ((cIdx != null) && cIdx.APIntValue.ULt((uint64)vecVT.Count))
			{
				int idx = (int)cIdx.ZExtValue;
				if (!originalDemandedElts[idx])
					return tlo.CombineTo(op, vec);
				KnownBits knownVec = default;
				var demandedVecElts = originalDemandedElts;
				demandedVecElts.ClearBit(idx);
				if (SimplifyDemandedBits(vec, originalDemandedBits, demandedVecElts, ref knownVec, ref tlo, depth + 1))
					return true;
				KnownBits knownScl = default;
				int numSclBits = scl.ScalarBits;
				let demandedSclBits = originalDemandedBits.ZExt(numSclBits);
				if (SimplifyDemandedBits(scl, demandedSclBits, ref knownScl, ref tlo, depth + 1))
					return true;
				knownScl = knownScl.Trunc(vecVT.ScalarBits);
				known = knownVec.IntersectWith(knownScl);
				return false;
			}
		case X86ISD.PACKSS:
			if (originalDemandedBits.IsSignedMin)
			{
				APInt demandedLHS = default;
				APInt demandedRHS = default;
				GetPackDemandedElts(type, originalDemandedElts, ref demandedLHS, ref demandedRHS);
				KnownBits knownLHS = default;
				KnownBits knownRHS = default;
				let signMask = APInt.SignedMin(bitWidth * 2);
				if (SimplifyDemandedBits(op[0], signMask, demandedLHS, ref knownLHS, ref tlo, depth + 1))
					return true;
				if (SimplifyDemandedBits(op[1], signMask, demandedRHS, ref knownRHS, ref tlo, depth + 1))
					return true;
				// Attempt to avoid multi-use ops if we don't need anything from them.
				let demandedOp0 = SimplifyMultipleUseDemandedBits(op[0], signMask, demandedLHS, tlo.mDAG, depth + 1);
				let demandedOp1 = SimplifyMultipleUseDemandedBits(op[1], signMask, demandedRHS, tlo.mDAG, depth + 1);
				if (demandedOp0.IsValid || demandedOp1.IsValid)
				{
					let op0 = demandedOp0.IsValid ? demandedOp0 : op[0];
					let op1 = demandedOp1.IsValid ? demandedOp1 : op[1];
					return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, op, type, op0, op1));
				}
			}
			// TODO - add general PACKSS/PACKUS SimplifyDemandedBits support.
		case X86ISD.VBROADCAST:
			let src = op[0];
			let srcVT = src.SimpleType;
			let demandedElts = APInt.OneBit(srcVT.IsVector ? srcVT.Count : 1, 0);
			if (SimplifyDemandedBits(src, originalDemandedBits, demandedElts, ref known, ref tlo, depth + 1))
				return true;
			// If we don't need the upper bits, attempt to narrow the broadcast source.
			// Don't attempt this on AVX512 as it might affect broadcast folding.
			// TODO: Should we attempt this for i32/i16 splats? They tend to be slower.
			if ((bitWidth == 64) && srcVT.IsScalarInteger && !mSubtarget.HasAVX512 && (originalDemandedBits.CountLeadingZeros() >= (bitWidth / 2)) &&
				src.mNode.HasOneUse)
			{
				let newSrcVT = MVT.Integer(bitWidth / 2);
				let newSrc = tlo.mDAG.GetNode(ISD.TRUNCATE, src, newSrcVT, src);
				let newVT = MVT.Vector(newSrcVT, type.Count * 2);
				let newBcst = tlo.mDAG.GetNode(X86ISD.VBROADCAST, op, newVT, newSrc);
				return tlo.CombineTo(op, tlo.mDAG.GetBitcast(type, newBcst));
			}
		case X86ISD.PCMPGT:
			if (SDPattern.IsBuildVectorAllZeros(op[0].mNode))
			{
				// iff we only need the signbit then we can use R directly.
				if (originalDemandedBits.IsSignedMin)
					return tlo.CombineTo(op, op[1]);
				// otherwise we just need R's signbit for the comparison.
				let signMask = APInt.SignedMin(bitWidth);
				if (SimplifyDemandedBits(op[1], signMask, originalDemandedElts, ref known, ref tlo, depth + 1))
					return true;
			}
		case X86ISD.MOVMSK:
			let src = op[0];
			let srcVT = src.SimpleType;
			int srcBits = srcVT.ScalarBits;
			let numElts = srcVT.Count;
			// If we don't need the sign bits at all just return zero.
			if (originalDemandedBits.CountTrailingZeros() >= numElts)
				return tlo.CombineTo(op, tlo.mDAG.GetConstant(0, op, type));
			// See if we only demand bits from the lower 128-bit vector.
			if (srcVT.Is256BitVector && (originalDemandedBits.ActiveBits <= (numElts / 2)))
			{
				let newSrc = Extract128BitVector(src, 0, tlo.mDAG, src);
				return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, op, type, newSrc));
			}
			// Only demand the vector elements of the sign bits we need.
			APInt knownUndef = default;
			APInt knownZero = default;
			let demandedElts = originalDemandedBits.ZExtOrTrunc(numElts);
			if (SimplifyDemandedVectorElts(src, demandedElts, ref knownUndef, ref knownZero, ref tlo, depth + 1))
				return true;
			known.mZero = knownZero.ZExt(bitWidth);
			known.mZero.SetHighBits(bitWidth - numElts);
			// MOVMSK only uses the MSB from each vector element.
			KnownBits knownSrc = default;
			let demandedSrcBits = APInt.SignedMin(srcBits);
			if (SimplifyDemandedBits(src, demandedSrcBits, demandedElts, ref knownSrc, ref tlo, depth + 1))
				return true;
			if (knownSrc.mOne[srcBits - 1])
				known.mOne.SetLowBits(numElts);
			else if (knownSrc.mZero[srcBits - 1])
				known.mZero.SetLowBits(numElts);
			// Attempt to avoid multi-use os if we don't need anything from it.
			let newSrc = SimplifyMultipleUseDemandedBits(src, demandedSrcBits, demandedElts, tlo.mDAG, depth + 1);
			if (newSrc.IsValid)
				return tlo.CombineTo(op, tlo.mDAG.GetNode(opc, op, type, newSrc));
			return false;
		case X86ISD.TESTP:
			let op0 = op[0];
			let op1 = op[1];
			let opVT = op0.SimpleType;
			// TESTPS/TESTPD only demands the sign bits of ALL the elements.
			KnownBits knownSrc = default;
			let signMask = APInt.SignedMin(opVT.ScalarBits);
			let assumeSingleUse = (op0 == op1) && op.mNode.IsOnlyUserOf(op0.mNode);
			return SimplifyDemandedBits(op0, signMask, ref knownSrc, ref tlo, depth + 1, assumeSingleUse) ||
				SimplifyDemandedBits(op1, signMask, ref knownSrc, ref tlo, depth + 1, assumeSingleUse);
		case X86ISD.CMOV:
			KnownBits known2 = default;
			if (SimplifyDemandedBits(op[1], originalDemandedBits, originalDemandedElts, ref known2, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedBits(op[0], originalDemandedBits, originalDemandedElts, ref known, ref tlo, depth + 1))
				return true;
			// Only known if known in both the LHS and RHS.
			known = known.IntersectWith(known2);
			return false;
		case X86ISD.BEXTR, X86ISD.BEXTRI:
			let op0 = op[0];
			var op1 = op[1];
			// Only bottom 16-bits of the control bits are required.
			if (let cst1 = op1.mNode as ConstantSDNode)
			{
				// NOTE: SimplifyDemandedBits won't do this for constants.
				let val1 = cst1.ZExtValue;
				uint64 maskedVal1 = val1 & 0xFFFF;
				if ((opc == X86ISD.BEXTR) && (maskedVal1 != val1))
				{
					SDLoc loc = op;
					return tlo.CombineTo(op, tlo.mDAG.GetNode(X86ISD.BEXTR, loc, type, op0, tlo.mDAG.GetConstant(maskedVal1, loc, type)));
				}
				int shift = (int)cst1.APIntValue.Extract(8, 0).ZExtValue;
				int length = (int)cst1.APIntValue.Extract(8, 8).ZExtValue;
				// If the length is 0, the result is 0.
				if (length == 0)
				{
					known.SetAllZero();
					return false;
				}
				if ((shift + length) <= bitWidth)
				{
					let demandedMask = APInt.BitsSet(bitWidth, shift, shift + length);
					if (SimplifyDemandedBits(op0, demandedMask, ref known, ref tlo, depth + 1))
						return true;
					known = known.ExtractBits(length, shift);
					known = known.ZExtOrTrunc(bitWidth);
					return false;
				}
			}
			else
			{
				KnownBits known1 = default;
				let demandedMask = APInt.LowBitsSet(bitWidth, 16);
				if (SimplifyDemandedBits(op1, demandedMask, ref known1, ref tlo, depth + 1))
					return true;
				// If the length is 0, replace with 0.
				let lengthBits = known1.ExtractBits(8, 8);
				if (lengthBits.IsZero)
					return tlo.CombineTo(op, tlo.mDAG.GetConstant(0, op, type));
			}
		case X86ISD.PDEP:
			let op0 = op[0];
			let op1 = op[1];
			let demandedBitsLZ = originalDemandedBits.CountLeadingZeros();
			let loMask = APInt.LowBitsSet(bitWidth, bitWidth - demandedBitsLZ);
			// If the demanded bits has leading zeroes, we don't demand those from the
			// mask.
			if (SimplifyDemandedBits(op1, loMask, ref known, ref tlo, depth + 1))
				return true;
			// The number of possible 1s in the mask determines the number of LSBs of
			// operand 0 used. Undemanded bits from the mask don't matter so filter
			// them before counting.
			KnownBits known2 = default;
			uint64 count = (uint64)(~known.mZero & loMask).PopCount();
			let demandedMask = APInt.LowBitsSet(bitWidth, (int)count);
			if (SimplifyDemandedBits(op0, demandedMask, ref known2, ref tlo, depth + 1))
				return true;
			// Zeroes are retained from the mask, but not ones.
			known.mOne.ClearAllBits();
			// The result will have at least as many trailing zeros as the non-mask
			// operand since bits can only map to the same or higher bit position.
			known.mZero.SetLowBits(known2.CountMinTrailingZeros);
			return false;
		case X86ISD.VPMADD52L, X86ISD.VPMADD52H:
			KnownBits knownOp0 = default;
			KnownBits knownOp1 = default;
			KnownBits knownOp2 = default;
			let op0 = op[0];
			let op1 = op[1];
			let op2 = op[2];
			//  Only demand the lower 52-bits of operands 0 / 1 (and all 64-bits of
			//  operand 2).
			let low52Bits = APInt.LowBitsSet(bitWidth, 52);
			if (SimplifyDemandedBits(op0, low52Bits, originalDemandedElts, ref knownOp0, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedBits(op1, low52Bits, originalDemandedElts, ref knownOp1, ref tlo, depth + 1))
				return true;
			if (SimplifyDemandedBits(op2, APInt.AllOnes(64), originalDemandedElts, ref knownOp2, ref tlo, depth + 1))
				return true;
			KnownBits knownMul = default;
			knownOp0 = knownOp0.Trunc(52);
			knownOp1 = knownOp1.Trunc(52);
			knownMul = (opc == X86ISD.VPMADD52L) ? KnownBits.Mul(knownOp0, knownOp1) : KnownBits.Mulhu(knownOp0, knownOp1);
			knownMul = knownMul.ZExt(64);
			// lo/hi(X * Y) + Z --> C + Z
			if (knownMul.IsConstant)
			{
				SDLoc loc = op;
				let c = tlo.mDAG.GetConstant(knownMul.Constant, loc, type);
				return tlo.CombineTo(op, tlo.mDAG.GetNode(ISD.ADD, loc, type, c, op2));
			}
			known = KnownBits.Add(knownMul, knownOp2);
			return false;
		}
		return base.SimplifyDemandedBitsForTargetNode(op, originalDemandedBits, originalDemandedElts, ref known, ref tlo, depth);
	}

	public override SDValue SimplifyMultipleUseDemandedBitsForTargetNode(SDValue op, APInt demandedBits, APInt demandedElts, SelectionDAG dag, int depth)
	{
		let numElts = demandedElts.Width;
		int32 opc = op.Opcode;
		let type = op.Type;
		switch (opc)
		{
		case X86ISD.PINSRB, X86ISD.PINSRW:
			// If we don't demand the inserted element, return the base vector.
			let vec = op[0];
			let cIdx = op[2].mNode as ConstantSDNode;
			let vecVT = vec.SimpleType;
			if ((cIdx != null) && cIdx.APIntValue.ULt((uint64)vecVT.Count) && !(demandedElts[(int)cIdx.ZExtValue]))
				return vec;
		case X86ISD.VSHLI:
			// If we are only demanding sign bits then we can use the shift source
			// directly.
			let op0 = op[0];
			int shAmt = (int)op.GetConstantOperand(1);
			let bitWidth = demandedBits.Width;
			let numSignBits = dag.ComputeNumSignBits(op0, demandedElts, depth + 1);
			int upperDemandedBits = bitWidth - demandedBits.CountTrailingZeros();
			if ((numSignBits > shAmt) && ((numSignBits - shAmt) >= upperDemandedBits))
				return op0;
		case X86ISD.VSRAI:
			if (demandedBits.IsSignedMin)
				return op[0];
		case X86ISD.PCMPGT:
			if (demandedBits.IsSignedMin && SDPattern.IsBuildVectorAllZeros(op[0].mNode))
				return op[1];
		case X86ISD.BLENDV:
			// BLENDV: Cond (MSB) ? LHS : RHS
			let cond = op[0];
			let lhs = op[1];
			let rhs = op[2];
			let condKnown = dag.ComputeKnownBits(cond, demandedElts, depth + 1);
			if (condKnown.IsNegative)
				return lhs;
			if (condKnown.IsNonNegative)
				return rhs;
		case X86ISD.ANDNP:
			// ANDNP = (~LHS & RHS);
			let lhs = op[0];
			let rhs = op[1];
			let lhsKnown = dag.ComputeKnownBits(lhs, demandedElts, depth + 1);
			let rhsKnown = dag.ComputeKnownBits(rhs, demandedElts, depth + 1);
			// If all of the demanded bits are known 0 on LHS and known 0 on RHS, then
			// the (inverted) LHS bits cannot contribute to the result of the 'andn' in
			// this context, so return RHS.
			if (demandedBits.IsSubsetOf(rhsKnown.mZero | lhsKnown.mZero))
				return rhs;
		}
		APInt shuffleUndef = default;
		APInt shuffleZero = default;
		let shuffleMask = scope List<int32>();
		let shuffleOps = scope List<SDValue>();
		if (GetTargetShuffleInputs(op, demandedElts, shuffleOps, shuffleMask, ref shuffleUndef, ref shuffleZero, dag, depth, false))
		{
			// If all the demanded elts are from one operand and are inline,
			// then we can use the operand directly.
			let numOps = shuffleOps.Count;
			if ((shuffleMask.Count == numElts) && AllOf(shuffleOps, scope (v) => type.Bits == v.Bits))
			{
				if (demandedElts.IsSubsetOf(shuffleUndef))
					return dag.GetUndef(type);
				if (demandedElts.IsSubsetOf(shuffleUndef | shuffleZero))
					return GetZeroVector(type.Simple, mSubtarget, dag, op);
				// Bitmask that indicates which ops have only been accessed 'inline'.
				var identityOp = APInt.AllOnes(numOps);
				for (int i = 0; i != numElts; ++i)
				{
					let m = shuffleMask[i];
					if (!demandedElts[i] || shuffleUndef[i])
						continue;
					int opIdx = m / numElts;
					int eltIdx = m % numElts;
					if ((m < 0) || (eltIdx != i))
					{
						identityOp.ClearAllBits();
						break;
					}
					identityOp &= APInt.OneBit(numOps, opIdx);
					if (identityOp == 0)
						break;
				}
				if (identityOp != 0)
					return dag.GetBitcast(type, shuffleOps[identityOp.CountTrailingZeros()]);
			}
		}
		return base.SimplifyMultipleUseDemandedBitsForTargetNode(op, demandedBits, demandedElts, dag, depth);
	}

	public override bool IsGuaranteedNotToBeUndefOrPoisonForTargetNode(SDValue op, APInt demandedElts, SelectionDAG dag, bool poisonOnly, int depth)
	{
		let numElts = demandedElts.Width;
		switch (op.Opcode)
		{
		case X86ISD.GlobalBaseReg, X86ISD.Wrapper, X86ISD.WrapperRIP:
			return true;
		case X86ISD.PACKSS, X86ISD.PACKUS:
			APInt demandedLHS = default;
			APInt demandedRHS = default;
			GetPackDemandedElts(op.SimpleType, demandedElts, ref demandedLHS, ref demandedRHS);
			return (demandedLHS.IsZero || dag.IsGuaranteedNotToBeUndefOrPoison(op[0], demandedLHS, poisonOnly, depth + 1)) &&
				(demandedRHS.IsZero || dag.IsGuaranteedNotToBeUndefOrPoison(op[1], demandedRHS, poisonOnly, depth + 1));
		case X86ISD.INSERTPS, X86ISD.BLENDI, X86ISD.PSHUFB, X86ISD.VZEXT_MOVL, X86ISD.PSHUFD, X86ISD.PSHUFHW, X86ISD.PSHUFLW, X86ISD.SHUFP, X86ISD.UNPCKL,
			X86ISD.UNPCKH, X86ISD.VPERMILPV, X86ISD.VPERMILPI, X86ISD.VPERMI, X86ISD.VPERMV, X86ISD.VPERMV3:
			let mask = scope List<int32>();
			let ops = scope List<SDValue>();
			if (GetTargetShuffleMask(op, true, ops, mask))
			{
				let demandedSrcElts = scope List<APInt>()..Resize(ops.Count, APInt.Zero(numElts));
				for (int i < mask.Count)
				{
					int m = mask[i];
					if (!(demandedElts[i]) || (m == cSentinelZero))
						continue;
					if (m == cSentinelUndef)
						return false;
					demandedSrcElts[m / numElts].SetBit(m % numElts);
				}
				for (int i < ops.Count)
				{
					if (!(demandedSrcElts[i].IsZero) && !dag.IsGuaranteedNotToBeUndefOrPoison(ops[i], demandedSrcElts[i], poisonOnly, depth + 1))
						return false;
				}
				return true;
			}
		case X86ISD.VBROADCAST:
			let src = op[0];
			let srcVT = src.SimpleType;
			if (srcVT.IsVector)
			{
				let demandedSrc = APInt.OneBit(srcVT.Count, 0);
				return dag.IsGuaranteedNotToBeUndefOrPoison(src, demandedSrc, poisonOnly, depth + 1);
			}
			return dag.IsGuaranteedNotToBeUndefOrPoison(src, poisonOnly, depth + 1);
		}
		return base.IsGuaranteedNotToBeUndefOrPoisonForTargetNode(op, demandedElts, dag, poisonOnly, depth);
	}

	public override bool CanCreateUndefOrPoisonForTargetNode(SDValue op, APInt demandedElts, SelectionDAG dag, bool poisonOnly, bool considerFlags, int depth)
	{
		switch (op.Opcode)
		{
		// SSE bit logic.
		case X86ISD.FAND, X86ISD.FOR, X86ISD.FXOR, X86ISD.FANDN, X86ISD.ANDNP, X86ISD.VPTERNLOG:
			return false;
		// SSE vector insert/extracts use modulo indices.
		case X86ISD.PINSRB, X86ISD.PINSRW, X86ISD.PEXTRB, X86ISD.PEXTRW:
			return false;
		// SSE vector multiplies are either inbounds or saturate.
		case X86ISD.VPMADDUBSW, X86ISD.VPMADDWD:
			return false;
		// SSE vector shifts handle out of bounds shift amounts.
		case X86ISD.VSHLI, X86ISD.VSRLI, X86ISD.VSRAI:
			return false;
		// SSE blends.
		case X86ISD.BLENDI, X86ISD.BLENDV:
			return false;
		// SSE packs.
		case X86ISD.PACKSS, X86ISD.PACKUS:
			return false;
		// SSE target shuffles.
		case X86ISD.INSERTPS, X86ISD.PSHUFB, X86ISD.VZEXT_MOVL, X86ISD.PSHUFD, X86ISD.PSHUFHW, X86ISD.PSHUFLW, X86ISD.SHUFP, X86ISD.UNPCKL, X86ISD.UNPCKH,
			X86ISD.VPERMILPV, X86ISD.VPERMILPI, X86ISD.VPERMI, X86ISD.VPERMV, X86ISD.VPERMV3, X86ISD.VBROADCAST:
			return false;
		// SSE comparisons handle all icmp/fcmp cases.
		// TODO: Add CMPM/MM with test coverage.
		case X86ISD.CMPP, X86ISD.PCMPEQ, X86ISD.PCMPGT:
			return false;
		// SSE signbit extraction.
		case X86ISD.MOVMSK:
			return false;
		// GFNI instructions.
		case X86ISD.GF2P8AFFINEINVQB, X86ISD.GF2P8AFFINEQB, X86ISD.GF2P8MULB:
			return false;
		case ISD.INTRINSIC_WO_CHAIN:
			switch (IntrinsicName(op.mNode, 0))
			{
			case "llvm.x86.sse2.pmadd.wd", "llvm.x86.avx2.pmadd.wd", "llvm.x86.avx512.pmaddw.d.512", "llvm.x86.ssse3.pmadd.ub.sw.128", "llvm.x86.avx2.pmadd.ub.sw",
				"llvm.x86.avx512.pmaddubs.w.512":
				return false;
			case "llvm.x86.avx512.vpermi2var.d.128", "llvm.x86.avx512.vpermi2var.d.256", "llvm.x86.avx512.vpermi2var.d.512", "llvm.x86.avx512.vpermi2var.hi.128",
				"llvm.x86.avx512.vpermi2var.hi.256", "llvm.x86.avx512.vpermi2var.hi.512", "llvm.x86.avx512.vpermi2var.pd.128", "llvm.x86.avx512.vpermi2var.pd.256",
				"llvm.x86.avx512.vpermi2var.pd.512", "llvm.x86.avx512.vpermi2var.ps.128", "llvm.x86.avx512.vpermi2var.ps.256", "llvm.x86.avx512.vpermi2var.ps.512",
				"llvm.x86.avx512.vpermi2var.q.128", "llvm.x86.avx512.vpermi2var.q.256", "llvm.x86.avx512.vpermi2var.q.512", "llvm.x86.avx512.vpermi2var.qi.128",
				"llvm.x86.avx512.vpermi2var.qi.256", "llvm.x86.avx512.vpermi2var.qi.512":
				return false;
			}
		}
		return base.CanCreateUndefOrPoisonForTargetNode(op, demandedElts, dag, poisonOnly, considerFlags, depth);
	}

	public override bool IsSplatValueForTargetNode(SDValue op, APInt demandedElts, ref APInt undefElts, SelectionDAG dag, int depth)
	{
		let numElts = demandedElts.Width;
		int32 opc = op.Opcode;
		switch (opc)
		{
		case X86ISD.VBROADCAST, X86ISD.VBROADCAST_LOAD:
			undefElts = APInt.Zero(numElts);
			return true;
		}
		return base.IsSplatValueForTargetNode(op, demandedElts, ref undefElts, dag, depth);
	}

	/// Helper to peek through bitops/trunc/setcc to determine size of source vector.
	/// Allows combineBitcastvxi1 to determine what size vector generated a <X x i1>.
	static bool CheckBitcastSrcVectorSize(SDValue src, int size, bool allowTruncate, int depth)
	{
		// Limit recursion.
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return false;
		switch (src.Opcode)
		{
		case ISD.TRUNCATE:
			if (!allowTruncate)
				return false;
			fallthrough;
		case ISD.SETCC:
			return src[0].Bits == size;
		case ISD.FREEZE:
			return CheckBitcastSrcVectorSize(src[0], size, allowTruncate, depth + 1);
		case ISD.AND, ISD.XOR, ISD.OR:
			return CheckBitcastSrcVectorSize(src[0], size, allowTruncate, depth + 1) && CheckBitcastSrcVectorSize(src[1], size, allowTruncate, depth + 1);
		case ISD.SELECT, ISD.VSELECT:
			return (src[0].ScalarBits == 1) && CheckBitcastSrcVectorSize(src[1], size, allowTruncate, depth + 1) &&
				CheckBitcastSrcVectorSize(src[2], size, allowTruncate, depth + 1);
		case ISD.BUILD_VECTOR:
			return SDPattern.IsBuildVectorAllZeros(src.mNode) || SDPattern.IsBuildVectorAllOnes(src.mNode);
		}
		return false;
	}
}
