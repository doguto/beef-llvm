// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/GlobalISel/GISelValueTracking.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Provides analysis for querying information about bits of values during GlobalISel. What targets can add is left out: no supported one does.
class GISelValueTracking
{
	MachineFunction mMF;
	MachineRegisterInfo mMRI;
	/// Nothing is known behind so many instructions.
	readonly int mMaxDepth;

	public this(MachineFunction func)
	{
		mMF = func;
		mMRI = func.mRegInfo;
		mMaxDepth = (func.TargetMachine.mOptLevel == .None) ? 2 : 6;
	}

	public KnownBits GetKnownBits(MachineInstr mi)
	{
		return GetKnownBits(mi[0].Reg);
	}

	public KnownBits GetKnownBits(Register r)
	{
		let ty = mMRI.GetType(r);
		// Since the number of lanes in a scalable vector is unknown at compile time,
		// we track one bit which is implicitly broadcast to all lanes.  This means
		// that all lanes in a scalable vector are considered demanded.
		let demandedElts = ty.IsFixedVector ? APInt.AllOnes(ty.Count) : APInt(1, 1);
		return GetKnownBits(r, demandedElts);
	}

	public KnownBits GetKnownBits(Register r, APInt demandedElts, int depth = 0)
	{
		KnownBits known = default;
		ComputeKnownBitsImpl(r, ref known, demandedElts, depth);
		return known;
	}

	public bool SignBitIsZero(Register r)
	{
		let ty = mMRI.GetType(r);
		let bitWidth = ty.ScalarBits;
		return APInt.SignedMin(bitWidth).IsSubsetOf(GetKnownZeroes(r));
	}

	public APInt GetKnownZeroes(Register r) => GetKnownBits(r).mZero;

	public APInt GetKnownOnes(Register r) => GetKnownBits(r).mOne;

	/// Compute known bits for the intersection of \p Src0 and \p Src1
	public void ComputeKnownBitsMin(Register src0, Register src1, ref KnownBits known, APInt demandedElts, int depth = 0)
	{
		// Test src1 first, since we canonicalize simpler expressions to the RHS.
		ComputeKnownBitsImpl(src1, ref known, demandedElts, depth);
		// If we don't know any bits, early out.
		if (known.IsUnknown)
			return;
		KnownBits known2 = default;
		ComputeKnownBitsImpl(src0, ref known2, demandedElts, depth);
		// Only known if known in both the LHS and RHS.
		known = known.IntersectWith(known2);
	}

	/// Bitfield extract is computed as (Src >> Offset) & Mask, where Mask is
	/// created using Width. Use this function when the inputs are KnownBits
	/// objects. TODO: Move this KnownBits.h if this is usable in more cases.
	public static KnownBits ExtractBits(int bitWidth, KnownBits srcOpKnown, KnownBits offsetKnown, KnownBits widthKnown)
	{
		var mask = KnownBits(bitWidth);
		mask.mZero = APInt.BitsSetFrom(bitWidth, (int)widthKnown.MaxValue.LimitedValue((uint64)bitWidth));
		mask.mOne = APInt.LowBitsSet(bitWidth, (int)widthKnown.MinValue.LimitedValue((uint64)bitWidth));
		return KnownBits.LShr(srcOpKnown, offsetKnown) & mask;
	}

	public void ComputeKnownBitsImpl(Register r, ref KnownBits known, APInt demandedElts, int depth = 0)
	{
		let mi = mMRI.GetVirtualDef(r);
		int opcode = mi.Opcode;
		let dstTy = mMRI.GetType(r);
		// Handle the case where this is called on a register that does not have a
		// type constraint. For example, it may be post-ISel or this target might not
		// preserve the type when early-selecting instructions.
		if (!dstTy.IsValid)
		{
			known = KnownBits();
			return;
		}
		let bitWidth = dstTy.ScalarBits;
		known = KnownBits(bitWidth);
		// Don't know anything
		// Depth may get bigger than max depth if it gets passed to a different
		// GISelValueTracking object.
		// This may happen when say a generic part uses a GISelValueTracking object
		// with some max depth, but then we hit TL.computeKnownBitsForTargetInstr
		// which creates a new GISelValueTracking object with a different and smaller
		// depth. If we just check for equality, we would never exit if the depth
		// that is passed down to the target specific GISelValueTracking object is
		// already bigger than its max depth.
		if (depth >= mMaxDepth)
			return;
		if (demandedElts.IsZero)
			return;
		// No demanded elts, better to assume we don't know anything.
		KnownBits known2 = default;
		switch (opcode)
		{
		case TargetOpcode.G_BUILD_VECTOR:
			// Collect the known bits that are shared by every demanded vector element.
			known.mZero.SetAllBits();
			known.mOne.SetAllBits();
			for (int i < mi.NumOperands - 1)
			{
				if (!(demandedElts[i]))
					continue;
				ComputeKnownBitsImpl(mi[i + 1].Reg, ref known2, APInt(1, 1), depth + 1);
				// Known bits are the values that are shared by every demanded element.
				known = known.IntersectWith(known2);
				// If we don't know any bits, early out.
				if (known.IsUnknown)
					break;
			}
		case TargetOpcode.G_SPLAT_VECTOR:
			ComputeKnownBitsImpl(mi[1].Reg, ref known, APInt(1, 1), depth + 1);
			// Implicitly truncate the bits to match the official semantics of
			// G_SPLAT_VECTOR.
			known = known.Trunc(bitWidth);
		case TargetOpcode.COPY, TargetOpcode.G_PHI, TargetOpcode.PHI:
			known.mOne = APInt.AllOnes(bitWidth);
			known.mZero = APInt.AllOnes(bitWidth);
			// Destination registers should not have subregisters at this
			// point of the pipeline, otherwise the main live-range will be
			// defined more than once, which is against SSA.
			// PHI's operand are a mix of registers and basic blocks interleaved.
			// We only care about the register ones.
			for (int idx = 1; idx < mi.NumOperands; idx += 2)
			{
				let src = mi[idx];
				let srcReg = src.Reg;
				let srcTy = mMRI.GetType(srcReg);
				// Look through trivial copies and phis but don't look through trivial
				// copies or phis of the form `%1:(s32) = OP %0:gpr32`, known-bits
				// analysis is currently unable to determine the bit width of a
				// register class.
				// We can't use NoSubRegister by name as it's defined by each target but
				// it's always defined to be 0 by tablegen.
				if (srcReg.IsVirtual && (src.SubReg == 0) && srcTy.IsValid)
				{
					// In case we're forwarding from a vector register to a non-vector
					// register we need to update the demanded elements to reflect this
					// before recursing.
					let nowDemandedElts = (srcTy.IsFixedVector && !dstTy.IsFixedVector) ? APInt.AllOnes(srcTy.Count) : demandedElts;
					// Known to be APInt(1, 1)
					// For COPYs we don't do anything, don't increase the depth.
					ComputeKnownBitsImpl(srcReg, ref known2, nowDemandedElts, depth + ((opcode != TargetOpcode.COPY) ? 1 : 0));
					known2 = known2.AnyExtOrTrunc(bitWidth);
					known = known.IntersectWith(known2);
					// If we reach a point where we don't know anything
					// just stop looking through the operands.
					if (known.IsUnknown)
						break;
				}
				else
				{
					// We know nothing.
					known = KnownBits(bitWidth);
					break;
				}
			}
		case TargetOpcode.G_CONSTANT:
			known = KnownBits.MakeConstant(mi[1].CImm.mValue);
		case TargetOpcode.G_FRAME_INDEX:
			let frameIdx = mi[1].Index;
			known.mZero.SetLowBits(MathExtras.Log2(mMF.mFrame[frameIdx].mAlign));
		case TargetOpcode.G_SUB:
			ComputeKnownBitsImpl(mi[1].Reg, ref known, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[2].Reg, ref known2, demandedElts, depth + 1);
			known = KnownBits.Sub(known, known2);
		case TargetOpcode.G_XOR:
			ComputeKnownBitsImpl(mi[2].Reg, ref known, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[1].Reg, ref known2, demandedElts, depth + 1);
			known ^= known2;
		case TargetOpcode.G_PTR_ADD:
			if (dstTy.IsVector)
				break;
			// G_PTR_ADD is like G_ADD. FIXME: Is this true for all targets?
			fallthrough;
		case TargetOpcode.G_ADD:
			ComputeKnownBitsImpl(mi[1].Reg, ref known, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[2].Reg, ref known2, demandedElts, depth + 1);
			known = KnownBits.Add(known, known2);
		case TargetOpcode.G_AND:
			// If either the LHS or the RHS are Zero, the result is zero.
			ComputeKnownBitsImpl(mi[2].Reg, ref known, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[1].Reg, ref known2, demandedElts, depth + 1);
			known &= known2;
		case TargetOpcode.G_OR:
			// If either the LHS or the RHS are Zero, the result is zero.
			ComputeKnownBitsImpl(mi[2].Reg, ref known, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[1].Reg, ref known2, demandedElts, depth + 1);
			known |= known2;
		case TargetOpcode.G_MUL:
			ComputeKnownBitsImpl(mi[2].Reg, ref known, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[1].Reg, ref known2, demandedElts, depth + 1);
			known = KnownBits.Mul(known, known2);
		case TargetOpcode.G_UMULH:
			ComputeKnownBitsImpl(mi[2].Reg, ref known, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[1].Reg, ref known2, demandedElts, depth + 1);
			known = KnownBits.Mulhu(known, known2);
		case TargetOpcode.G_SMULH:
			ComputeKnownBitsImpl(mi[2].Reg, ref known, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[1].Reg, ref known2, demandedElts, depth + 1);
			known = KnownBits.Mulhs(known, known2);
		case TargetOpcode.G_SELECT:
			ComputeKnownBitsMin(mi[2].Reg, mi[3].Reg, ref known, demandedElts, depth + 1);
		case TargetOpcode.G_SMIN:
			// TODO: Handle clamp pattern with number of sign bits
			KnownBits knownRHS = default;
			ComputeKnownBitsImpl(mi[1].Reg, ref known, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[2].Reg, ref knownRHS, demandedElts, depth + 1);
			known = KnownBits.SMin(known, knownRHS);
		case TargetOpcode.G_SMAX:
			// TODO: Handle clamp pattern with number of sign bits
			KnownBits knownRHS = default;
			ComputeKnownBitsImpl(mi[1].Reg, ref known, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[2].Reg, ref knownRHS, demandedElts, depth + 1);
			known = KnownBits.SMax(known, knownRHS);
		case TargetOpcode.G_UMIN:
			KnownBits knownRHS = default;
			ComputeKnownBitsImpl(mi[1].Reg, ref known, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[2].Reg, ref knownRHS, demandedElts, depth + 1);
			known = KnownBits.UMin(known, knownRHS);
		case TargetOpcode.G_UMAX:
			KnownBits knownRHS = default;
			ComputeKnownBitsImpl(mi[1].Reg, ref known, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[2].Reg, ref knownRHS, demandedElts, depth + 1);
			known = KnownBits.UMax(known, knownRHS);
		case TargetOpcode.G_FCMP, TargetOpcode.G_ICMP:
			if (dstTy.IsVector)
				break;
			if ((!dstTy.IsVector) && (bitWidth > 1))
				known.mZero.SetBitsFrom(1);
		case TargetOpcode.G_SEXT:
			ComputeKnownBitsImpl(mi[1].Reg, ref known, demandedElts, depth + 1);
			// If the sign bit is known to be zero or one, then sext will extend
			// it to the top bits, else it will just zext.
			known = known.SExt(bitWidth);
		case TargetOpcode.G_ASSERT_SEXT, TargetOpcode.G_SEXT_INREG:
			ComputeKnownBitsImpl(mi[1].Reg, ref known, demandedElts, depth + 1);
			known = known.SextInReg(mi[2].Imm);
		case TargetOpcode.G_ANYEXT:
			ComputeKnownBitsImpl(mi[1].Reg, ref known, demandedElts, depth + 1);
			known = known.AnyExt(bitWidth);
		case TargetOpcode.G_LOAD:
			let mmo = mi.MemOperands[0];
			var knownRange = KnownBits(mmo.mType.ScalarBits);
			let ranges = mmo.mRanges;
			if (ranges != null)
				ValueTracking.ComputeKnownBitsFromRangeMetadata(ranges, ref knownRange);
			known = knownRange.AnyExt(known.BitWidth);
		case TargetOpcode.G_SEXTLOAD, TargetOpcode.G_ZEXTLOAD:
			if (dstTy.IsVector)
				break;
			let mmo = mi.MemOperands[0];
			var knownRange = KnownBits(mmo.mType.ScalarBits);
			let ranges = mmo.mRanges;
			if (ranges != null)
				ValueTracking.ComputeKnownBitsFromRangeMetadata(ranges, ref knownRange);
			known = (opcode == TargetOpcode.G_SEXTLOAD) ? knownRange.SExt(known.BitWidth) : knownRange.ZExt(known.BitWidth);
		case TargetOpcode.G_ASHR:
			KnownBits lhsKnown = default;
			KnownBits rhsKnown = default;
			ComputeKnownBitsImpl(mi[1].Reg, ref lhsKnown, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[2].Reg, ref rhsKnown, demandedElts, depth + 1);
			known = KnownBits.AShr(lhsKnown, rhsKnown);
		case TargetOpcode.G_LSHR:
			KnownBits lhsKnown = default;
			KnownBits rhsKnown = default;
			ComputeKnownBitsImpl(mi[1].Reg, ref lhsKnown, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[2].Reg, ref rhsKnown, demandedElts, depth + 1);
			known = KnownBits.LShr(lhsKnown, rhsKnown);
		case TargetOpcode.G_SHL:
			KnownBits lhsKnown = default;
			KnownBits rhsKnown = default;
			ComputeKnownBitsImpl(mi[1].Reg, ref lhsKnown, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[2].Reg, ref rhsKnown, demandedElts, depth + 1);
			known = KnownBits.Shl(lhsKnown, rhsKnown);
		case TargetOpcode.G_INTTOPTR, TargetOpcode.G_PTRTOINT:
			if (dstTy.IsVector)
				break;
			// Fall through and handle them the same as zext/trunc.
			fallthrough;
		case TargetOpcode.G_ZEXT, TargetOpcode.G_TRUNC:
			let srcReg = mi[1].Reg;
			ComputeKnownBitsImpl(srcReg, ref known, demandedElts, depth + 1);
			known = known.ZExtOrTrunc(bitWidth);
		case TargetOpcode.G_ASSERT_ZEXT:
			let srcReg = mi[1].Reg;
			ComputeKnownBitsImpl(srcReg, ref known, demandedElts, depth + 1);
			int srcBitWidth = mi[2].Imm;
			let inMask = APInt.LowBitsSet(bitWidth, srcBitWidth);
			known.mZero |= ~inMask;
			known.mOne &= ~known.mZero;
		case TargetOpcode.G_ASSERT_ALIGN:
			int64 logOfAlign = MathExtras.Log2((uint64)mi[2].Imm);
			// TODO: Should use maximum with source
			// If a node is guaranteed to be aligned, set low zero bits accordingly as
			// well as clearing one bits.
			known.mZero.SetLowBits(logOfAlign);
			known.mOne.ClearLowBits(logOfAlign);
		case TargetOpcode.G_MERGE_VALUES:
			let numOps = mi.NumOperands;
			int opSize = mMRI.GetType(mi[1].Reg).Bits;
			for (int i < numOps - 1)
			{
				KnownBits srcOpKnown = default;
				ComputeKnownBitsImpl(mi[i + 1].Reg, ref srcOpKnown, demandedElts, depth + 1);
				known.InsertBits(srcOpKnown, i * opSize);
			}
		case TargetOpcode.G_UNMERGE_VALUES:
			let numOps = mi.NumOperands;
			let srcReg = mi[numOps - 1].Reg;
			let srcTy = mMRI.GetType(srcReg);
			if (srcTy.IsVector && (srcTy.ScalarType != dstTy.ScalarType))
				return;
			// TODO: Handle vector->subelement unmerges
			// Figure out the result operand index
			int dstIdx = 0;
			for (; (dstIdx != (numOps - 1)) && (mi[dstIdx].Reg != r); ++dstIdx)
			{
			}
			var subDemandedElts = demandedElts;
			if (srcTy.IsVector)
			{
				int dstLanes = dstTy.IsVector ? dstTy.Count : 1;
				subDemandedElts = demandedElts.ZExt(srcTy.Count).Shl(dstIdx * dstLanes);
			}
			KnownBits srcOpKnown = default;
			ComputeKnownBitsImpl(srcReg, ref srcOpKnown, subDemandedElts, depth + 1);
			if (srcTy.IsVector)
				known = srcOpKnown;
			else
				known = srcOpKnown.ExtractBits(bitWidth, bitWidth * dstIdx);
		case TargetOpcode.G_BSWAP:
			let srcReg = mi[1].Reg;
			ComputeKnownBitsImpl(srcReg, ref known, demandedElts, depth + 1);
			known = known.ByteSwap();
		case TargetOpcode.G_BITREVERSE:
			let srcReg = mi[1].Reg;
			ComputeKnownBitsImpl(srcReg, ref known, demandedElts, depth + 1);
			known = known.ReverseBits();
		case TargetOpcode.G_CTPOP:
			ComputeKnownBitsImpl(mi[1].Reg, ref known2, demandedElts, depth + 1);
			// We can bound the space the count needs.  Also, bits known to be zero
			// can't contribute to the population.
			let bitsPossiblySet = known2.CountMaxPopulation;
			let lowBits = MathExtras.BitWidth((.)bitsPossiblySet);
			known.mZero.SetBitsFrom(lowBits);
			// TODO: we could bound Known.One using the lower bound on the number of
			// bits which might be set provided by popcnt KnownOne2.
		case TargetOpcode.G_UBFX:
			KnownBits srcOpKnown = default;
			KnownBits offsetKnown = default;
			KnownBits widthKnown = default;
			ComputeKnownBitsImpl(mi[1].Reg, ref srcOpKnown, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[2].Reg, ref offsetKnown, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[3].Reg, ref widthKnown, demandedElts, depth + 1);
			known = ExtractBits(bitWidth, srcOpKnown, offsetKnown, widthKnown);
		case TargetOpcode.G_SBFX:
			KnownBits srcOpKnown = default;
			KnownBits offsetKnown = default;
			KnownBits widthKnown = default;
			ComputeKnownBitsImpl(mi[1].Reg, ref srcOpKnown, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[2].Reg, ref offsetKnown, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[3].Reg, ref widthKnown, demandedElts, depth + 1);
			offsetKnown = offsetKnown.SExt(bitWidth);
			widthKnown = widthKnown.SExt(bitWidth);
			known = ExtractBits(bitWidth, srcOpKnown, offsetKnown, widthKnown);
			// Sign extend the extracted value using shift left and arithmetic shift
			// right.
			let extKnown = KnownBits.MakeConstant(APInt(bitWidth, (uint64)bitWidth));
			let shiftKnown = KnownBits.Sub(extKnown, widthKnown);
			known = KnownBits.AShr(KnownBits.Shl(known, shiftKnown), shiftKnown);
		case TargetOpcode.G_UADDO, TargetOpcode.G_UADDE, TargetOpcode.G_SADDO, TargetOpcode.G_SADDE:
			if (mi[1].Reg == r)
			{
				// If we know the result of a compare has the top bits zero, use this
				// info.
				if ((!dstTy.IsVector) && (bitWidth > 1))
					known.mZero.SetBitsFrom(1);
				break;
			}
			// With [US]ADDE, a carry bit may be added in.
			var carry = KnownBits(1);
			if ((opcode == TargetOpcode.G_UADDE) || (opcode == TargetOpcode.G_SADDE))
			{
				ComputeKnownBitsImpl(mi[4].Reg, ref carry, demandedElts, depth + 1);
				// Carry has bit width 1
				carry = carry.Trunc(1);
			}
			else
				carry.SetAllZero();
			ComputeKnownBitsImpl(mi[2].Reg, ref known, demandedElts, depth + 1);
			ComputeKnownBitsImpl(mi[3].Reg, ref known2, demandedElts, depth + 1);
			known = KnownBits.ComputeForAddCarry(known, known2, carry);
		case TargetOpcode.G_USUBO, TargetOpcode.G_USUBE, TargetOpcode.G_SSUBO, TargetOpcode.G_SSUBE, TargetOpcode.G_UMULO, TargetOpcode.G_SMULO:
			if (mi[1].Reg == r)
			{
				// If we know the result of a compare has the top bits zero, use this
				// info.
				if ((!dstTy.IsVector) && (bitWidth > 1))
					known.mZero.SetBitsFrom(1);
			}
		case TargetOpcode.G_CTLZ, TargetOpcode.G_CTLZ_ZERO_UNDEF:
			KnownBits srcOpKnown = default;
			ComputeKnownBitsImpl(mi[1].Reg, ref srcOpKnown, demandedElts, depth + 1);
			// If we have a known 1, its position is our upper bound.
			let possibleLZ = srcOpKnown.CountMaxLeadingZeros;
			let lowBits = MathExtras.BitWidth((.)possibleLZ);
			known.mZero.SetBitsFrom(lowBits);
		case TargetOpcode.G_EXTRACT_VECTOR_ELT:
			let extract = mi;
			let inVec = extract[1].Reg;
			let eltNo = extract[2].Reg;
			let constEltNo = GISel.GetIConstantVRegVal(eltNo, mMRI);
			let vecVT = mMRI.GetType(inVec);
			// computeKnownBits not yet implemented for scalable vectors.
			if (vecVT.IsScalableVector)
				break;
			let eltBitWidth = vecVT.ScalarBits;
			int numSrcElts = vecVT.Count;
			// A return type different from the vector's element type may lead to
			// issues with pattern selection. Bail out to avoid that.
			if (bitWidth > eltBitWidth)
				break;
			known.mZero.SetAllBits();
			known.mOne.SetAllBits();
			// If we know the element index, just demand that vector element, else for
			// an unknown element index, ignore DemandedElts and demand them all.
			var demandedSrcElts = APInt.AllOnes(numSrcElts);
			if (constEltNo.HasValue && constEltNo.Value.ULt((uint64)numSrcElts))
				demandedSrcElts = APInt.OneBit(numSrcElts, (int)constEltNo.Value.ZExtValue);
			ComputeKnownBitsImpl(inVec, ref known, demandedSrcElts, depth + 1);
		case TargetOpcode.G_SHUFFLE_VECTOR:
			APInt demandedLHS = default;
			APInt demandedRHS = default;
			// Collect the known bits that are shared by every vector element referenced
			// by the shuffle.
			int numElts = mMRI.GetType(mi[1].Reg).Count;
			if (!VectorUtils.GetShuffleDemandedElts(numElts, mi[3].Shuffle, demandedElts, ref demandedLHS, ref demandedRHS))
				break;
			// Known bits are the values that are shared by every demanded element.
			known.mZero.SetAllBits();
			known.mOne.SetAllBits();
			if (!demandedLHS.IsZero)
			{
				ComputeKnownBitsImpl(mi[1].Reg, ref known2, demandedLHS, depth + 1);
				known = known.IntersectWith(known2);
			}
			// If we don't know any bits, early out.
			if (known.IsUnknown)
				break;
			if (!demandedRHS.IsZero)
			{
				ComputeKnownBitsImpl(mi[2].Reg, ref known2, demandedRHS, depth + 1);
				known = known.IntersectWith(known2);
			}
		case TargetOpcode.G_CONCAT_VECTORS:
			if (mMRI.GetType(mi[0].Reg).IsScalableVector)
				break;
			// Split DemandedElts and test each of the demanded subvectors.
			known.mZero.SetAllBits();
			known.mOne.SetAllBits();
			int numSubVectorElts = mMRI.GetType(mi[1].Reg).Count;
			for (int i < mi.NumOperands - 1)
			{
				let demandedSub = demandedElts.Extract(numSubVectorElts, i * numSubVectorElts);
				if (!demandedSub.IsZero)
				{
					ComputeKnownBitsImpl(mi[i + 1].Reg, ref known2, demandedSub, depth + 1);
					known = known.IntersectWith(known2);
				}
				// If we don't know any bits, early out.
				if (known.IsUnknown)
					break;
			}
		case TargetOpcode.G_ABS:
			let srcReg = mi[1].Reg;
			ComputeKnownBitsImpl(srcReg, ref known, demandedElts, depth + 1);
			known = known.Abs();
			known.mZero.SetHighBits(ComputeNumSignBits(srcReg, demandedElts, depth + 1) - 1);
		default:
		}
	}

	/// Compute number of sign bits for the intersection of \p Src0 and \p Src1
	public int ComputeNumSignBitsMin(Register src0, Register src1, APInt demandedElts, int depth = 0)
	{
		// Test src1 first, since we canonicalize simpler expressions to the RHS.
		let src1SignBits = ComputeNumSignBits(src1, demandedElts, depth);
		if (src1SignBits == 1)
			return 1;
		return Math.Min(ComputeNumSignBits(src0, demandedElts, depth), src1SignBits);
	}

	/// Compute the known number of sign bits with attached range metadata in the
	/// memory operand. If this is an extending load, accounts for the behavior of
	/// the high bits.
	public static int ComputeNumSignBitsFromRangeMetadata(MachineInstr ld, int tyBits)
	{
		let ranges = ld.MemOperands[0].mRanges;
		if (ranges == null)
			return 1;
		var cr = ConstantRange.GetConstantRangeFromMetadata(ranges);
		if (tyBits > cr.BitWidth)
		{
			switch (ld.Opcode)
			{
			case TargetOpcode.G_SEXTLOAD:
				cr = cr.SignExtend((uint32)tyBits);
			case TargetOpcode.G_ZEXTLOAD:
				cr = cr.ZeroExtend((uint32)tyBits);
			default:
				break;
			}
		}
		return Math.Min(cr.SignedMin.NumSignBits, cr.SignedMax.NumSignBits);
	}

	public int ComputeNumSignBits(Register r, APInt demandedElts, int depth = 0)
	{
		let mi = mMRI.GetVirtualDef(r);
		int opcode = mi.Opcode;
		if (opcode == TargetOpcode.G_CONSTANT)
			return mi[1].CImm.mValue.NumSignBits;
		if (depth == mMaxDepth)
			return 1;
		if (demandedElts.IsZero)
			return 1;
		// No demanded elts, better to assume we don't know anything.
		let dstTy = mMRI.GetType(r);
		let tyBits = dstTy.ScalarBits;
		// Handle the case where this is called on a register that does not have a
		// type constraint. This is unlikely to occur except by looking through copies
		// but it is possible for the initial register being queried to be in this
		// state.
		if (!dstTy.IsValid)
			return 1;
		int firstAnswer = 1;
		switch (opcode)
		{
		case TargetOpcode.COPY:
			let src = mi[1];
			if (src.Reg.IsVirtual && (src.SubReg == 0) && mMRI.GetType(src.Reg).IsValid)
			{
				// Don't increment Depth for this one since we didn't do any work.
				return ComputeNumSignBits(src.Reg, demandedElts, depth);
			}
			return 1;
		case TargetOpcode.G_SEXT:
			let src = mi[1].Reg;
			let srcTy = mMRI.GetType(src);
			int tmp = dstTy.ScalarBits - srcTy.ScalarBits;
			return ComputeNumSignBits(src, demandedElts, depth + 1) + tmp;
		case TargetOpcode.G_ASSERT_SEXT, TargetOpcode.G_SEXT_INREG:
			// Max of the input and what this extends.
			let src = mi[1].Reg;
			int srcBits = mi[2].Imm;
			int inRegBits = (tyBits - srcBits) + 1;
			return Math.Max(ComputeNumSignBits(src, demandedElts, depth + 1), inRegBits);
		case TargetOpcode.G_LOAD:
			let ld = mi;
			if (!demandedElts.IsOne)
				break;
			return ComputeNumSignBitsFromRangeMetadata(ld, tyBits);
		case TargetOpcode.G_SEXTLOAD:
			let ld = mi;
			// FIXME: We need an in-memory type representation.
			if (dstTy.IsVector)
				return 1;
			let numBits = ComputeNumSignBitsFromRangeMetadata(ld, tyBits);
			if (numBits != 1)
				return numBits;
			// e.g. i16->i32 = '17' bits known.
			let mmo = mi.MemOperands[0];
			return (tyBits - mmo.SizeInBits) + 1;
		case TargetOpcode.G_ZEXTLOAD:
			let ld = mi;
			// FIXME: We need an in-memory type representation.
			if (dstTy.IsVector)
				return 1;
			let numBits = ComputeNumSignBitsFromRangeMetadata(ld, tyBits);
			if (numBits != 1)
				return numBits;
			// e.g. i16->i32 = '16' bits known.
			let mmo = mi.MemOperands[0];
			return tyBits - mmo.SizeInBits;
		case TargetOpcode.G_AND, TargetOpcode.G_OR, TargetOpcode.G_XOR:
			let src1 = mi[1].Reg;
			let src1NumSignBits = ComputeNumSignBits(src1, demandedElts, depth + 1);
			if (src1NumSignBits != 1)
			{
				let src2 = mi[2].Reg;
				let src2NumSignBits = ComputeNumSignBits(src2, demandedElts, depth + 1);
				firstAnswer = Math.Min(src1NumSignBits, src2NumSignBits);
			}
		case TargetOpcode.G_ASHR:
			let src1 = mi[1].Reg;
			let src2 = mi[2].Reg;
			firstAnswer = ComputeNumSignBits(src1, demandedElts, depth + 1);
			let c = GetValidMinimumShiftAmount(src2, demandedElts, depth + 1);
			if (c.HasValue)
				firstAnswer = (int)Math.Min((uint64)firstAnswer + c.Value, (uint64)tyBits);
		case TargetOpcode.G_SHL:
			let src1 = mi[1].Reg;
			let src2 = mi[2].Reg;
			let shAmtRange = GetValidShiftAmountRange(src2, demandedElts, depth + 1);
			if (shAmtRange.HasValue)
			{
				let maxShAmt = shAmtRange.Value.UnsignedMax.ZExtValue;
				let minShAmt = shAmtRange.Value.UnsignedMin.ZExtValue;
				let extMI = mMRI.GetVirtualDef(src1);
				int extOpc = extMI.Opcode;
				// Try to look through ZERO/SIGN/ANY_EXTEND. If all extended bits are
				// shifted out, then we can compute the number of sign bits for the
				// operand being extended. A future improvement could be to pass along the
				// "shifted left by" information in the recursive calls to
				// ComputeKnownSignBits. Allowing us to handle this more generically.
				if ((extOpc == TargetOpcode.G_SEXT) || (extOpc == TargetOpcode.G_ZEXT) || (extOpc == TargetOpcode.G_ANYEXT))
				{
					let extTy = mMRI.GetType(src1);
					let extendee = extMI[1].Reg;
					let extendeeTy = mMRI.GetType(extendee);
					uint64 sizeDiff = (uint64)(extTy.ScalarBits - extendeeTy.ScalarBits);
					if (sizeDiff <= minShAmt)
					{
						int tmp = (int)(sizeDiff + (uint64)ComputeNumSignBits(extendee, demandedElts, depth + 1));
						if (maxShAmt < (uint64)tmp)
							return (int)((uint64)tmp - maxShAmt);
					}
				}
				// shl destroys sign bits, ensure it doesn't shift out all sign bits.
				let tmp = ComputeNumSignBits(src1, demandedElts, depth + 1);
				if (maxShAmt < (uint64)tmp)
					return (int)((uint64)tmp - maxShAmt);
			}
		case TargetOpcode.G_TRUNC:
			let src = mi[1].Reg;
			let srcTy = mMRI.GetType(src);
			// Check if the sign bits of source go down as far as the truncated value.
			let dstTyBits = dstTy.ScalarBits;
			let numSrcBits = srcTy.ScalarBits;
			let numSrcSignBits = ComputeNumSignBits(src, demandedElts, depth + 1);
			if (numSrcSignBits > (numSrcBits - dstTyBits))
				return numSrcSignBits - (numSrcBits - dstTyBits);
		case TargetOpcode.G_SELECT:
			return ComputeNumSignBitsMin(mi[2].Reg, mi[3].Reg, demandedElts, depth + 1);
		case TargetOpcode.G_SMIN, TargetOpcode.G_SMAX, TargetOpcode.G_UMIN, TargetOpcode.G_UMAX:
			return ComputeNumSignBitsMin(mi[1].Reg, mi[2].Reg, demandedElts, depth + 1);
		case TargetOpcode.G_SADDO, TargetOpcode.G_SADDE, TargetOpcode.G_UADDO, TargetOpcode.G_UADDE, TargetOpcode.G_SSUBO, TargetOpcode.G_SSUBE,
			TargetOpcode.G_USUBO, TargetOpcode.G_USUBE, TargetOpcode.G_SMULO, TargetOpcode.G_UMULO:
			// If compares returns 0/-1, all bits are sign bits.
			// We know that we have an integer-based boolean since these operations
			// are only available for integer.
			if (mi[1].Reg == r)
			{
				if (dstTy.IsVector)
					return tyBits;
			}
		case TargetOpcode.G_SUB:
			let src2 = mi[2].Reg;
			let src2NumSignBits = ComputeNumSignBits(src2, demandedElts, depth + 1);
			if (src2NumSignBits == 1)
				return 1;
			// Early out.
			// Handle NEG.
			let src1 = mi[1].Reg;
			let known1 = GetKnownBits(src1, demandedElts, depth);
			if (known1.IsZero)
			{
				let known2 = GetKnownBits(src2, demandedElts, depth);
				// If the input is known to be 0 or 1, the output is 0/-1, which is all
				// sign bits set.
				if ((known2.mZero | APInt(tyBits, 1)).IsAllOnes)
					return tyBits;
				// If the input is known to be positive (the sign bit is known clear),
				// the output of the NEG has, at worst, the same number of sign bits as
				// the input.
				if (known2.IsNonNegative)
				{
					firstAnswer = src2NumSignBits;
					break;
				}
				// Otherwise, we treat this like a SUB.
			}
			let src1NumSignBits = ComputeNumSignBits(src1, demandedElts, depth + 1);
			if (src1NumSignBits == 1)
				return 1;
			// Early Out.
			// Sub can have at most one carry bit.  Thus we know that the output
			// is, at worst, one more bit than the inputs.
			firstAnswer = Math.Min(src1NumSignBits, src2NumSignBits) - 1;
		case TargetOpcode.G_ADD:
			let src2 = mi[2].Reg;
			let src2NumSignBits = ComputeNumSignBits(src2, demandedElts, depth + 1);
			if (src2NumSignBits <= 2)
				return 1;
			// Early out.
			let src1 = mi[1].Reg;
			let src1NumSignBits = ComputeNumSignBits(src1, demandedElts, depth + 1);
			if (src1NumSignBits == 1)
				return 1;
			// Early Out.
			// Special case decrementing a value (ADD X, -1):
			let known2 = GetKnownBits(src2, demandedElts, depth);
			if (known2.IsAllOnes)
			{
				let known1 = GetKnownBits(src1, demandedElts, depth);
				// If the input is known to be 0 or 1, the output is 0/-1, which is all
				// sign bits set.
				if ((known1.mZero | APInt(tyBits, 1)).IsAllOnes)
					return tyBits;
				// If we are subtracting one from a positive number, there is no carry
				// out of the result.
				if (known1.IsNonNegative)
				{
					firstAnswer = src1NumSignBits;
					break;
				}
				// Otherwise, we treat this like an ADD.
			}
			// Add can have at most one carry bit.  Thus we know that the output
			// is, at worst, one more bit than the inputs.
			firstAnswer = Math.Min(src1NumSignBits, src2NumSignBits) - 1;
		case TargetOpcode.G_FCMP, TargetOpcode.G_ICMP:
			if (tyBits == 1)
				break;
			if (dstTy.IsVector)
				return tyBits;
			// All bits are sign bits.
			// Every always-zero bit is a sign bit.
			return tyBits - 1;
		case TargetOpcode.G_BUILD_VECTOR:
			// Collect the known bits that are shared by every demanded vector element.
			firstAnswer = tyBits;
			let singleDemandedElt = APInt(1, 1);
			for (int i < mi.NumOperands - 1)
			{
				if (!(demandedElts[i]))
					continue;
				let tmp2 = ComputeNumSignBits(mi[i + 1].Reg, singleDemandedElt, depth + 1);
				firstAnswer = Math.Min(firstAnswer, tmp2);
				// If we don't know any bits, early out.
				if (firstAnswer == 1)
					break;
			}
		case TargetOpcode.G_CONCAT_VECTORS:
			if (mMRI.GetType(mi[0].Reg).IsScalableVector)
				break;
			firstAnswer = tyBits;
			// Determine the minimum number of sign bits across all demanded
			// elts of the input vectors. Early out if the result is already 1.
			int numSubVectorElts = mMRI.GetType(mi[1].Reg).Count;
			for (int i < mi.NumOperands - 1)
			{
				let demandedSub = demandedElts.Extract(numSubVectorElts, i * numSubVectorElts);
				if (demandedSub.IsZero)
					continue;
				let tmp2 = ComputeNumSignBits(mi[i + 1].Reg, demandedSub, depth + 1);
				firstAnswer = Math.Min(firstAnswer, tmp2);
				// If we don't know any bits, early out.
				if (firstAnswer == 1)
					break;
			}
		case TargetOpcode.G_SHUFFLE_VECTOR:
			// Collect the minimum number of sign bits that are shared by every vector
			// element referenced by the shuffle.
			APInt demandedLHS = default;
			APInt demandedRHS = default;
			let src1 = mi[1].Reg;
			int numElts = mMRI.GetType(src1).Count;
			if (!VectorUtils.GetShuffleDemandedElts(numElts, mi[3].Shuffle, demandedElts, ref demandedLHS, ref demandedRHS))
				return 1;
			if (!demandedLHS.IsZero)
				firstAnswer = ComputeNumSignBits(src1, demandedLHS, depth + 1);
			// If we don't know anything, early out and try computeKnownBits fall-back.
			if (firstAnswer == 1)
				break;
			if (!demandedRHS.IsZero)
			{
				let tmp2 = ComputeNumSignBits(mi[2].Reg, demandedRHS, depth + 1);
				firstAnswer = Math.Min(firstAnswer, tmp2);
			}
		case TargetOpcode.G_SPLAT_VECTOR:
			// Check if the sign bits of source go down as far as the truncated value.
			let src = mi[1].Reg;
			let numSrcSignBits = ComputeNumSignBits(src, APInt(1, 1), depth + 1);
			int numSrcBits = mMRI.GetType(src).Bits;
			if (numSrcSignBits > (numSrcBits - tyBits))
				return numSrcSignBits - (numSrcBits - tyBits);
		default:
		}
		// Finally, if we can prove that the top bits of the result are 0's or 1's,
		// use this information.
		let known = GetKnownBits(r, demandedElts, depth);
		APInt mask = default;
		if (known.IsNonNegative)
		{
			// sign bit is 0
			mask = known.mZero;
		}
		else if (known.IsNegative)
		{
			// sign bit is 1;
			mask = known.mOne;
		}
		else
		{
			// Nothing known.
			return firstAnswer;
		}
		// Okay, we know that the sign bit in Mask is set.  Use CLO to determine
		// the number of identical bits in the top of the input value.
		mask <<= (mask.Width - tyBits);
		return Math.Max(firstAnswer, mask.CountLeadingOnes());
	}

	public int ComputeNumSignBits(Register r, int depth = 0)
	{
		let ty = mMRI.GetType(r);
		let demandedElts = ty.IsFixedVector ? APInt.AllOnes(ty.Count) : APInt(1, 1);
		return ComputeNumSignBits(r, demandedElts, depth);
	}

	public ConstantRange? GetValidShiftAmountRange(Register r, APInt demandedElts, int depth)
	{
		// Shifting more than the bitwidth is not valid.
		let mi = mMRI.GetVirtualDef(r);
		int opcode = mi.Opcode;
		let ty = mMRI.GetType(r);
		let bitWidth = ty.ScalarBits;
		if (opcode == TargetOpcode.G_CONSTANT)
		{
			let shAmt = mi[1].CImm.mValue;
			if (shAmt.UGe((uint64)bitWidth))
				return null;
			return ConstantRange(shAmt);
		}
		if (opcode == TargetOpcode.G_BUILD_VECTOR)
		{
			APInt? minAmt = null;
			APInt? maxAmt = null;
			for (int i < mi.NumOperands - 1)
			{
				if (!demandedElts[i])
					continue;
				let op = mMRI.GetVirtualDef(mi[i + 1].Reg);
				if (op.Opcode != TargetOpcode.G_CONSTANT)
				{
					minAmt = maxAmt = null;
					break;
				}
				let shAmt = op[1].CImm.mValue;
				if (shAmt.UGe((uint64)bitWidth))
					return null;
				if ((minAmt == null) || minAmt.Value.UGt(shAmt))
					minAmt = shAmt;
				if ((maxAmt == null) || maxAmt.Value.ULt(shAmt))
					maxAmt = shAmt;
			}
			if ((minAmt != null) && (maxAmt != null))
				return ConstantRange(minAmt.Value, maxAmt.Value + APInt(bitWidth, 1));
		}
		// Use computeKnownBits to find a hidden constant/knownbits (usually type
		// legalized). e.g. Hidden behind multiple bitcasts/build_vector/casts etc.
		let knownAmt = GetKnownBits(r, demandedElts, depth);
		if (knownAmt.MaxValue.ULt((uint64)bitWidth))
			return ConstantRange.FromKnownBits(knownAmt, false);
		return null;
	}

	public uint64? GetValidMinimumShiftAmount(Register r, APInt demandedElts, int depth = 0)
	{
		let amtRange = GetValidShiftAmountRange(r, demandedElts, depth);
		if (amtRange.HasValue)
			return amtRange.Value.UnsignedMin.ZExtValue;
		return null;
	}
}
