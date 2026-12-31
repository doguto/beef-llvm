// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/GlobalISel/LegalizationArtifactCombiner.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Combines the instructions that legalization leaves to connect types, such as G_TRUNC and G_ANYEXT, or merges.
class LegalizationArtifactCombiner
{
	MachineIRBuilder mBuilder;
	MachineRegisterInfo mMRI;
	LegalizerInfo mLI;
	GISelValueTracking mVT;

	public this(MachineIRBuilder builder, MachineRegisterInfo regInfo, LegalizerInfo info, GISelValueTracking tracking)
	{
		mBuilder = builder;
		mMRI = regInfo;
		mLI = info;
		mVT = tracking;
	}

	/// Whether the register comes from this cast, and of what.
	bool MatchCast(Register register, int opcode, ref Register source)
	{
		let inst = mMRI.GetVirtualDef(register);
		if ((inst == null) || (inst.Opcode != opcode))
			return false;
		source = inst[1].Reg;
		return true;
	}

	public static bool IsArtifactCast(int opc)
	{
		switch (opc)
		{
		case TargetOpcode.G_TRUNC, TargetOpcode.G_SEXT, TargetOpcode.G_ZEXT, TargetOpcode.G_ANYEXT:
			return true;
		default:
			return false;
		}
	}

	public bool TryCombineAnyExt(MachineInstr mi, List<MachineInstr> deadInsts, List<Register> updatedDefs, GISelObserverWrapper observer)
	{
		mBuilder.SetInstrAndDebugLoc(mi);
		let dstReg = mi[0].Reg;
		let srcReg = LookThroughCopyInstrs(mi[1].Reg);
		// aext(trunc x) - > aext/copy/trunc x
		Register truncSrc = default;
		if (MatchCast(srcReg, TargetOpcode.G_TRUNC, ref truncSrc))
		{
			if (mMRI.GetType(dstReg) == mMRI.GetType(truncSrc))
				ReplaceRegOrBuildCopy(dstReg, truncSrc, mMRI, mBuilder, updatedDefs, observer);
			else
				mBuilder.BuildAnyExtOrTrunc(dstReg, truncSrc);
			updatedDefs.Add(dstReg);
			MarkInstAndDefDead(mi, mMRI.GetVirtualDef(srcReg), deadInsts);
			return true;
		}
		// aext([asz]ext x) -> [asz]ext x
		Register extSrc = default;
		let extMI = mMRI.GetVirtualDef(srcReg);
		if (MatchCast(srcReg, TargetOpcode.G_ANYEXT, ref extSrc) || MatchCast(srcReg, TargetOpcode.G_SEXT, ref extSrc) || MatchCast(srcReg, TargetOpcode.G_ZEXT, ref extSrc))
		{
			mBuilder.BuildInstr(extMI.Opcode, dstReg, extSrc);
			updatedDefs.Add(dstReg);
			MarkInstAndDefDead(mi, extMI, deadInsts);
			return true;
		}
		// Try to fold aext(g_constant) when the larger constant type is legal.
		let srcMI = mMRI.GetVirtualDef(srcReg);
		if (srcMI.Opcode == TargetOpcode.G_CONSTANT)
		{
			let dstTy = mMRI.GetType(dstReg);
			if (IsInstLegal(LegalityQuery(TargetOpcode.G_CONSTANT, scope LLT[](dstTy))))
			{
				let cstVal = srcMI[1];
				let mergedLocation = DebugInfo.GetMergedLocation(mi.mDebugLoc, srcMI.mDebugLoc);
				// Set the debug location to the merged location of the SrcMI and the MI
				// if the aext fold is successful.
				mBuilder.mDebugLoc = mergedLocation;
				mBuilder.BuildConstant(dstReg, cstVal.CImm.mValue.SExt(dstTy.Bits));
				updatedDefs.Add(dstReg);
				MarkInstAndDefDead(mi, srcMI, deadInsts);
				return true;
			}
		}
		return TryFoldImplicitDef(mi, deadInsts, updatedDefs, observer);
	}

	public bool TryCombineZExt(MachineInstr mi, List<MachineInstr> deadInsts, List<Register> updatedDefs, GISelObserverWrapper observer)
	{
		mBuilder.SetInstrAndDebugLoc(mi);
		let dstReg = mi[0].Reg;
		let srcReg = LookThroughCopyInstrs(mi[1].Reg);
		// zext(trunc x) - > and (aext/copy/trunc x), mask
		// zext(sext x) -> and (sext x), mask
		Register truncSrc = default;
		Register sextSrc = default;
		if (MatchCast(srcReg, TargetOpcode.G_TRUNC, ref truncSrc) || MatchCast(srcReg, TargetOpcode.G_SEXT, ref sextSrc))
		{
			let dstTy = mMRI.GetType(dstReg);
			if (IsInstUnsupported(LegalityQuery(TargetOpcode.G_AND, scope LLT[](dstTy))) || IsConstantUnsupported(dstTy))
				return false;
			let srcTy = mMRI.GetType(srcReg);
			let maskVal = APInt.AllOnes(srcTy.ScalarBits);
			if (sextSrc.IsValid && (dstTy != mMRI.GetType(sextSrc)))
				sextSrc = mBuilder.BuildSExtOrTrunc(dstTy, sextSrc)[0].Reg;
			if (truncSrc.IsValid && (dstTy != mMRI.GetType(truncSrc)))
				truncSrc = mBuilder.BuildAnyExtOrTrunc(dstTy, truncSrc)[0].Reg;
			let extMaskVal = maskVal.ZExt(dstTy.ScalarBits);
			let andSrc = sextSrc.IsValid ? sextSrc : truncSrc;
			// Elide G_AND and mask constant if possible.
			// The G_AND would also be removed by the post-legalize redundant_and
			// combine, but in this very common case, eliding early and regardless of
			// OptLevel results in significant compile-time and O0 code-size
			// improvements. Inserting unnecessary instructions between boolean defs
			// and uses hinders a lot of folding during ISel.
			if ((mVT != null) && (mVT.GetKnownZeroes(andSrc) | extMaskVal).IsAllOnes)
				ReplaceRegOrBuildCopy(dstReg, andSrc, mMRI, mBuilder, updatedDefs, observer);
			else
			{
				let mask = mBuilder.BuildConstant(dstTy, extMaskVal);
				mBuilder.BuildAnd(dstReg, andSrc, mask);
			}
			MarkInstAndDefDead(mi, mMRI.GetVirtualDef(srcReg), deadInsts);
			return true;
		}
		// zext(zext x) -> (zext x)
		Register zextSrc = default;
		if (MatchCast(srcReg, TargetOpcode.G_ZEXT, ref zextSrc))
		{
			observer.ChangingInstr(mi);
			mi[1].Reg = zextSrc;
			observer.ChangedInstr(mi);
			updatedDefs.Add(dstReg);
			MarkDefDead(mi, mMRI.GetVirtualDef(srcReg), deadInsts);
			return true;
		}
		// Try to fold zext(g_constant) when the larger constant type is legal.
		let srcMI = mMRI.GetVirtualDef(srcReg);
		if (srcMI.Opcode == TargetOpcode.G_CONSTANT)
		{
			let dstTy = mMRI.GetType(dstReg);
			if (IsInstLegal(LegalityQuery(TargetOpcode.G_CONSTANT, scope LLT[](dstTy))))
			{
				let cstVal = srcMI[1];
				mBuilder.BuildConstant(dstReg, cstVal.CImm.mValue.ZExt(dstTy.Bits));
				updatedDefs.Add(dstReg);
				MarkInstAndDefDead(mi, srcMI, deadInsts);
				return true;
			}
		}
		return TryFoldImplicitDef(mi, deadInsts, updatedDefs, observer);
	}

	public bool TryCombineSExt(MachineInstr mi, List<MachineInstr> deadInsts, List<Register> updatedDefs, GISelObserverWrapper observer)
	{
		mBuilder.SetInstrAndDebugLoc(mi);
		let dstReg = mi[0].Reg;
		let srcReg = LookThroughCopyInstrs(mi[1].Reg);
		// sext(trunc x) - > (sext_inreg (aext/copy/trunc x), c)
		Register truncSrc = default;
		if (MatchCast(srcReg, TargetOpcode.G_TRUNC, ref truncSrc))
		{
			let dstTy = mMRI.GetType(dstReg);
			if (IsInstUnsupported(LegalityQuery(TargetOpcode.G_SEXT_INREG, scope LLT[](dstTy))))
				return false;
			let srcTy = mMRI.GetType(srcReg);
			uint64 sizeInBits = (uint64)srcTy.ScalarBits;
			if (dstTy != mMRI.GetType(truncSrc))
				truncSrc = mBuilder.BuildAnyExtOrTrunc(dstTy, truncSrc)[0].Reg;
			// Elide G_SEXT_INREG if possible. This is similar to eliding G_AND in
			// tryCombineZExt. Refer to the comment in tryCombineZExt for rationale.
			if ((mVT != null) && ((uint64)mVT.ComputeNumSignBits(truncSrc) > ((uint64)dstTy.ScalarBits - sizeInBits)))
				ReplaceRegOrBuildCopy(dstReg, truncSrc, mMRI, mBuilder, updatedDefs, observer);
			else
				mBuilder.BuildSExtInReg(dstReg, truncSrc, (int64)sizeInBits);
			MarkInstAndDefDead(mi, mMRI.GetVirtualDef(srcReg), deadInsts);
			return true;
		}
		// sext(zext x) -> (zext x)
		// sext(sext x) -> (sext x)
		Register extSrc = default;
		let extMI = mMRI.GetVirtualDef(srcReg);
		if (MatchCast(srcReg, TargetOpcode.G_ZEXT, ref extSrc) || MatchCast(srcReg, TargetOpcode.G_SEXT, ref extSrc))
		{
			mBuilder.BuildInstr(extMI.Opcode, dstReg, extSrc);
			updatedDefs.Add(dstReg);
			MarkInstAndDefDead(mi, mMRI.GetVirtualDef(srcReg), deadInsts);
			return true;
		}
		// Try to fold sext(g_constant) when the larger constant type is legal.
		let srcMI = mMRI.GetVirtualDef(srcReg);
		if (srcMI.Opcode == TargetOpcode.G_CONSTANT)
		{
			let dstTy = mMRI.GetType(dstReg);
			if (IsInstLegal(LegalityQuery(TargetOpcode.G_CONSTANT, scope LLT[](dstTy))))
			{
				let cstVal = srcMI[1];
				mBuilder.BuildConstant(dstReg, cstVal.CImm.mValue.SExt(dstTy.Bits));
				updatedDefs.Add(dstReg);
				MarkInstAndDefDead(mi, srcMI, deadInsts);
				return true;
			}
		}
		return TryFoldImplicitDef(mi, deadInsts, updatedDefs, observer);
	}

	public bool TryCombineTrunc(MachineInstr mi, List<MachineInstr> deadInsts, List<Register> updatedDefs, GISelObserverWrapper observer)
	{
		mBuilder.SetInstr(mi);
		let dstReg = mi[0].Reg;
		let dstTy = mMRI.GetType(dstReg);
		let srcReg = LookThroughCopyInstrs(mi[1].Reg);
		// Try to fold trunc(g_constant) when the smaller constant type is legal.
		let srcMI = mMRI.GetVirtualDef(srcReg);
		if (srcMI.Opcode == TargetOpcode.G_CONSTANT)
		{
			if (IsInstLegal(LegalityQuery(TargetOpcode.G_CONSTANT, scope LLT[](dstTy))))
			{
				let cstVal = srcMI[1];
				mBuilder.BuildConstant(dstReg, cstVal.CImm.mValue.Trunc(dstTy.Bits));
				updatedDefs.Add(dstReg);
				MarkInstAndDefDead(mi, srcMI, deadInsts);
				return true;
			}
		}
		// Try to fold trunc(merge) to directly use the source of the merge.
		// This gets rid of large, difficult to legalize, merges
		let srcMerge = GInstr.As(srcMI, .GMerge);
		if (srcMerge != null)
		{
			let mergeSrcReg = srcMerge[0 + 1].Reg;
			let mergeSrcTy = mMRI.GetType(mergeSrcReg);
			// We can only fold if the types are scalar
			int dstSize = dstTy.Bits;
			int mergeSrcSize = mergeSrcTy.Bits;
			if (!dstTy.IsScalar || !mergeSrcTy.IsScalar)
				return false;
			if (dstSize < mergeSrcSize)
			{
				// When the merge source is larger than the destination, we can just
				// truncate the merge source directly
				if (IsInstUnsupported(LegalityQuery(TargetOpcode.G_TRUNC, scope LLT[](dstTy, mergeSrcTy))))
					return false;
				mBuilder.BuildTrunc(dstReg, mergeSrcReg);
				updatedDefs.Add(dstReg);
			}
			else if (dstSize == mergeSrcSize)
			{
				// If the sizes match we can simply try to replace the register
				ReplaceRegOrBuildCopy(dstReg, mergeSrcReg, mMRI, mBuilder, updatedDefs, observer);
			}
			else if ((dstSize % mergeSrcSize) == 0)
			{
				// If the trunc size is a multiple of the merge source size we can use
				// a smaller merge instead
				if (IsInstUnsupported(LegalityQuery(TargetOpcode.G_MERGE_VALUES, scope LLT[](dstTy, mergeSrcTy))))
					return false;
				int numSrcs = dstSize / mergeSrcSize;
				let srcRegs = scope List<Register>()..Resize(numSrcs);
				for (int i < numSrcs)
					srcRegs[i] = srcMerge[i + 1].Reg;
				mBuilder.BuildMergeValues(dstReg, srcRegs);
				updatedDefs.Add(dstReg);
			}
			else
			{
				// Unable to combine
				return false;
			}
			MarkInstAndDefDead(mi, srcMerge, deadInsts);
			return true;
		}
		// trunc(trunc) -> trunc
		Register truncSrc = default;
		if (MatchCast(srcReg, TargetOpcode.G_TRUNC, ref truncSrc))
		{
			// Always combine trunc(trunc) since the eventual resulting trunc must be
			// legal anyway as it must be legal for all outputs of the consumer type
			// set.
			mBuilder.BuildTrunc(dstReg, truncSrc);
			updatedDefs.Add(dstReg);
			MarkInstAndDefDead(mi, mMRI.GetVirtualDef(truncSrc), deadInsts);
			return true;
		}
		// trunc(ext x) -> x
		let finder = scope ArtifactValueFinder(mMRI, mBuilder, mLI);
		let foundReg = finder.FindValueFromDef(dstReg, 0, dstTy.Bits, dstTy);
		if (foundReg.IsValid)
		{
			let foundRegTy = mMRI.GetType(foundReg);
			if (dstTy == foundRegTy)
			{
				ReplaceRegOrBuildCopy(dstReg, foundReg, mMRI, mBuilder, updatedDefs, observer);
				updatedDefs.Add(dstReg);
				MarkInstAndDefDead(mi, mMRI.GetVirtualDef(srcReg), deadInsts);
				return true;
			}
		}
		return false;
	}

	/// Try to fold G_[ASZ]EXT (G_IMPLICIT_DEF).
	public bool TryFoldImplicitDef(MachineInstr mi, List<MachineInstr> deadInsts, List<Register> updatedDefs, GISelObserverWrapper observer)
	{
		int opcode = mi.Opcode;
		let defMI = GISel.GetOpcodeDef(TargetOpcode.G_IMPLICIT_DEF, mi[1].Reg, mMRI);
		if (defMI != null)
		{
			mBuilder.SetInstr(mi);
			let dstReg = mi[0].Reg;
			let dstTy = mMRI.GetType(dstReg);
			if (opcode == TargetOpcode.G_ANYEXT)
			{
				// G_ANYEXT (G_IMPLICIT_DEF) -> G_IMPLICIT_DEF
				if (!IsInstLegal(LegalityQuery(TargetOpcode.G_IMPLICIT_DEF, scope LLT[](dstTy))))
					return false;
				let impl = mBuilder.BuildUndef(dstTy);
				ReplaceRegOrBuildCopy(dstReg, impl[0].Reg, mMRI, mBuilder, updatedDefs, observer);
				updatedDefs.Add(dstReg);
			}
			else
			{
				// G_[SZ]EXT (G_IMPLICIT_DEF) -> G_CONSTANT 0 because the top
				// bits will be 0 for G_ZEXT and 0/1 for the G_SEXT.
				if (IsConstantUnsupported(dstTy))
					return false;
				let cnst = mBuilder.BuildConstant(dstTy, 0);
				ReplaceRegOrBuildCopy(dstReg, cnst[0].Reg, mMRI, mBuilder, updatedDefs, observer);
				updatedDefs.Add(dstReg);
			}
			MarkInstAndDefDead(mi, defMI, deadInsts);
			return true;
		}
		return false;
	}

	public bool TryFoldUnmergeCast(MachineInstr mi, MachineInstr castMI, List<MachineInstr> deadInsts, List<Register> updatedDefs)
	{
		int castOpc = castMI.Opcode;
		if (!IsArtifactCast(castOpc))
			return false;
		int numDefs = mi.NumOperands - 1;
		let castSrcReg = castMI[1].Reg;
		let castSrcTy = mMRI.GetType(castSrcReg);
		let destTy = mMRI.GetType(mi[0].Reg);
		let srcTy = mMRI.GetType(mi[numDefs].Reg);
		int castSrcSize = castSrcTy.Bits;
		int destSize = destTy.Bits;
		if (castOpc == TargetOpcode.G_TRUNC)
		{
			if (srcTy.IsVector && (srcTy.ScalarType == destTy.ScalarType))
			{
				//  %1:_(<4 x s8>) = G_TRUNC %0(<4 x s32>)
				//  %2:_(s8), %3:_(s8), %4:_(s8), %5:_(s8) = G_UNMERGE_VALUES %1
				// =>
				//  %6:_(s32), %7:_(s32), %8:_(s32), %9:_(s32) = G_UNMERGE_VALUES %0
				//  %2:_(s8) = G_TRUNC %6
				//  %3:_(s8) = G_TRUNC %7
				//  %4:_(s8) = G_TRUNC %8
				//  %5:_(s8) = G_TRUNC %9
				int unmergeNumElts = destTy.IsVector ? (castSrcTy.Count / numDefs) : 1;
				let unmergeTy = castSrcTy.ChangeCount(unmergeNumElts);
				let srcWideTy = srcTy.ChangeCount(unmergeNumElts);
				if (IsInstUnsupported(LegalityQuery(TargetOpcode.G_UNMERGE_VALUES, scope LLT[](unmergeTy, castSrcTy))) ||
					(mLI.GetAction(LegalityQuery(TargetOpcode.G_TRUNC, scope LLT[](srcWideTy, unmergeTy))).mAction == GLegalizeAction.MoreElements))
					return false;
				mBuilder.SetInstr(mi);
				let newUnmerge = mBuilder.BuildUnmerge(unmergeTy, castSrcReg);
				for (int i < numDefs)
				{
					let defReg = mi[i].Reg;
					updatedDefs.Add(defReg);
					mBuilder.BuildTrunc(defReg, newUnmerge[i].Reg);
				}
				MarkInstAndDefDead(mi, castMI, deadInsts);
				return true;
			}
			if (castSrcTy.IsScalar && srcTy.IsScalar && !destTy.IsVector)
			{
				//  %1:_(s16) = G_TRUNC %0(s32)
				//  %2:_(s8), %3:_(s8) = G_UNMERGE_VALUES %1
				// =>
				//  %2:_(s8), %3:_(s8), %4:_(s8), %5:_(s8) = G_UNMERGE_VALUES %0
				// Unmerge(trunc) can be combined if the trunc source size is a multiple
				// of the unmerge destination size
				if ((castSrcSize % destSize) != 0)
					return false;
				// Check if the new unmerge is supported
				if (IsInstUnsupported(LegalityQuery(TargetOpcode.G_UNMERGE_VALUES, scope LLT[](destTy, castSrcTy))))
					return false;
				// Gather the original destination registers and create new ones for the
				// unused bits
				int newNumDefs = castSrcSize / destSize;
				let dstRegs = scope List<Register>()..Resize(newNumDefs);
				for (int idx < newNumDefs)
				{
					if (idx < numDefs)
						dstRegs[idx] = mi[idx].Reg;
					else
						dstRegs[idx] = mMRI.CreateGeneric(destTy);
				}
				// Build new unmerge
				mBuilder.SetInstr(mi);
				mBuilder.BuildUnmerge(dstRegs, castSrcReg);
				updatedDefs.AddRange(dstRegs);
				MarkInstAndDefDead(mi, castMI, deadInsts);
				return true;
			}
		}
		// TODO: support combines with other casts as well
		return false;
	}

	public static bool CanFoldMergeOpcode(int mergeOp, int convertOp, LLT opTy, LLT destTy)
	{
		// Check if we found a definition that is like G_MERGE_VALUES.
		switch (mergeOp)
		{
		case TargetOpcode.G_BUILD_VECTOR, TargetOpcode.G_MERGE_VALUES:
			if (convertOp == 0)
				return true;
			return !destTy.IsVector && opTy.IsVector && (destTy == opTy.Element);
		case TargetOpcode.G_CONCAT_VECTORS:
			if (convertOp == 0)
				return true;
			if (!destTy.IsVector)
				return false;
			int opEltSize = opTy.Element.Bits;
			// Don't handle scalarization with a cast that isn't in the same
			// direction as the vector cast. This could be handled, but it would
			// require more intermediate unmerges.
			if (convertOp == TargetOpcode.G_TRUNC)
				return destTy.Bits <= opEltSize;
			return destTy.Bits >= opEltSize;
		default:
			return false;
		}
	}

	/// Try to replace DstReg with SrcReg or build a COPY instruction
	/// depending on the register constraints.
	public static void ReplaceRegOrBuildCopy(Register dstReg, Register srcReg, MachineRegisterInfo mri, MachineIRBuilder builder, List<Register> updatedDefs,
		GISelChangeObserver observer)
	{
		if (!GISel.CanReplaceReg(dstReg, srcReg, mri))
		{
			builder.BuildCopy(dstReg, srcReg);
			updatedDefs.Add(dstReg);
			return;
		}
		let useMIs = scope List<MachineInstr>();
		// Get the users and notify the observer before replacing.
		for (let useMI in mri.UseInstructions(dstReg))
		{
			useMIs.Add(useMI);
			observer.ChangingInstr(useMI);
		}
		// Replace the registers.
		mri.ReplaceRegister(dstReg, srcReg);
		updatedDefs.Add(srcReg);
		// Notify the observer that we changed the instructions.
		for (let useMI in useMIs)
			observer.ChangedInstr(useMI);
	}

	/// Return the operand index in \p MI that defines \p Def
	public static int GetDefIndex(MachineInstr mi, Register searchDef)
	{
		int defIdx = 0;
		for (let def in mi.ExplicitDefs)
		{
			if (def.Reg == searchDef)
				break;
			++defIdx;
		}
		return defIdx;
	}

	public bool TryCombineUnmergeValues(MachineInstr mi, List<MachineInstr> deadInsts, List<Register> updatedDefs, GISelChangeObserver observer)
	{
		let numDefs = (mi.NumOperands - 1);
		let srcReg = (mi[mi.NumOperands - 1].Reg);
		let defSrcReg = GISel.GetDefSrcRegIgnoringCopies(srcReg, mMRI);
		if (!defSrcReg.HasValue)
			return false;
		let srcDef = defSrcReg.Value.mMI;
		let opTy = mMRI.GetType(srcReg);
		let destTy = mMRI.GetType(mi[0].Reg);
		let srcDefIdx = GetDefIndex(srcDef, defSrcReg.Value.mReg);
		mBuilder.SetInstrAndDebugLoc(mi);
		let finder = scope ArtifactValueFinder(mMRI, mBuilder, mLI);
		if (finder.TryCombineUnmergeDefs(mi, observer, updatedDefs))
		{
			MarkInstAndDefDead(mi, srcDef, deadInsts, srcDefIdx);
			return true;
		}
		let srcUnmerge = GInstr.As(srcDef, .GUnmerge);
		if (srcUnmerge != null)
		{
			// %0:_(<4 x s16>) = G_FOO
			// %1:_(<2 x s16>), %2:_(<2 x s16>) = G_UNMERGE_VALUES %0
			// %3:_(s16), %4:_(s16) = G_UNMERGE_VALUES %1
			// %3:_(s16), %4:_(s16), %5:_(s16), %6:_(s16) = G_UNMERGE_VALUES %0
			let srcUnmergeSrc = (srcUnmerge[srcUnmerge.NumOperands - 1].Reg);
			let srcUnmergeSrcTy = mMRI.GetType(srcUnmergeSrc);
			// If we need to decrease the number of vector elements in the result type
			// of an unmerge, this would involve the creation of an equivalent unmerge
			// to copy back to the original result registers.
			let actionStep = mLI.GetAction(LegalityQuery(TargetOpcode.G_UNMERGE_VALUES, scope LLT[](opTy, srcUnmergeSrcTy)));
			switch (actionStep.mAction)
			{
			case GLegalizeAction.Legal:
				if (!opTy.IsVector || !mLI.IsLegal(LegalityQuery(TargetOpcode.G_UNMERGE_VALUES, scope LLT[](destTy, srcUnmergeSrcTy))))
					return false;
			case GLegalizeAction.Lower, GLegalizeAction.Unsupported:
				break;
			case GLegalizeAction.FewerElements, GLegalizeAction.NarrowScalar:
				if (actionStep.mTypeIdx == 1)
					return false;
			default:
				return false;
			}
			let newUnmerge = mBuilder.BuildUnmerge(destTy, srcUnmergeSrc);
			// TODO: Should we try to process out the other defs now? If the other
			// defs of the source unmerge are also unmerged, we end up with a separate
			// unmerge for each one.
			for (int i < numDefs)
			{
				let def = mi[i].Reg;
				ReplaceRegOrBuildCopy(def, newUnmerge[(srcDefIdx * numDefs) + i].Reg, mMRI, mBuilder, updatedDefs, observer);
			}
			MarkInstAndDefDead(mi, srcUnmerge, deadInsts, srcDefIdx);
			return true;
		}
		var mergeI = srcDef;
		int convertOp = 0;
		// Handle intermediate conversions
		let srcOp = srcDef.Opcode;
		if (IsArtifactCast(srcOp))
		{
			convertOp = srcOp;
			mergeI = GISel.GetDefIgnoringCopies(srcDef[1].Reg, mMRI);
		}
		if ((mergeI == null) || !CanFoldMergeOpcode(mergeI.Opcode, convertOp, opTy, destTy))
		{
			// We might have a chance to combine later by trying to combine
			// unmerge(cast) first
			return TryFoldUnmergeCast(mi, srcDef, deadInsts, updatedDefs);
		}
		int numMergeRegs = mergeI.NumOperands - 1;
		if (numMergeRegs < numDefs)
		{
			if ((numDefs % numMergeRegs) != 0)
				return false;
			mBuilder.SetInstr(mi);
			// Transform to UNMERGEs, for example
			//   %1 = G_MERGE_VALUES %4, %5
			//   %9, %10, %11, %12 = G_UNMERGE_VALUES %1
			// to
			//   %9, %10 = G_UNMERGE_VALUES %4
			//   %11, %12 = G_UNMERGE_VALUES %5
			int newNumDefs = numDefs / numMergeRegs;
			for (int idx < numMergeRegs)
			{
				let dstRegs = scope List<Register>();
				int defIdx = idx * newNumDefs;
				for (int j = 0; j < newNumDefs; ++j, ++defIdx)
					dstRegs.Add(mi[defIdx].Reg);
				if (convertOp != 0)
				{
					let mergeDstTy = mMRI.GetType(srcDef[0].Reg);
					// This is a vector that is being split and casted. Extract to the
					// element type, and do the conversion on the scalars (or smaller
					// vectors).
					let mergeEltTy = mergeDstTy.Divide(numMergeRegs);
					// Handle split to smaller vectors, with conversions.
					// %2(<8 x s8>) = G_CONCAT_VECTORS %0(<4 x s8>), %1(<4 x s8>)
					// %3(<8 x s16>) = G_SEXT %2
					// %4(<2 x s16>), %5(<2 x s16>), %6(<2 x s16>), %7(<2 x s16>) =
					// G_UNMERGE_VALUES %3
					// =>
					// %8(<4 x s16>) = G_SEXT %0
					// %9(<4 x s16>) = G_SEXT %1
					// %4(<2 x s16>), %5(<2 x s16>) = G_UNMERGE_VALUES %8
					// %7(<2 x s16>), %7(<2 x s16>) = G_UNMERGE_VALUES %9
					let tmpReg = mMRI.CreateGeneric(mergeEltTy);
					mBuilder.BuildInstr(convertOp, tmpReg, mergeI[idx + 1].Reg);
					mBuilder.BuildUnmerge(dstRegs, tmpReg);
				}
				else
					mBuilder.BuildUnmerge(dstRegs, mergeI[idx + 1].Reg);
				updatedDefs.AddRange(dstRegs);
			}
		}
		else if (numMergeRegs > numDefs)
		{
			if ((convertOp != 0) || ((numMergeRegs % numDefs) != 0))
				return false;
			mBuilder.SetInstr(mi);
			// Transform to MERGEs
			//   %6 = G_MERGE_VALUES %17, %18, %19, %20
			//   %7, %8 = G_UNMERGE_VALUES %6
			// to
			//   %7 = G_MERGE_VALUES %17, %18
			//   %8 = G_MERGE_VALUES %19, %20
			int numRegs = numMergeRegs / numDefs;
			for (int defIdx < numDefs)
			{
				let regs = scope List<Register>();
				int idx = (numRegs * defIdx) + 1;
				for (int j = 0; j < numRegs; ++j, ++idx)
					regs.Add(mergeI[idx].Reg);
				let defReg = mi[defIdx].Reg;
				mBuilder.BuildMergeLikeInstr(defReg, regs);
				updatedDefs.Add(defReg);
			}
		}
		else
		{
			let mergeSrcTy = mMRI.GetType(mergeI[1].Reg);
			if ((convertOp == 0) && (destTy != mergeSrcTy))
			{
				if (destTy.IsPointer)
					convertOp = TargetOpcode.G_INTTOPTR;
				else if (mergeSrcTy.IsPointer)
					convertOp = TargetOpcode.G_PTRTOINT;
				else
					convertOp = TargetOpcode.G_BITCAST;
			}
			if (convertOp != 0)
			{
				mBuilder.SetInstr(mi);
				for (int idx < numDefs)
				{
					let defReg = mi[idx].Reg;
					let mergeSrc = mergeI[idx + 1].Reg;
					if (!mMRI.HasNoUses(defReg))
					{
						mBuilder.BuildInstr(convertOp, defReg, mergeSrc);
						updatedDefs.Add(defReg);
					}
				}
				MarkInstAndDefDead(mi, mergeI, deadInsts);
				return true;
			}
			mBuilder.SetInstr(mi);
			for (int idx < numDefs)
			{
				let dstReg = mi[idx].Reg;
				let srcReg = mergeI[idx + 1].Reg;
				ReplaceRegOrBuildCopy(dstReg, srcReg, mMRI, mBuilder, updatedDefs, observer);
			}
		}
		MarkInstAndDefDead(mi, mergeI, deadInsts);
		return true;
	}

	public bool TryCombineExtract(MachineInstr mi, List<MachineInstr> deadInsts, List<Register> updatedDefs)
	{
		// Try to use the source registers from a G_MERGE_VALUES
		// %2 = G_MERGE_VALUES %0, %1
		// %3 = G_EXTRACT %2, N
		// =>
		// for N < %2.getSizeInBits() / 2
		//     %3 = G_EXTRACT %0, N
		// for N >= %2.getSizeInBits() / 2
		//    %3 = G_EXTRACT %1, (N - %0.getSizeInBits()
		let dstReg = mi[0].Reg;
		let srcReg = LookThroughCopyInstrs(mi[1].Reg);
		let mergeI = mMRI.GetVirtualDef(srcReg);
		if ((mergeI != null) && (mergeI.Opcode == TargetOpcode.G_IMPLICIT_DEF))
		{
			mBuilder.SetInstrAndDebugLoc(mi);
			mBuilder.BuildUndef(dstReg);
			updatedDefs.Add(dstReg);
			MarkInstAndDefDead(mi, mergeI, deadInsts);
			return true;
		}
		if ((mergeI == null) || !GInstr.Is(mergeI, .GMergeLikeInstr))
			return false;
		let dstTy = mMRI.GetType(dstReg);
		let srcTy = mMRI.GetType(srcReg);
		// TODO: Do we need to check if the resulting extract is supported?
		int extractDstSize = dstTy.Bits;
		int offset = mi[2].Imm;
		int numMergeSrcs = mergeI.NumOperands - 1;
		int mergeSrcSize = srcTy.Bits / numMergeSrcs;
		int mergeSrcIdx = offset / mergeSrcSize;
		// Compute the offset of the last bit the extract needs.
		int endMergeSrcIdx = ((offset + extractDstSize) - 1) / mergeSrcSize;
		// Can't handle the case where the extract spans multiple inputs.
		if (mergeSrcIdx != endMergeSrcIdx)
			return false;
		// TODO: We could modify MI in place in most cases.
		mBuilder.SetInstr(mi);
		mBuilder.BuildExtract(dstReg, mergeI[mergeSrcIdx + 1].Reg, (uint64)(offset - (mergeSrcIdx * mergeSrcSize)));
		updatedDefs.Add(dstReg);
		MarkInstAndDefDead(mi, mergeI, deadInsts);
		return true;
	}

	/// Try to combine away MI.
	/// Returns true if it combined away the MI.
	/// Adds instructions that are dead as a result of the combine
	/// into DeadInsts, which can include MI.
	public bool TryCombineInstruction(MachineInstr mi, List<MachineInstr> deadInsts, GISelObserverWrapper wrapperObserver)
	{
		let finder = scope ArtifactValueFinder(mMRI, mBuilder, mLI);
		// This might be a recursive call, and we might have DeadInsts already
		// populated. To avoid bad things happening later with multiple vreg defs
		// etc, process the dead instructions now if any.
		if (!deadInsts.IsEmpty)
			DeleteMarkedDeadInsts(deadInsts, wrapperObserver);
		// Put here every vreg that was redefined in such a way that it's at least
		// possible that one (or more) of its users (immediate or COPY-separated)
		// could become artifact combinable with the new definition (or the
		// instruction reachable from it through a chain of copies if any).
		let updatedDefs = scope List<Register>();
		var changed = false;
		switch (mi.Opcode)
		{
		case TargetOpcode.G_ANYEXT:
			changed = TryCombineAnyExt(mi, deadInsts, updatedDefs, wrapperObserver);
		case TargetOpcode.G_ZEXT:
			changed = TryCombineZExt(mi, deadInsts, updatedDefs, wrapperObserver);
		case TargetOpcode.G_SEXT:
			changed = TryCombineSExt(mi, deadInsts, updatedDefs, wrapperObserver);
		case TargetOpcode.G_UNMERGE_VALUES:
			changed = TryCombineUnmergeValues(mi, deadInsts, updatedDefs, wrapperObserver);
		case TargetOpcode.G_MERGE_VALUES, TargetOpcode.G_BUILD_VECTOR, TargetOpcode.G_CONCAT_VECTORS:
			for (let u in mMRI.UseInstructions(mi[0].Reg))
			{
				if ((u.Opcode == TargetOpcode.G_UNMERGE_VALUES) || (u.Opcode == TargetOpcode.G_TRUNC))
				{
					updatedDefs.Add(mi[0].Reg);
					break;
				}
			}
			changed = finder.TryCombineMergeLike(mi, deadInsts, updatedDefs, wrapperObserver);
		case TargetOpcode.G_EXTRACT:
			changed = TryCombineExtract(mi, deadInsts, updatedDefs);
		case TargetOpcode.G_TRUNC:
			changed = TryCombineTrunc(mi, deadInsts, updatedDefs, wrapperObserver);
			if (!changed)
			{
				// Try to combine truncates away even if they are legal. As all artifact
				// combines at the moment look only "up" the def-use chains, we achieve
				// that by throwing truncates' users (with look through copies) into the
				// ArtifactList again.
				updatedDefs.Add(mi[0].Reg);
			}
		default:
			return false;
		}
		// If the main loop through the ArtifactList found at least one combinable
		// pair of artifacts, not only combine it away (as done above), but also
		// follow the def-use chain from there to combine everything that can be
		// combined within this def-use chain of artifacts.
		while (!updatedDefs.IsEmpty)
		{
			let newDef = updatedDefs.PopBack();
			for (let use in mMRI.UseInstructions(newDef))
			{
				switch (use.Opcode)
				{
				// Keep this list in sync with the list of all artifact combines.
				case TargetOpcode.G_ANYEXT, TargetOpcode.G_ZEXT, TargetOpcode.G_SEXT, TargetOpcode.G_UNMERGE_VALUES, TargetOpcode.G_EXTRACT, TargetOpcode.G_TRUNC,
					TargetOpcode.G_BUILD_VECTOR:
					wrapperObserver.ChangedInstr(use);
				case TargetOpcode.G_ASSERT_SEXT, TargetOpcode.G_ASSERT_ZEXT, TargetOpcode.G_ASSERT_ALIGN, TargetOpcode.COPY:
					let copy = use[0].Reg;
					if (copy.IsVirtual)
						updatedDefs.Add(copy);
				default:
					break;
				}
			}
		}
		return changed;
	}

	public static Register GetArtifactSrcReg(MachineInstr mi)
	{
		switch (mi.Opcode)
		{
		case TargetOpcode.COPY, TargetOpcode.G_TRUNC, TargetOpcode.G_ZEXT, TargetOpcode.G_ANYEXT, TargetOpcode.G_SEXT, TargetOpcode.G_EXTRACT,
			TargetOpcode.G_ASSERT_SEXT, TargetOpcode.G_ASSERT_ZEXT, TargetOpcode.G_ASSERT_ALIGN:
			return mi[1].Reg;
		case TargetOpcode.G_UNMERGE_VALUES:
			return mi[mi.NumOperands - 1].Reg;
		default:
			Runtime.FatalError("Not a legalization artifact happen");
		}
	}

	/// Mark a def of one of MI's original operands, DefMI, as dead if changing MI
	/// (either by killing it or changing operands) results in DefMI being dead
	/// too. In-between COPYs or artifact-casts are also collected if they are
	/// dead.
	/// MI is not marked dead.
	public void MarkDefDead(MachineInstr mi, MachineInstr defMI, List<MachineInstr> deadInsts, int defIdx = 0)
	{
		// Collect all the copy instructions that are made dead, due to deleting
		// this instruction. Collect all of them until the Trunc(DefMI).
		// Eg,
		// %1(s1) = G_TRUNC %0(s32)
		// %2(s1) = COPY %1(s1)
		// %3(s1) = COPY %2(s1)
		// %4(s32) = G_ANYEXT %3(s1)
		// In this case, we would have replaced %4 with a copy of %0,
		// and as a result, %3, %2, %1 are dead.
		var prevMI = mi;
		while (prevMI != defMI)
		{
			let prevRegSrc = GetArtifactSrcReg(prevMI);
			let tmpDef = mMRI.GetVirtualDef(prevRegSrc);
			if (mMRI.HasOneUse(prevRegSrc))
			{
				if (tmpDef != defMI)
					deadInsts.Add(tmpDef);
			}
			else
				break;
			prevMI = tmpDef;
		}
		if (prevMI == defMI)
		{
			int i = 0;
			var isDead = true;
			for (let def in defMI.ExplicitDefs)
			{
				if (i != defIdx)
				{
					if (!mMRI.HasNoUses(def.Reg))
					{
						isDead = false;
						break;
					}
				}
				else
				{
					if (!mMRI.HasOneUse(defMI[defIdx].Reg))
						break;
				}
				++i;
			}
			if (isDead)
				deadInsts.Add(defMI);
		}
	}

	/// Mark MI as dead. If a def of one of MI's operands, DefMI, would also be
	/// dead due to MI being killed, then mark DefMI as dead too.
	/// Some of the combines (extends(trunc)), try to walk through redundant
	/// copies in between the extends and the truncs, and this attempts to collect
	/// the in between copies if they're dead.
	public void MarkInstAndDefDead(MachineInstr mi, MachineInstr defMI, List<MachineInstr> deadInsts, int defIdx = 0)
	{
		deadInsts.Add(mi);
		MarkDefDead(mi, defMI, deadInsts, defIdx);
	}

	/// Erase the dead instructions in the list and call the observer hooks.
	/// Normally the Legalizer will deal with erasing instructions that have been
	/// marked dead. However, for the trunc(ext(x)) cases we can end up trying to
	/// process instructions which have been marked dead, but otherwise break the
	/// MIR by introducing multiple vreg defs. For those cases, allow the combines
	/// to explicitly delete the instructions before we run into trouble.
	public void DeleteMarkedDeadInsts(List<MachineInstr> deadInsts, GISelObserverWrapper wrapperObserver)
	{
		for (let deadMI in deadInsts)
		{
			wrapperObserver.ErasingInstr(deadMI);
			deadMI.Erase();
		}
		deadInsts.Clear();
	}

	/// Checks if the target legalizer info has specified anything about the
	/// instruction, or if unsupported.
	public bool IsInstUnsupported(LegalityQuery query)
	{
		let step = mLI.GetAction(query);
		return (step.mAction == GLegalizeAction.Unsupported) || (step.mAction == GLegalizeAction.NotFound);
	}

	public bool IsInstLegal(LegalityQuery query) => mLI.GetAction(query).mAction == GLegalizeAction.Legal;

	public bool IsConstantUnsupported(LLT ty)
	{
		if (!ty.IsVector)
			return IsInstUnsupported(LegalityQuery(TargetOpcode.G_CONSTANT, scope LLT[](ty)));
		let eltTy = ty.Element;
		return IsInstUnsupported(LegalityQuery(TargetOpcode.G_CONSTANT, scope LLT[](eltTy))) ||
			IsInstUnsupported(LegalityQuery(TargetOpcode.G_BUILD_VECTOR, scope LLT[](ty, eltTy)));
	}

	/// Looks through copy instructions and returns the actual
	/// source register.
	public Register LookThroughCopyInstrs(Register reg)
	{
		let tmpReg = GISel.GetSrcRegIgnoringCopies(reg, mMRI);
		return tmpReg.IsValid ? tmpReg : reg;
	}
}

/// This class provides utilities for finding source registers of specific bit ranges in an artifact. The routines can look through the source registers if
/// they're other artifacts to try to find a non-artifact source of a value.
class ArtifactValueFinder
{
	MachineRegisterInfo mMRI;
	MachineIRBuilder mMIB;
	LegalizerInfo mLI;
	/// Stores the best register found in the current query so far.
	Register mCurrentBest = .None;

	public this(MachineRegisterInfo regInfo, MachineIRBuilder builder, LegalizerInfo info)
	{
		mMRI = regInfo;
		mMIB = builder;
		mLI = info;
	}

	/// Given an concat_vector op \p Concat and a start bit and size, try to
	/// find the origin of the value defined by that start position and size.
	/// \returns a register with the requested size, or the current best
	/// register found during the current query.
	public Register FindValueFromConcat(MachineInstr concat, int startBit, int size)
	{
		// Find the source operand that provides the bits requested.
		let src1Reg = concat[0 + 1].Reg;
		int srcSize = mMRI.GetType(src1Reg).Bits;
		// Operand index of the source that provides the start of the bit range.
		int startSrcIdx = (startBit / srcSize) + 1;
		// Offset into the source at which the bit range starts.
		int inRegOffset = startBit % srcSize;
		// Check that the bits don't span multiple sources.
		// FIXME: we might be able return multiple sources? Or create an
		// appropriate concat to make it fit.
		if ((inRegOffset + size) > srcSize)
			return mCurrentBest;
		let srcReg = concat[startSrcIdx].Reg;
		if ((inRegOffset == 0) && (size == srcSize))
		{
			mCurrentBest = srcReg;
			return FindValueFromDefImpl(srcReg, 0, size, mMRI.GetType(srcReg));
		}
		return FindValueFromDefImpl(srcReg, inRegOffset, size, mMRI.GetType(srcReg));
	}

	/// Given an build_vector op \p BV and a start bit and size, try to find
	/// the origin of the value defined by that start position and size.
	/// \returns a register with the requested size, or the current best
	/// register found during the current query.
	public Register FindValueFromBuildVector(MachineInstr bv, int startBit, int size)
	{
		// Find the source operand that provides the bits requested.
		let src1Reg = bv[0 + 1].Reg;
		int srcSize = mMRI.GetType(src1Reg).Bits;
		// Operand index of the source that provides the start of the bit range.
		int startSrcIdx = (startBit / srcSize) + 1;
		// Offset into the source at which the bit range starts.
		int inRegOffset = startBit % srcSize;
		if (inRegOffset != 0)
			return mCurrentBest;
		// Give up, bits don't start at a scalar source.
		if (size < srcSize)
			return mCurrentBest;
		// Scalar source is too large for requested bits.
		// If the bits cover multiple sources evenly, then create a new
		// build_vector to synthesize the required size, if that's been requested.
		if (size > srcSize)
		{
			if ((size % srcSize) > 0)
				return mCurrentBest;
			// Isn't covered exactly by sources.
			int numSrcsUsed = size / srcSize;
			// If we're requesting all of the sources, just return this def.
			if (numSrcsUsed == (bv.NumOperands - 1))
				return bv[0].Reg;
			let srcTy = mMRI.GetType(src1Reg);
			let newBVTy = LLT.Vector(numSrcsUsed, srcTy);
			// Check if the resulting build vector would be legal.
			let actionStep = mLI.GetAction(LegalityQuery(TargetOpcode.G_BUILD_VECTOR, scope LLT[](newBVTy, srcTy)));
			if (actionStep.mAction != GLegalizeAction.Legal)
				return mCurrentBest;
			let newSrcs = scope List<Register>();
			for (int srcIdx = startSrcIdx; srcIdx < startSrcIdx + numSrcsUsed; srcIdx++)
				newSrcs.Add(bv[srcIdx].Reg);
			mMIB.SetInstrAndDebugLoc(bv);
			return mMIB.BuildBuildVector(newBVTy, newSrcs)[0].Reg;
		}
		// A single source is requested, just return it.
		return bv[startSrcIdx].Reg;
	}

	/// Given an G_INSERT op \p MI and a start bit and size, try to find
	/// the origin of the value defined by that start position and size.
	/// \returns a register with the requested size, or the current best
	/// register found during the current query.
	public Register FindValueFromInsert(MachineInstr mi, int startBit, int size)
	{
		let containerSrcReg = mi[1].Reg;
		let insertedReg = mi[2].Reg;
		let insertedRegTy = mMRI.GetType(insertedReg);
		int insertOffset = mi[3].Imm;
		// There are 4 possible container/insertreg + requested bit-range layouts
		// that the instruction and query could be representing.
		// For: %_ = G_INSERT %CONTAINER, %INS, InsOff (abbrev. to 'IO')
		// and a start bit 'SB', with size S, giving an end bit 'EB', we could
		// have...
		// Scenario A:
		//  |  INS    |  CONTAINER     |
		//       |   |
		//       SB  EB
		// Scenario B:
		//  |  INS    |  CONTAINER     |
		//                |    |
		//                SB   EB
		// Scenario C:
		//  |  CONTAINER    |  INS     |
		//       |    |
		//       SB   EB
		// Scenario D:
		//  |  CONTAINER    |  INS     |
		//                     |   |
		//                     SB  EB
		// So therefore, A and D are requesting data from the INS operand, while
		// B and C are requesting from the container operand.
		int insertedEndBit = insertOffset + insertedRegTy.Bits;
		int endBit = startBit + size;
		int newStartBit = 0;
		Register srcRegToUse = default;
		if ((endBit <= insertOffset) || (insertedEndBit <= startBit))
		{
			srcRegToUse = containerSrcReg;
			newStartBit = startBit;
			return FindValueFromDefImpl(srcRegToUse, newStartBit, size, mMRI.GetType(srcRegToUse));
		}
		if ((insertOffset <= startBit) && (endBit <= insertedEndBit))
		{
			srcRegToUse = insertedReg;
			newStartBit = startBit - insertOffset;
			if ((newStartBit == 0) && (size == mMRI.GetType(srcRegToUse).Bits))
				mCurrentBest = srcRegToUse;
			return FindValueFromDefImpl(srcRegToUse, newStartBit, size, mMRI.GetType(srcRegToUse));
		}
		// The bit range spans both the inserted and container regions.
		return default;
	}

	/// Given an G_SEXT, G_ZEXT, G_ANYEXT op \p MI and a start bit and
	/// size, try to find the origin of the value defined by that start
	/// position and size.
	/// \returns a register with the requested size, or the current best
	/// register found during the current query.
	public Register FindValueFromExt(MachineInstr mi, int startBit, int size)
	{
		let srcReg = mi[1].Reg;
		let srcType = mMRI.GetType(srcReg);
		int srcSize = srcType.Bits;
		// Currently we don't go into vectors.
		if (!srcType.IsScalar)
			return mCurrentBest;
		if ((startBit + size) > srcSize)
			return mCurrentBest;
		if ((startBit == 0) && (srcType.Bits == size))
			mCurrentBest = srcReg;
		return FindValueFromDefImpl(srcReg, startBit, size, srcType);
	}

	/// Given an G_TRUNC op \p MI and a start bit and size, try to find
	/// the origin of the value defined by that start position and size.
	/// \returns a register with the requested size, or the current best
	/// register found during the current query.
	public Register FindValueFromTrunc(MachineInstr mi, int startBit, int size)
	{
		let srcReg = mi[1].Reg;
		let srcType = mMRI.GetType(srcReg);
		// Currently we don't go into vectors.
		if (!srcType.IsScalar)
			return mCurrentBest;
		return FindValueFromDefImpl(srcReg, startBit, size, srcType);
	}

	/// Internal implementation for findValueFromDef(). findValueFromDef()
	/// initializes some data like the CurrentBest register, which this method
	/// and its callees rely upon.
	public Register FindValueFromDefImpl(Register defReg, int startBit, int size, LLT dstTy)
	{
		var defReg;
		let defSrcReg = GISel.GetDefSrcRegIgnoringCopies(defReg, mMRI);
		let def = defSrcReg.Value.mMI;
		defReg = defSrcReg.Value.mReg;
		// If the instruction has a single def, then simply delegate the search.
		// For unmerge however with multiple defs, we need to compute the offset
		// into the source of the unmerge.
		switch (def.Opcode)
		{
		case TargetOpcode.G_CONCAT_VECTORS:
			return FindValueFromConcat(def, startBit, size);
		case TargetOpcode.G_UNMERGE_VALUES:
			int defStartBit = 0;
			int defSize = mMRI.GetType(defReg).Bits;
			for (let mo in def.ExplicitDefs)
			{
				if (mo.Reg == defReg)
					break;
				defStartBit += defSize;
			}
			let srcReg = def[def.NumOperands - 1].Reg;
			let srcOriginReg = FindValueFromDefImpl(srcReg, startBit + defStartBit, size, dstTy);
			if (srcOriginReg.IsValid)
				return srcOriginReg;
			// Failed to find a further value. If the StartBit and Size perfectly
			// covered the requested DefReg, return that since it's better than
			// nothing.
			if ((startBit == 0) && (size == defSize))
				return defReg;
			return mCurrentBest;
		case TargetOpcode.G_BUILD_VECTOR:
			return FindValueFromBuildVector(def, startBit, size);
		case TargetOpcode.G_INSERT:
			return FindValueFromInsert(def, startBit, size);
		case TargetOpcode.G_TRUNC:
			return FindValueFromTrunc(def, startBit, size);
		case TargetOpcode.G_SEXT, TargetOpcode.G_ZEXT, TargetOpcode.G_ANYEXT:
			return FindValueFromExt(def, startBit, size);
		case TargetOpcode.G_IMPLICIT_DEF:
			if (mMRI.GetType(defReg) == dstTy)
				return defReg;
			mMIB.SetInstrAndDebugLoc(def);
			return mMIB.BuildUndef(dstTy)[0].Reg;
		default:
			return mCurrentBest;
		}
	}

	/// Try to find a source of the value defined in the def \p DefReg, starting
	/// at position \p StartBit with size \p Size.
	/// \returns a register with the requested size, or an empty Register if no
	/// better value could be found.
	public Register FindValueFromDef(Register defReg, int startBit, int size, LLT dstTy)
	{
		mCurrentBest = .None;
		let foundReg = FindValueFromDefImpl(defReg, startBit, size, dstTy);
		return (foundReg != defReg) ? foundReg : .None;
	}

	/// Try to combine the defs of an unmerge \p MI by attempting to find
	/// values that provides the bits for each def reg.
	/// \returns true if all the defs of the unmerge have been made dead.
	public bool TryCombineUnmergeDefs(MachineInstr mi, GISelChangeObserver observer, List<Register> updatedDefs)
	{
		let numDefs = (mi.NumOperands - 1);
		let destTy = mMRI.GetType(mi[0].Reg);
		let deadDefs = scope List<bool>()..Resize(numDefs);
		for (int defIdx < numDefs)
		{
			let defReg = mi[defIdx].Reg;
			if (mMRI.HasNoUsesNoDebug(defReg))
			{
				deadDefs[defIdx] = true;
				continue;
			}
			let foundVal = FindValueFromDef(defReg, 0, destTy.Bits, destTy);
			if (!foundVal.IsValid)
				continue;
			if (mMRI.GetType(foundVal) != destTy)
				continue;
			LegalizationArtifactCombiner.ReplaceRegOrBuildCopy(defReg, foundVal, mMRI, mMIB, updatedDefs, observer);
			// We only want to replace the uses, not the def of the old reg.
			observer.ChangingInstr(mi);
			mi[defIdx].Reg = defReg;
			observer.ChangedInstr(mi);
			deadDefs[defIdx] = true;
		}
		return !deadDefs.Contains(false);
	}

	public MachineInstr FindUnmergeThatDefinesReg(Register reg, int size, ref int defOperandIdx)
	{
		let def = FindValueFromDefImpl(reg, 0, size, mMRI.GetType(reg));
		if (def.IsValid)
		{
			let unmerge = GInstr.As(mMRI.GetVirtualDef(def), .GUnmerge);
			if (unmerge != null)
			{
				for (let operand in unmerge.ExplicitDefs)
				{
					if (operand.Reg == def)
						defOperandIdx = @operand.Index;
				}
				return unmerge;
			}
		}
		return null;
	}

	/// Check if sequence of elements from merge-like instruction is defined by
	/// another sequence of elements defined by unmerge. Most often this is the
	/// same sequence. Search for elements using findValueFromDefImpl.
	public bool IsSequenceFromUnmerge(MachineInstr mi, int mergeStartIdx, MachineInstr unmerge, int unmergeIdxStart, int numElts, int eltSize, bool allowUndef)
	{
		for (int i = mergeStartIdx; i < mergeStartIdx + numElts; i++)
		{
			int eltUnmergeIdx = 0;
			let eltUnmerge = FindUnmergeThatDefinesReg(mi[i + 1].Reg, eltSize, ref eltUnmergeIdx);
			// Check if source i comes from the same Unmerge.
			if (eltUnmerge == unmerge)
			{
				// Check that source i's def has same index in sequence in Unmerge.
				if ((i - mergeStartIdx) != (eltUnmergeIdx - unmergeIdxStart))
					return false;
			}
			else if (!allowUndef || (mMRI.GetVirtualDef(mi[i + 1].Reg).Opcode != TargetOpcode.G_IMPLICIT_DEF))
				return false;
		}
		return true;
	}

	public bool TryCombineMergeLike(MachineInstr mi, List<MachineInstr> deadInsts, List<Register> updatedDefs, GISelChangeObserver observer)
	{
		let elt0 = mi[0 + 1].Reg;
		let eltTy = mMRI.GetType(elt0);
		int eltSize = eltTy.Bits;
		int elt0UnmergeIdx = 0;
		// Search for unmerge that will be candidate for combine.
		let unmerge = FindUnmergeThatDefinesReg(elt0, eltSize, ref elt0UnmergeIdx);
		if (unmerge == null)
			return false;
		let numMIElts = (mi.NumOperands - 1);
		let dst = mi[0].Reg;
		let dstTy = mMRI.GetType(dst);
		let unmergeSrc = (unmerge[unmerge.NumOperands - 1].Reg);
		let unmergeSrcTy = mMRI.GetType(unmergeSrc);
		// Recognize copy of UnmergeSrc to Dst.
		// Unmerge UnmergeSrc and reassemble it using merge-like opcode into Dst.
		// %0:_(EltTy), %1, ... = G_UNMERGE_VALUES %UnmergeSrc:_(Ty)
		// %Dst:_(Ty) = G_merge_like_opcode %0:_(EltTy), %1, ...
		// %Dst:_(Ty) = COPY %UnmergeSrc:_(Ty)
		if ((dstTy == unmergeSrcTy) && (elt0UnmergeIdx == 0))
		{
			if (!IsSequenceFromUnmerge(mi, 0, unmerge, 0, numMIElts, eltSize, dstTy.IsVector))
				return false;
			LegalizationArtifactCombiner.ReplaceRegOrBuildCopy(dst, unmergeSrc, mMRI, mMIB, updatedDefs, observer);
			deadInsts.Add(mi);
			return true;
		}
		// Recognize UnmergeSrc that can be unmerged to DstTy directly.
		// Types have to be either both vector or both non-vector types.
		// In case of vector types, the scalar elements need to match.
		// Merge-like opcodes are combined one at the time. First one creates new
		// unmerge, following should use the same unmerge (builder performs CSE).
		// %0:_(EltTy), %1, %2, %3 = G_UNMERGE_VALUES %UnmergeSrc:_(UnmergeSrcTy)
		// %Dst:_(DstTy) = G_merge_like_opcode %0:_(EltTy), %1
		// %AnotherDst:_(DstTy) = G_merge_like_opcode %2:_(EltTy), %3
		// %Dst:_(DstTy), %AnotherDst = G_UNMERGE_VALUES %UnmergeSrc
		if (((!dstTy.IsVector && !unmergeSrcTy.IsVector) || (dstTy.IsVector && unmergeSrcTy.IsVector && (dstTy.ScalarType == unmergeSrcTy.ScalarType))) &&
			((elt0UnmergeIdx % numMIElts) == 0) && (GISel.GetCoverTy(unmergeSrcTy, dstTy) == unmergeSrcTy))
		{
			if (!IsSequenceFromUnmerge(mi, 0, unmerge, elt0UnmergeIdx, numMIElts, eltSize, false))
				return false;
			mMIB.SetInstrAndDebugLoc(mi);
			let newUnmerge = mMIB.BuildUnmerge(dstTy, (unmerge[unmerge.NumOperands - 1].Reg));
			int dstIdx = (elt0UnmergeIdx * eltSize) / dstTy.Bits;
			LegalizationArtifactCombiner.ReplaceRegOrBuildCopy(dst, newUnmerge[dstIdx].Reg, mMRI, mMIB, updatedDefs, observer);
			deadInsts.Add(mi);
			return true;
		}
		// Recognize when multiple unmerged sources with UnmergeSrcTy type
		// can be merged into Dst with DstTy type directly.
		// Types have to be either both vector or both non-vector types.
		// %0:_(EltTy), %1 = G_UNMERGE_VALUES %UnmergeSrc:_(UnmergeSrcTy)
		// %2:_(EltTy), %3 = G_UNMERGE_VALUES %AnotherUnmergeSrc:_(UnmergeSrcTy)
		// %Dst:_(DstTy) = G_merge_like_opcode %0:_(EltTy), %1, %2, %3
		// %Dst:_(DstTy) = G_merge_like_opcode %UnmergeSrc, %AnotherUnmergeSrc
		if ((dstTy.IsVector == unmergeSrcTy.IsVector) && (GISel.GetCoverTy(dstTy, unmergeSrcTy) == dstTy))
		{
			let concatSources = scope List<Register>();
			let numElts = (unmerge.NumOperands - 1);
			for (int i = 0; i < (mi.NumOperands - 1); i += numElts)
			{
				int eltUnmergeIdx = 0;
				let unmergeI = FindUnmergeThatDefinesReg(mi[i + 1].Reg, eltSize, ref eltUnmergeIdx);
				// All unmerges have to be the same size.
				if ((unmergeI == null) || ((unmergeI.NumOperands - 1) != numElts) || (eltUnmergeIdx != 0))
					return false;
				if (!IsSequenceFromUnmerge(mi, i, unmergeI, 0, numElts, eltSize, false))
					return false;
				concatSources.Add((unmergeI[unmergeI.NumOperands - 1].Reg));
			}
			mMIB.SetInstrAndDebugLoc(mi);
			mMIB.BuildMergeLikeInstr(dst, concatSources);
			deadInsts.Add(mi);
			return true;
		}
		return false;
	}
}
