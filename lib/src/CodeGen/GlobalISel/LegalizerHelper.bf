// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/GlobalISel/LegalizerHelper.h and llvm/lib/CodeGen/GlobalISel/LegalizerHelper.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Several lists, which it owns.
class Lists<T>
{
	List<T>[] mLists ~ DeleteContainerAndItems!(_);

	public this(int count)
	{
		mLists = new .[count];
		for (var list in ref mLists)
			list = new .();
	}

	public List<T> this[int index] => mLists[index];
	public int Count => mLists.Count;
}

/// The actions that make an instruction legal. Of upstream's cases these are the ones that the rules of a supported target ask for; for all others the
/// result is that the instruction can't be legalized.
class LegalizerHelper
{
	/// Common values for the parts of a wide shift.
	struct ShiftParams
	{
		/// Number of complete words to shift, and of bits within them.
		public Register mWordShift;
		public Register mBitShift;
		/// Bits of a word minus mBitShift.
		public Register mInvBitShift;
		public Register mZero;
		/// For ASHR: the sign in all bits.
		public Register mSignBit;
	}

	/// Expose MIRBuilder so clients can set their own RecordInsertInstruction functions.
	public MachineIRBuilder mMIRBuilder;
	/// To keep track of changes made by the LegalizerHelper.
	public GISelChangeObserver mObserver;
	MachineRegisterInfo mMRI;
	LegalizerInfo mLI;
	TargetLowering mTLI;

	public this(MachineFunction func, LegalizerInfo info, GISelChangeObserver observer, MachineIRBuilder builder)
	{
		mMIRBuilder = builder;
		mObserver = observer;
		mMRI = func.mRegInfo;
		mLI = info;
		mTLI = func.mSubtarget.TargetLowering;
	}

	static MachineInstr NextNoDebug(MachineInstr inst) => MachineBasicBlock.SkipDebugForward(inst.mNext);

	/// The library function for an instruction.
	static RTLIB GetRTLibDesc(int opcode, int size)
	{
		StringView name;
		switch (opcode)
		{
		case TargetOpcode.G_SDIV: name = "SDIV_I";
		case TargetOpcode.G_UDIV: name = "UDIV_I";
		case TargetOpcode.G_SREM: name = "SREM_I";
		case TargetOpcode.G_UREM: name = "UREM_I";
		case TargetOpcode.G_LROUND: name = "LROUND_F";
		case TargetOpcode.G_LLROUND: name = "LLROUND_F";
		case TargetOpcode.G_FEXP: name = "EXP_F";
		case TargetOpcode.G_FEXP2: name = "EXP2_F";
		case TargetOpcode.G_FEXP10: name = "EXP10_F";
		case TargetOpcode.G_FPOW: name = "POW_F";
		case TargetOpcode.G_FPOWI: name = "POWI_F";
		case TargetOpcode.G_FSIN: name = "SIN_F";
		case TargetOpcode.G_FCOS: name = "COS_F";
		case TargetOpcode.G_FTAN: name = "TAN_F";
		case TargetOpcode.G_FASIN: name = "ASIN_F";
		case TargetOpcode.G_FACOS: name = "ACOS_F";
		case TargetOpcode.G_FATAN: name = "ATAN_F";
		case TargetOpcode.G_FATAN2: name = "ATAN2_F";
		case TargetOpcode.G_FSINH: name = "SINH_F";
		case TargetOpcode.G_FCOSH: name = "COSH_F";
		case TargetOpcode.G_FTANH: name = "TANH_F";
		case TargetOpcode.G_FSINCOS: name = "SINCOS_F";
		case TargetOpcode.G_FLOG: name = "LOG_F";
		case TargetOpcode.G_FLOG2: name = "LOG2_F";
		case TargetOpcode.G_FLOG10: name = "LOG10_F";
		case TargetOpcode.G_FCEIL: name = "CEIL_F";
		case TargetOpcode.G_FFLOOR: name = "FLOOR_F";
		case TargetOpcode.G_INTRINSIC_TRUNC: name = "TRUNC_F";
		case TargetOpcode.G_INTRINSIC_ROUNDEVEN: name = "ROUNDEVEN_F";
		default: Runtime.FatalError("Unknown libcall function");
		}
		return RTLIB.Find(scope String()..AppendF($"{name}{size}"));
	}

	/// Try to break down \p OrigTy into \p NarrowTy sized pieces.
	/// Returns the number of \p NarrowTy elements needed to reconstruct \p OrigTy,
	/// with any leftover piece as type \p LeftoverTy
	/// Returns -1 in the first element of the pair if the breakdown is not
	/// satisfiable.
	static (int, int) GetNarrowTypeBreakDown(LLT origTy, LLT narrowTy, out LLT leftoverTy)
	{
		int size = origTy.Bits;
		int narrowSize = narrowTy.Bits;
		leftoverTy = .None;
		int numParts = size / narrowSize;
		int leftoverSize = size - (numParts * narrowSize);
		if (leftoverSize == 0)
			return (numParts, 0);
		if (narrowTy.IsVector)
		{
			let eltSize = origTy.ScalarBits;
			if ((leftoverSize % eltSize) != 0)
				return (-1, -1);
			leftoverTy = origTy.ChangeCount(leftoverSize / eltSize);
		}
		else
			leftoverTy = LLT.Scalar(leftoverSize);
		int numLeftover = leftoverSize / leftoverTy.Bits;
		return (numParts, numLeftover);
	}

	public static IRType GetFloatTypeForLLT(Context ctx, LLT ty)
	{
		if (!ty.IsScalar)
			return null;
		switch (ty.Bits)
		{
		case 16:
			return ctx.GetSimple(.Half);
		case 32:
			return ctx.GetSimple(.Float);
		case 64:
			return ctx.GetSimple(.Double);
		case 80:
			return ctx.GetSimple(.X86FP80);
		case 128:
			return ctx.GetSimple(.FP128);
		default:
			return null;
		}
	}

	public LegalizeResult LegalizeInstrStep(MachineInstr mi)
	{
		mMIRBuilder.SetInstrAndDebugLoc(mi);
		if (mi.IsIntrinsicOpcode)
			return mLI.LegalizeIntrinsic(this, mi) ? LegalizeResult.Legalized : LegalizeResult.UnableToLegalize;
		let step = mLI.GetAction(mi, mMRI);
		switch (step.mAction)
		{
		case GLegalizeAction.Legal:
			return LegalizeResult.AlreadyLegal;
		case GLegalizeAction.Libcall:
			return Libcall(mi);
		case GLegalizeAction.NarrowScalar:
			return NarrowScalar(mi, step.mTypeIdx, step.mNewType);
		case GLegalizeAction.WidenScalar:
			return WidenScalar(mi, step.mTypeIdx, step.mNewType);
		case GLegalizeAction.Bitcast:
			// The rules of x86 never ask for it.
			return LegalizeResult.UnableToLegalize;
		case GLegalizeAction.Lower:
			return Lower(mi, step.mTypeIdx, step.mNewType);
		case GLegalizeAction.FewerElements:
			return FewerElementsVector(mi, step.mTypeIdx, step.mNewType);
		case GLegalizeAction.MoreElements:
			return MoreElementsVector(mi, step.mTypeIdx, step.mNewType);
		case GLegalizeAction.Custom:
			return mLI.LegalizeCustom(this, mi) ? LegalizeResult.Legalized : LegalizeResult.UnableToLegalize;
		default:
			return LegalizeResult.UnableToLegalize;
		}
	}

	public void InsertParts(Register dstReg, LLT resultTy, LLT partTy, Span<Register> partRegs, LLT leftoverTy = default, Span<Register> leftoverRegs = default)
	{
		if (!leftoverTy.IsValid)
		{
			if (!resultTy.IsVector)
			{
				mMIRBuilder.BuildMergeLikeInstr(dstReg, partRegs);
				return;
			}
			if (partTy.IsVector)
				mMIRBuilder.BuildConcatVectors(dstReg, partRegs);
			else
				mMIRBuilder.BuildBuildVector(dstReg, partRegs);
			return;
		}
		// Merge sub-vectors with different number of elements and insert into DstReg.
		if (resultTy.IsVector)
		{
			let allRegs = scope List<Register>()..AddRange(partRegs);
			allRegs.AddRange(leftoverRegs);
			MergeMixedSubvectors(dstReg, allRegs);
			return;
		}
		let gcdRegs = scope List<Register>();
		let gcdTy = GISel.GetGCDType(GISel.GetGCDType(resultTy, leftoverTy), partTy);
		for (let partReg in partRegs)
			ExtractGCDType(gcdRegs, gcdTy, partReg);
		for (let partReg in leftoverRegs)
			ExtractGCDType(gcdRegs, gcdTy, partReg);
		let resultLCMTy = BuildLCMMergePieces(resultTy, leftoverTy, gcdTy, gcdRegs);
		BuildWidenedRemergeToDst(dstReg, resultLCMTy, gcdRegs);
	}

	public void AppendVectorElts(List<Register> elts, Register reg)
	{
		let ty = mMRI.GetType(reg);
		let regElts = scope List<Register>();
		GISel.ExtractParts(reg, ty.ScalarType, ty.Count, regElts, mMIRBuilder, mMRI);
		elts.AddRange(regElts);
	}

	/// Merge \p PartRegs with different types into \p DstReg.
	public void MergeMixedSubvectors(Register dstReg, Span<Register> partRegs)
	{
		let allElts = scope List<Register>();
		for (int i < partRegs.Count - 1)
			AppendVectorElts(allElts, partRegs[i]);
		let leftover = partRegs[partRegs.Count - 1];
		if (!(mMRI.GetType(leftover).IsVector))
			allElts.Add(leftover);
		else
			AppendVectorElts(allElts, leftover);
		mMIRBuilder.BuildMergeLikeInstr(dstReg, allElts);
	}

	/// Append the result registers of G_UNMERGE_VALUES \p MI to \p Regs.
	public static void GetUnmergeResults(List<Register> regs, MachineInstr mi)
	{
		let startIdx = regs.Count;
		int numResults = mi.NumOperands - 1;
		regs.Resize((regs.Count + numResults));
		for (int i < numResults)
			regs[startIdx + i] = mi[i].Reg;
	}

	public void ExtractGCDType(List<Register> parts, LLT gcdTy, Register srcReg)
	{
		let srcTy = mMRI.GetType(srcReg);
		if (srcTy == gcdTy)
		{
			// If the source already evenly divides the result type, we don't need to do
			// anything.
			parts.Add(srcReg);
		}
		else
		{
			// Need to split into common type sized pieces.
			let unmerge = mMIRBuilder.BuildUnmerge(gcdTy, srcReg);
			GetUnmergeResults(parts, unmerge);
		}
	}

	public LLT ExtractGCDType(List<Register> parts, LLT dstTy, LLT narrowTy, Register srcReg)
	{
		let srcTy = mMRI.GetType(srcReg);
		let gcdTy = GISel.GetGCDType(GISel.GetGCDType(srcTy, narrowTy), dstTy);
		ExtractGCDType(parts, gcdTy, srcReg);
		return gcdTy;
	}

	public LLT BuildLCMMergePieces(LLT dstTy, LLT narrowTy, LLT gcdTy, List<Register> vRegs, int padStrategy = TargetOpcode.G_ANYEXT)
	{
		let lcmTy = GISel.GetLCMType(dstTy, narrowTy);
		int numParts = lcmTy.Bits / narrowTy.Bits;
		int numSubParts = narrowTy.Bits / gcdTy.Bits;
		let numOrigSrc = vRegs.Count;
		Register padReg = default;
		// Get a value we can use to pad the source value if the sources won't evenly
		// cover the result type.
		if (numOrigSrc < (numParts * numSubParts))
		{
			if (padStrategy == TargetOpcode.G_ZEXT)
				padReg = mMIRBuilder.BuildConstant(gcdTy, 0)[0].Reg;
			else if (padStrategy == TargetOpcode.G_ANYEXT)
				padReg = mMIRBuilder.BuildUndef(gcdTy)[0].Reg;
			else
			{
				// Shift the sign bit of the low register through the high register.
				let shiftAmt = mMIRBuilder.BuildConstant(LLT.Scalar(64), gcdTy.Bits - 1);
				padReg = mMIRBuilder.BuildAShr(gcdTy, vRegs.Back, shiftAmt)[0].Reg;
			}
		}
		// Registers for the final merge to be produced.
		let remerge = scope List<Register>()..Resize(numParts);
		// Registers needed for intermediate merges, which will be merged into a
		// source for Remerge.
		let subMerge = scope List<Register>()..Resize(numSubParts);
		// Once we've fully read off the end of the original source bits, we can reuse
		// the same high bits for remaining padding elements.
		Register allPadReg = default;
		// Build merges to the LCM type to cover the original result type.
		for (int i < numParts)
		{
			var allMergePartsArePadding = true;
			// Build the requested merges to the requested type.
			for (int j < numSubParts)
			{
				int idx = (i * numSubParts) + j;
				if (idx >= numOrigSrc)
				{
					subMerge[j] = padReg;
					continue;
				}
				subMerge[j] = vRegs[idx];
				// There are meaningful bits here we can't reuse later.
				allMergePartsArePadding = false;
			}
			// If we've filled up a complete piece with padding bits, we can directly
			// emit the natural sized constant if applicable, rather than a merge of
			// smaller constants.
			if (allMergePartsArePadding && (!allPadReg.IsValid))
			{
				if (padStrategy == TargetOpcode.G_ANYEXT)
					allPadReg = mMIRBuilder.BuildUndef(narrowTy)[0].Reg;
				else if (padStrategy == TargetOpcode.G_ZEXT)
					allPadReg = mMIRBuilder.BuildConstant(narrowTy, 0)[0].Reg;
				// If this is a sign extension, we can't materialize a trivial constant
				// with the right type and have to produce a merge.
			}
			if (allPadReg.IsValid)
			{
				// Avoid creating additional instructions if we're just adding additional
				// copies of padding bits.
				remerge[i] = allPadReg;
				continue;
			}
			if (numSubParts == 1)
				remerge[i] = subMerge[0];
			else
				remerge[i] = mMIRBuilder.BuildMergeLikeInstr(narrowTy, subMerge)[0].Reg;
			// In the sign extend padding case, re-use the first all-signbit merge.
			if (allMergePartsArePadding && (!allPadReg.IsValid))
				allPadReg = remerge[i];
		}
		vRegs.Clear();
		vRegs.AddRange(remerge);
		return lcmTy;
	}

	public void BuildWidenedRemergeToDst(Register dstReg, LLT lcmTy, Span<Register> remergeRegs)
	{
		let dstTy = mMRI.GetType(dstReg);
		// Create the merge to the widened source, and extract the relevant bits into
		// the result.
		if (dstTy == lcmTy)
		{
			mMIRBuilder.BuildMergeLikeInstr(dstReg, remergeRegs);
			return;
		}
		let remerge = mMIRBuilder.BuildMergeLikeInstr(lcmTy, remergeRegs);
		if (dstTy.IsScalar && lcmTy.IsScalar)
		{
			mMIRBuilder.BuildTrunc(dstReg, remerge);
			return;
		}
		if (lcmTy.IsVector)
		{
			int numDefs = lcmTy.Bits / dstTy.Bits;
			let unmergeDefs = scope List<Register>()..Resize(numDefs);
			unmergeDefs[0] = dstReg;
			for (int i = 1; i < numDefs; i++)
				unmergeDefs[i] = mMRI.CreateGeneric(dstTy);
			mMIRBuilder.BuildUnmerge(unmergeDefs, mMIRBuilder.BuildMergeLikeInstr(lcmTy, remergeRegs));
			return;
		}
		Runtime.FatalError("unhandled case");
	}

	/// Whether the attributes of the result allow to return what a call returned. noalias and nonnull have no influence on the calling sequence.
	static bool CanReturnResultOfCall(IRFunction func)
	{
		let attributes = func.mAttributes.mRet;
		if (attributes == null)
			return true;
		for (let attribute in attributes.mAttrs)
		{
			if ((attribute.mKind != .NoAlias) && (attribute.mKind != .NonNull))
				return false;
		}
		return true;
	}

	/// True if an instruction is in tail position in its caller. Intended for
	/// legalizing libcalls as tail calls when possible.
	public static bool IsLibCallInTailPosition(CallArg result, MachineInstr mi, TargetInstrInfo tii, MachineRegisterInfo mri)
	{
		let mbb = mi.mParent;
		let f = mbb.mFunc.mSource;
		// Conservatively require the attributes of the call to match those of
		// the return. Ignore NoAlias and NonNull because they don't affect the
		// call sequence.
		if (!CanReturnResultOfCall(f))
			return false;
		// Only tail call if the following instruction is a standard return or if we
		// have a `thisreturn` callee, and a sequence like:
		//   G_MEMCPY %0, %1, %2
		//   $x0 = COPY %0
		//   RET_ReallyLR implicit $x0
		var next = NextNoDebug(mi);
		if ((next != null) && next.IsCopy)
		{
			// For MEMCPY/MOMMOVE/MEMSET these will be the first use (the dst), as the
			// mempy/etc routines return the same parameter. For other it will be the
			// returned value.
			let vReg = mi[0].Reg;
			if (!vReg.IsVirtual || (vReg != next[1].Reg))
				return false;
			let pReg = next[0].Reg;
			if (!pReg.IsPhysical)
				return false;
			let ret = NextNoDebug(next);
			if ((ret == null) || !ret.IsReturn)
				return false;
			if ((ret.NumOperands - ret.NumExplicitOperands) != 1)
				return false;
			if (!ret[0].IsReg || (pReg != ret[0].Reg))
				return false;
			// Skip over the COPY that we just validated.
			next = ret;
		}
		if ((next == null) || tii.IsTailCall(next) || !next.IsReturn)
			return false;
		return true;
	}

	public static LegalizeResult CreateLibcall(MachineIRBuilder mirBuilder, StringView name, CallArg result, Span<CallArg> args, uint32 cc,
		MachineInstr mi)
	{
		let cli = mirBuilder.mFunc.mSubtarget.CallLowering;
		let info = scope GCallInfo();
		info.mCallConv = cc;
		info.mCallee = .External(mirBuilder.mFunc.CreateSymbolName(name));
		info.SetReturn(result);
		if (mi != null)
		{
			info.mIsTailCall = (result.mType.IsVoid || (result.mType == mirBuilder.mFunc.mSource.ReturnType)) &&
				IsLibCallInTailPosition(result, mi, mirBuilder.mInstrInfo, mirBuilder.mRegInfo);
		}
		for (let arg in args)
			info.AddArg(arg);
		if (!cli.LowerCall(mirBuilder, info))
			return LegalizeResult.UnableToLegalize;
		if ((mi != null) && info.mLoweredTailCall)
		{
			// We must have a return following the call (or debug insts) to get past
			// isLibCallInTailPosition.
			repeat
			{
				let next = mi.mNext;
				// We lowered a tail call, so the call is now the return from the block.
				// Delete the old return.
				next.Erase();
			}
			while (mi.mNext != null);
		}
		return LegalizeResult.Legalized;
	}

	public static LegalizeResult CreateLibcall(MachineIRBuilder mirBuilder, RTLIB libcall, CallArg result, Span<CallArg> args,
		MachineInstr mi)
	{
		let tli = mirBuilder.mFunc.mSubtarget.TargetLowering;
		let name = tli.GetLibcallName(libcall);
		if (name.IsEmpty)
			return LegalizeResult.UnableToLegalize;
		let cc = tli.GetLibcallCallingConv(libcall);
		return CreateLibcall(mirBuilder, name, result, args, cc, mi);
	}

	/// Useful for libcalls where all operands have the same type.
	public static LegalizeResult SimpleLibcall(MachineInstr mi, MachineIRBuilder mirBuilder, int size, IRType opType)
	{
		let libcall = GetRTLibDesc(mi.Opcode, size);
		// FIXME: What does the original arg index mean here?
		let args = scope List<CallArg>();
		for (let mo in mi.mOperands.Slice(1))
			args.Add(CallArg(mo.Reg, opType, 0));
		return CreateLibcall(mirBuilder, libcall, CallArg(mi[0].Reg, opType, 0), args, mi);
	}

	public LegalizeResult EmitSincosLibcall(MachineInstr mi, MachineIRBuilder mirBuilder, int size, IRType opType)
	{
		let mf = mi.Func;
		let mri = mf.mRegInfo;
		let dstSin = mi[0].Reg;
		let dstCos = mi[1].Reg;
		let src = mi[2].Reg;
		let dstTy = mri.GetType(dstSin);
		int memSize = dstTy.Bytes;
		let alignment = GetStackTemporaryAlignment(dstTy);
		let loc = mirBuilder.DataLayout;
		let addrSpace = loc.mAllocaAddressSpace;
		MachinePointerInfo ptrInfo = default;
		let stackPtrSin = CreateStackTemporary(memSize, alignment, out ptrInfo)[0].Reg;
		let stackPtrCos = CreateStackTemporary(memSize, alignment, out ptrInfo)[0].Reg;
		let ctx = mf.mSource.mModule.mContext;
		let libcallResult = CreateLibcall(mirBuilder, GetRTLibDesc(mi.Opcode, size), CallArg(.None, ctx.VoidType, 0),
			scope CallArg[](.(src, opType, 0), .(stackPtrSin, ctx.GetPointer(addrSpace), 1), .(stackPtrCos, ctx.GetPointer(addrSpace), 2)),
			mi);
		if (libcallResult != LegalizeResult.Legalized)
			return LegalizeResult.UnableToLegalize;
		let loadMMOSin = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Load, LLT.Scalar(memSize * 8), alignment);
		let loadMMOCos = mf.CreateMemOperand(ptrInfo, MachineMemOperand.Flags.Load, LLT.Scalar(memSize * 8), alignment);
		mirBuilder.BuildLoad(dstSin, stackPtrSin, loadMMOSin);
		mirBuilder.BuildLoad(dstCos, stackPtrCos, loadMMOCos);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public static LegalizeResult CreateMemLibcall(MachineIRBuilder mirBuilder, MachineRegisterInfo mri, MachineInstr mi)
	{
		let ctx = mirBuilder.mFunc.mSource.mModule.mContext;
		let args = scope List<CallArg>();
		// Add all the args, except for the last which is an imm denoting 'tail'.
		for (int i < mi.NumOperands - 1)
		{
			let reg = mi[i].Reg;
			// Need derive an IR type for call lowering.
			let opLLT = mri.GetType(reg);
			IRType opTy = null;
			if (opLLT.IsPointer)
				opTy = ctx.GetPointer(opLLT.AddressSpace);
			else
				opTy = ctx.GetInt(opLLT.Bits);
			args.Add(CallArg(reg, opTy, 0));
		}
		let cli = mirBuilder.mFunc.mSubtarget.CallLowering;
		let tli = mirBuilder.mFunc.mSubtarget.TargetLowering;
		RTLIB rtLibcall = default;
		switch (mi.Opcode)
		{
		case TargetOpcode.G_MEMCPY:
			rtLibcall = tli.MemcpyLibcall;
		case TargetOpcode.G_MEMMOVE:
			rtLibcall = RTLIB.MEMMOVE;
		case TargetOpcode.G_MEMSET:
			rtLibcall = RTLIB.MEMSET;
		default:
			Runtime.FatalError("unsupported opcode");
		}
		// All of these return their first argument.
		args[0].mIsReturned = true;
		let name = tli.GetLibcallName(rtLibcall);
		// Unsupported libcall on the target.
		if (name.IsEmpty)
			return LegalizeResult.UnableToLegalize;
		let info = scope GCallInfo();
		info.mCallConv = tli.GetLibcallCallingConv(rtLibcall);
		info.mCallee = .External(mirBuilder.mFunc.CreateSymbolName(name));
		let result = CallArg(.None, ctx.VoidType, 0);
		info.SetReturn(result);
		info.mIsTailCall = (mi[mi.NumOperands - 1].Imm != 0) && IsLibCallInTailPosition(result, mi, mirBuilder.mInstrInfo, mri);
		for (let arg in args)
			info.AddArg(arg);
		if (!cli.LowerCall(mirBuilder, info))
			return LegalizeResult.UnableToLegalize;
		if (info.mLoweredTailCall)
		{
			// We must have a return following the call (or debug insts) to get past
			// isLibCallInTailPosition.
			repeat
			{
				let next = mi.mNext;
				// We lowered a tail call, so the call is now the return from the block.
				// Delete the old return.
				next.Erase();
			}
			while (mi.mNext != null);
		}
		return LegalizeResult.Legalized;
	}

	/// Only for G_FPEXT, the one conversion with a library function in the rules.
	public static LegalizeResult ConversionLibcall(MachineInstr mi, MachineIRBuilder mirBuilder, IRType toType, IRType fromType)
	{
		let func = mirBuilder.mFunc;
		let tli = func.mSubtarget.TargetLowering;
		let libcall = RTLIB.GetFPExt(tli.GetValueType(func.DataLayout, fromType), tli.GetValueType(func.DataLayout, toType));
		return CreateLibcall(mirBuilder, libcall, CallArg(mi[0].Reg, toType, 0), scope CallArg[](.(mi[1].Reg, fromType, 0)), mi);
	}

	public LegalizeResult Libcall(MachineInstr mi)
	{
		let ctx = mMIRBuilder.mFunc.mSource.mModule.mContext;
		switch (mi.Opcode)
		{
		case TargetOpcode.G_SDIV, TargetOpcode.G_UDIV, TargetOpcode.G_SREM, TargetOpcode.G_UREM:
			let llTy = mMRI.GetType(mi[0].Reg);
			int size = llTy.Bits;
			let hlTy = ctx.GetInt(size);
			let status = SimpleLibcall(mi, mMIRBuilder, size, hlTy);
			if (status != LegalizeResult.Legalized)
				return status;
		case TargetOpcode.G_FPOW, TargetOpcode.G_FCOS, TargetOpcode.G_FSIN, TargetOpcode.G_FTAN, TargetOpcode.G_FACOS, TargetOpcode.G_FASIN, TargetOpcode.G_FATAN, TargetOpcode.G_FATAN2, TargetOpcode.G_FCOSH, TargetOpcode.G_FSINH, TargetOpcode.G_FTANH, TargetOpcode.G_FLOG10, TargetOpcode.G_FLOG, TargetOpcode.G_FLOG2, TargetOpcode.G_FEXP, TargetOpcode.G_FEXP2, TargetOpcode.G_FEXP10, TargetOpcode.G_FCEIL, TargetOpcode.G_FFLOOR, TargetOpcode.G_INTRINSIC_TRUNC, TargetOpcode.G_INTRINSIC_ROUNDEVEN:
			let llTy = mMRI.GetType(mi[0].Reg);
			int size = llTy.Bits;
			let hlTy = GetFloatTypeForLLT(ctx, llTy);
			if ((hlTy == null) || ((size != 32) && (size != 64) && (size != 80) && (size != 128)))
				return LegalizeResult.UnableToLegalize;
			let status = SimpleLibcall(mi, mMIRBuilder, size, hlTy);
			if (status != LegalizeResult.Legalized)
				return status;
		case TargetOpcode.G_FSINCOS:
			let llTy = mMRI.GetType(mi[0].Reg);
			int size = llTy.Bits;
			let hlTy = GetFloatTypeForLLT(ctx, llTy);
			if ((hlTy == null) || ((size != 32) && (size != 64) && (size != 80) && (size != 128)))
				return LegalizeResult.UnableToLegalize;
			return EmitSincosLibcall(mi, mMIRBuilder, size, hlTy);
		case TargetOpcode.G_LROUND, TargetOpcode.G_LLROUND:
			let llTy = mMRI.GetType(mi[1].Reg);
			int size = llTy.Bits;
			let hlTy = GetFloatTypeForLLT(ctx, llTy);
			let iTy = ctx.GetInt(mMRI.GetType(mi[0].Reg).Bits);
			if ((hlTy == null) || ((size != 32) && (size != 64) && (size != 80) && (size != 128)))
				return LegalizeResult.UnableToLegalize;
			let libcall = GetRTLibDesc(mi.Opcode, size);
			let status = CreateLibcall(mMIRBuilder, libcall, CallArg(mi[0].Reg, iTy, 0), scope CallArg[](.(mi[1].Reg, hlTy, 0)), mi);
			if (status != LegalizeResult.Legalized)
				return status;
			mi.Erase();
			return LegalizeResult.Legalized;
		case TargetOpcode.G_FPOWI:
			let llTy = mMRI.GetType(mi[0].Reg);
			int size = llTy.Bits;
			let hlTy = GetFloatTypeForLLT(ctx, llTy);
			let iTy = ctx.GetInt(mMRI.GetType(mi[2].Reg).Bits);
			if ((hlTy == null) || ((size != 32) && (size != 64) && (size != 80) && (size != 128)))
				return LegalizeResult.UnableToLegalize;
			let libcall = GetRTLibDesc(mi.Opcode, size);
			let args = scope List<CallArg>(scope CallArg[](.(mi[1].Reg, hlTy, 0), .(mi[2].Reg, iTy, 1)));
			args[1].mIsSExt = true;
			let status = CreateLibcall(mMIRBuilder, libcall, CallArg(mi[0].Reg, hlTy, 0), args, mi);
			if (status != LegalizeResult.Legalized)
				return status;
		case TargetOpcode.G_FPEXT:
			let fromTy = GetFloatTypeForLLT(ctx, mMRI.GetType(mi[1].Reg));
			let toTy = GetFloatTypeForLLT(ctx, mMRI.GetType(mi[0].Reg));
			if ((fromTy == null) || (toTy == null))
				return LegalizeResult.UnableToLegalize;
			let status = ConversionLibcall(mi, mMIRBuilder, toTy, fromTy);
			if (status != LegalizeResult.Legalized)
				return status;
		case TargetOpcode.G_MEMCPY, TargetOpcode.G_MEMMOVE, TargetOpcode.G_MEMSET:
			let result = CreateMemLibcall(mMIRBuilder, mMIRBuilder.mRegInfo, mi);
			if (result != LegalizeResult.Legalized)
				return result;
			mi.Erase();
			return result;
		default:
			return LegalizeResult.UnableToLegalize;
		}
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult NarrowScalar(MachineInstr mi, int typeIdx, LLT narrowTy)
	{
		let sizeOp0 = (uint64)mMRI.GetType(mi[0].Reg).Bits;
		let narrowSize = (uint64)narrowTy.Bits;
		switch (mi.Opcode)
		{
		case TargetOpcode.G_IMPLICIT_DEF:
			let dstReg = mi[0].Reg;
			let dstTy = mMRI.GetType(dstReg);
			// If SizeOp0 is not an exact multiple of NarrowSize, emit
			// G_ANYEXT(G_IMPLICIT_DEF). Cast result to vector if needed.
			// FIXME: Although this would also be legal for the general case, it causes
			//  a lot of regressions in the emitted code (superfluous COPYs, artifact
			//  combines not being hit). This seems to be a problem related to the
			//  artifact combiner.
			if ((sizeOp0 % narrowSize) != 0)
			{
				let implicitTy = dstTy.ChangeElement(narrowTy);
				let implicitReg = mMIRBuilder.BuildUndef(implicitTy)[0].Reg;
				mMIRBuilder.BuildAnyExt(dstReg, implicitReg);
				mi.Erase();
				return LegalizeResult.Legalized;
			}
			int numParts = (int)(sizeOp0 / narrowSize);
			let dstRegs = scope List<Register>();
			for (int i < numParts)
				dstRegs.Add(mMIRBuilder.BuildUndef(narrowTy)[0].Reg);
			if (dstTy.IsVector)
				mMIRBuilder.BuildBuildVector(dstReg, dstRegs);
			else
				mMIRBuilder.BuildMergeLikeInstr(dstReg, dstRegs);
			mi.Erase();
			return LegalizeResult.Legalized;
		case TargetOpcode.G_CONSTANT:
			let ty = mMRI.GetType(mi[0].Reg);
			let val = mi[1].CImm.mValue;
			int totalSize = ty.Bits;
			int narrowSize = narrowTy.Bits;
			int numParts = totalSize / narrowSize;
			let partRegs = scope List<Register>();
			for (int i < numParts)
			{
				int offset = i * narrowSize;
				let k = mMIRBuilder.BuildConstant(narrowTy, val.LShr(offset).Trunc(narrowSize));
				partRegs.Add(k[0].Reg);
			}
			LLT leftoverTy = default;
			int leftoverBits = totalSize - (numParts * narrowSize);
			let leftoverRegs = scope List<Register>();
			if (leftoverBits != 0)
			{
				leftoverTy = LLT.Scalar(leftoverBits);
				let k = mMIRBuilder.BuildConstant(leftoverTy, val.LShr(numParts * narrowSize).Trunc(leftoverBits));
				leftoverRegs.Add(k[0].Reg);
			}
			InsertParts(mi[0].Reg, ty, narrowTy, partRegs, leftoverTy, leftoverRegs);
			mi.Erase();
			return LegalizeResult.Legalized;
		case TargetOpcode.G_SEXT, TargetOpcode.G_ZEXT, TargetOpcode.G_ANYEXT:
			return NarrowScalarExt(mi, typeIdx, narrowTy);
		case TargetOpcode.G_CONSTANT_FOLD_BARRIER, TargetOpcode.G_FREEZE:
			if (typeIdx != 0)
				return LegalizeResult.UnableToLegalize;
			let ty = mMRI.GetType(mi[0].Reg);
			// Should widen scalar first
			if ((ty.Bits % narrowTy.Bits) != 0)
				return LegalizeResult.UnableToLegalize;
			let unmerge = mMIRBuilder.BuildUnmerge(narrowTy, mi[1].Reg);
			let parts = scope List<Register>();
			for (int i < unmerge.NumExplicitDefs)
				parts.Add(mMIRBuilder.BuildInstr(mi.Opcode, narrowTy, unmerge[i].Reg)[0].Reg);
			mMIRBuilder.BuildMergeLikeInstr(mi[0].Reg, parts);
			mi.Erase();
			return LegalizeResult.Legalized;
		case TargetOpcode.G_ADD, TargetOpcode.G_SUB, TargetOpcode.G_UADDO, TargetOpcode.G_USUBO, TargetOpcode.G_UADDE, TargetOpcode.G_USUBE:
			return NarrowScalarAddSub(mi, typeIdx, narrowTy);
		case TargetOpcode.G_MUL, TargetOpcode.G_UMULH:
			return NarrowScalarMul(mi, narrowTy);
		case TargetOpcode.G_LOAD:
			let loadMI = mi;
			let dstReg = loadMI[0].Reg;
			let dstTy = mMRI.GetType(dstReg);
			if (dstTy.IsVector)
				return LegalizeResult.UnableToLegalize;
			if (8 * loadMI.MemOperands[0].mType.Bytes != dstTy.Bits)
			{
				let tmpReg = mMRI.CreateGeneric(narrowTy);
				mMIRBuilder.BuildLoad(tmpReg, loadMI[1].Reg, loadMI.MemOperands[0]);
				mMIRBuilder.BuildAnyExt(dstReg, tmpReg);
				loadMI.Erase();
				return LegalizeResult.Legalized;
			}
			return ReduceLoadStoreWidth(loadMI, typeIdx, narrowTy);
		case TargetOpcode.G_ZEXTLOAD, TargetOpcode.G_SEXTLOAD:
			let loadMI = mi;
			let dstReg = loadMI[0].Reg;
			let ptrReg = loadMI[1].Reg;
			let tmpReg = mMRI.CreateGeneric(narrowTy);
			let mmo = loadMI.MemOperands[0];
			int memSize = mmo.SizeInBits;
			if ((uint64)memSize == narrowSize)
				mMIRBuilder.BuildLoad(tmpReg, ptrReg, mmo);
			else if ((uint64)memSize < narrowSize)
				mMIRBuilder.BuildLoadInstr(loadMI.Opcode, tmpReg, ptrReg, mmo);
			else if ((uint64)memSize > narrowSize)
			{
				// FIXME: Need to split the load.
				return LegalizeResult.UnableToLegalize;
			}
			if (GInstr.Is(loadMI, .GZExtLoad))
				mMIRBuilder.BuildZExt(dstReg, tmpReg);
			else
				mMIRBuilder.BuildSExt(dstReg, tmpReg);
			loadMI.Erase();
			return LegalizeResult.Legalized;
		case TargetOpcode.G_STORE:
			let storeMI = mi;
			let srcReg = storeMI[0].Reg;
			let srcTy = mMRI.GetType(srcReg);
			if (srcTy.IsVector)
				return LegalizeResult.UnableToLegalize;
			int numParts = (int)(sizeOp0 / narrowSize);
			int handledSize = numParts * narrowTy.Bits;
			int leftoverBits = srcTy.Bits - handledSize;
			if (srcTy.IsVector && (leftoverBits != 0))
				return LegalizeResult.UnableToLegalize;
			if (8 * storeMI.MemOperands[0].mType.Bytes != srcTy.Bits)
			{
				let tmpReg = mMRI.CreateGeneric(narrowTy);
				mMIRBuilder.BuildTrunc(tmpReg, srcReg);
				mMIRBuilder.BuildStore(tmpReg, storeMI[1].Reg, storeMI.MemOperands[0]);
				storeMI.Erase();
				return LegalizeResult.Legalized;
			}
			return ReduceLoadStoreWidth(storeMI, 0, narrowTy);
		case TargetOpcode.G_SELECT:
			return NarrowScalarSelect(mi, typeIdx, narrowTy);
		case TargetOpcode.G_AND, TargetOpcode.G_OR, TargetOpcode.G_XOR:
			// Legalize bitwise operation:
			// A = BinOp<Ty> B, C
			// into:
			// B1, ..., BN = G_UNMERGE_VALUES B
			// C1, ..., CN = G_UNMERGE_VALUES C
			// A1 = BinOp<Ty/N> B1, C2
			// ...
			// AN = BinOp<Ty/N> BN, CN
			// A = G_MERGE_VALUES A1, ..., AN
			return NarrowScalarBasic(mi, typeIdx, narrowTy);
		case TargetOpcode.G_SHL, TargetOpcode.G_LSHR, TargetOpcode.G_ASHR:
			return NarrowScalarShift(mi, typeIdx, narrowTy);
		case TargetOpcode.G_CTLZ, TargetOpcode.G_CTTZ, TargetOpcode.G_CTTZ_ZERO_UNDEF, TargetOpcode.G_CTPOP:
			if (typeIdx == 1)
			{
				switch (mi.Opcode)
				{
				case TargetOpcode.G_CTLZ, TargetOpcode.G_CTLZ_ZERO_UNDEF:
					return NarrowScalarCTLZ(mi, typeIdx, narrowTy);
				case TargetOpcode.G_CTTZ, TargetOpcode.G_CTTZ_ZERO_UNDEF:
					return NarrowScalarCTTZ(mi, typeIdx, narrowTy);
				case TargetOpcode.G_CTPOP:
					return NarrowScalarCTPOP(mi, typeIdx, narrowTy);
				default:
					return LegalizeResult.UnableToLegalize;
				}
			}
			mObserver.ChangingInstr(mi);
			NarrowScalarDst(mi, narrowTy, 0, TargetOpcode.G_ZEXT);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_PTRTOINT:
			if (typeIdx != 0)
				return LegalizeResult.UnableToLegalize;
			mObserver.ChangingInstr(mi);
			NarrowScalarDst(mi, narrowTy, 0, TargetOpcode.G_ZEXT);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_PHI:
			// FIXME: add support for when SizeOp0 isn't an exact multiple of
			// NarrowSize.
			if ((sizeOp0 % narrowSize) != 0)
				return LegalizeResult.UnableToLegalize;
			int numParts = (int)(sizeOp0 / narrowSize);
			let dstRegs = scope List<Register>()..Resize(numParts);
			let srcRegs = scope Lists<Register>(mi.NumOperands / 2);
			mObserver.ChangingInstr(mi);
			for (int i = 1; i < mi.NumOperands; i += 2)
			{
				let opMBB = mi[i + 1].Block;
				mMIRBuilder.SetInsertPt(opMBB, opMBB.FirstTerminatorForward);
				GISel.ExtractParts(mi[i].Reg, narrowTy, numParts, srcRegs[i / 2], mMIRBuilder, mMRI);
			}
			let mbb = mi.mParent;
			mMIRBuilder.SetInsertPt(mbb, mi);
			for (int i < numParts)
			{
				dstRegs[i] = mMRI.CreateGeneric(narrowTy);
				let mib = mMIRBuilder.BuildInstr(TargetOpcode.G_PHI).Def(dstRegs[i]);
				for (int j = 1; j < mi.NumOperands; j += 2)
					mib.Use(srcRegs[j / 2][i]).Add(mi[j + 1]);
			}
			mMIRBuilder.SetInsertPt(mbb, mbb.FirstNonPHI);
			mMIRBuilder.BuildMergeLikeInstr(mi[0], dstRegs);
			mObserver.ChangedInstr(mi);
			mi.Erase();
			return LegalizeResult.Legalized;
		case TargetOpcode.G_ICMP:
			let lhs = mi[2].Reg;
			let srcTy = mMRI.GetType(lhs);
			let pred = (CmpPredicate)mi[1].Predicate;
			LLT leftoverTy = default;
			// Example: s88 -> s64 (NarrowTy) + s24 (leftover)
			let lhsPartRegs = scope List<Register>();
			let lhsLeftoverRegs = scope List<Register>();
			if (!GISel.ExtractParts(lhs, srcTy, narrowTy, ref leftoverTy, lhsPartRegs, lhsLeftoverRegs, mMIRBuilder, mMRI))
				return LegalizeResult.UnableToLegalize;
			LLT unused = default;
			// Matches LeftoverTy; G_ICMP LHS and RHS are the same type.
			let rhsPartRegs = scope List<Register>();
			let rhsLeftoverRegs = scope List<Register>();
			if (!GISel.ExtractParts(mi[3].Reg, srcTy, narrowTy, ref unused, rhsPartRegs, rhsLeftoverRegs, mMIRBuilder, mMRI))
				return LegalizeResult.UnableToLegalize;
			// We now have the LHS and RHS of the compare split into narrow-type
			// registers, plus potentially some leftover type.
			let dst = mi[0].Reg;
			let resTy = mMRI.GetType(dst);
			if (pred.IsEquality)
			{
				// For each part on the LHS and RHS, keep track of the result of XOR-ing
				// them together. For each equal part, the result should be all 0s. For
				// each non-equal part, we'll get at least one 1.
				let zero = mMIRBuilder.BuildConstant(narrowTy, 0);
				let xors = scope List<Register>();
				for (int i < lhsPartRegs.Count)
				{
					let lhs = lhsPartRegs[i];
					let rhs = rhsPartRegs[i];
					let xor = mMIRBuilder.BuildXor(narrowTy, lhs, rhs)[0].Reg;
					xors.Add(xor);
				}
				// Build a G_XOR for each leftover register. Each G_XOR must be widened
				// to the desired narrow type so that we can OR them together later.
				let widenedXors = scope List<Register>();
				for (int i < lhsLeftoverRegs.Count)
				{
					let lhs = lhsLeftoverRegs[i];
					let rhs = rhsLeftoverRegs[i];
					let xor = mMIRBuilder.BuildXor(leftoverTy, lhs, rhs)[0].Reg;
					let gcdTy = ExtractGCDType(widenedXors, narrowTy, leftoverTy, xor);
					BuildLCMMergePieces(leftoverTy, narrowTy, gcdTy, widenedXors, TargetOpcode.G_ZEXT);
					xors.AddRange(widenedXors);
				}
				// Now, for each part we broke up, we know if they are equal/not equal
				// based off the G_XOR. We can OR these all together and compare against
				// 0 to get the result.
				var or = mMIRBuilder.BuildOr(narrowTy, xors[0], xors[1]);
				for (int i = 2; i < xors.Count; i++)
					or = mMIRBuilder.BuildOr(narrowTy, or, xors[i]);
				mMIRBuilder.BuildICmp(pred, dst, or, zero);
			}
			else
			{
				Register cmpIn = default;
				for (int i < lhsPartRegs.Count)
				{
					Register cmpOut = default;
					CmpPredicate partPred;
					if ((i == (lhsPartRegs.Count - 1)) && lhsLeftoverRegs.IsEmpty)
					{
						partPred = pred;
						cmpOut = dst;
					}
					else
					{
						partPred = pred.Unsigned;
						cmpOut = mMRI.CreateGeneric(resTy);
					}
					if (!cmpIn.IsValid)
						mMIRBuilder.BuildICmp(partPred, cmpOut, lhsPartRegs[i], rhsPartRegs[i]);
					else
					{
						let cmp = mMIRBuilder.BuildICmp(partPred, resTy, lhsPartRegs[i], rhsPartRegs[i]);
						let cmpEq = mMIRBuilder.BuildICmp(CmpPredicate.IEQ, resTy, lhsPartRegs[i], rhsPartRegs[i]);
						mMIRBuilder.BuildSelect(cmpOut, cmpEq, cmpIn, cmp);
					}
					cmpIn = cmpOut;
				}
				for (int i < lhsLeftoverRegs.Count)
				{
					Register cmpOut = default;
					CmpPredicate partPred;
					if (i == (lhsLeftoverRegs.Count - 1))
					{
						partPred = pred;
						cmpOut = dst;
					}
					else
					{
						partPred = pred.Unsigned;
						cmpOut = mMRI.CreateGeneric(resTy);
					}
					if (!cmpIn.IsValid)
						mMIRBuilder.BuildICmp(partPred, cmpOut, lhsLeftoverRegs[i], rhsLeftoverRegs[i]);
					else
					{
						let cmp = mMIRBuilder.BuildICmp(partPred, resTy, lhsLeftoverRegs[i], rhsLeftoverRegs[i]);
						let cmpEq = mMIRBuilder.BuildICmp(CmpPredicate.IEQ, resTy, lhsLeftoverRegs[i], rhsLeftoverRegs[i]);
						mMIRBuilder.BuildSelect(cmpOut, cmpEq, cmpIn, cmp);
					}
					cmpIn = cmpOut;
				}
			}
			mi.Erase();
			return LegalizeResult.Legalized;
		case TargetOpcode.G_FCMP:
			if (typeIdx != 0)
				return LegalizeResult.UnableToLegalize;
			mObserver.ChangingInstr(mi);
			NarrowScalarDst(mi, narrowTy, 0, TargetOpcode.G_ZEXT);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_BSWAP:
			if ((sizeOp0 % narrowSize) != 0)
				return LegalizeResult.UnableToLegalize;
			mObserver.ChangingInstr(mi);
			let srcRegs = scope List<Register>();
			let dstRegs = scope List<Register>();
			int numParts = (int)(sizeOp0 / narrowSize);
			GISel.ExtractParts(mi[1].Reg, narrowTy, numParts, srcRegs, mMIRBuilder, mMRI);
			for (int i < numParts)
			{
				let dstPart = mMIRBuilder.BuildInstr(mi.Opcode, narrowTy, srcRegs[(numParts - 1) - i]);
				dstRegs.Add(dstPart[0].Reg);
			}
			mMIRBuilder.BuildMergeLikeInstr(mi[0], dstRegs);
			mObserver.ChangedInstr(mi);
			mi.Erase();
			return LegalizeResult.Legalized;
		case TargetOpcode.G_PTR_ADD:
			if (typeIdx != 1)
				return LegalizeResult.UnableToLegalize;
			mObserver.ChangingInstr(mi);
			NarrowScalarSrc(mi, narrowTy, 2);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_FPTOUI, TargetOpcode.G_FPTOSI:
			return NarrowScalarFPTOI(mi, typeIdx, narrowTy);
		default:
			return LegalizeResult.UnableToLegalize;
		}
	}

	public void WidenScalarSrc(MachineInstr mi, LLT wideTy, int opIdx, int extOpcode)
	{
		ref MachineOperand mo = ref mi[opIdx];
		let extB = mMIRBuilder.BuildInstr(extOpcode, wideTy, mo);
		mo.Reg = extB[0].Reg;
	}

	public void NarrowScalarSrc(MachineInstr mi, LLT narrowTy, int opIdx)
	{
		ref MachineOperand mo = ref mi[opIdx];
		let extB = mMIRBuilder.BuildTrunc(narrowTy, mo);
		mo.Reg = extB[0].Reg;
	}

	public void WidenScalarDst(MachineInstr mi, LLT wideTy, int opIdx = 0, int truncOpcode = TargetOpcode.G_TRUNC)
	{
		ref MachineOperand mo = ref mi[opIdx];
		let dstExt = mMRI.CreateGeneric(wideTy);
		mMIRBuilder.mPosition = mMIRBuilder.mPosition.mNext;
		mMIRBuilder.BuildInstr(truncOpcode, mo, dstExt);
		mo.Reg = dstExt;
	}

	public void NarrowScalarDst(MachineInstr mi, LLT narrowTy, int opIdx, int extOpcode)
	{
		ref MachineOperand mo = ref mi[opIdx];
		let dstTrunc = mMRI.CreateGeneric(narrowTy);
		mMIRBuilder.mPosition = mMIRBuilder.mPosition.mNext;
		mMIRBuilder.BuildInstr(extOpcode, mo, dstTrunc);
		mo.Reg = dstTrunc;
	}

	public void MoreElementsVectorDst(MachineInstr mi, LLT wideTy, int opIdx)
	{
		ref MachineOperand mo = ref mi[opIdx];
		mMIRBuilder.mPosition = mMIRBuilder.mPosition.mNext;
		let dst = mo.Reg;
		let dstExt = mMRI.CreateGeneric(wideTy);
		mo.Reg = dstExt;
		mMIRBuilder.BuildDeleteTrailingVectorElements(dst, dstExt);
	}

	public void MoreElementsVectorSrc(MachineInstr mi, LLT moreTy, int opIdx)
	{
		ref MachineOperand mo = ref mi[opIdx];
		mo.Reg = mMIRBuilder.BuildPadVectorWithUndefElements(moreTy, mo)[0].Reg;
	}

	public LegalizeResult WidenScalarMergeValues(MachineInstr mi, int typeIdx, LLT wideTy)
	{
		if (typeIdx != 1)
			return LegalizeResult.UnableToLegalize;
		let (dstReg, dstTy, src1Reg, src1Ty) = mi.GetFirst2RegLLTs();
		if (dstTy.IsVector)
			return LegalizeResult.UnableToLegalize;
		let srcTy = mMRI.GetType(src1Reg);
		int dstSize = dstTy.Bits;
		int srcSize = srcTy.Bits;
		int wideSize = wideTy.Bits;
		int numMerge = ((dstSize + wideSize) - 1) / wideSize;
		let numOps = mi.NumOperands;
		int numSrc = mi.NumOperands - 1;
		int partSize = dstTy.Bits / numSrc;
		if (wideSize >= dstSize)
		{
			// Directly pack the bits in the target type.
			var resultReg = mMIRBuilder.BuildZExt(wideTy, src1Reg)[0].Reg;
			for (int i = 2; i < numOps; i++)
			{
				int offset = (i - 1) * partSize;
				let srcReg = mi[i].Reg;
				let zextInput = mMIRBuilder.BuildZExt(wideTy, srcReg);
				let nextResult = (((i + 1) == numOps) && (wideTy == dstTy)) ? dstReg : mMRI.CreateGeneric(wideTy);
				let shiftAmt = mMIRBuilder.BuildConstant(wideTy, offset);
				let shl = mMIRBuilder.BuildShl(wideTy, zextInput, shiftAmt);
				mMIRBuilder.BuildOr(nextResult, resultReg, shl);
				resultReg = nextResult;
			}
			if (wideSize > dstSize)
				mMIRBuilder.BuildTrunc(dstReg, resultReg);
			else if (dstTy.IsPointer)
				mMIRBuilder.BuildIntToPtr(dstReg, resultReg);
			mi.Erase();
			return LegalizeResult.Legalized;
		}
		// Unmerge the original values to the GCD type, and recombine to the next
		// multiple greater than the original type.
		// %3:_(s12) = G_MERGE_VALUES %0:_(s4), %1:_(s4), %2:_(s4) -> s6
		// %4:_(s2), %5:_(s2) = G_UNMERGE_VALUES %0
		// %6:_(s2), %7:_(s2) = G_UNMERGE_VALUES %1
		// %8:_(s2), %9:_(s2) = G_UNMERGE_VALUES %2
		// %10:_(s6) = G_MERGE_VALUES %4, %5, %6
		// %11:_(s6) = G_MERGE_VALUES %7, %8, %9
		// %12:_(s12) = G_MERGE_VALUES %10, %11
		// Padding with undef if necessary:
		// %2:_(s8) = G_MERGE_VALUES %0:_(s4), %1:_(s4) -> s6
		// %3:_(s2), %4:_(s2) = G_UNMERGE_VALUES %0
		// %5:_(s2), %6:_(s2) = G_UNMERGE_VALUES %1
		// %7:_(s2) = G_IMPLICIT_DEF
		// %8:_(s6) = G_MERGE_VALUES %3, %4, %5
		// %9:_(s6) = G_MERGE_VALUES %6, %7, %7
		// %10:_(s12) = G_MERGE_VALUES %8, %9
		let gcd = (int)GISel.Gcd((.)srcSize, (.)wideSize);
		let gcdTy = LLT.Scalar(gcd);
		let newMergeRegs = scope List<Register>();
		let unmerges = scope List<Register>();
		let wideDstTy = LLT.Scalar(numMerge * wideSize);
		// Decompose the original operands if they don't evenly divide.
		for (let mo in mi.mOperands.Slice(1))
		{
			let srcReg = mo.Reg;
			if (gcd == srcSize)
				unmerges.Add(srcReg);
			else
			{
				let unmerge = mMIRBuilder.BuildUnmerge(gcdTy, srcReg);
				for (int j < unmerge.NumOperands - 1)
					unmerges.Add(unmerge[j].Reg);
			}
		}
		// Pad with undef to the next size that is a multiple of the requested size.
		if (unmerges.Count != (numMerge * wideSize))
		{
			let undefReg = mMIRBuilder.BuildUndef(gcdTy)[0].Reg;
			for (int i = unmerges.Count; i < numMerge * wideSize; i++)
				unmerges.Add(undefReg);
		}
		int partsPerGCD = wideSize / gcd;
		// Build merges of each piece.
		Span<Register> pieces = unmerges;
		for (int i < numMerge)
		{
			let merge = mMIRBuilder.BuildMergeLikeInstr(wideTy, pieces.Slice(i * partsPerGCD, partsPerGCD));
			newMergeRegs.Add(merge[0].Reg);
		}
		// A truncate may be necessary if the requested type doesn't evenly divide the
		// original result type.
		if (dstTy.Bits == wideDstTy.Bits)
			mMIRBuilder.BuildMergeLikeInstr(dstReg, newMergeRegs);
		else
		{
			let finalMerge = mMIRBuilder.BuildMergeLikeInstr(wideDstTy, newMergeRegs);
			mMIRBuilder.BuildTrunc(dstReg, finalMerge[0].Reg);
		}
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult WidenScalarUnmergeValues(MachineInstr mi, int typeIdx, LLT wideTy)
	{
		if (typeIdx != 0)
			return LegalizeResult.UnableToLegalize;
		int numDst = mi.NumOperands - 1;
		var srcReg = mi[numDst].Reg;
		var srcTy = mMRI.GetType(srcReg);
		if (srcTy.IsVector)
			return LegalizeResult.UnableToLegalize;
		let dst0Reg = mi[0].Reg;
		let dstTy = mMRI.GetType(dst0Reg);
		if (!dstTy.IsScalar)
			return LegalizeResult.UnableToLegalize;
		if (wideTy.Bits >= srcTy.Bits)
		{
			if (srcTy.IsPointer)
			{
				let loc = mMIRBuilder.DataLayout;
				if (loc.IsNonIntegral(srcTy.AddressSpace))
					return LegalizeResult.UnableToLegalize;
				srcTy = LLT.Scalar(srcTy.Bits);
				srcReg = mMIRBuilder.BuildPtrToInt(srcTy, srcReg)[0].Reg;
			}
			// Widen SrcTy to WideTy. This does not affect the result, but since the
			// user requested this size, it is probably better handled than SrcTy and
			// should reduce the total number of legalization artifacts.
			if (wideTy.Bits > srcTy.Bits)
			{
				srcTy = wideTy;
				srcReg = mMIRBuilder.BuildAnyExt(wideTy, srcReg)[0].Reg;
			}
			// Theres no unmerge type to target. Directly extract the bits from the
			// source type
			int dstSize = dstTy.Bits;
			mMIRBuilder.BuildTrunc(dst0Reg, srcReg);
			for (int i = 1; i < numDst; i++)
			{
				let shiftAmt = mMIRBuilder.BuildConstant(srcTy, dstSize * i);
				let shr = mMIRBuilder.BuildLShr(srcTy, srcReg, shiftAmt);
				mMIRBuilder.BuildTrunc(mi[i], shr);
			}
			mi.Erase();
			return LegalizeResult.Legalized;
		}
		// Extend the source to a wider type.
		let lcmTy = GISel.GetLCMType(srcTy, wideTy);
		var wideSrc = srcReg;
		if (lcmTy.Bits != srcTy.Bits)
		{
			// TODO: If this is an integral address space, cast to integer and anyext.
			if (srcTy.IsPointer)
				return LegalizeResult.UnableToLegalize;
			wideSrc = mMIRBuilder.BuildAnyExt(lcmTy, wideSrc)[0].Reg;
		}
		let unmerge = mMIRBuilder.BuildUnmerge(wideTy, wideSrc);
		// Create a sequence of unmerges and merges to the original results. Since we
		// may have widened the source, we will need to pad the results with dead defs
		// to cover the source register.
		// e.g. widen s48 to s64:
		// %1:_(s48), %2:_(s48) = G_UNMERGE_VALUES %0:_(s96)
		// =>
		//  %4:_(s192) = G_ANYEXT %0:_(s96)
		//  %5:_(s64), %6, %7 = G_UNMERGE_VALUES %4 ; Requested unmerge
		//  ; unpack to GCD type, with extra dead defs
		//  %8:_(s16), %9, %10, %11 = G_UNMERGE_VALUES %5:_(s64)
		//  %12:_(s16), %13, dead %14, dead %15 = G_UNMERGE_VALUES %6:_(s64)
		//  dead %16:_(s16), dead %17, dead %18, dead %18 = G_UNMERGE_VALUES %7:_(s64)
		//  %1:_(s48) = G_MERGE_VALUES %8:_(s16), %9, %10   ; Remerge to destination
		//  %2:_(s48) = G_MERGE_VALUES %11:_(s16), %12, %13 ; Remerge to destination
		let gcdTy = GISel.GetGCDType(wideTy, dstTy);
		int numUnmerge = unmerge.NumOperands - 1;
		int partsPerRemerge = dstTy.Bits / gcdTy.Bits;
		// Directly unmerge to the destination without going through a GCD type
		// if possible
		if (partsPerRemerge == 1)
		{
			int partsPerUnmerge = wideTy.Bits / dstTy.Bits;
			for (int i < numUnmerge)
			{
				let mib = mMIRBuilder.BuildInstr(TargetOpcode.G_UNMERGE_VALUES);
				for (int j < partsPerUnmerge)
				{
					int idx = (i * partsPerUnmerge) + j;
					if (idx < numDst)
						mib.Def(mi[idx].Reg);
					else
					{
						// Create dead def for excess components.
						mib.Def(mMRI.CreateGeneric(dstTy));
					}
				}
				mib.Use(unmerge[i].Reg);
			}
		}
		else
		{
			let parts = scope List<Register>();
			for (int j < numUnmerge)
				ExtractGCDType(parts, gcdTy, unmerge[j].Reg);
			let remergeParts = scope List<Register>();
			for (int i < numDst)
			{
				for (int j < partsPerRemerge)
				{
					int idx = (i * partsPerRemerge) + j;
					remergeParts.Add(parts[idx]);
				}
				mMIRBuilder.BuildMergeLikeInstr(mi[i].Reg, remergeParts);
				remergeParts.Clear();
			}
		}
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult WidenScalarAddSubOverflow(MachineInstr mi, int typeIdx, LLT wideTy)
	{
		int opcode = 0;
		int extOpcode = 0;
		Register? carryIn = null;
		switch (mi.Opcode)
		{
		case TargetOpcode.G_SADDO:
			opcode = TargetOpcode.G_ADD;
			extOpcode = TargetOpcode.G_SEXT;
		case TargetOpcode.G_SSUBO:
			opcode = TargetOpcode.G_SUB;
			extOpcode = TargetOpcode.G_SEXT;
		case TargetOpcode.G_UADDO:
			opcode = TargetOpcode.G_ADD;
			extOpcode = TargetOpcode.G_ZEXT;
		case TargetOpcode.G_USUBO:
			opcode = TargetOpcode.G_SUB;
			extOpcode = TargetOpcode.G_ZEXT;
		case TargetOpcode.G_SADDE:
			opcode = TargetOpcode.G_UADDE;
			extOpcode = TargetOpcode.G_SEXT;
			carryIn = mi[4].Reg;
		case TargetOpcode.G_SSUBE:
			opcode = TargetOpcode.G_USUBE;
			extOpcode = TargetOpcode.G_SEXT;
			carryIn = mi[4].Reg;
		case TargetOpcode.G_UADDE:
			opcode = TargetOpcode.G_UADDE;
			extOpcode = TargetOpcode.G_ZEXT;
			carryIn = mi[4].Reg;
		case TargetOpcode.G_USUBE:
			opcode = TargetOpcode.G_USUBE;
			extOpcode = TargetOpcode.G_ZEXT;
			carryIn = mi[4].Reg;
		default:
			Runtime.FatalError("Unexpected opcode!");
		}
		if (typeIdx == 1)
		{
			let boolExtOp = mMIRBuilder.GetBoolExtOp(wideTy.IsVector, false);
			mObserver.ChangingInstr(mi);
			if (carryIn.HasValue)
				WidenScalarSrc(mi, wideTy, 4, boolExtOp);
			WidenScalarDst(mi, wideTy, 1);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		}
		let lhsExt = mMIRBuilder.BuildInstr(extOpcode, wideTy, mi[2]);
		let rhsExt = mMIRBuilder.BuildInstr(extOpcode, wideTy, mi[3]);
		// Do the arithmetic in the larger type.
		Register newOp = default;
		if (carryIn.HasValue)
		{
			let carryOutTy = mMRI.GetType(mi[1].Reg);
			newOp = mMIRBuilder.BuildInstr(opcode, scope DstOp[](wideTy, carryOutTy), scope SrcOp[](lhsExt, rhsExt, carryIn.Value))[0].Reg;
		}
		else
			newOp = mMIRBuilder.BuildInstr(opcode, wideTy, lhsExt, rhsExt)[0].Reg;
		let origTy = mMRI.GetType(mi[0].Reg);
		let truncOp = mMIRBuilder.BuildTrunc(origTy, newOp);
		let extOp = mMIRBuilder.BuildInstr(extOpcode, wideTy, truncOp);
		// There is no overflow if the ExtOp is the same as NewOp.
		mMIRBuilder.BuildICmp(CmpPredicate.INE, mi[1], newOp, extOp);
		// Now trunc the NewOp to the original result.
		mMIRBuilder.BuildTrunc(mi[0], newOp);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult WidenScalar(MachineInstr mi, int typeIdx, LLT wideTy)
	{
		int opcode = mi.Opcode;
		switch (opcode)
		{
		case TargetOpcode.G_MERGE_VALUES:
			return WidenScalarMergeValues(mi, typeIdx, wideTy);
		case TargetOpcode.G_UNMERGE_VALUES:
			return WidenScalarUnmergeValues(mi, typeIdx, wideTy);
		case TargetOpcode.G_UADDO, TargetOpcode.G_USUBO, TargetOpcode.G_UADDE, TargetOpcode.G_USUBE:
			return WidenScalarAddSubOverflow(mi, typeIdx, wideTy);
		case TargetOpcode.G_CTTZ, TargetOpcode.G_CTTZ_ZERO_UNDEF, TargetOpcode.G_CTLZ, TargetOpcode.G_CTPOP:
			if (typeIdx == 0)
			{
				mObserver.ChangingInstr(mi);
				WidenScalarDst(mi, wideTy, 0);
				mObserver.ChangedInstr(mi);
				return LegalizeResult.Legalized;
			}
			let srcReg = mi[1].Reg;
			// First extend the input.
			int extOpc = ((opcode == TargetOpcode.G_CTTZ) || (opcode == TargetOpcode.G_CTTZ_ZERO_UNDEF)) ? TargetOpcode.G_ANYEXT : TargetOpcode.G_ZEXT;
			var mibSrc = mMIRBuilder.BuildInstr(extOpc, wideTy, srcReg);
			let curTy = mMRI.GetType(srcReg);
			int newOpc = opcode;
			if (newOpc == TargetOpcode.G_CTTZ)
			{
				// The count is the same in the larger type except if the original
				// value was zero.  This can be handled by setting the bit just off
				// the top of the original type.
				let topBit = APInt.OneBit(wideTy.Bits, curTy.Bits);
				mibSrc = mMIRBuilder.BuildOr(wideTy, mibSrc, mMIRBuilder.BuildConstant(wideTy, topBit));
				// Now we know the operand is non-zero, use the more relaxed opcode.
				newOpc = TargetOpcode.G_CTTZ_ZERO_UNDEF;
			}
			int sizeDiff = wideTy.Bits - curTy.Bits;
			if (opcode == TargetOpcode.G_CTLZ_ZERO_UNDEF)
			{
				// An optimization where the result is the CTLZ after the left shift by
				// (Difference in widety and current ty), that is,
				// MIBSrc = MIBSrc << (sizeinbits(WideTy) - sizeinbits(CurTy))
				// Result = ctlz MIBSrc
				mibSrc = mMIRBuilder.BuildShl(wideTy, mibSrc, mMIRBuilder.BuildConstant(wideTy, sizeDiff));
			}
			// Perform the operation at the larger size.
			var mibNewOp = mMIRBuilder.BuildInstr(newOpc, wideTy, mibSrc);
			// This is already the correct result for CTPOP and CTTZs
			if (opcode == TargetOpcode.G_CTLZ)
			{
				// The correct result is NewOp - (Difference in widety and current ty).
				mibNewOp = mMIRBuilder.BuildSub(wideTy, mibNewOp, mMIRBuilder.BuildConstant(wideTy, sizeDiff));
			}
			mMIRBuilder.BuildZExtOrTrunc(mi[0], mibNewOp);
			mi.Erase();
			return LegalizeResult.Legalized;
		case TargetOpcode.G_BSWAP:
			mObserver.ChangingInstr(mi);
			let dstReg = mi[0].Reg;
			let shrReg = mMRI.CreateGeneric(wideTy);
			let dstExt = mMRI.CreateGeneric(wideTy);
			let shiftAmtReg = mMRI.CreateGeneric(wideTy);
			WidenScalarSrc(mi, wideTy, 1, TargetOpcode.G_ANYEXT);
			mi[0].Reg = dstExt;
			mMIRBuilder.mPosition = mMIRBuilder.mPosition.mNext;
			let ty = mMRI.GetType(dstReg);
			int diffBits = wideTy.ScalarBits - ty.ScalarBits;
			mMIRBuilder.BuildConstant(shiftAmtReg, diffBits);
			mMIRBuilder.BuildLShr(shrReg, dstExt, shiftAmtReg);
			mMIRBuilder.BuildTrunc(dstReg, shrReg);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_FREEZE, TargetOpcode.G_CONSTANT_FOLD_BARRIER:
			mObserver.ChangingInstr(mi);
			WidenScalarSrc(mi, wideTy, 1, TargetOpcode.G_ANYEXT);
			WidenScalarDst(mi, wideTy);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_ADD, TargetOpcode.G_AND, TargetOpcode.G_MUL, TargetOpcode.G_OR, TargetOpcode.G_XOR, TargetOpcode.G_SUB:
			mObserver.ChangingInstr(mi);
			WidenScalarSrc(mi, wideTy, 1, TargetOpcode.G_ANYEXT);
			WidenScalarSrc(mi, wideTy, 2, TargetOpcode.G_ANYEXT);
			WidenScalarDst(mi, wideTy);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_SHL:
			mObserver.ChangingInstr(mi);
			if (typeIdx == 0)
			{
				WidenScalarSrc(mi, wideTy, 1, TargetOpcode.G_ANYEXT);
				WidenScalarDst(mi, wideTy);
			}
			else
			{
				// The "number of bits to shift" operand must preserve its value as an
				// unsigned integer:
				WidenScalarSrc(mi, wideTy, 2, TargetOpcode.G_ZEXT);
			}
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_SDIV, TargetOpcode.G_SREM, TargetOpcode.G_SMIN, TargetOpcode.G_SMAX:
			mObserver.ChangingInstr(mi);
			WidenScalarSrc(mi, wideTy, 1, TargetOpcode.G_SEXT);
			WidenScalarSrc(mi, wideTy, 2, TargetOpcode.G_SEXT);
			WidenScalarDst(mi, wideTy);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_ASHR, TargetOpcode.G_LSHR:
			mObserver.ChangingInstr(mi);
			if (typeIdx == 0)
			{
				int cvtOp = (opcode == TargetOpcode.G_ASHR) ? TargetOpcode.G_SEXT : TargetOpcode.G_ZEXT;
				WidenScalarSrc(mi, wideTy, 1, cvtOp);
				WidenScalarDst(mi, wideTy);
			}
			else
			{
				// The "number of bits to shift" operand must preserve its value as an
				// unsigned integer:
				WidenScalarSrc(mi, wideTy, 2, TargetOpcode.G_ZEXT);
			}
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_UDIV, TargetOpcode.G_UREM:
			mObserver.ChangingInstr(mi);
			WidenScalarSrc(mi, wideTy, 1, TargetOpcode.G_ZEXT);
			WidenScalarSrc(mi, wideTy, 2, TargetOpcode.G_ZEXT);
			WidenScalarDst(mi, wideTy);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_UMIN, TargetOpcode.G_UMAX:
			let ty = mMRI.GetType(mi[0].Reg);
			let ctx = mMIRBuilder.mFunc.mSource.mModule.mContext;
			int extOpc = TargetOpcode.G_ZEXT;
			mObserver.ChangingInstr(mi);
			WidenScalarSrc(mi, wideTy, 1, extOpc);
			WidenScalarSrc(mi, wideTy, 2, extOpc);
			WidenScalarDst(mi, wideTy);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_SELECT:
			mObserver.ChangingInstr(mi);
			if (typeIdx == 0)
			{
				// Perform operation at larger width (any extension is fine here, high
				// bits don't affect the result) and then truncate the result back to the
				// original type.
				WidenScalarSrc(mi, wideTy, 2, TargetOpcode.G_ANYEXT);
				WidenScalarSrc(mi, wideTy, 3, TargetOpcode.G_ANYEXT);
				WidenScalarDst(mi, wideTy);
			}
			else
			{
				let isVec = mMRI.GetType(mi[1].Reg).IsVector;
				// Explicit extension is required here since high bits affect the result.
				WidenScalarSrc(mi, wideTy, 1, mMIRBuilder.GetBoolExtOp(isVec, false));
			}
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_FPTOSI, TargetOpcode.G_FPTOUI:
			mObserver.ChangingInstr(mi);
			if (typeIdx == 0)
				WidenScalarDst(mi, wideTy);
			else
				WidenScalarSrc(mi, wideTy, 1, TargetOpcode.G_FPEXT);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_SITOFP:
			mObserver.ChangingInstr(mi);
			if (typeIdx == 0)
				WidenScalarDst(mi, wideTy, 0, TargetOpcode.G_FPTRUNC);
			else
				WidenScalarSrc(mi, wideTy, 1, TargetOpcode.G_SEXT);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_UITOFP:
			mObserver.ChangingInstr(mi);
			if (typeIdx == 0)
				WidenScalarDst(mi, wideTy, 0, TargetOpcode.G_FPTRUNC);
			else
				WidenScalarSrc(mi, wideTy, 1, TargetOpcode.G_ZEXT);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_LOAD, TargetOpcode.G_SEXTLOAD, TargetOpcode.G_ZEXTLOAD:
			mObserver.ChangingInstr(mi);
			WidenScalarDst(mi, wideTy);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_STORE:
			if (typeIdx != 0)
				return LegalizeResult.UnableToLegalize;
			let ty = mMRI.GetType(mi[0].Reg);
			if (!ty.IsScalar)
			{
				// We need to widen the vector element type.
				mObserver.ChangingInstr(mi);
				WidenScalarSrc(mi, wideTy, 0, TargetOpcode.G_ANYEXT);
				// We also need to adjust the MMO to turn this into a truncating store.
				var mmo = mi.MemOperands[0];
				let mf = mMIRBuilder.mFunc;
				let newMMO = mf.CreateMemOperand(mmo, mmo.mPointer, ty);
				mi.SetMemOperands(scope MachineMemOperand[](newMMO), mf);
				mObserver.ChangedInstr(mi);
				return LegalizeResult.Legalized;
			}
			mObserver.ChangingInstr(mi);
			int extType = (ty.ScalarBits == 1) ? TargetOpcode.G_ZEXT : TargetOpcode.G_ANYEXT;
			WidenScalarSrc(mi, wideTy, 0, extType);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_CONSTANT:
			ref MachineOperand srcMO = ref mi[1];
			let ctx = mMIRBuilder.mFunc.mSource.mModule.mContext;
			int extOpc = (int32)mLI.GetExtOpcodeForWideningConstant(mMRI.GetType(mi[0].Reg));
			let srcVal = srcMO.CImm.mValue;
			let val = (extOpc == TargetOpcode.G_SEXT) ? srcVal.SExt(wideTy.Bits) : srcVal.ZExt(wideTy.Bits);
			mObserver.ChangingInstr(mi);
			srcMO = .CImm((ConstantInt)ctx.GetInt(ctx.GetInt(val.Width), val));
			srcMO.mParent = mi;
			WidenScalarDst(mi, wideTy);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_IMPLICIT_DEF:
			mObserver.ChangingInstr(mi);
			WidenScalarDst(mi, wideTy);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_FCMP:
			mObserver.ChangingInstr(mi);
			if (typeIdx == 0)
				WidenScalarDst(mi, wideTy);
			else
			{
				WidenScalarSrc(mi, wideTy, 2, TargetOpcode.G_FPEXT);
				WidenScalarSrc(mi, wideTy, 3, TargetOpcode.G_FPEXT);
			}
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_ICMP:
			mObserver.ChangingInstr(mi);
			if (typeIdx == 0)
				WidenScalarDst(mi, wideTy);
			else
			{
				let srcTy = mMRI.GetType(mi[2].Reg);
				let pred = (CmpPredicate)mi[1].Predicate;
				let ctx = mMIRBuilder.mFunc.mSource.mModule.mContext;
				int extOpcode = pred.IsSigned ? TargetOpcode.G_SEXT : TargetOpcode.G_ZEXT;
				WidenScalarSrc(mi, wideTy, 2, extOpcode);
				WidenScalarSrc(mi, wideTy, 3, extOpcode);
			}
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_PTR_ADD:
			mObserver.ChangingInstr(mi);
			WidenScalarSrc(mi, wideTy, 2, TargetOpcode.G_SEXT);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_PHI:
			mObserver.ChangingInstr(mi);
			for (int i = 1; i < mi.NumOperands; i += 2)
			{
				let opMBB = mi[i + 1].Block;
				mMIRBuilder.SetInsertPt(opMBB, opMBB.FirstTerminatorForward);
				WidenScalarSrc(mi, wideTy, i, TargetOpcode.G_ANYEXT);
			}
			let mbb = mi.mParent;
			// The builder goes behind this instruction before it adds something.
			mMIRBuilder.SetInsertPt(mbb, mbb.GetPrevious(mbb.FirstNonPHI));
			WidenScalarDst(mi, wideTy);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_INTRINSIC_TRUNC, TargetOpcode.G_INTRINSIC_ROUNDEVEN:
			mObserver.ChangingInstr(mi);
			for (int i = 1; i < mi.NumOperands; i++)
				WidenScalarSrc(mi, wideTy, i, TargetOpcode.G_FPEXT);
			WidenScalarDst(mi, wideTy, 0, TargetOpcode.G_FPTRUNC);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_LROUND, TargetOpcode.G_LLROUND:
			mObserver.ChangingInstr(mi);
			if (typeIdx == 0)
				WidenScalarDst(mi, wideTy);
			else
				WidenScalarSrc(mi, wideTy, 1, TargetOpcode.G_FPEXT);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_PTRTOINT:
			if (typeIdx != 0)
				return LegalizeResult.UnableToLegalize;
			mObserver.ChangingInstr(mi);
			WidenScalarDst(mi, wideTy, 0);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		default:
			return LegalizeResult.UnableToLegalize;
		}
	}

	public LegalizeResult Lower(MachineInstr mi, int typeIdx, LLT lowerHintTy)
	{
		switch (mi.Opcode)
		{
		case TargetOpcode.G_FNEG:
			let (res, subByReg) = mi.GetFirst2Regs();
			let ty = mMRI.GetType(res);
			let signMask = mMIRBuilder.BuildConstant(ty, APInt.SignedMin(ty.ScalarBits));
			mMIRBuilder.BuildXor(res, subByReg, signMask);
			mi.Erase();
			return LegalizeResult.Legalized;
		case TargetOpcode.G_UITOFP:
			return LowerUITOFP(mi);
		case TargetOpcode.G_FPTOUI:
			return LowerFPTOUI(mi);
		case TargetOpcode.G_SMIN, TargetOpcode.G_SMAX, TargetOpcode.G_UMIN, TargetOpcode.G_UMAX:
			return LowerMinMax(mi);
		case TargetOpcode.G_SEXT_INREG:
			let sizeInBits = mi[2].Imm;
			let (dstReg, srcReg) = mi.GetFirst2Regs();
			let dstTy = mMRI.GetType(dstReg);
			let tmpRes = mMRI.CreateGeneric(dstTy);
			let mibSz = mMIRBuilder.BuildConstant(dstTy, dstTy.ScalarBits - sizeInBits);
			mMIRBuilder.BuildShl(tmpRes, srcReg, mibSz[0]);
			mMIRBuilder.BuildAShr(dstReg, tmpRes, mibSz[0]);
			mi.Erase();
			return LegalizeResult.Legalized;
		case TargetOpcode.G_DYN_STACKALLOC:
			return LowerDynStackAlloc(mi);
		case TargetOpcode.G_STACKSAVE:
			return LowerStackSave(mi);
		case TargetOpcode.G_STACKRESTORE:
			return LowerStackRestore(mi);
		case TargetOpcode.G_FABS:
			return LowerFAbs(mi);
		default:
			return LegalizeResult.UnableToLegalize;
		}
	}

	public uint64 GetStackTemporaryAlignment(LLT ty, uint64 minAlign = 1) => Math.Max(MathExtras.PowerOf2Ceil((uint64)ty.Bytes), minAlign);

	public MachineInstr CreateStackTemporary(int bytes, uint64 alignment, out MachinePointerInfo ptrInfo)
	{
		let mf = mMIRBuilder.mFunc;
		let loc = mMIRBuilder.DataLayout;
		let frameIdx = mf.mFrame.CreateObject(bytes, alignment);
		let addrSpace = loc.mAllocaAddressSpace;
		let framePtrTy = LLT.Pointer(addrSpace, loc.PointerBits(addrSpace));
		ptrInfo = MachinePointerInfo.FixedStack(mf, frameIdx);
		return mMIRBuilder.BuildFrameIndex(framePtrTy, frameIdx);
	}

	/// Check that all vector operands have same number of elements. Other operands
	/// should be listed in NonVecOp.
	/// Fill \p DstOps with DstOps that have same number of elements combined as
	/// the Ty. These DstOps have either scalar type when \p NumElts = 1 or are
	/// vectors with \p NumElts elements. When Ty.getNumElements() is not multiple
	/// of \p NumElts last DstOp (leftover) has fewer then \p NumElts elements.
	public static void MakeDstOps(List<DstOp> dstOps, LLT ty, int numElts)
	{
		LLT leftoverTy = default;
		let narrowTy = ty.ChangeCount(numElts);
		int numParts = 0;
		int numLeftover = 0;
		(numParts, numLeftover) = GetNarrowTypeBreakDown(ty, narrowTy, out leftoverTy);
		for (int i < numParts)
			dstOps.Add(narrowTy);
		if (leftoverTy.IsValid)
			dstOps.Add(leftoverTy);
	}

	/// Handle splitting vector operations which need to have the same number of
	/// elements in each type index, but each type index may have a different element
	/// type.
	/// e.g.  <4 x s64> = G_SHL <4 x s64>, <4 x s32> ->
	///       <2 x s64> = G_SHL <2 x s64>, <2 x s32>
	///       <2 x s64> = G_SHL <2 x s64>, <2 x s32>
	/// Also handles some irregular breakdown cases, e.g.
	/// e.g.  <3 x s64> = G_SHL <3 x s64>, <3 x s32> ->
	///       <2 x s64> = G_SHL <2 x s64>, <2 x s32>
	///             s64 = G_SHL s64, s32
	public LegalizeResult FewerElementsVectorMultiEltType(MachineInstr mi, int numElts)
	{
		int origNumElts = mMRI.GetType(mi[0].Reg).Count;
		int numInputs = mi.NumOperands - mi.NumExplicitDefs;
		let numDefs = mi.NumExplicitDefs;
		// Create DstOps (sub-vectors with NumElts elts + Leftover) for each output.
		// Build instructions with DstOps to use instruction found by CSE directly.
		// CSE copies found instruction into given vreg when building with vreg dest.
		let outputOpsPieces = scope Lists<DstOp>(numDefs);
		// Output registers will be taken from created instructions.
		let outputRegs = scope Lists<Register>(numDefs);
		for (int i < numDefs)
			MakeDstOps(outputOpsPieces[i], mMRI.GetType(mi[i].Reg), numElts);
		// Split vector input operands into sub-vectors with NumElts elts + Leftover.
		let inputOpsPieces = scope Lists<SrcOp>(numInputs);
		int useNo = 0;
		for (var useIdx = numDefs; useIdx < mi.NumOperands; ++useIdx, ++useNo)
		{
			let splitPieces = scope List<Register>();
			GISel.ExtractVectorParts(mi[useIdx].Reg, numElts, splitPieces, mMIRBuilder, mMRI);
			for (let piece in splitPieces)
				inputOpsPieces[useNo].Add(piece);
		}
		int numLeftovers = ((origNumElts % numElts) != 0) ? 1 : 0;
		// Take i-th piece of each input operand split and build sub-vector/scalar
		// instruction. Set i-th DstOp(s) from OutputOpsPieces as destination(s).
		for (int i < (origNumElts / numElts) + numLeftovers)
		{
			let defs = scope List<DstOp>();
			for (int dstNo < numDefs)
				defs.Add(outputOpsPieces[dstNo][i]);
			let uses = scope List<SrcOp>();
			for (int inputNo < numInputs)
				uses.Add(inputOpsPieces[inputNo][i]);
			let part = mMIRBuilder.BuildInstr(mi.Opcode, defs, uses, mi.mFlags & MachineInstr.cAllMath);
			for (int dstNo < numDefs)
				outputRegs[dstNo].Add(part[dstNo].Reg);
		}
		// Merge small outputs into MI's output for each def operand.
		if (numLeftovers != 0)
		{
			for (int i < numDefs)
				MergeMixedSubvectors(mi[i].Reg, outputRegs[i]);
		}
		else
		{
			for (int i < numDefs)
				mMIRBuilder.BuildMergeLikeInstr(mi[i].Reg, outputRegs[i]);
		}
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult FewerElementsVectorPhi(MachineInstr mi, int numElts)
	{
		int origNumElts = mMRI.GetType(mi[0].Reg).Count;
		int numInputs = mi.NumOperands - mi.NumExplicitDefs;
		let numDefs = mi.NumExplicitDefs;
		let outputOpsPieces = scope List<DstOp>();
		let outputRegs = scope List<Register>();
		MakeDstOps(outputOpsPieces, mMRI.GetType(mi[0].Reg), numElts);
		// Instructions that perform register split will be inserted in basic block
		// where register is defined (basic block is in the next operand).
		let inputOpsPieces = scope Lists<Register>(numInputs / 2);
		int useNo = 0;
		for (var useIdx = numDefs; useIdx < mi.NumOperands; useIdx += 2, ++useNo)
		{
			let opMBB = mi[useIdx + 1].Block;
			mMIRBuilder.SetInsertPt(opMBB, opMBB.FirstTerminatorForward);
			GISel.ExtractVectorParts(mi[useIdx].Reg, numElts, inputOpsPieces[useNo], mMIRBuilder, mMRI);
		}
		// Build PHIs with fewer elements.
		int numLeftovers = ((origNumElts % numElts) != 0) ? 1 : 0;
		mMIRBuilder.SetInsertPt(mi.mParent, mi);
		for (int i < (origNumElts / numElts) + numLeftovers)
		{
			let phi = mMIRBuilder.BuildInstr(TargetOpcode.G_PHI);
			phi.Def(mMRI.CreateGeneric(outputOpsPieces[i].GetType(mMRI)));
			outputRegs.Add(phi[0].Reg);
			for (int j < numInputs / 2)
			{
				phi.Use(inputOpsPieces[j][i]);
				phi.Add(mi[(1 + (j * 2)) + 1]);
			}
		}
		// Set the insert point after the existing PHIs
		let mbb = mi.mParent;
		mMIRBuilder.SetInsertPt(mbb, mbb.FirstNonPHI);
		// Merge small outputs into MI's def.
		if (numLeftovers != 0)
			MergeMixedSubvectors(mi[0].Reg, outputRegs);
		else
			mMIRBuilder.BuildMergeLikeInstr(mi[0].Reg, outputRegs);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult FewerElementsVectorMerge(MachineInstr mi, int typeIdx, LLT narrowTy)
	{
		let (dstReg, dstTy, srcReg, srcTy) = mi.GetFirst2RegLLTs();
		// Requires compatible types. Otherwise user of DstReg did not perform unmerge
		// that should have been artifact combined. Most likely instruction that uses
		// DstReg has to do more/fewer elements legalization compatible with NarrowTy.
		if (narrowTy == srcTy)
			return LegalizeResult.UnableToLegalize;
		// This attempts to lower part of LCMTy merge/unmerge sequence. Intended use
		// is for old mir tests. Since the changes to more/fewer elements it should no
		// longer be possible to generate MIR like this when starting from llvm-ir
		// because LCMTy approach was replaced with merge/unmerge to vector elements.
		if (typeIdx == 1)
		{
			if (((dstTy.Bits % narrowTy.Bits) != 0) || (narrowTy.Count >= srcTy.Count))
				return LegalizeResult.UnableToLegalize;
			// %2:_(DstTy) = G_CONCAT_VECTORS %0:_(SrcTy), %1:_(SrcTy)
			// %3:_(EltTy), %4, %5 = G_UNMERGE_VALUES %0:_(SrcTy)
			// %6:_(EltTy), %7, %8 = G_UNMERGE_VALUES %1:_(SrcTy)
			// %9:_(NarrowTy) = G_BUILD_VECTOR %3:_(EltTy), %4
			// %10:_(NarrowTy) = G_BUILD_VECTOR %5:_(EltTy), %6
			// %11:_(NarrowTy) = G_BUILD_VECTOR %7:_(EltTy), %8
			// %2:_(DstTy) = G_CONCAT_VECTORS %9:_(NarrowTy), %10, %11
			let elts = scope List<Register>();
			let eltTy = mMRI.GetType(mi[1].Reg).ScalarType;
			for (int i = 1; i < mi.NumOperands; i++)
			{
				let unmerge = mMIRBuilder.BuildUnmerge(eltTy, mi[i].Reg);
				for (int j < unmerge.NumExplicitDefs)
					elts.Add(unmerge[j].Reg);
			}
			let narrowTyElts = scope List<Register>();
			int numNarrowTyElts = narrowTy.Count;
			int numNarrowTyPieces = dstTy.Count / numNarrowTyElts;
			int offset = 0;
			for (int i = 0; i < numNarrowTyPieces; ++i, offset += numNarrowTyElts)
			{
				let pieces = Span<Register>(&elts[offset], numNarrowTyElts);
				narrowTyElts.Add(mMIRBuilder.BuildMergeLikeInstr(narrowTy, pieces)[0].Reg);
			}
			mMIRBuilder.BuildMergeLikeInstr(dstReg, narrowTyElts);
			mi.Erase();
			return LegalizeResult.Legalized;
		}
		if (((narrowTy.Bits % srcTy.Bits) != 0) || ((dstTy.Bits % narrowTy.Bits) != 0))
			return LegalizeResult.UnableToLegalize;
		// This is most likely SrcTy (smaller then register size) packed in DstTy
		// (larger then register size) and since merge was not combined it will be
		// lowered to bit sequence packing into register. Merge SrcTy to NarrowTy
		// (register size) pieces first. Then merge each of NarrowTy pieces to DstTy.
		// %0:_(DstTy) = G_MERGE_VALUES %1:_(SrcTy), %2, %3, %4
		// %5:_(NarrowTy) = G_MERGE_VALUES %1:_(SrcTy), %2 - sequence of bits in reg
		// %6:_(NarrowTy) = G_MERGE_VALUES %3:_(SrcTy), %4
		// %0:_(DstTy)  = G_MERGE_VALUES %5:_(NarrowTy), %6 - reg sequence
		let narrowTyElts = scope List<Register>();
		int numParts = dstTy.Count / narrowTy.Count;
		int numSrcElts = srcTy.IsVector ? srcTy.Count : 1;
		int numElts = narrowTy.Count / numSrcElts;
		for (int i < numParts)
		{
			let sources = scope List<Register>();
			for (int j < numElts)
				sources.Add(mi[(1 + (i * numElts)) + j].Reg);
			narrowTyElts.Add(mMIRBuilder.BuildMergeLikeInstr(narrowTy, sources)[0].Reg);
		}
		mMIRBuilder.BuildMergeLikeInstr(dstReg, narrowTyElts);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult ReduceLoadStoreWidth(MachineInstr ldStMI, int typeIdx, LLT narrowTy)
	{
		// FIXME: Don't know how to handle secondary types yet.
		if (typeIdx != 0)
			return LegalizeResult.UnableToLegalize;
		if (!narrowTy.IsByteSized)
			return LegalizeResult.UnableToLegalize;
		// This implementation doesn't work for atomics. Give up instead of doing
		// something invalid.
		if (ldStMI.MemOperands[0].IsAtomic)
			return LegalizeResult.UnableToLegalize;
		let isLoad = GInstr.Is(ldStMI, .GLoad);
		let valReg = ldStMI[0].Reg;
		let addrReg = ldStMI[1].Reg;
		let valTy = mMRI.GetType(valReg);
		// FIXME: Do we need a distinct NarrowMemory legalize action?
		if (valTy.Bits != 8 * ldStMI.MemOperands[0].mType.Bytes)
			return LegalizeResult.UnableToLegalize;
		int numParts = -1;
		int numLeftover = -1;
		LLT leftoverTy = default;
		let narrowRegs = scope List<Register>();
		let narrowLeftoverRegs = scope List<Register>();
		if (isLoad)
			(numParts, numLeftover) = GetNarrowTypeBreakDown(valTy, narrowTy, out leftoverTy);
		else
		{
			if (GISel.ExtractParts(valReg, valTy, narrowTy, ref leftoverTy, narrowRegs, narrowLeftoverRegs, mMIRBuilder, mMRI))
			{
				numParts = narrowRegs.Count;
				numLeftover = narrowLeftoverRegs.Count;
			}
		}
		if (numParts == -1)
			return LegalizeResult.UnableToLegalize;
		let ptrTy = mMRI.GetType(addrReg);
		let offsetTy = LLT.Scalar(ptrTy.Bits);
		int totalSize = valTy.Bits;
		// Split the load/store into PartTy sized pieces starting at Offset. If this
		// is a load, return the new registers in ValRegs. For a store, each elements
		// of ValRegs should be PartTy. Returns the next offset that needs to be
		// handled.
				var mmo = ldStMI.MemOperands[0];
		int SplitTypePieces(LLT partTy, List<Register> valRegs, int numParts, int offset)
		{
			var offset;
			let mf = mMIRBuilder.mFunc;
			int partSize = partTy.Bits;
			let e = numParts;
			for (int idx = 0; (idx != e) && (offset < totalSize); ++idx)
			{
				int byteOffset = offset / 8;
				Register newAddrReg = default;
				mMIRBuilder.MaterializeObjectPtrOffset(ref newAddrReg, addrReg, offsetTy, (uint64)byteOffset);
				let newMMO = mf.CreateMemOperand(mmo, byteOffset, partTy);
				if (isLoad)
				{
					let dst = mMRI.CreateGeneric(partTy);
					valRegs.Add(dst);
					mMIRBuilder.BuildLoad(dst, newAddrReg, newMMO);
				}
				else
					mMIRBuilder.BuildStore(valRegs[idx], newAddrReg, newMMO);
				offset = offset + partSize;
			}
			return offset;
		}
		int offset = 0;
		let handledOffset = SplitTypePieces(narrowTy, narrowRegs, numParts, offset);
		// Handle the rest of the register if this isn't an even type breakdown.
		if (leftoverTy.IsValid)
			SplitTypePieces(leftoverTy, narrowLeftoverRegs, numLeftover, handledOffset);
		if (isLoad)
			InsertParts(valReg, valTy, narrowTy, narrowRegs, leftoverTy, narrowLeftoverRegs);
		ldStMI.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult FewerElementsVector(MachineInstr mi, int typeIdx, LLT narrowTy)
	{
		let gmi = mi;
		int numElts = narrowTy.IsVector ? narrowTy.Count : 1;
		switch (mi.Opcode)
		{
		case TargetOpcode.G_IMPLICIT_DEF, TargetOpcode.G_AND, TargetOpcode.G_OR, TargetOpcode.G_XOR, TargetOpcode.G_ADD, TargetOpcode.G_SUB, TargetOpcode.G_MUL, TargetOpcode.G_SMULH, TargetOpcode.G_UMULH, TargetOpcode.G_INTRINSIC_ROUNDEVEN, TargetOpcode.G_INTRINSIC_TRUNC, TargetOpcode.G_FREEZE, TargetOpcode.G_SHL, TargetOpcode.G_LSHR, TargetOpcode.G_ASHR, TargetOpcode.G_ZEXT, TargetOpcode.G_SEXT, TargetOpcode.G_ANYEXT, TargetOpcode.G_UADDO, TargetOpcode.G_USUBO, TargetOpcode.G_UADDE, TargetOpcode.G_USUBE:
			return FewerElementsVectorMultiEltType(gmi, numElts);
		case TargetOpcode.G_PHI:
			return FewerElementsVectorPhi(gmi, numElts);
		case TargetOpcode.G_BUILD_VECTOR:
			return FewerElementsVectorMerge(mi, typeIdx, narrowTy);
		case TargetOpcode.G_LOAD, TargetOpcode.G_STORE:
			return ReduceLoadStoreWidth(mi, typeIdx, narrowTy);
		default:
			return LegalizeResult.UnableToLegalize;
		}
	}

	public LegalizeResult NarrowScalarShiftByConstant(MachineInstr mi, APInt amt, LLT halfTy, LLT amtTy)
	{
		let inL = mMRI.CreateGeneric(halfTy);
		let inH = mMRI.CreateGeneric(halfTy);
		mMIRBuilder.BuildUnmerge(scope Register[](inL, inH), mi[1]);
		if (amt.IsZero)
		{
			mMIRBuilder.BuildMergeLikeInstr(mi[0], scope Register[](inL, inH));
			mi.Erase();
			return LegalizeResult.Legalized;
		}
		let nvt = halfTy;
		int nvtBits = halfTy.Bits;
		int vtBits = 2 * nvtBits;
		Register lo;
		Register hi;
		if (mi.Opcode == TargetOpcode.G_SHL)
		{
			if (amt.UGt((uint64)vtBits))
				lo = hi = mMIRBuilder.BuildConstant(nvt, 0)[0].Reg;
			else if (amt.UGt((uint64)nvtBits))
			{
				lo = mMIRBuilder.BuildConstant(nvt, 0)[0].Reg;
				hi = mMIRBuilder.BuildShl(nvt, inL, mMIRBuilder.BuildConstant(amtTy, amt - APInt(amt.Width, (uint64)nvtBits)))[0].Reg;
			}
			else if ((amt == (uint64)nvtBits))
			{
				lo = mMIRBuilder.BuildConstant(nvt, 0)[0].Reg;
				hi = inL;
			}
			else
			{
				lo = mMIRBuilder.BuildShl(nvt, inL, mMIRBuilder.BuildConstant(amtTy, amt))[0].Reg;
				let orLHS = mMIRBuilder.BuildShl(nvt, inH, mMIRBuilder.BuildConstant(amtTy, amt));
				let orRHS = mMIRBuilder.BuildLShr(nvt, inL, mMIRBuilder.BuildConstant(amtTy, APInt(amt.Width, (uint64)nvtBits) - amt));
				hi = mMIRBuilder.BuildOr(nvt, orLHS, orRHS)[0].Reg;
			}
		}
		else if (mi.Opcode == TargetOpcode.G_LSHR)
		{
			if (amt.UGt((uint64)vtBits))
				lo = hi = mMIRBuilder.BuildConstant(nvt, 0)[0].Reg;
			else if (amt.UGt((uint64)nvtBits))
			{
				lo = mMIRBuilder.BuildLShr(nvt, inH, mMIRBuilder.BuildConstant(amtTy, amt - APInt(amt.Width, (uint64)nvtBits)))[0].Reg;
				hi = mMIRBuilder.BuildConstant(nvt, 0)[0].Reg;
			}
			else if ((amt == (uint64)nvtBits))
			{
				lo = inH;
				hi = mMIRBuilder.BuildConstant(nvt, 0)[0].Reg;
			}
			else
			{
				let shiftAmtConst = mMIRBuilder.BuildConstant(amtTy, amt);
				let orLHS = mMIRBuilder.BuildLShr(nvt, inL, shiftAmtConst);
				let orRHS = mMIRBuilder.BuildShl(nvt, inH, mMIRBuilder.BuildConstant(amtTy, APInt(amt.Width, (uint64)nvtBits) - amt));
				lo = mMIRBuilder.BuildOr(nvt, orLHS, orRHS)[0].Reg;
				hi = mMIRBuilder.BuildLShr(nvt, inH, shiftAmtConst)[0].Reg;
			}
		}
		else
		{
			if (amt.UGt((uint64)vtBits))
				hi = lo = mMIRBuilder.BuildAShr(nvt, inH, mMIRBuilder.BuildConstant(amtTy, nvtBits - 1))[0].Reg;
			else if (amt.UGt((uint64)nvtBits))
			{
				lo = mMIRBuilder.BuildAShr(nvt, inH, mMIRBuilder.BuildConstant(amtTy, amt - APInt(amt.Width, (uint64)nvtBits)))[0].Reg;
				hi = mMIRBuilder.BuildAShr(nvt, inH, mMIRBuilder.BuildConstant(amtTy, nvtBits - 1))[0].Reg;
			}
			else if ((amt == (uint64)nvtBits))
			{
				lo = inH;
				hi = mMIRBuilder.BuildAShr(nvt, inH, mMIRBuilder.BuildConstant(amtTy, nvtBits - 1))[0].Reg;
			}
			else
			{
				let shiftAmtConst = mMIRBuilder.BuildConstant(amtTy, amt);
				let orLHS = mMIRBuilder.BuildLShr(nvt, inL, shiftAmtConst);
				let orRHS = mMIRBuilder.BuildShl(nvt, inH, mMIRBuilder.BuildConstant(amtTy, APInt(amt.Width, (uint64)nvtBits) - amt));
				lo = mMIRBuilder.BuildOr(nvt, orLHS, orRHS)[0].Reg;
				hi = mMIRBuilder.BuildAShr(nvt, inH, shiftAmtConst)[0].Reg;
			}
		}
		mMIRBuilder.BuildMergeLikeInstr(mi[0], scope Register[](lo, hi));
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult NarrowScalarShift(MachineInstr mi, int typeIdx, LLT requestedTy)
	{
		if (typeIdx == 1)
		{
			mObserver.ChangingInstr(mi);
			NarrowScalarSrc(mi, requestedTy, 2);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		}
		let dstReg = mi[0].Reg;
		let dstTy = mMRI.GetType(dstReg);
		if (dstTy.IsVector)
			return LegalizeResult.UnableToLegalize;
		let amt = mi[2].Reg;
		let shiftAmtTy = mMRI.GetType(amt);
		let dstEltSize = dstTy.ScalarBits;
		if ((dstEltSize % 2) != 0)
			return LegalizeResult.UnableToLegalize;
		// Check if we should use multi-way splitting instead of recursive binary
		// splitting.
		// Multi-way splitting directly decomposes wide shifts (e.g., 128-bit ->
		// 4×32-bit) in a single legalization step, avoiding the recursive overhead
		// and dependency chains created by usual binary splitting approach
		// (128->64->32).
		// The >= 8 parts threshold ensures we only use this optimization when binary
		// splitting would require multiple recursive passes, avoiding overhead for
		// simple 2-way splits where binary approach is sufficient.
		if (requestedTy.IsValid && requestedTy.IsScalar && ((dstEltSize % requestedTy.Bits) == 0))
		{
			int numParts = dstEltSize / requestedTy.Bits;
			// Use multiway if we have 8 or more parts (i.e., would need 3+ recursive
			// steps).
			if (numParts >= 8)
				return NarrowScalarShiftMultiway(mi, requestedTy);
		}
		// Fall back to binary splitting:
		// Ignore the input type. We can only go to exactly half the size of the
		// input. If that isn't small enough, the resulting pieces will be further
		// legalized.
		int newBitSize = dstEltSize / 2;
		let halfTy = LLT.Scalar(newBitSize);
		let condTy = LLT.Scalar(1);
		let vRegAndVal = GISel.GetIConstantVRegValWithLookThrough(amt, mMRI);
		if (vRegAndVal.HasValue)
			return NarrowScalarShiftByConstant(mi, vRegAndVal.Value.mValue, halfTy, shiftAmtTy);
		// TODO: Expand with known bits.
		// Handle the fully general expansion by an unknown amount.
		let newBits = mMIRBuilder.BuildConstant(shiftAmtTy, newBitSize);
		let inL = mMRI.CreateGeneric(halfTy);
		let inH = mMRI.CreateGeneric(halfTy);
		mMIRBuilder.BuildUnmerge(scope Register[](inL, inH), mi[1]);
		let amtExcess = mMIRBuilder.BuildSub(shiftAmtTy, amt, newBits);
		let amtLack = mMIRBuilder.BuildSub(shiftAmtTy, newBits, amt);
		let zero = mMIRBuilder.BuildConstant(shiftAmtTy, 0);
		let isShort = mMIRBuilder.BuildICmp(CmpPredicate.IULT, condTy, amt, newBits);
		let isZero = mMIRBuilder.BuildICmp(CmpPredicate.IEQ, condTy, amt, zero);
		let resultRegs = scope Register[2];
		switch (mi.Opcode)
		{
		case TargetOpcode.G_SHL:
			// Short: ShAmt < NewBitSize
			let loS = mMIRBuilder.BuildShl(halfTy, inL, amt);
			let loOr = mMIRBuilder.BuildLShr(halfTy, inL, amtLack);
			let hiOr = mMIRBuilder.BuildShl(halfTy, inH, amt);
			let hiS = mMIRBuilder.BuildOr(halfTy, loOr, hiOr);
			// Long: ShAmt >= NewBitSize
			let loL = mMIRBuilder.BuildConstant(halfTy, 0);
			// Lo part is zero.
			let hiL = mMIRBuilder.BuildShl(halfTy, inL, amtExcess);
			// Hi from Lo part.
			let lo = mMIRBuilder.BuildSelect(halfTy, isShort, loS, loL);
			let hi = mMIRBuilder.BuildSelect(halfTy, isZero, inH, mMIRBuilder.BuildSelect(halfTy, isShort, hiS, hiL));
			resultRegs[0] = lo[0].Reg;
			resultRegs[1] = hi[0].Reg;
		case TargetOpcode.G_LSHR, TargetOpcode.G_ASHR:
			// Short: ShAmt < NewBitSize
			let hiS = mMIRBuilder.BuildInstr(mi.Opcode, halfTy, inH, amt);
			let loOr = mMIRBuilder.BuildLShr(halfTy, inL, amt);
			let hiOr = mMIRBuilder.BuildShl(halfTy, inH, amtLack);
			let loS = mMIRBuilder.BuildOr(halfTy, loOr, hiOr);
			// Long: ShAmt >= NewBitSize
			MachineInstr hiL;
			if (mi.Opcode == TargetOpcode.G_LSHR)
			{
				hiL = mMIRBuilder.BuildConstant(halfTy, 0);
				// Hi part is zero.
			}
			else
			{
				let shiftAmt = mMIRBuilder.BuildConstant(shiftAmtTy, newBitSize - 1);
				hiL = mMIRBuilder.BuildAShr(halfTy, inH, shiftAmt);
				// Sign of Hi part.
			}
			let loL = mMIRBuilder.BuildInstr(mi.Opcode, halfTy, inH, amtExcess);
			// Lo from Hi part.
			let lo = mMIRBuilder.BuildSelect(halfTy, isZero, inL, mMIRBuilder.BuildSelect(halfTy, isShort, loS, loL));
			let hi = mMIRBuilder.BuildSelect(halfTy, isShort, hiS, hiL);
			resultRegs[0] = lo[0].Reg;
			resultRegs[1] = hi[0].Reg;
		default:
			Runtime.FatalError("not a shift");
		}
		mMIRBuilder.BuildMergeLikeInstr(dstReg, resultRegs);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public Register BuildConstantShiftPart(int opcode, int partIdx, int numParts, Span<Register> srcParts, ShiftParams paramsValue, LLT targetTy, LLT shiftAmtTy)
	{
		let wordShiftConst = GISel.GetIConstantVRegVal(paramsValue.mWordShift, mMRI);
		let bitShiftConst = GISel.GetIConstantVRegVal(paramsValue.mBitShift, mMRI);
		int shiftWords = (int)wordShiftConst.Value.ZExtValue;
		int shiftBits = (int)bitShiftConst.Value.ZExtValue;
		let needsInterWordShift = shiftBits != 0;
		switch (opcode)
		{
		case TargetOpcode.G_SHL:
			// Data moves from lower indices to higher indices
			// If this part would come from a source beyond our range, it's zero
			if (partIdx < shiftWords)
				return paramsValue.mZero;
			int srcIdx = partIdx - shiftWords;
			if (!needsInterWordShift)
				return srcParts[srcIdx];
			// Combine shifted main part with carry from previous part
			let hi = mMIRBuilder.BuildShl(targetTy, srcParts[srcIdx], paramsValue.mBitShift);
			if (srcIdx > 0)
			{
				let lo = mMIRBuilder.BuildLShr(targetTy, srcParts[srcIdx - 1], paramsValue.mInvBitShift);
				return mMIRBuilder.BuildOr(targetTy, hi, lo)[0].Reg;
			}
			return hi[0].Reg;
		case TargetOpcode.G_LSHR:
			int srcIdx = partIdx + shiftWords;
			if (srcIdx >= numParts)
				return paramsValue.mZero;
			if (!needsInterWordShift)
				return srcParts[srcIdx];
			// Combine shifted main part with carry from next part
			let lo = mMIRBuilder.BuildLShr(targetTy, srcParts[srcIdx], paramsValue.mBitShift);
			if ((srcIdx + 1) < numParts)
			{
				let hi = mMIRBuilder.BuildShl(targetTy, srcParts[srcIdx + 1], paramsValue.mInvBitShift);
				return mMIRBuilder.BuildOr(targetTy, lo, hi)[0].Reg;
			}
			return lo[0].Reg;
		case TargetOpcode.G_ASHR:
			// Like LSHR but preserves sign bit
			int srcIdx = partIdx + shiftWords;
			if (srcIdx >= numParts)
				return paramsValue.mSignBit;
			if (!needsInterWordShift)
				return srcParts[srcIdx];
			// Only the original MSB part uses arithmetic shift to preserve sign. All
			// other parts use logical shift since they're just moving data bits.
			let lo = (srcIdx == (numParts - 1)) ? mMIRBuilder.BuildAShr(targetTy, srcParts[srcIdx], paramsValue.mBitShift) : mMIRBuilder.BuildLShr(targetTy,
				srcParts[srcIdx], paramsValue.mBitShift);
			let hiSrc = ((srcIdx + 1) < numParts) ? srcParts[srcIdx + 1] : paramsValue.mSignBit;
			let hi = mMIRBuilder.BuildShl(targetTy, hiSrc, paramsValue.mInvBitShift);
			return mMIRBuilder.BuildOr(targetTy, lo, hi)[0].Reg;
		default:
			Runtime.FatalError("not a shift");
		}
	}

	public Register BuildVariableShiftPart(int opcode, Register mainOperand, Register shiftAmt, LLT targetTy, Register carryOperand = default)
	{
		// This helper generates a single output part for variable shifts by combining
		// the main operand (shifted by BitShift) with carry bits from an adjacent
		// part.
		// For G_ASHR, individual parts don't have their own sign bit, only the
		// complete value does. So we use LSHR for the main operand shift in ASHR
		// context.
		int mainOpcode = (opcode == TargetOpcode.G_ASHR) ? TargetOpcode.G_LSHR : opcode;
		// Perform the primary shift on the main operand
		let mainShifted = mMIRBuilder.BuildInstr(mainOpcode, targetTy, mainOperand, shiftAmt)[0].Reg;
		// No carry operand available
		if (!carryOperand.IsValid)
			return mainShifted;
		// If BitShift is 0 (word-aligned shift), no inter-word bit movement occurs,
		// so carry bits aren't needed.
		let shiftAmtTy = mMRI.GetType(shiftAmt);
		let zeroConst = mMIRBuilder.BuildConstant(shiftAmtTy, 0);
		let boolTy = LLT.Scalar(1);
		let isZeroBitShift = mMIRBuilder.BuildICmp(CmpPredicate.IEQ, boolTy, shiftAmt, zeroConst);
		// Extract bits from the adjacent part that will "carry over" into this part.
		// The carry direction is opposite to the main shift direction, so we can
		// align the two shifted values before combining them with OR.
		// Determine the carry shift opcode (opposite direction)
		int carryOpcode = (opcode == TargetOpcode.G_SHL) ? TargetOpcode.G_LSHR : TargetOpcode.G_SHL;
		// Calculate inverse shift amount: BitWidth - ShiftAmt
		let targetBitsConst = mMIRBuilder.BuildConstant(shiftAmtTy, targetTy.ScalarBits);
		let invShiftAmt = mMIRBuilder.BuildSub(shiftAmtTy, targetBitsConst, shiftAmt);
		// Shift the carry operand
		let carryBits = mMIRBuilder.BuildInstr(carryOpcode, targetTy, carryOperand, invShiftAmt)[0].Reg;
		// If BitShift is 0, don't include carry bits (InvShiftAmt would equal
		// TargetBits which would be poison for the individual carry shift operation).
		let zeroReg = mMIRBuilder.BuildConstant(targetTy, 0);
		let safeCarryBits = mMIRBuilder.BuildSelect(targetTy, isZeroBitShift, zeroReg, carryBits)[0].Reg;
		// Combine the main shifted part with the carry bits
		return mMIRBuilder.BuildOr(targetTy, mainShifted, safeCarryBits)[0].Reg;
	}

	public LegalizeResult NarrowScalarShiftByConstantMultiway(MachineInstr mi, APInt amt, LLT targetTy, LLT shiftAmtTy)
	{
		// Any wide shift can be decomposed into WordShift + BitShift components.
		// When shift amount is known constant, directly compute the decomposition
		// values and generate constant registers.
		let dstReg = mi[0].Reg;
		let srcReg = mi[1].Reg;
		let dstTy = mMRI.GetType(dstReg);
		let dstBits = dstTy.ScalarBits;
		let targetBits = targetTy.ScalarBits;
		int numParts = dstBits / targetBits;
		// When the shift amount is known at compile time, we just calculate which
		// source parts contribute to each output part.
		let srcParts = scope List<Register>();
		GISel.ExtractParts(srcReg, targetTy, numParts, srcParts, mMIRBuilder, mMRI);
		if (amt.IsZero)
		{
			// No shift needed, just copy
			mMIRBuilder.BuildMergeLikeInstr(dstReg, srcParts);
			mi.Erase();
			return LegalizeResult.Legalized;
		}
		ShiftParams paramsValue = default;
		int shiftWords = (int)(amt.ZExtValue / (uint64)targetBits);
		int shiftBits = (int)(amt.ZExtValue % (uint64)targetBits);
		// Generate constants and values needed by all shift types
		paramsValue.mWordShift = mMIRBuilder.BuildConstant(shiftAmtTy, shiftWords)[0].Reg;
		paramsValue.mBitShift = mMIRBuilder.BuildConstant(shiftAmtTy, shiftBits)[0].Reg;
		paramsValue.mInvBitShift = mMIRBuilder.BuildConstant(shiftAmtTy, targetBits - shiftBits)[0].Reg;
		paramsValue.mZero = mMIRBuilder.BuildConstant(targetTy, 0)[0].Reg;
		// For ASHR, we need the sign-extended value to fill shifted-out positions
		if (mi.Opcode == TargetOpcode.G_ASHR)
			paramsValue.mSignBit = mMIRBuilder.BuildAShr(targetTy, srcParts[srcParts.Count - 1], mMIRBuilder.BuildConstant(shiftAmtTy, targetBits - 1))[0].Reg;
		let dstParts = scope List<Register>()..Resize(numParts);
		for (int i < numParts)
			dstParts[i] = BuildConstantShiftPart(mi.Opcode, i, numParts, srcParts, paramsValue, targetTy, shiftAmtTy);
		mMIRBuilder.BuildMergeLikeInstr(dstReg, dstParts);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult NarrowScalarShiftMultiway(MachineInstr mi, LLT targetTy)
	{
		let dstReg = mi[0].Reg;
		let srcReg = mi[1].Reg;
		let amtReg = mi[2].Reg;
		let dstTy = mMRI.GetType(dstReg);
		let shiftAmtTy = mMRI.GetType(amtReg);
		let dstBits = dstTy.ScalarBits;
		let targetBits = targetTy.ScalarBits;
		int numParts = dstBits / targetBits;
		// If the shift amount is known at compile time, we can use direct indexing
		// instead of generating select chains in the general case.
		let vRegAndVal = GISel.GetIConstantVRegValWithLookThrough(amtReg, mMRI);
		if (vRegAndVal.HasValue)
			return NarrowScalarShiftByConstantMultiway(mi, vRegAndVal.Value.mValue, targetTy, shiftAmtTy);
		// For runtime-variable shift amounts, we must generate a more complex
		// sequence that handles all possible shift values using select chains.
		// Split the input into target-sized pieces
		let srcParts = scope List<Register>();
		GISel.ExtractParts(srcReg, targetTy, numParts, srcParts, mMIRBuilder, mMRI);
		// Shifting by zero should be a no-op.
		let zeroAmtConst = mMIRBuilder.BuildConstant(shiftAmtTy, 0);
		let boolTy = LLT.Scalar(1);
		let isZeroShift = mMIRBuilder.BuildICmp(CmpPredicate.IEQ, boolTy, amtReg, zeroAmtConst);
		// Any wide shift can be decomposed into two components:
		// 1. WordShift: number of complete target-sized words to shift
		// 2. BitShift: number of bits to shift within each word
		// Example: 128-bit >> 50 with 32-bit target:
		//   WordShift = 50 / 32 = 1 (shift right by 1 complete word)
		//   BitShift = 50 % 32 = 18 (shift each word right by 18 bits)
		let targetBitsLog2 = MathExtras.Log2((uint32)targetBits);
		let targetBitsLog2Const = mMIRBuilder.BuildConstant(shiftAmtTy, targetBitsLog2);
		let targetBitsMask = mMIRBuilder.BuildConstant(shiftAmtTy, targetBits - 1);
		let wordShift = mMIRBuilder.BuildLShr(shiftAmtTy, amtReg, targetBitsLog2Const)[0].Reg;
		let bitShift = mMIRBuilder.BuildAnd(shiftAmtTy, amtReg, targetBitsMask)[0].Reg;
		// Fill values:
		// - SHL/LSHR: fill with zeros
		// - ASHR: fill with sign-extended MSB
		let zeroReg = mMIRBuilder.BuildConstant(targetTy, 0)[0].Reg;
		Register fillValue = default;
		if (mi.Opcode == TargetOpcode.G_ASHR)
		{
			let targetBitsMinusOneConst = mMIRBuilder.BuildConstant(shiftAmtTy, targetBits - 1);
			fillValue = mMIRBuilder.BuildAShr(targetTy, srcParts[numParts - 1], targetBitsMinusOneConst)[0].Reg;
		}
		else
			fillValue = zeroReg;
		let dstParts = scope List<Register>()..Resize(numParts);
		// For each output part, generate a select chain that chooses the correct
		// result based on the runtime WordShift value. This handles all possible
		// word shift amounts by pre-calculating what each would produce.
		for (int i < numParts)
		{
			// Initialize with appropriate default value for this shift type
			var inBoundsResult = fillValue;
			// clang-format off
			// Build a branchless select chain by pre-computing results for all possible
			// WordShift values (0 to NumParts-1). Each iteration nests a new select:
			// K=0: select(WordShift==0, result0, FillValue)
			// K=1: select(WordShift==1, result1, select(WordShift==0, result0, FillValue))
			// K=2: select(WordShift==2, result2, select(WordShift==1, result1, select(...)))
			// clang-format on
			for (int k < numParts)
			{
				let wordShiftKConst = mMIRBuilder.BuildConstant(shiftAmtTy, k);
				let isWordShiftK = mMIRBuilder.BuildICmp(CmpPredicate.IEQ, boolTy, wordShift, wordShiftKConst);
				// Calculate source indices for this word shift
				// For 4-part 128-bit value with K=1 word shift:
				// SHL:  [3][2][1][0] << K  =>  [2][1][0][Z]
				//     -> (MainIdx = I-K, CarryIdx = I-K-1)
				// LSHR: [3][2][1][0] >> K  =>  [Z][3][2][1]
				//     -> (MainIdx = I+K, CarryIdx = I+K+1)
				int mainSrcIdx = 0;
				int carrySrcIdx = 0;
				// Index for the word that provides the carried-in bits.
				switch (mi.Opcode)
				{
				case TargetOpcode.G_SHL:
					mainSrcIdx = i - k;
					carrySrcIdx = mainSrcIdx - 1;
				case TargetOpcode.G_LSHR, TargetOpcode.G_ASHR:
					mainSrcIdx = i + k;
					carrySrcIdx = mainSrcIdx + 1;
				default:
					Runtime.FatalError("Not a shift");
				}
				// Check bounds and build the result for this word shift
				Register resultForK = default;
				if ((mainSrcIdx >= 0) && (mainSrcIdx < numParts))
				{
					let mainOp = srcParts[mainSrcIdx];
					Register carryOp = default;
					// Determine carry operand with bounds checking
					if ((carrySrcIdx >= 0) && (carrySrcIdx < numParts))
						carryOp = srcParts[carrySrcIdx];
					else if ((mi.Opcode == TargetOpcode.G_ASHR) && (carrySrcIdx >= numParts))
						carryOp = fillValue;
					// Use sign extension
					resultForK = BuildVariableShiftPart(mi.Opcode, mainOp, bitShift, targetTy, carryOp);
				}
				else
				{
					// Out of bounds - use fill value for this k
					resultForK = fillValue;
				}
				// Select this result if WordShift equals k
				inBoundsResult = mMIRBuilder.BuildSelect(targetTy, isWordShiftK, resultForK, inBoundsResult)[0].Reg;
			}
			// Handle zero-shift special case: if shift is 0, use original input
			dstParts[i] = mMIRBuilder.BuildSelect(targetTy, isZeroShift, srcParts[i], inBoundsResult)[0].Reg;
		}
		mMIRBuilder.BuildMergeLikeInstr(dstReg, dstParts);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult MoreElementsVectorPhi(MachineInstr mi, int typeIdx, LLT moreTy)
	{
		mObserver.ChangingInstr(mi);
		let e = mi.NumOperands;
		for (int i = 1; i != e; i += 2)
		{
			let opMBB = mi[i + 1].Block;
			mMIRBuilder.SetInsertPt(opMBB, opMBB.FirstTerminator);
			MoreElementsVectorSrc(mi, moreTy, i);
		}
		let mbb = mi.mParent;
		// The builder goes behind this instruction before it adds something.
			mMIRBuilder.SetInsertPt(mbb, mbb.GetPrevious(mbb.FirstNonPHI));
		MoreElementsVectorDst(mi, moreTy, 0);
		mObserver.ChangedInstr(mi);
		return LegalizeResult.Legalized;
	}

	public LegalizeResult MoreElementsVector(MachineInstr mi, int typeIdx, LLT moreTy)
	{
		int opc = mi.Opcode;
		switch (opc)
		{
		case TargetOpcode.G_IMPLICIT_DEF:
			if (typeIdx != 0)
				return LegalizeResult.UnableToLegalize;
			mObserver.ChangingInstr(mi);
			MoreElementsVectorDst(mi, moreTy, 0);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_AND, TargetOpcode.G_OR, TargetOpcode.G_XOR, TargetOpcode.G_ADD, TargetOpcode.G_SUB, TargetOpcode.G_MUL:
			mObserver.ChangingInstr(mi);
			MoreElementsVectorSrc(mi, moreTy, 1);
			MoreElementsVectorSrc(mi, moreTy, 2);
			MoreElementsVectorDst(mi, moreTy, 0);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_SHL, TargetOpcode.G_ASHR, TargetOpcode.G_LSHR:
			mObserver.ChangingInstr(mi);
			MoreElementsVectorSrc(mi, moreTy, 1);
			// The shift operand may have a different scalar type from the source and
			// destination operands.
			let shiftMoreTy = moreTy.ChangeElement(mMRI.GetType(mi[2].Reg).Element);
			MoreElementsVectorSrc(mi, shiftMoreTy, 2);
			MoreElementsVectorDst(mi, moreTy, 0);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_FREEZE:
			if (typeIdx != 0)
				return LegalizeResult.UnableToLegalize;
			mObserver.ChangingInstr(mi);
			MoreElementsVectorSrc(mi, moreTy, 1);
			MoreElementsVectorDst(mi, moreTy, 0);
			mObserver.ChangedInstr(mi);
			return LegalizeResult.Legalized;
		case TargetOpcode.G_PHI:
			return MoreElementsVectorPhi(mi, typeIdx, moreTy);
		case TargetOpcode.G_BUILD_VECTOR:
			let elts = scope List<SrcOp>();
			for (let op in mi.ExplicitUses)
				elts.Add(op.Reg);
			for (int i = elts.Count; i < moreTy.Count; i++)
				elts.Add(mMIRBuilder.BuildUndef(moreTy.ScalarType));
			mMIRBuilder.BuildDeleteTrailingVectorElements(mi[0].Reg, mMIRBuilder.BuildInstr(opc, moreTy, elts));
			mi.Erase();
			return LegalizeResult.Legalized;
		default:
			return LegalizeResult.UnableToLegalize;
		}
	}

	public void MultiplyRegisters(List<Register> dstRegs, Span<Register> src1Regs, Span<Register> src2Regs, LLT narrowTy)
	{
		let b = mMIRBuilder;
		let srcParts = src1Regs.Count;
		let dstParts = dstRegs.Count;
		int dstIdx = 0;
		// Low bits of the result.
		var factorSum = b.BuildMul(narrowTy, src1Regs[dstIdx], src2Regs[dstIdx])[0].Reg;
		dstRegs[dstIdx] = factorSum;
		Register carrySumPrevDstIdx = default;
		let factors = scope List<Register>();
		for (dstIdx = 1; dstIdx < dstParts; dstIdx++)
		{
			// Collect low parts of muls for DstIdx.
			for (int i = ((dstIdx + 1) < srcParts) ? 0 : ((dstIdx - srcParts) + 1); i <= Math.Min(dstIdx, srcParts - 1); ++i)
			{
				let mul = b.BuildMul(narrowTy, src1Regs[dstIdx - i], src2Regs[i]);
				factors.Add(mul[0].Reg);
			}
			// Collect high parts of muls from previous DstIdx.
			for (int i = (dstIdx < srcParts) ? 0 : (dstIdx - srcParts); i <= Math.Min(dstIdx - 1, srcParts - 1); ++i)
			{
				let umulh = b.BuildUMulH(narrowTy, src1Regs[(dstIdx - 1) - i], src2Regs[i]);
				factors.Add(umulh[0].Reg);
			}
			// Add CarrySum from additions calculated for previous DstIdx.
			if (dstIdx != 1)
				factors.Add(carrySumPrevDstIdx);
			Register carrySum = default;
			// Add all factors and accumulate all carries into CarrySum.
			if (dstIdx != (dstParts - 1))
			{
				let uaddo = b.BuildUAddo(narrowTy, LLT.Scalar(1), factors[0], factors[1]);
				factorSum = uaddo[0].Reg;
				carrySum = b.BuildZExt(narrowTy, uaddo[1].Reg)[0].Reg;
				for (int i = 2; i < factors.Count; i++)
				{
					let uaddo = b.BuildUAddo(narrowTy, LLT.Scalar(1), factorSum, factors[i]);
					factorSum = uaddo[0].Reg;
					let carry = b.BuildZExt(narrowTy, uaddo[1].Reg);
					carrySum = b.BuildAdd(narrowTy, carrySum, carry)[0].Reg;
				}
			}
			else
			{
				// Since value for the next index is not calculated, neither is CarrySum.
				factorSum = b.BuildAdd(narrowTy, factors[0], factors[1])[0].Reg;
				for (int i = 2; i < factors.Count; i++)
					factorSum = b.BuildAdd(narrowTy, factorSum, factors[i])[0].Reg;
			}
			carrySumPrevDstIdx = carrySum;
			dstRegs[dstIdx] = factorSum;
			factors.Clear();
		}
	}

	public LegalizeResult NarrowScalarAddSub(MachineInstr mi, int typeIdx, LLT narrowTy)
	{
		if (typeIdx != 0)
			return LegalizeResult.UnableToLegalize;
		let dstReg = mi[0].Reg;
		let dstType = mMRI.GetType(dstReg);
		// FIXME: add support for vector types
		if (dstType.IsVector)
			return LegalizeResult.UnableToLegalize;
		int opcode = mi.Opcode;
		int opO = 0;
		int opE = 0;
		int opF = 0;
		switch (opcode)
		{
		case TargetOpcode.G_SADDO, TargetOpcode.G_SADDE, TargetOpcode.G_UADDO, TargetOpcode.G_UADDE, TargetOpcode.G_ADD:
			opO = TargetOpcode.G_UADDO;
			opE = TargetOpcode.G_UADDE;
			opF = TargetOpcode.G_UADDE;
			if ((opcode == TargetOpcode.G_SADDO) || (opcode == TargetOpcode.G_SADDE))
				opF = TargetOpcode.G_SADDE;
		case TargetOpcode.G_SSUBO, TargetOpcode.G_SSUBE, TargetOpcode.G_USUBO, TargetOpcode.G_USUBE, TargetOpcode.G_SUB:
			opO = TargetOpcode.G_USUBO;
			opE = TargetOpcode.G_USUBE;
			opF = TargetOpcode.G_USUBE;
			if ((opcode == TargetOpcode.G_SSUBO) || (opcode == TargetOpcode.G_SSUBE))
				opF = TargetOpcode.G_SSUBE;
		default:
			Runtime.FatalError("Unexpected add/sub opcode!");
		}
		// 1 for a plain add/sub, 2 if this is an operation with a carry-out.
		let numDefs = mi.NumExplicitDefs;
		let src1 = mi[numDefs].Reg;
		let src2 = mi[numDefs + 1].Reg;
		Register carryDst = default;
		Register carryIn = default;
		if (numDefs == 2)
			carryDst = mi[1].Reg;
		if (mi.NumOperands == (numDefs + 3))
			carryIn = mi[numDefs + 2].Reg;
		let regTy = mMRI.GetType(mi[0].Reg);
		LLT leftoverTy = default;
		LLT dummyTy = default;
		let src1Regs = scope List<Register>();
		let src2Regs = scope List<Register>();
		let src1Left = scope List<Register>();
		let src2Left = scope List<Register>();
		let dstRegs = scope List<Register>();
		GISel.ExtractParts(src1, regTy, narrowTy, ref leftoverTy, src1Regs, src1Left, mMIRBuilder, mMRI);
		GISel.ExtractParts(src2, regTy, narrowTy, ref dummyTy, src2Regs, src2Left, mMIRBuilder, mMRI);
		let narrowParts = src1Regs.Count;
		src1Regs.AddRange(src1Left);
		src2Regs.AddRange(src2Left);
		dstRegs.Reserve(src1Regs.Count);
		for (int i < src1Regs.Count)
		{
			let dstReg = mMRI.CreateGeneric(mMRI.GetType(src1Regs[i]));
			Register carryOut = default;
			// Forward the final carry-out to the destination register
			if ((i == (src1Regs.Count - 1)) && carryDst.IsValid)
				carryOut = carryDst;
			else
				carryOut = mMRI.CreateGeneric(LLT.Scalar(1));
			if (!carryIn.IsValid)
				mMIRBuilder.BuildInstr(opO, scope DstOp[](dstReg, carryOut), scope SrcOp[](src1Regs[i], src2Regs[i]));
			else if (i == (src1Regs.Count - 1))
				mMIRBuilder.BuildInstr(opF, scope DstOp[](dstReg, carryOut), scope SrcOp[](src1Regs[i], src2Regs[i], carryIn));
			else
				mMIRBuilder.BuildInstr(opE, scope DstOp[](dstReg, carryOut), scope SrcOp[](src1Regs[i], src2Regs[i], carryIn));
			dstRegs.Add(dstReg);
			carryIn = carryOut;
		}
		InsertParts(mi[0].Reg, regTy, narrowTy, ((Span<Register>)dstRegs).Slice(0, narrowParts), leftoverTy, ((Span<Register>)dstRegs).Slice(narrowParts));
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult NarrowScalarMul(MachineInstr mi, LLT narrowTy)
	{
		let (dstReg, src1, src2) = mi.GetFirst3Regs();
		let ty = mMRI.GetType(dstReg);
		if (ty.IsVector)
			return LegalizeResult.UnableToLegalize;
		int size = ty.Bits;
		int narrowSize = narrowTy.Bits;
		if ((size % narrowSize) != 0)
			return LegalizeResult.UnableToLegalize;
		int numParts = size / narrowSize;
		let isMulHigh = mi.Opcode == TargetOpcode.G_UMULH;
		int dstTmpParts = numParts * (isMulHigh ? 2 : 1);
		let src1Parts = scope List<Register>();
		let src2Parts = scope List<Register>();
		let dstTmpRegs = scope List<Register>()..Resize(dstTmpParts);
		GISel.ExtractParts(src1, narrowTy, numParts, src1Parts, mMIRBuilder, mMRI);
		GISel.ExtractParts(src2, narrowTy, numParts, src2Parts, mMIRBuilder, mMRI);
		MultiplyRegisters(dstTmpRegs, src1Parts, src2Parts, narrowTy);
		// Take only high half of registers if this is high mul.
		let dstRegs = Span<Register>(&dstTmpRegs[dstTmpParts - numParts], numParts);
		mMIRBuilder.BuildMergeLikeInstr(dstReg, dstRegs);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult NarrowScalarFPTOI(MachineInstr mi, int typeIdx, LLT narrowTy)
	{
		if (typeIdx != 0)
			return LegalizeResult.UnableToLegalize;
		let isSigned = mi.Opcode == TargetOpcode.G_FPTOSI;
		let src = mi[1].Reg;
		let srcTy = mMRI.GetType(src);
		// If all finite floats fit into the narrowed integer type, we can just swap
		// out the result type. This is practically only useful for conversions from
		// half to at least 16-bits, so just handle the one case.
		if ((srcTy.ScalarType != LLT.Scalar(16)) || (narrowTy.ScalarBits < (isSigned ? 17 : 16)))
			return LegalizeResult.UnableToLegalize;
		mObserver.ChangingInstr(mi);
		NarrowScalarDst(mi, narrowTy, 0, isSigned ? TargetOpcode.G_SEXT : TargetOpcode.G_ZEXT);
		mObserver.ChangedInstr(mi);
		return LegalizeResult.Legalized;
	}

	public LegalizeResult NarrowScalarBasic(MachineInstr mi, int typeIdx, LLT narrowTy)
	{
		let dstReg = mi[0].Reg;
		let dstTy = mMRI.GetType(dstReg);
		let dstRegs = scope List<Register>();
		let dstLeftoverRegs = scope List<Register>();
		let src0Regs = scope List<Register>();
		let src0LeftoverRegs = scope List<Register>();
		let src1Regs = scope List<Register>();
		let src1LeftoverRegs = scope List<Register>();
		LLT leftoverTy = default;
		if (!GISel.ExtractParts(mi[1].Reg, dstTy, narrowTy, ref leftoverTy, src0Regs, src0LeftoverRegs, mMIRBuilder, mMRI))
			return LegalizeResult.UnableToLegalize;
		LLT unused = default;
		if (!GISel.ExtractParts(mi[2].Reg, dstTy, narrowTy, ref unused, src1Regs, src1LeftoverRegs, mMIRBuilder, mMRI))
			Runtime.FatalError("inconsistent extractParts result");
		for (int i < src1Regs.Count)
		{
			let inst = mMIRBuilder.BuildInstr(mi.Opcode, narrowTy, src0Regs[i], src1Regs[i]);
			dstRegs.Add(inst[0].Reg);
		}
		for (int i < src1LeftoverRegs.Count)
		{
			let inst = mMIRBuilder.BuildInstr(mi.Opcode, leftoverTy, src0LeftoverRegs[i], src1LeftoverRegs[i]);
			dstLeftoverRegs.Add(inst[0].Reg);
		}
		InsertParts(dstReg, dstTy, narrowTy, dstRegs, leftoverTy, dstLeftoverRegs);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult NarrowScalarExt(MachineInstr mi, int typeIdx, LLT narrowTy)
	{
		if (typeIdx != 0)
			return LegalizeResult.UnableToLegalize;
		let (dstReg, srcReg) = mi.GetFirst2Regs();
		let dstTy = mMRI.GetType(dstReg);
		if (dstTy.IsVector)
			return LegalizeResult.UnableToLegalize;
		let parts = scope List<Register>();
		let gcdTy = ExtractGCDType(parts, dstTy, narrowTy, srcReg);
		let lcmTy = BuildLCMMergePieces(dstTy, narrowTy, gcdTy, parts, mi.Opcode);
		BuildWidenedRemergeToDst(dstReg, lcmTy, parts);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult NarrowScalarSelect(MachineInstr mi, int typeIdx, LLT narrowTy)
	{
		if (typeIdx != 0)
			return LegalizeResult.UnableToLegalize;
		let condReg = mi[1].Reg;
		let condTy = mMRI.GetType(condReg);
		if (condTy.IsVector)
			return LegalizeResult.UnableToLegalize;
		let dstReg = mi[0].Reg;
		let dstTy = mMRI.GetType(dstReg);
		let dstRegs = scope List<Register>();
		let dstLeftoverRegs = scope List<Register>();
		let src1Regs = scope List<Register>();
		let src1LeftoverRegs = scope List<Register>();
		let src2Regs = scope List<Register>();
		let src2LeftoverRegs = scope List<Register>();
		LLT leftoverTy = default;
		if (!GISel.ExtractParts(mi[2].Reg, dstTy, narrowTy, ref leftoverTy, src1Regs, src1LeftoverRegs, mMIRBuilder, mMRI))
			return LegalizeResult.UnableToLegalize;
		LLT unused = default;
		if (!GISel.ExtractParts(mi[3].Reg, dstTy, narrowTy, ref unused, src2Regs, src2LeftoverRegs, mMIRBuilder, mMRI))
			Runtime.FatalError("inconsistent extractParts result");
		for (int i < src1Regs.Count)
		{
			let select = mMIRBuilder.BuildSelect(narrowTy, condReg, src1Regs[i], src2Regs[i]);
			dstRegs.Add(select[0].Reg);
		}
		for (int i < src1LeftoverRegs.Count)
		{
			let select = mMIRBuilder.BuildSelect(leftoverTy, condReg, src1LeftoverRegs[i], src2LeftoverRegs[i]);
			dstLeftoverRegs.Add(select[0].Reg);
		}
		InsertParts(dstReg, dstTy, narrowTy, dstRegs, leftoverTy, dstLeftoverRegs);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult NarrowScalarCTLZ(MachineInstr mi, int typeIdx, LLT narrowTy)
	{
		if (typeIdx != 1)
			return LegalizeResult.UnableToLegalize;
		let (dstReg, dstTy, srcReg, srcTy) = mi.GetFirst2RegLLTs();
		int narrowSize = narrowTy.Bits;
		if (srcTy.IsScalar && (srcTy.Bits == (2 * narrowSize)))
		{
			let isUndef = mi.Opcode == TargetOpcode.G_CTLZ_ZERO_UNDEF;
			let b = mMIRBuilder;
			let unmergeSrc = b.BuildUnmerge(narrowTy, srcReg);
			// ctlz(Hi:Lo) -> Hi == 0 ? (NarrowSize + ctlz(Lo)) : ctlz(Hi)
			let c0 = b.BuildConstant(narrowTy, 0);
			let hiIsZero = b.BuildICmp(CmpPredicate.IEQ, LLT.Scalar(1), unmergeSrc[1].Reg, c0);
			let loCTLZ = isUndef ? b.BuildCTLZZEROUNDEF(dstTy, unmergeSrc[0].Reg) : b.BuildCTLZ(dstTy, unmergeSrc[0].Reg);
			let cNarrowSize = b.BuildConstant(dstTy, narrowSize);
			let hiIsZeroCTLZ = b.BuildAdd(dstTy, loCTLZ, cNarrowSize);
			let hiCTLZ = b.BuildCTLZZEROUNDEF(dstTy, unmergeSrc[1].Reg);
			b.BuildSelect(dstReg, hiIsZero, hiIsZeroCTLZ, hiCTLZ);
			mi.Erase();
			return LegalizeResult.Legalized;
		}
		return LegalizeResult.UnableToLegalize;
	}

	public LegalizeResult NarrowScalarCTTZ(MachineInstr mi, int typeIdx, LLT narrowTy)
	{
		if (typeIdx != 1)
			return LegalizeResult.UnableToLegalize;
		let (dstReg, dstTy, srcReg, srcTy) = mi.GetFirst2RegLLTs();
		int narrowSize = narrowTy.Bits;
		if (srcTy.IsScalar && (srcTy.Bits == (2 * narrowSize)))
		{
			let isUndef = mi.Opcode == TargetOpcode.G_CTTZ_ZERO_UNDEF;
			let b = mMIRBuilder;
			let unmergeSrc = b.BuildUnmerge(narrowTy, srcReg);
			// cttz(Hi:Lo) -> Lo == 0 ? (cttz(Hi) + NarrowSize) : cttz(Lo)
			let c0 = b.BuildConstant(narrowTy, 0);
			let loIsZero = b.BuildICmp(CmpPredicate.IEQ, LLT.Scalar(1), unmergeSrc[0].Reg, c0);
			let hiCTTZ = isUndef ? b.BuildCTTZZEROUNDEF(dstTy, unmergeSrc[1].Reg) : b.BuildCTTZ(dstTy, unmergeSrc[1].Reg);
			let cNarrowSize = b.BuildConstant(dstTy, narrowSize);
			let loIsZeroCTTZ = b.BuildAdd(dstTy, hiCTTZ, cNarrowSize);
			let loCTTZ = b.BuildCTTZZEROUNDEF(dstTy, unmergeSrc[0].Reg);
			b.BuildSelect(dstReg, loIsZero, loIsZeroCTTZ, loCTTZ);
			mi.Erase();
			return LegalizeResult.Legalized;
		}
		return LegalizeResult.UnableToLegalize;
	}

	public LegalizeResult NarrowScalarCTPOP(MachineInstr mi, int typeIdx, LLT narrowTy)
	{
		if (typeIdx != 1)
			return LegalizeResult.UnableToLegalize;
		let (dstReg, dstTy, srcReg, srcTy) = mi.GetFirst2RegLLTs();
		int narrowSize = narrowTy.Bits;
		if (srcTy.IsScalar && (srcTy.Bits == (2 * narrowSize)))
		{
			let unmergeSrc = mMIRBuilder.BuildUnmerge(narrowTy, mi[1]);
			let loCTPOP = mMIRBuilder.BuildCTPOP(dstTy, unmergeSrc[0].Reg);
			let hiCTPOP = mMIRBuilder.BuildCTPOP(dstTy, unmergeSrc[1].Reg);
			mMIRBuilder.BuildAdd(dstReg, hiCTPOP, loCTPOP);
			mi.Erase();
			return LegalizeResult.Legalized;
		}
		return LegalizeResult.UnableToLegalize;
	}

	/// Expand s32 = G_UITOFP s64 to an IEEE float representation using bit
	/// operations and G_SITOFP
	public LegalizeResult LowerU64ToF32WithSITOFP(MachineInstr mi)
	{
		let (dst, src) = mi.GetFirst2Regs();
		let s64 = LLT.Scalar(64);
		let s32 = LLT.Scalar(32);
		let s1 = LLT.Scalar(1);
		// For i64 < INT_MAX we simply reuse SITOFP.
		// Otherwise, divide i64 by 2, round result by ORing with the lowest bit
		// saved before division, convert to float by SITOFP, multiply the result
		// by 2.
		let one = mMIRBuilder.BuildConstant(s64, 1);
		let zero = mMIRBuilder.BuildConstant(s64, 0);
		// Result if Src < INT_MAX
		let smallResult = mMIRBuilder.BuildSITOFP(s32, src);
		// Result if Src >= INT_MAX
		let halved = mMIRBuilder.BuildLShr(s64, src, one);
		let lowerBit = mMIRBuilder.BuildAnd(s64, src, one);
		let roundedHalved = mMIRBuilder.BuildOr(s64, halved, lowerBit);
		let halvedFP = mMIRBuilder.BuildSITOFP(s32, roundedHalved);
		let largeResult = mMIRBuilder.BuildFAdd(s32, halvedFP, halvedFP);
		// Check if the original value is larger than INT_MAX by comparing with
		// zero to pick one of the two conversions.
		let isLarge = mMIRBuilder.BuildICmp(CmpPredicate.ISLT, s1, src, zero);
		mMIRBuilder.BuildSelect(dst, isLarge, largeResult, smallResult);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	/// Expand s64 = G_UITOFP s64 using bit and float arithmetic operations to an
	/// IEEE double representation.
	public LegalizeResult LowerU64ToF64BitFloatOps(MachineInstr mi)
	{
		let (dst, src) = mi.GetFirst2Regs();
		let s64 = LLT.Scalar(64);
		let s32 = LLT.Scalar(32);
		// We create double value from 32 bit parts with 32 exponent difference.
		// Note that + and - are float operations that adjust the implicit leading
		// one, the bases 2^52 and 2^84 are for illustrative purposes.
		// X = 2^52 * 1.0...LowBits
		// Y = 2^84 * 1.0...HighBits
		// Scratch = 2^84 * 1.0...HighBits - 2^84 * 1.0 - 2^52 * 1.0
		//         = - 2^52 * 1.0...HighBits
		// Result = - 2^52 * 1.0...HighBits + 2^52 * 1.0...LowBits
		let twoP52 = mMIRBuilder.BuildConstant(s64, 4841369599423283200);
		let twoP84 = mMIRBuilder.BuildConstant(s64, 4985484787499139072);
		let twoP52P84 = BitConverter.Convert<int64, double>(4985484787500187648);
		let twoP52P84FP = mMIRBuilder.BuildFConstant(s64, twoP52P84);
		let halfWidth = mMIRBuilder.BuildConstant(s64, 32);
		var lowBits = mMIRBuilder.BuildTrunc(s32, src);
		lowBits = mMIRBuilder.BuildZExt(s64, lowBits);
		let lowBitsFP = mMIRBuilder.BuildOr(s64, twoP52, lowBits);
		let highBits = mMIRBuilder.BuildLShr(s64, src, halfWidth);
		let highBitsFP = mMIRBuilder.BuildOr(s64, twoP84, highBits);
		let scratch = mMIRBuilder.BuildFSub(s64, highBitsFP, twoP52P84FP);
		mMIRBuilder.BuildFAdd(dst, scratch, lowBitsFP);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	/// i64->fp16 itofp can be lowered to i64->f64,f64->f32,f32->f16. We cannot
	/// convert fpround f64->f16 without double-rounding, so we manually perform the
	/// lowering here where we know it is valid.
	public static LegalizeResult Loweri64tof16ITOFP(MachineInstr mi, Register dst, LLT dstTy, Register src, LLT srcTy, MachineIRBuilder mirBuilder)
	{
		let m1 = (mi.Opcode == TargetOpcode.G_UITOFP) ? mirBuilder.BuildUITOFP(srcTy, src) : mirBuilder.BuildSITOFP(srcTy, src);
		let s32Ty = srcTy.ChangeElementSize(32);
		let m2 = mirBuilder.BuildFPTrunc(s32Ty, m1);
		mirBuilder.BuildFPTrunc(dst, m2);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult LowerUITOFP(MachineInstr mi)
	{
		let (dst, dstTy, src, srcTy) = mi.GetFirst2RegLLTs();
		if (srcTy == LLT.Scalar(1))
		{
			let trueValue = mMIRBuilder.BuildFConstant(dstTy, 1.0);
			let falseValue = mMIRBuilder.BuildFConstant(dstTy, 0.0);
			mMIRBuilder.BuildSelect(dst, src, trueValue, falseValue);
			mi.Erase();
			return LegalizeResult.Legalized;
		}
		if ((dstTy.ScalarBits == 16) && (srcTy.ScalarBits == 64))
			return Loweri64tof16ITOFP(mi, dst, dstTy, src, srcTy, mMIRBuilder);
		if (srcTy != LLT.Scalar(64))
			return LegalizeResult.UnableToLegalize;
		if (dstTy == LLT.Scalar(32))
			return LowerU64ToF32WithSITOFP(mi);
		if (dstTy == LLT.Scalar(64))
			return LowerU64ToF64BitFloatOps(mi);
		return LegalizeResult.UnableToLegalize;
	}

	public LegalizeResult LowerFPTOUI(MachineInstr mi)
	{
		let (dst, dstTy, src, srcTy) = mi.GetFirst2RegLLTs();
		let s64 = LLT.Scalar(64);
		let s32 = LLT.Scalar(32);
		if ((srcTy != s64) && (srcTy != s32))
			return LegalizeResult.UnableToLegalize;
		if ((dstTy != s32) && (dstTy != s64))
			return LegalizeResult.UnableToLegalize;
		// FPTOSI gives same result as FPTOUI for positive signed integers.
		// FPTOUI needs to deal with fp values that convert to unsigned integers
		// greater or equal to 2^31 for float or 2^63 for double. For brevity 2^Exp.
		let twoPExpInt = APInt.SignedMin(dstTy.Bits);
		let twoPExpFP = APFloat.FromInt((srcTy.Bits == 32) ? .Single : .Double, twoPExpInt, false);
		let fptosi = mMIRBuilder.BuildFPTOSI(dstTy, src);
		let threshold = mMIRBuilder.BuildFConstant(srcTy, twoPExpFP);
		// For fp Value greater or equal to Threshold(2^Exp), we use FPTOSI on
		// (Value - 2^Exp) and add 2^Exp by setting highest bit in result to 1.
		let fSub = mMIRBuilder.BuildFSub(srcTy, src, threshold);
		let resLowBits = mMIRBuilder.BuildFPTOSI(dstTy, fSub);
		let resHighBit = mMIRBuilder.BuildConstant(dstTy, twoPExpInt);
		let res = mMIRBuilder.BuildXor(dstTy, resLowBits, resHighBit);
		let s1 = LLT.Scalar(1);
		let fcmp = mMIRBuilder.BuildFCmp(CmpPredicate.ULT, s1, src, threshold);
		mMIRBuilder.BuildSelect(dst, fcmp, fptosi, res);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public static CmpPredicate MinMaxToCompare(int opc)
	{
		switch (opc)
		{
		case TargetOpcode.G_SMIN:
			return CmpPredicate.ISLT;
		case TargetOpcode.G_SMAX:
			return CmpPredicate.ISGT;
		case TargetOpcode.G_UMIN:
			return CmpPredicate.IULT;
		case TargetOpcode.G_UMAX:
			return CmpPredicate.IUGT;
		default:
			Runtime.FatalError("not in integer min/max");
		}
	}

	public LegalizeResult LowerMinMax(MachineInstr mi)
	{
		let (dst, src0, src1) = mi.GetFirst3Regs();
		let pred = MinMaxToCompare(mi.Opcode);
		let cmpType = mMRI.GetType(dst).ChangeElement(LLT.Scalar(1));
		let cmp = mMIRBuilder.BuildICmp(pred, cmpType, src0, src1);
		mMIRBuilder.BuildSelect(dst, cmp, src0, src1);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public Register GetDynStackAllocTargetPtr(Register spReg, Register allocSize, uint64 alignment, LLT ptrTy)
	{
		let intPtrTy = LLT.Scalar(ptrTy.Bits);
		var spTmp = mMIRBuilder.BuildCopy(ptrTy, spReg);
		spTmp = mMIRBuilder.BuildCast(intPtrTy, spTmp);
		// Subtract the final alloc from the SP. We use G_PTRTOINT here so we don't
		// have to generate an extra instruction to negate the alloc and then use
		// G_PTR_ADD to add the negative offset.
		var allocValue = mMIRBuilder.BuildSub(intPtrTy, spTmp, allocSize);
		if (alignment > 1)
		{
			var alignMask = APInt(intPtrTy.Bits, alignment, true);
			alignMask.Negate();
			let alignCst = mMIRBuilder.BuildConstant(intPtrTy, alignMask);
			allocValue = mMIRBuilder.BuildAnd(intPtrTy, allocValue, alignCst);
		}
		return mMIRBuilder.BuildCast(ptrTy, allocValue)[0].Reg;
	}

	public LegalizeResult LowerDynStackAlloc(MachineInstr mi)
	{
		let mf = mi.Func;
		let dst = mi[0].Reg;
		let allocSize = mi[1].Reg;
		let alignment = (uint64)mi[2].Imm;
		let ptrTy = mMRI.GetType(dst);
		let spReg = mTLI.GetStackPointerRegisterToSaveRestore();
		let spTmp = GetDynStackAllocTargetPtr(spReg, allocSize, alignment, ptrTy);
		mMIRBuilder.BuildCopy(spReg, spTmp);
		mMIRBuilder.BuildCopy(dst, spTmp);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult LowerStackSave(MachineInstr mi)
	{
		let stackPtr = mTLI.GetStackPointerRegisterToSaveRestore();
		if (!stackPtr.IsValid)
			return LegalizeResult.UnableToLegalize;
		mMIRBuilder.BuildCopy(mi[0], stackPtr);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult LowerStackRestore(MachineInstr mi)
	{
		let stackPtr = mTLI.GetStackPointerRegisterToSaveRestore();
		if (!stackPtr.IsValid)
			return LegalizeResult.UnableToLegalize;
		mMIRBuilder.BuildCopy(stackPtr, mi[0]);
		mi.Erase();
		return LegalizeResult.Legalized;
	}

	public LegalizeResult LowerFAbs(MachineInstr mi)
	{
		let srcReg = mi[1].Reg;
		let dstReg = mi[0].Reg;
		let ty = mMRI.GetType(dstReg);
		// Reset sign bit
		mMIRBuilder.BuildAnd(dstReg, srcReg, mMIRBuilder.BuildConstant(ty, APInt.SignedMax(ty.ScalarBits)));
		mi.Erase();
		return LegalizeResult.Legalized;
	}
}
