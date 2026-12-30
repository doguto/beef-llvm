// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Target/TargetMachine.h, llvm/include/llvm/Target/TargetOptions.h and llvm/include/llvm/Support/CodeGen.h
using System;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

enum CodeGenOptLevel : uint8
{
	case None, Less, Default, Aggressive;
}

enum RelocModel : uint8
{
	case Static, PIC, DynamicNoPIC, ROPI, RWPI, ROPI_RWPI;
}

enum CodeModel : uint8
{
	case Tiny, Small, Kernel, Medium, Large;
}

enum FPOpFusion : uint8
{
	case Fast, Standard, Strict;
}

/// Settings that all targets have.
class TargetOptions
{
	public bool mNoTrappingFPMath = true;
	public bool mNoSignedZerosFPMath;
	public bool mNoNaNsFPMath;
	public bool mEnableAIXExtendedAltivecABI;
	public bool mHonorSignDependentRoundingFPMath;
	public bool mNoZerosInBSS;
	public bool mGuaranteedTailCallOpt;
	public bool mStackSymbolOrdering = true;
	public bool mEnableFastISel;
	public bool mUseInitArray = true;
	public bool mFunctionSections;
	public bool mDataSections;
	public bool mEmulatedTLS;
	public bool mTrapUnreachable;
	public bool mNoTrapAfterNoreturn;
	public bool mIsSoftFloat;
	public bool mEmitCallSiteInfo;
	public FPOpFusion mAllowFPOpFusion = .Standard;
	/// In bytes, 0 for the choice of the target.
	public uint64 mLoopAlignment;
}

/// The machine that code is generated for.
abstract class TargetMachine
{
	public String mTriple = new .() ~ delete _;
	public String mCPU = new .() ~ delete _;
	public TargetOptions mOptions = new .() ~ delete _;
	public RelocModel mRelocModel = .Static;
	public CodeModel mCodeModel = .Small;
	public CodeGenOptLevel mOptLevel = .Default;

	public bool IsPositionIndependent => mRelocModel == .PIC;
	/// Whether the linker cannot put the symbol into another module. For ELF; the driver refuses other object formats.
	public virtual bool ShouldAssumeDSOLocal(GlobalValue global) => (global != null) && (global.mDSOLocal || global.ImpliesDSOLocal);
	public virtual bool IsNoopAddrSpaceCast(int from, int to) => from == to;
}
