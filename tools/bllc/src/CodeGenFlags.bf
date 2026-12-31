// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/CommandFlags.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.TargetParser;
using BeefLLVM.Target;

namespace bllc;

/// The options of llc for the target and the generated code.
class CodeGenFlags
{
	public String mTriple = new .() ~ delete _;
	public String mCPU = new .() ~ delete _;
	public String mFeatures = new .() ~ delete _;
	String mFramePointer = new .() ~ delete _;
	RelocModel mRelocModel = .Static;
	CodeModel mCodeModel = .Small;
	public CodeGenOptLevel mOptLevel = .Default;
	uint64 mLargeDataThreshold;
	bool? mEmulatedTLS;
	bool? mFastISel;
	bool mFunctionSections, mDataSections, mUniqueSectionNames = true, mSeparateNamedSections, mNoZerosInBSS, mUseConstructors, mTrapUnreachable,
		mNoTrapAfterNoreturn, mGuaranteedTailCallOpt, mDisableTailCalls, mKeepSymbolOrder;
	bool mUseRegistersForDeoptValues, mUseRegistersForGCPointersInLandingPad, mPassGCPointersInCSR, mRestrictStatepointRemat, mEnablePatchPointLiveness = true, mEnableImplicitNullChecks;
	int mMaxRegistersForGCPointers;
	int? mMaxCSRStatepoints;
	/// Options that say which passes run before selection.
	List<String> mPassOptions = new .() ~ DeleteContainerAndItems!(_);
	/// Whether assembly explains itself in comments.
	public bool mIsVerbose = true;
	public bool mShowsEncoding;
	/// Syntax of assembly, which the source has at first too.
	public bool mIsIntel;
	/// Syntax of the instructions in the output, or -1 for the same.
	public int mOutputVariant = -1;

	/// Returns false if the option is for something else.
	public bool ParseOption(StringView option)
	{
		let arg = option.StartsWith("--") ? option.Substring(1) : option;
		let equals = arg.IndexOf('=');
		let value = (equals < 0) ? StringView() : arg.Substring(equals + 1);
		bool isValid = true;
		bool Flag()
		{
			switch (value)
			{
			case "", "true", "TRUE", "True", "1": return true;
			case "false", "FALSE", "False", "0": return false;
			default:
				isValid = false;
				return false;
			}
		}
		switch ((equals < 0) ? arg : arg.Substring(0, equals))
		{
		case "-mtriple": mTriple.Set(value);
		case "-mcpu": mCPU.Set(value);
		case "-mattr": mFeatures.Append(mFeatures.IsEmpty ? "" : ",", value);
		case "-relocation-model":
			switch (value)
			{
			case "static": mRelocModel = .Static;
			// x86-64 has no model of its own for code that may only be in programs.
			case "pic", "dynamic-no-pic": mRelocModel = .PIC;
			default: return false;
			}
		case "-code-model":
			switch (value)
			{
			case "small": mCodeModel = .Small;
			case "kernel": mCodeModel = .Kernel;
			case "medium": mCodeModel = .Medium;
			case "large": mCodeModel = .Large;
			default: return false;
			}
		case "-large-data-threshold":
			if (!(uint64.Parse(value) case .Ok(out mLargeDataThreshold)))
				return false;
		case "-fast-isel": mFastISel = Flag();
		case "-O0": mOptLevel = .None;
		case "-O1": mOptLevel = .Less;
		case "-O2": mOptLevel = .Default;
		case "-O3": mOptLevel = .Aggressive;
		case "-frame-pointer": mFramePointer.Set(value);
		case "-function-sections": mFunctionSections = Flag();
		case "-data-sections": mDataSections = Flag();
		case "-unique-section-names": mUniqueSectionNames = Flag();
		case "-separate-named-sections": mSeparateNamedSections = Flag();
		case "-nozero-initialized-in-bss": mNoZerosInBSS = Flag();
		case "-use-ctors": mUseConstructors = Flag();
		case "-emulated-tls": mEmulatedTLS = Flag();
		case "-trap-unreachable": mTrapUnreachable = Flag();
		case "-no-trap-after-noreturn": mNoTrapAfterNoreturn = Flag();
		case "-tailcallopt": mGuaranteedTailCallOpt = Flag();
		case "-disable-tail-calls": mDisableTailCalls = Flag();
		case "-stack-symbol-ordering": mKeepSymbolOrder = !Flag();
		case "-max-registers-for-gc-values", "-fixup-max-csr-statepoints":
			if (!(int.Parse(value) case .Ok(let count)))
				return false;
			if (arg.StartsWith("-max"))
				mMaxRegistersForGCPointers = count;
			else
				mMaxCSRStatepoints = count;
		case "-use-registers-for-deopt-values": mUseRegistersForDeoptValues = Flag();
		case "-use-registers-for-gc-values-in-landing-pad": mUseRegistersForGCPointersInLandingPad = Flag();
		case "-fixup-allow-gcptr-in-csr": mPassGCPointersInCSR = Flag();
		case "-restrict-statepoint-remat": mRestrictStatepointRemat = Flag();
		case "-enable-x86-scalar-amx": X86LowerAMXIntrinsics.sIsEnabled = Flag();
		case "-enable-implicit-null-checks": mEnableImplicitNullChecks = Flag();
		case "-imp-null-check-page-size", "-imp-null-max-insts-to-consider":
			if (!(int.Parse(value) case .Ok(let limit)))
				return false;
			if (arg.StartsWith("-imp-null-check"))
				ImplicitNullChecks.sPageSize = limit;
			else
				ImplicitNullChecks.sMaxInstructions = limit;
		case "-enable-patchpoint-liveness": mEnablePatchPointLiveness = Flag();
		case "-asm-verbose": mIsVerbose = Flag();
		case "-disable-lsr", "-disable-select-optimize": mPassOptions.Add(new .(arg.Substring(1)));
		case "-x86-asm-syntax":
			switch (value)
			{
			case "att": mIsIntel = false;
			case "intel": mIsIntel = true;
			default: return false;
			}
		case "-output-asm-variant":
			switch (value)
			{
			case "0", "1": mOutputVariant = value[0] - '0';
			default: return false;
			}
		// The second name is that of llvm-mc.
		case "-show-mc-encoding", "-show-encoding": mShowsEncoding = Flag();
		default: return false;
		}
		return isValid;
	}

	public void SetPassOptions(AnalysisManager analyses)
	{
		for (let option in mPassOptions)
			analyses.SetFlag(option);
	}

	/// Whether CreateMachine chose the target, which the output of a module does not mention.
	public bool mIsDefaultTriple;

	/// Prepares a module for these options, and returns the description of the target.
	public X86ELFMachine CreateMachine(Module module)
	{
		if (!mTriple.IsEmpty)
		{
			module.mTargetTriple.Clear();
			TripleNormalizer.Normalize(mTriple, module.mTargetTriple);
		}
		if (module.mTargetTriple.IsEmpty)
		{
			module.mTargetTriple.Set("x86_64-unknown-linux-gnu");
			mIsDefaultTriple = true;
		}
		let machine = new X86ELFMachine(module);
		machine.mRelocModel = mRelocModel;
		machine.mCodeModel = mCodeModel;
		machine.mOptLevel = mOptLevel;
		machine.mLargeDataThreshold = mLargeDataThreshold;
		let options = machine.mOptions;
		options.mFunctionSections = mFunctionSections;
		options.mDataSections = mDataSections;
		options.mUniqueSectionNames = mUniqueSectionNames;
		options.mSeparateNamedSections = mSeparateNamedSections;
		options.mNoZerosInBSS = mNoZerosInBSS;
		options.mUseInitArray = !mUseConstructors;
		options.mGuaranteedTailCallOpt = mGuaranteedTailCallOpt;
		options.mStackSymbolOrdering = !mKeepSymbolOrder;
		options.mNoTrapAfterNoreturn = mNoTrapAfterNoreturn;
		options.mFastISel = mFastISel;
		options.mUseRegistersForDeoptValues = mUseRegistersForDeoptValues;
		options.mUseRegistersForGCPointersInLandingPad = mUseRegistersForGCPointersInLandingPad;
		options.mPassGCPointersInCSR = mPassGCPointersInCSR;
		options.mRestrictStatepointRemat = mRestrictStatepointRemat;
		options.mEnableImplicitNullChecks = mEnableImplicitNullChecks;
		options.mEnablePatchPointLiveness = mEnablePatchPointLiveness;
		options.mMaxRegistersForGCPointers = mMaxRegistersForGCPointers;
		options.mMaxCSRStatepoints = mMaxCSRStatepoints;
		if (mTrapUnreachable)
			options.mTrapUnreachable = true;
		if (mEmulatedTLS != null)
			options.mEmulatedTLS = mEmulatedTLS.Value;
		for (let func in module.mFunctions)
			SetAttributes(func);
		return machine;
	}

	/// The attributes of the function win over the processor, and the given features over the function's.
	public void SetAttributes(IRFunction func)
	{
		if (!mCPU.IsEmpty && !func.HasFnAttribute("target-cpu"))
			func.AddFnAttr("target-cpu", mCPU);
		if (!mFeatures.IsEmpty)
		{
			let features = scope String();
			if (let old = func.GetFnAttribute("target-features"))
				features.Append(old.mString);
			for (let feature in mFeatures.Split(',', .RemoveEmptyEntries))
			{
				if (!features.IsEmpty && !features.EndsWith(','))
					features.Append(',');
				if (!feature.StartsWith('+') && !feature.StartsWith('-'))
					features.Append('+');
				features.Append(feature);
			}
			func.AddFnAttr("target-features", features);
		}
		if (!mFramePointer.IsEmpty && !func.HasFnAttribute("frame-pointer"))
			func.AddFnAttr("frame-pointer", mFramePointer);
		if (mDisableTailCalls && !func.HasFnAttribute("disable-tail-calls"))
			func.AddFnAttr("disable-tail-calls", "true");
	}
}
