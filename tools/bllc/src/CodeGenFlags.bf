// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/CommandFlags.cpp
using System;
using System.Collections;
using System.IO;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.TargetParser;
using BeefLLVM.Target;

namespace bllc;

/// The options of llc for the target and the generated code.
class CodeGenFlags
{
	/// The file to write, for debug information; empty for the standard output.
	public String mOutputName = new .() ~ delete _;
	public String mTriple = new .() ~ delete _;
	public String mCPU = new .() ~ delete _;
	public String mFeatures = new .() ~ delete _;
	String mFramePointer = new .() ~ delete _;
	/// Null for the default of the target.
	RelocModel? mRelocModel;
	/// Without it the module decides.
	CodeModel? mCodeModel;
	public CodeGenOptLevel mOptLevel = .Default;
	uint64 mLargeDataThreshold;
	bool? mEmulatedTLS;
	bool? mFastISel;
	bool mGlobalISel;
	int mGlobalISelAbort = 1;
	bool mFunctionSections, mDataSections, mUniqueSectionNames = true, mSeparateNamedSections, mNoZerosInBSS, mUseConstructors, mTrapUnreachable,
		mNoTrapAfterNoreturn, mGuaranteedTailCallOpt, mKeepSymbolOrder;
	/// Null for the default of the target.
	ExceptionModel? mExceptionModel;
	bool mEnableIPRA, mEmitCallGraphSection, mEmitCallSiteInfo, mForceDwarfFrameSection;
	public DwarfDebugOptions mDwarf = new .() ~ delete _;
	bool mUseRegistersForDeoptValues, mUseRegistersForGCPointersInLandingPad, mPassGCPointersInCSR, mRestrictStatepointRemat, mEnablePatchPointLiveness = true, mEnableImplicitNullChecks;
	int mMaxRegistersForGCPointers;
	int? mMaxCSRStatepoints;
	enum Allocator { case Default, Greedy, Basic, Fast; }

	Allocator mAllocator;
	bool? mDisableTailCalls, mOptimizeRegisterAllocation, mNoNaNs, mNoSignedZeros;
	bool mUsesIntegratedAssembler = true, mRealignsStack, mEnableTLSDESC, mEmitStackSizes, mRelaxRelocations = true, mNeverMarksSwiftAsyncFrames;
	BasicBlockSection mBlockSections;
	String mBlockSectionsProfile = new .() ~ delete _;
	String mBlockSectionsProfileName = new .() ~ delete _;
	bool mBlockAddressMap, mUniqueBlockSectionNames, mSplitsFunctions;
	int mBinutilsVersion = 226;
	FPOpFusion mFusion = .Standard;
	/// The names are constants.
	List<StringView> mDisabledPasses = new .() ~ delete _;
	/// Null if all passes run.
	PassRange mPassRange ~ delete _;
	public bool WritesMachineIR => (mPassRange != null) && !mPassRange.IsComplete;
	/// Options that say which passes run before selection.
	List<String> mPassOptions = new .() ~ DeleteContainerAndItems!(_);
	/// Whether assembly explains itself in comments.
	public bool mIsVerbose = true;
	public bool mShowsEncoding;
	/// COFF objects note the time.
	public bool mIsIncrementalLinkerCompatible;
	public bool mRelaxesAll;
	bool mEmitAddrsig, mPartitionsStaticData;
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
		bool? Choice()
		{
			switch (value)
			{
			case "Default": return null;
			case "Enable": return true;
			case "Disable": return false;
			default:
				isValid = false;
				return null;
			}
		}
		switch ((equals < 0) ? arg : arg.Substring(0, equals))
		{
		case "-mtriple": mTriple.Set(value);
		case "-mcpu": mCPU.Set(value);
		case "-mattr": mFeatures.Append(mFeatures.IsEmpty ? "" : ",", scope String(value)..ToLower());
		case "-relocation-model":
			switch (value)
			{
			case "static": mRelocModel = .Static;
			// x86-64 has no model of its own for code that may only be in programs.
			case "pic": mRelocModel = .PIC;
			case "dynamic-no-pic": mRelocModel = .DynamicNoPIC;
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
		case "-global-isel": mGlobalISel = Flag();
		case "-global-isel-abort":
			switch (value)
			{
			case "0", "1", "2": mGlobalISelAbort = value[0] - '0';
			default: return false;
			}
		case "-regbankselect-fast": RegBankSelect.sMode = .Fast;
		case "-regbankselect-greedy": RegBankSelect.sMode = .Greedy;
		case "-enable-cse-in-irtranslator": IRTranslator.sCSE = Flag();
		case "-enable-cse-in-legalizer": Legalizer.sCSE = Flag();
		case "-pass-remarks-missed":
			// The remarks of other passes are not there.
			if (!value.StartsWith("gisel"))
				return false;
			GISel.sRemarks = true;
		case "-O0", "-O=0": mOptLevel = .None;
		case "-O1", "-O=1": mOptLevel = .Less;
		case "-O2", "-O=2": mOptLevel = .Default;
		case "-O3", "-O=3": mOptLevel = .Aggressive;
		case "-frame-pointer": mFramePointer.Set(value);
		case "-start-before", "-start-after", "-stop-before", "-stop-after":
			if (mPassRange == null)
				mPassRange = new .();
			let isStart = arg.StartsWith("-start");
			let isBefore = arg.Contains("-before");
			if (!mPassRange.Set(isStart ? (isBefore ? .StartBefore : .StartAfter) : (isBefore ? .StopBefore : .StopAfter), value))
				return false;
		case "-print-after": return MachinePassPrinting.Add(MachinePassPrinting.sAfter, value);
		case "-print-before": return MachinePassPrinting.Add(MachinePassPrinting.sBefore, value);
		case "-print-after-all": MachinePassPrinting.sAfterAll = Flag();
		case "-print-before-all": MachinePassPrinting.sBeforeAll = Flag();
		case "-print-after-isel": MachinePassPrinting.sAfterSelection = Flag();
		case "-filter-print-funcs":
			for (let name in value.Split(','))
				MachinePassPrinting.sFunctions.Add(new .(name));
		case "-addrsig": mEmitAddrsig = Flag();
		case "-partition-static-data-sections": mPartitionsStaticData = Flag();
		case "-function-sections": mFunctionSections = Flag();
		case "-data-sections": mDataSections = Flag();
		case "-unique-section-names": mUniqueSectionNames = Flag();
		case "-separate-named-sections": mSeparateNamedSections = Flag();
		case "-experimental-debug-variable-locations": mDwarf.mUseDebugInstrRef = Flag();
		case "-force-instr-ref-livedebugvalues": mDwarf.mForceInstrRefValues = Flag();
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
		case "-emit-call-site-info": mEmitCallSiteInfo = Flag();
		case "-call-graph-section": mEmitCallGraphSection = Flag();
		case "-enable-ipra": mEnableIPRA = Flag();
		case "-exception-model":
			switch (value)
			{
			case "default": mExceptionModel = null;
			case "dwarf": mExceptionModel = .DwarfCFI;
			case "wineh": mExceptionModel = .WinEH;
			case "sjlj": mExceptionModel = .SjLj;
			default: return false;
			}
		case "-force-dwarf-frame-section": mForceDwarfFrameSection = Flag();
		case "-debug-entry-values": mDwarf.mForceEntryValues = Flag();
		case "-strict-dwarf": mDwarf.mIsStrict = Flag();
		case "-incremental-linker-compatible": mIsIncrementalLinkerCompatible = Flag();
		case "-dwarf64": mDwarf.mIsDwarf64 = Flag();
		case "-dwarf-version":
			if (!(int.Parse(value) case .Ok(out mDwarf.mVersion)))
				return false;
		case "-split-dwarf-file": mDwarf.mSplitDwarfFile.Set(value);
		case "-debugger-tune":
			switch (value)
			{
			case "gdb": mDwarf.mTuning = .GDB;
			case "lldb": mDwarf.mTuning = .LLDB;
			case "dbx": mDwarf.mTuning = .DBX;
			case "sce": mDwarf.mTuning = .SCE;
			default: return false;
			}
		case "-accel-tables":
			switch (value)
			{
			case "Default": mDwarf.mAccelTables = .Default;
			case "Disable": mDwarf.mAccelTables = .None;
			case "Apple": mDwarf.mAccelTables = .Apple;
			case "Dwarf": mDwarf.mAccelTables = .Dwarf;
			default: return false;
			}
		case "-minimize-addr-in-v5":
			switch (value)
			{
			case "Default": mDwarf.mMinimizeAddr = .Default;
			case "Disabled": mDwarf.mMinimizeAddr = .Disabled;
			case "Ranges": mDwarf.mMinimizeAddr = .Ranges;
			case "Expressions": mDwarf.mMinimizeAddr = .Expressions;
			case "Form": mDwarf.mMinimizeAddr = .Form;
			default: return false;
			}
		case "-dwarf-linkage-names":
			switch (value)
			{
			case "Default": mDwarf.mUseAllLinkageNames = null;
			case "All": mDwarf.mUseAllLinkageNames = true;
			case "Abstract": mDwarf.mUseAllLinkageNames = false;
			default: return false;
			}
		case "-generate-type-units": mDwarf.mGenerateTypeUnits = Flag();
		case "-generate-arange-section": mDwarf.mGenerateARanges = Flag();
		case "-use-gnu-debug-macro": mDwarf.mUseGNUDebugMacro = Flag();
		case "-no-dwarf-ranges-section": mDwarf.mNoRangesSection = Flag();
		// Nothing reads this one upstream either.
		case "-use-dwarf-ranges-base-address-specifier": Flag();
		case "-split-dwarf-cross-cu-references": mDwarf.mSplitCrossUnitReferences = Flag();
		case "-add-linkage-names-to-declaration-call-origins": mDwarf.mAddLinkageNamesToCallOrigins = Flag();
		case "-emit-func-debug-line-table-offsets": mDwarf.mEmitFuncLineTableOffsets = Flag();
		case "-dwarf-use-key-instructions": mDwarf.mKeyInstructionsAreStmts = Flag();
		case "-dwarf-sections-as-references": mDwarf.mUseSectionsAsReferences = Choice() == true;
		case "-dwarf-inlined-strings": mDwarf.mUseInlineStrings = Choice() == true;
		case "-dwarf-op-convert": mDwarf.mUseOpConvert = Choice();
		case "-use-unknown-locations": mDwarf.mUnknownLocations = Choice();
		// Options of llvm-mc
		case "-large-code-model": mIsLargeCodeModel = Flag();
		case "-no-exec-stack": mHasNoExecStack = Flag();
		case "-preserve-comments": mPreservesAsmComments = Flag();
		case "-masm-integers": mHasMasmIntegers = Flag();
		case "-crel": mUsesCrel = Flag();
		case "-I": mIncludeDirectories.Add(new .(value));
		case "-asm-macro-max-nesting-depth":
			if (!(int.Parse(value) case .Ok(out mMaxMacroNesting)))
				return false;
		case "-defsym":
			// 0x10 and 020 are hexadecimal and octal.
			let assign = value.IndexOf('=');
			if (assign <= 0)
				return false;
			if (!(ParseInteger(value.Substring(assign + 1)) case .Ok(let number)))
				return false;
			mDefinedSymbols.Add((new .(value.Substring(0, assign)), number));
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
		case "-optimize-regalloc": mOptimizeRegisterAllocation = Flag();
		case "-regalloc":
			switch (value)
			{
			case "default": mAllocator = .Default;
			case "greedy": mAllocator = .Greedy;
			case "basic": mAllocator = .Basic;
			case "fast": mAllocator = .Fast;
			default: return false;
			}
		case "-no-integrated-as": mUsesIntegratedAssembler = !Flag();
		case "-binutils-version":
			if (value == "none")
				mBinutilsVersion = int.MaxValue;
			else
			{
				let dot = value.IndexOf('.');
				if (!(int.Parse((dot < 0) ? value : value.Substring(0, dot)) case .Ok(let major)))
					return false;
				int minor = 0;
				if ((dot >= 0) && !(int.Parse(value.Substring(dot + 1)) case .Ok(out minor)))
					return false;
				mBinutilsVersion = major * 100 + minor;
			}
		// Without the runtime library of Darwin, auto is the same as always.
		case "-swift-async-fp":
			switch (value)
			{
			case "auto", "always": mNeverMarksSwiftAsyncFrames = false;
			case "never": mNeverMarksSwiftAsyncFrames = true;
			default: return false;
			}
		case "-basic-block-sections":
			mBlockSections = .None;
			if (value == "all")
				mBlockSections = .All;
			else if (value != "none")
			{
				mBlockSections = .List;
				mBlockSectionsProfileName.Set(value);
				mBlockSectionsProfile.Clear();
				if (File.ReadAllText(value, mBlockSectionsProfile, true) case .Err)
					CodeGenError.Fatal(scope $"Error loading basic block sections function list file: {value}");
			}
		case "-ms-secure-hotpatch-functions-list": WindowsSecureHotPatching.sFunctionsList.Set(value);
		case "-ms-secure-hotpatch-functions-file":
			if (File.ReadAllText(value, WindowsSecureHotPatching.sFunctionsFile..Clear(), true) case .Err)
				CodeGenError.Fatal(scope $"failed to open hotpatch functions file (--ms-hotpatch-functions-file): {value} : No such file or directory");
		case "-basic-block-address-map": mBlockAddressMap = Flag();
		case "-unique-basic-block-section-names": mUniqueBlockSectionNames = Flag();
		case "-split-machine-functions": mSplitsFunctions = Flag();
		case "-enable-tlsdesc": mEnableTLSDESC = Flag();
		case "-stack-size-section": mEmitStackSizes = Flag();
		case "-x86-branches-within-32B-boundaries": X86AsmBackend.sAlignsWithin32Bytes = Flag();
		case "-x86-align-branch-boundary":
			if (!(uint64.Parse(value) case .Ok(let boundary)) || ((boundary & (boundary - 1)) != 0))
				return false;
			X86AsmBackend.sBranchBoundary = boundary;
		case "-x86-align-branch":
			if (!X86AsmBackend.ParseBranchKinds(value, let kinds))
				return false;
			X86AsmBackend.sBranchKinds = kinds;
		case "-x86-pad-max-prefix-size":
			if (!(int.Parse(value) case .Ok(out X86AsmBackend.sMaxPrefixSize)))
				return false;
		case "-x86-pad-for-align": X86AsmBackend.sPadsForAlign = Flag();
		case "-x86-pad-for-branch-align": X86AsmBackend.sPadsForBranchAlign = Flag();
		// These choose between two forms of the same constants in the memory of llc. There is only one here.
		case "-use-constant-int-for-fixed-length-splat", "-use-constant-fp-for-fixed-length-splat", "-use-constant-int-for-scalable-splat",
			"-use-constant-fp-for-scalable-splat": Flag();
		case "-mc-relax-all": mRelaxesAll = Flag();
		case "-save-temp-labels": MCContext.sSavesTempLabels = Flag();
		case "-x86-relax-relocations": mRelaxRelocations = Flag();
		case "-stackrealign": mRealignsStack = Flag();
		case "-enable-no-nans-fp-math": mNoNaNs = Flag();
		case "-enable-no-signed-zeros-fp-math": mNoSignedZeros = Flag();
		case "-enable-misched":
			if (!Flag())
				mDisabledPasses.Add("machine-scheduler");
		case "-fp-contract":
			switch (value)
			{
			case "fast": mFusion = .Fast;
			case "on": mFusion = .Standard;
			case "off": mFusion = .Strict;
			default: return false;
			}
		// Programs for Linux have nothing else anyway.
		case "-exception-model": return value == "dwarf";
		// These say what to do when something fails that does not fail here, or check more of what happens.
		case "-fast-isel-abort", "-disable-gisel-legality-check", "-verify-coalescing", "-verify-regalloc", "-verify-dom-info", "-verify-loop-info", "-verify-misched", "-enable-legalize-types-checking", "-verify-each",
			"-simplifycfg-require-and-preserve-domtree", "-emit-compact-unwind-non-canonical",
			"-machine-combiner-verify-pattern-order":
		default:
			if ((arg.Length > 1) && (value.IsEmpty || !value.StartsWith('=')))
			{
				let name = arg.Substring(1, ((equals < 0) ? arg.Length : equals) - 1);
				if (let pass = GetDisabledPass(name))
				{
					if (Flag())
						mDisabledPasses.Add(pass);
					break;
				}
				return CodeGenTuning.Set(name, value);
			}
			return false;
		}
		return isValid;
	}

	/// The pass that an option turns off, or an empty text.
	static StringView? GetDisabledPass(StringView option)
	{
		switch (option)
		{
		case "disable-block-placement": return "block-placement";
		case "disable-branch-fold": return "branch-folder";
		case "disable-cgp": return "codegenprepare";
		case "disable-constant-hoisting": return "consthoist";
		case "disable-copyprop": return "machine-cp";
		case "disable-early-taildup": return "early-tailduplication";
		case "disable-expand-reductions": return "expand-reductions";
		case "disable-machine-cse": return "machine-cse";
		case "disable-machine-dce": return "dead-mi-elimination";
		case "disable-machine-licm": return "early-machinelicm";
		case "disable-machine-sink": return "machine-sink";
		case "disable-mergeicmps": return "mergeicmps";
		case "disable-partial-libcall-inlining": return "partially-inline-libcalls";
		case "disable-post-ra": return "post-RA-sched";
		case "disable-postra-machine-licm": return "machinelicm";
		case "disable-postra-machine-sink": return "postra-machine-sink";
		case "disable-ssc": return "stack-slot-coloring";
		case "disable-tail-duplicate": return "tailduplication";
		default: return null;
		}
	}

	public void SetPassOptions(AnalysisManager analyses)
	{
		for (let option in mPassOptions)
			analyses.SetFlag(option);
	}

	/// Whether the output is only checked.
	public bool mDropsOutput;

	/// Whether CreateMachine chose the target, which the output of a module does not mention.
	public bool mIsDefaultTriple;

	public bool mIsLargeCodeModel;
	bool mHasNoExecStack;
	bool mPreservesAsmComments;
	bool mHasMasmIntegers;
	/// Whether assembly gets debug information. (-g)
	public bool mDescribesAssembly;
	/// Where debug information of assembly says that the compiler ran.
	public String mCompilationDir = new .() ~ delete _;
	bool mUsesCrel;
	int mMaxMacroNesting = 20;
	List<String> mIncludeDirectories = new .() ~ DeleteContainerAndItems!(_);
	List<(String name, int64 value)> mDefinedSymbols = new .() ~ {
		for (let entry in _)
			delete entry.name;
		delete _;
	};

	/// 0x, 0b and 0 start numbers with other bases.
	static Result<int64> ParseInteger(StringView text)
	{
		var digits = text;
		let isNegative = digits.StartsWith('-');
		if (isNegative)
			digits.RemoveFromStart(1);
		int numberBase = 10;
		if (digits.StartsWith("0x", .OrdinalIgnoreCase))
		{
			numberBase = 16;
			digits.RemoveFromStart(2);
		}
		else if (digits.StartsWith("0b", .OrdinalIgnoreCase))
		{
			numberBase = 2;
			digits.RemoveFromStart(2);
		}
		else if ((digits.Length > 1) && (digits[0] == '0'))
		{
			numberBase = 8;
			digits.RemoveFromStart(1);
		}
		if (digits.IsEmpty)
			return .Err;
		int64 result = 0;
		for (let c in digits.RawChars)
		{
			let digit = StringExtras.DigitValue(c);
			if ((digit < 0) || (digit >= numberBase))
				return .Err;
			result = result &* numberBase &+ digit;
		}
		return isNegative ? -result : result;
	}

	/// Passes on what only matters to assembly source.
	public void SetAssemblerOptions(MCContext context)
	{
		context.mHasNoExecStack = mHasNoExecStack;
		context.mPreservesAsmComments = mPreservesAsmComments;
		context.mHasMasmIntegers = mHasMasmIntegers;
		context.mUsesCrel = mUsesCrel;
		context.mRelaxesRelocations = mRelaxRelocations;
		context.mMaxMacroNesting = mMaxMacroNesting;
		for (let directory in mIncludeDirectories)
			context.mIncludeDirectories.Add(new .(directory));
		for (let (name, value) in mDefinedSymbols)
			context.mDefinedSymbols.Add((new .(name), value));
	}

	/// Appends the data layout for a module with a triple, which the options may replace.
	public void GetDataLayout(StringView triple, String layout)
	{
		let normalized = scope String();
		if (!mTriple.IsEmpty)
			TripleNormalizer.Normalize(mTriple, normalized);
		X86TargetMachine.GetDataLayout(mTriple.IsEmpty ? triple : normalized, layout);
	}

	/// Prepares a module for these options, and returns the description of the target.
	public X86Machine CreateMachine(Module module)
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
		let machine = new X86Machine(module);
		// ELF and x86-64 have no model for code that only dynamic executables can use.
		let is64Bit = X86MCTargetDesc.GetWidth(module.mTargetTriple).Is64Bit;
		if (mRelocModel == null)
			// Win64 requires rip-rel addressing, thus we force it to PIC. Otherwise we use static relocation model by default.
			machine.mRelocModel = (Triple(module.mTargetTriple).IsWindows && is64Bit) ? .PIC : .Static;
		else
			machine.mRelocModel = (mRelocModel.Value != .DynamicNoPIC) ? mRelocModel.Value : (is64Bit ? .PIC : .Static);
		if (let model = module.GetModuleFlag("Code Model") as ConstantInt)
		{
			let number = model.ZExtValue;
			if ((number < (uint64)CodeModel.Small) || (number > (uint64)CodeModel.Large))
			{
				if (mCodeModel == null)
					CodeGenError.Fatal(scope $"the code model {number} of the module is not supported");
			}
			else
				machine.mCodeModel = (CodeModel)number;
		}
		if (mCodeModel != null)
			machine.mCodeModel = mCodeModel.Value;
		machine.mOptLevel = mOptLevel;
		machine.mPassRange = mPassRange;
		machine.mLargeDataThreshold = mLargeDataThreshold;
		let options = machine.mOptions;
		options.mObjectFilenameForDebug.Set(mOutputName);
		options.mFunctionSections = mFunctionSections;
		options.mDataSections = mDataSections;
		options.mUniqueSectionNames = mUniqueSectionNames;
		options.mSeparateNamedSections = mSeparateNamedSections;
		options.mNoZerosInBSS = mNoZerosInBSS;
		options.mUseInitArray = !mUseConstructors;
		options.mGuaranteedTailCallOpt = mGuaranteedTailCallOpt;
		options.mStackSymbolOrdering = !mKeepSymbolOrder;
		options.mNoTrapAfterNoreturn = mNoTrapAfterNoreturn;
		options.mEmitCallSiteInfo = mEmitCallSiteInfo;
		options.mEmitCallGraphSection = mEmitCallGraphSection;
		options.mEnableIPRA = mEnableIPRA;
		options.mForceDwarfFrameSection = mForceDwarfFrameSection;
		if ((mExceptionModel != null) && (mExceptionModel.Value == .WinEH) && (options.mExceptionModel != .WinEH))
			CodeGenError.Fatal("this exception model is not supported for the target");
		if (mExceptionModel != null)
			options.mExceptionModel = mExceptionModel.Value;
		options.mDwarf.Set(mDwarf);
		options.mDwarf.mSupportsEntryValues = true;
		options.mFastISel = mFastISel;
		options.mGlobalISel = mGlobalISel;
		options.mGlobalISelAbort = mGlobalISelAbort == 1;
		options.mGlobalISelWarns = mGlobalISelAbort == 2;
		options.mUseRegistersForDeoptValues = mUseRegistersForDeoptValues;
		options.mUseRegistersForGCPointersInLandingPad = mUseRegistersForGCPointersInLandingPad;
		options.mEmitAddrsig = mEmitAddrsig;
		options.mPartitionsStaticData = mPartitionsStaticData;
		options.mPassGCPointersInCSR = mPassGCPointersInCSR;
		options.mRestrictStatepointRemat = mRestrictStatepointRemat;
		options.mEnableImplicitNullChecks = mEnableImplicitNullChecks;
		options.mEnablePatchPointLiveness = mEnablePatchPointLiveness;
		options.mMaxRegistersForGCPointers = mMaxRegistersForGCPointers;
		options.mMaxCSRStatepoints = mMaxCSRStatepoints;
		options.mRegisterAllocator = (mAllocator == .Basic) ? "regallocbasic" : (mAllocator == .Greedy) ? "greedy" : (mAllocator == .Fast) ? "regallocfast" : "";
		options.mOptimizeRegisterAllocation = mOptimizeRegisterAllocation;
		let optimizesAllocation = mOptimizeRegisterAllocation ?? (mOptLevel != .None);
		if ((mAllocator == .Greedy || mAllocator == .Basic) && !optimizesAllocation)
			CodeGenError.Fatal("must use fast (default) register allocator for unoptimized regalloc");
		options.mNeverMarksSwiftAsyncFrames = mNeverMarksSwiftAsyncFrames;
		options.mBlockSections = mBlockSections;
		options.mBlockSectionsProfile.Set(mBlockSectionsProfile);
		options.mBlockSectionsProfileName.Set(mBlockSectionsProfileName);
		options.mBlockAddressMap = mBlockAddressMap;
		options.mUniqueBlockSectionNames = mUniqueBlockSectionNames;
		options.mSplitsFunctions = mSplitsFunctions;
		options.mEnableTLSDESC = mEnableTLSDESC;
		options.mEmitStackSizeSection = mEmitStackSizes;
		options.mX86RelaxRelocations = mRelaxRelocations;
		options.mUsesIntegratedAssembler = mUsesIntegratedAssembler;
		options.mBinutilsVersion = mBinutilsVersion;
		options.mAllowFPOpFusion = mFusion;
		for (let pass in mDisabledPasses)
		{
			let name = new String(pass);
			if (!machine.mDisabledPasses.Add(name))
				delete name;
		}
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
		if (mDisableTailCalls != null)
			func.AddFnAttr("disable-tail-calls", mDisableTailCalls.Value ? "true" : "false");
		if (mRealignsStack)
			func.AddFnAttr("stackrealign", "");
		if ((mNoNaNs != null) && !func.HasFnAttribute("no-nans-fp-math"))
			func.AddFnAttr("no-nans-fp-math", mNoNaNs.Value ? "true" : "false");
		if ((mNoSignedZeros != null) && !func.HasFnAttribute("no-signed-zeros-fp-math"))
			func.AddFnAttr("no-signed-zeros-fp-math", mNoSignedZeros.Value ? "true" : "false");
	}
}
