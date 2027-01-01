// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Target/TargetMachine.h, llvm/include/llvm/Target/TargetOptions.h and llvm/include/llvm/Support/CodeGen.h
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.TargetParser;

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

/// Which blocks of a function get sections of their own.
enum BasicBlockSection : uint8
{
	case None, All, List;
}

/// Settings that all targets have.
/// How exceptions find the functions that handle them.
enum ExceptionModel
{
	DwarfCFI,
	/// Functions register themselves at run time.
	SjLj,
	/// The tables of Windows.
	WinEH
}

class TargetOptions
{
	/// Goes into the debug information for Windows; empty if the output is not a file.
	public String mObjectFilenameForDebug = new .() ~ delete _;
	public bool mNoTrappingFPMath = true;
	public BasicBlockSection mBlockSections;
	/// The contents and the name of the profile that has the sections for BasicBlockSection.List.
	public String mBlockSectionsProfile = new .() ~ delete _;
	public String mBlockSectionsProfileName = new .() ~ delete _;
	/// Sections for blocks get names instead of numbers.
	public bool mUniqueBlockSectionNames;
	/// Emit a section that maps blocks to their addresses.
	public bool mBlockAddressMap;
	/// Move cold blocks into a section of their own.
	public bool mSplitsFunctions;
	public bool mNoSignedZerosFPMath;
	/// Do not set a bit in the frame pointer for frames with a context for asynchronous functions of Swift.
	public bool mNeverMarksSwiftAsyncFrames;
	/// Use descriptors for thread-local storage.
	public bool mEnableTLSDESC;
	/// Emit a section with the size of the stack frame of every function.
	public bool mEmitStackSizeSection;
	/// Use relocations that let the linker relax an instruction.
	public bool mX86RelaxRelocations = true;
	public bool mNoNaNsFPMath;
	public bool mEnableAIXExtendedAltivecABI;
	public bool mHonorSignDependentRoundingFPMath;
	public bool mNoZerosInBSS;
	public bool mGuaranteedTailCallOpt;
	public bool mStackSymbolOrdering = true;
	/// Whether to select instructions without a graph where possible. If nothing is said, only unoptimized functions do that.
	public bool? mFastISel;
	/// Whether functions are selected by GlobalISel.
	public bool mGlobalISel;
	/// Whether a function that GlobalISel cannot compile ends the program. Otherwise SelectionDAG compiles it.
	public bool mGlobalISelAbort = true;
	/// Whether the fallback to SelectionDAG prints a warning.
	public bool mGlobalISelWarns;
	public bool mUseInitArray = true;
	public bool mFunctionSections;
	public bool mDataSections;
	/// Whether jump tables, constants and variables go into different sections depending on how often the program uses them.
	public bool mPartitionsStaticData;
	/// Whether the object lists the symbols whose addresses matter.
	public bool mEmitAddrsig;
	/// Whether the section of a function or variable has a name of its own. If not, a number tells sections with the same name apart.
	public bool mUniqueSectionNames = true;
	/// Whether each symbol with a section attribute gets a section of its own.
	public bool mSeparateNamedSections;
	public bool mEmulatedTLS;
	public bool mTrapUnreachable;
	public bool mNoTrapAfterNoreturn;
	public bool mIsSoftFloat;
	public bool mEmitCallSiteInfo;
	public bool mEmitCallGraphSection;
	/// Whether callers know which registers the functions of the module change.
	public bool mEnableIPRA;
	public FPOpFusion mAllowFPOpFusion = .Standard;
	/// Whether .debug_frame is there besides .eh_frame.
	public bool mForceDwarfFrameSection;
	public ExceptionModel mExceptionModel = .DwarfCFI;
	public DwarfDebugOptions mDwarf = new .() ~ delete _;

	// Statepoints and patch points

	/// Allow using registers for non pointer deopt args.
	public bool mUseRegistersForDeoptValues;
	/// Allow using registers for gc pointer in landing pad.
	public bool mUseRegistersForGCPointersInLandingPad;
	/// Max number of virtual registers allowed to pass GC pointer meta args in.
	public int mMaxRegistersForGCPointers;
	/// Allow passing GC Pointer arguments in callee saved registers.
	public bool mPassGCPointersInCSR;
	/// Max number of statepoints allowed to pass GC Ptrs in registers, if there is a limit.
	public int? mMaxCSRStatepoints;
	/// Restrict remat for statepoint operands.
	public bool mRestrictStatepointRemat;
	/// Enable PatchPoint Liveness Analysis Pass.
	public bool mEnablePatchPointLiveness = true;
	/// Whether memory operations take the place of null checks, with tables of where to go on.
	public bool mEnableImplicitNullChecks;

	/// Whether registers are allocated for whole functions. Null for the choice of the optimization level.
	public bool? mOptimizeRegisterAllocation;
	/// The pass that allocates registers after optimizing passes, or empty for the usual one.
	public StringView mRegisterAllocator;
	/// Whether inline assembly is parsed here. Otherwise it goes into the output as it is, for another assembler.
	public bool mUsesIntegratedAssembler = true;
	/// The version of the assembler and the linker times 100, so that 2.26 is 226.
	public int mBinutilsVersion = 226;
	/// Whether the assembler knows what is new in this version.
	public bool HasAssembler(int version) => mUsesIntegratedAssembler || (mBinutilsVersion >= version);
}

/// The machine that code is generated for.
abstract class TargetMachine
{
	public String mTriple = new .() ~ delete _;
	public String mCPU = new .() ~ delete _;

	BasicBlockSectionsProfileReader mBlockSectionsProfile ~ delete _;
	/// Null unless registers are allocated across functions.
	public RegisterUsageInfo mRegisterUsage ~ delete _;
	/// Null unless static data goes into sections by hotness.
	public StaticDataProfile mStaticData ~ delete _;
	Module mProfiledModule;

	/// The profile with the sections for the blocks of a module.
	public BasicBlockSectionsProfileReader GetBlockSectionsProfile(Module module)
	{
		if (mProfiledModule != module)
		{
			delete mBlockSectionsProfile;
			mBlockSectionsProfile = new .(mOptions.mBlockSectionsProfile, mOptions.mBlockSectionsProfileName, module);
			mProfiledModule = module;
		}
		return mBlockSectionsProfile;
	}
	public TargetOptions mOptions = new .() ~ delete _;
	public RelocModel mRelocModel = .Static;
	public CodeModel mCodeModel = .Small;
	public uint64 mLargeDataThreshold = 0;
	public CodeGenOptLevel mOptLevel = .Default;
	/// Null if all passes run. It belongs to the driver.
	public PassRange mPassRange;
	/// Passes that never run, as if they were not part of code generation.
	public HashSet<String> mDisabledPasses = new .() ~ DeleteContainerAndItems!(_);
	public bool RunsPass(StringView name) => !mDisabledPasses.ContainsAlt(name) && ((mPassRange == null) || mPassRange.Takes(name));

	public bool EnablesFastISel => mOptions.mFastISel ?? ((mOptLevel == .None) && !mOptions.mGlobalISel);
	/// Another choice of the way to select instructions comes first.
	public bool EnablesGlobalISel => mOptions.mGlobalISel && (mOptions.mFastISel != true);

	/// Sets the options that a function chooses by its attributes. Has to be called before a function is compiled.
	public void ResetTargetOptions(IRFunction func)
	{
		mOptions.mNoNaNsFPMath = func.GetFnAttribute("no-nans-fp-math")?.mString == "true";
		mOptions.mNoSignedZerosFPMath = func.GetFnAttribute("no-signed-zeros-fp-math")?.mString == "true";
	}

	public bool IsPositionIndependent => mRelocModel == .PIC;
	/// Whether the linker cannot put the symbol into another module.
	public virtual bool ShouldAssumeDSOLocal(GlobalValue global) => (global != null) && (global.mDSOLocal || global.ImpliesDSOLocal);
	/// Whether the global may be more than 2 GB away.
	/// How to address a thread-local variable: the best model that is possible here, or the one that the variable asks for if it is better.
	public ThreadLocalMode GetTLSModel(GlobalValue global)
	{
		let level = global.mModule.GetModuleFlag("PIE Level") as ConstantInt;
		let isShared = (mRelocModel == .PIC) && ((level == null) || level.mValue.IsZero);
		let isLocal = ShouldAssumeDSOLocal(global);
		let model = isShared ? (isLocal ? ThreadLocalMode.LocalDynamic : ThreadLocalMode.GeneralDynamic) : (isLocal ? ThreadLocalMode.LocalExec : ThreadLocalMode.InitialExec);
		return ((int)global.mThreadLocal > (int)model) ? global.mThreadLocal : model;
	}

	public bool IsLargeGlobalValue(GlobalValue global)
	{
		let triple = Triple(mTriple);
		if (triple.mArch != "x86_64")
			return false;
		if (!triple.IsOSBinFormatELF)
			return mCodeModel == .Large;
		// Be conservative if we can't find an underlying GlobalObject.
		let object = global.AliaseeObject;
		if (object == null)
			return true;
		bool HasPrefix(StringView prefix) => object.mSection.StartsWith(prefix) && ((object.mSection.Length == prefix.Length) || (object.mSection[prefix.Length] == '.'));
		let hasSection = (object.mSection != null) && !object.mSection.IsEmpty;
		let variable = object as GlobalVariable;
		// Functions/GlobalIFuncs are only large under the large code model.
		if (variable == null)
			return hasSection ? HasPrefix(".ltext") : (mCodeModel == .Large);
		if ((variable.mThreadLocal != .None))
			return false;
		// For x86-64, we treat an explicit GlobalVariable small code model to mean that the global should be placed in a small section, and ditto for
		// large.
		if (variable.mCodeModel != null)
		{
			if (variable.mCodeModel == "small")
				return false;
			if (variable.mCodeModel == "large")
				return true;
		}
		// Treat all globals in explicit sections as small, except for the standard large sections of .lbss, .ldata, .lrodata.
		if (hasSection)
			return HasPrefix(".lbss") || HasPrefix(".ldata") || HasPrefix(".lrodata");
		// Respect large data threshold for medium and large code models.
		if ((mCodeModel != .Medium) && (mCodeModel != .Large))
			return false;
		if (!variable.mValueType.IsSized)
			return true;
		// Linker defined start/stop symbols can point to arbitrary points in the binary, so treat them as large.
		if (variable.IsDeclaration && ((variable.Name == "__ehdr_start") || variable.Name.StartsWith("__start_") || variable.Name.StartsWith("__stop_")))
			return true;
		if (!variable.IsDeclaration && (variable.mLinkage != .AvailableExternally) && variable.mIsConstant && (mRelocModel != .Static) &&
			(TargetLoweringObjectFile.GetRelocationInfo(variable.Initializer) == .Global))
			return false;
		let size = global.mModule.mDataLayout.AllocSize(variable.mValueType);
		return (size == 0) || (size > mLargeDataThreshold);
	}
	public virtual bool IsNoopAddrSpaceCast(int from, int to) => from == to;
}
