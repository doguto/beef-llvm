// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86Subtarget.cpp and of the processors and features in llvm/lib/Target/X86/X86.td
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.TargetParser;

namespace BeefLLVM.Target;

/// What the processor that a function is compiled for can do, from the target triple and the attributes of the function.
class X86Subtarget
{
	const String cData = Compiler.ReadText("data/x86-subtarget.txt");

	/// Room for cFeatureCount bits.
	typealias FeatureBits = uint64[4];

	/// A line of the table.
	struct Entry
	{
		public StringView mName;
		public FeatureBits mBits;
		public FeatureBits mTuneBits;
		public StringView mSchedModel;
		public int mMicroOpBufferSize;
		public int mMispredictPenalty;
	}

	/// With all that they imply.
	static List<Entry> sFeatures = new .() ~ delete _;
	static Dictionary<StringView, Entry> sProcessors = new .() ~ delete _;

	static this()
	{
		Compiler.Assert(cFeatureCount <= 256);
		for (let line in cData.Split('\n', .RemoveEmptyEntries))
		{
			let parts = scope List<StringView>(line.Split(' '));
			if (parts[0] == "F")
				sFeatures.Add(.() { mName = parts[1], mBits = ParseBits(parts[2], sFeatures.Count) });
			else
				sProcessors.Add(parts[1], .() { mName = parts[1], mSchedModel = parts[2], mMicroOpBufferSize = int.Parse(parts[3]).Value, mMispredictPenalty = int.Parse(parts[4]).Value,
					mBits = ParseBits(parts[5]), mTuneBits = ParseBits(parts[6]) });
		}
		// Features may imply later ones.
		bool changed;
		repeat
		{
			changed = false;
			for (var entry in ref sFeatures)
			{
				let bits = WithImplied(entry.mBits);
				changed |= bits != entry.mBits;
				entry.mBits = bits;
			}
		}
		while (changed);
		for (var entry in ref sProcessors.Values)
		{
			entry.mBits = WithImplied(entry.mBits);
			entry.mTuneBits = WithImplied(entry.mTuneBits);
		}
	}

	static FeatureBits ParseBits(StringView list, int also = -1)
	{
		FeatureBits result = .();
		if (also >= 0)
			SetBit(ref result, also);
		if (list != "-")
		{
			for (let number in list.Split(','))
				SetBit(ref result, int.Parse(number).Value);
		}
		return result;
	}

	static void SetBit(ref FeatureBits bits, int index) => bits[index / 64] |= 1UL << (index % 64);
	static bool TestBit(FeatureBits bits, int index) => (bits[index / 64] & (1UL << (index % 64))) != 0;

	static void Merge(ref FeatureBits bits, FeatureBits more)
	{
		for (int i < bits.Count)
			bits[i] |= more[i];
	}

	static FeatureBits WithImplied(FeatureBits bits)
	{
		var result = bits;
		for (int i < cFeatureCount)
		{
			if (TestBit(bits, i))
				Merge(ref result, sFeatures[i].mBits);
		}
		return result;
	}

	static int FindFeature(StringView name)
	{
		for (int i < sFeatures.Count)
		{
			if (sFeatures[i].mName == name)
				return i;
		}
		return -1;
	}

	/// Sets or clears a feature with a sign in front of its name. Unknown ones do nothing.
	void ApplyFeature(StringView feature)
	{
		if (!feature.StartsWith('+') && !feature.StartsWith('-'))
			return;
		let index = FindFeature(feature.Substring(1));
		if (index < 0)
			return;
		if (feature[0] == '+')
		{
			Merge(ref mFeatures, sFeatures[index].mBits);
			return;
		}
		// Takes along everything that needs the feature.
		for (int i < cFeatureCount)
		{
			if (TestBit(sFeatures[i].mBits, index))
				mFeatures[i / 64] &= ~(1UL << (i % 64));
		}
	}

	FeatureBits mFeatures;
	/// The processor to optimize for.
	public readonly StringView mTuneCPU;
	/// Of the processor to optimize for.
	public readonly StringView mSchedModel;
	public readonly int mMicroOpBufferSize;
	/// The cycles that a branch takes longer when it was not predicted.
	public readonly int mMispredictPenalty;
	public readonly StringView mTriple;
	public readonly bool mIs64Bit;
	/// Null for analyses of IR without a code generator.
	public readonly TargetMachine mTM;
	int mPreferVectorWidth = int32.MaxValue;
	int mRequiredVectorWidth = int32.MaxValue;

	static bool IsArch64(StringView arch) => (arch == "x86_64") || (arch == "amd64") || (arch == "x86_64h");

	static StringView Arch(StringView triple)
	{
		let end = triple.IndexOf('-');
		return (end >= 0) ? triple.Substring(0, end) : triple;
	}

	public static bool IsKnownTriple(StringView triple)
	{
		let arch = Arch(triple);
		return IsArch64(arch) || (arch == "x86") || ((arch.Length == 4) && arch.StartsWith('i') && arch.EndsWith("86"));
	}

	/// defaultTriple is for modules without one.
	public this(IRFunction func, AnalysisManager analyses, TargetMachine machine = null, StringView defaultTriple = "")
	{
		mTM = machine;
		mTriple = func.mModule.mTargetTriple;
		if (mTriple.IsEmpty)
			mTriple = defaultTriple;
		mIs64Bit = IsArch64(Arch(mTriple));
		mStackAlignOverride = (func.mModule.GetModuleFlag("override-stack-alignment") as ConstantInt)?.mValue.ZExtValue ?? 0;
		StringView Attribute(StringView name) => func.GetFnAttribute(name)?.mString ?? default(StringView);

		var cpu = Attribute("target-cpu");
		var tune = Attribute("tune-cpu");
		// Many front ends name "x86-64" by default, which is no wish for its tuning.
		if (tune.IsEmpty)
			tune = (cpu == "x86-64") ? "generic" : cpu;
		if (cpu.IsEmpty)
			cpu = "generic";
		if (tune.IsEmpty)
			tune = "i586";
		mTuneCPU = tune;
		mFeatures = FindProcessor(cpu, analyses).mBits;
		let tuneProcessor = FindProcessor(tune, analyses);
		Merge(ref mFeatures, tuneProcessor.mTuneBits);
		mSchedModel = tuneProcessor.mSchedModel;
		mMicroOpBufferSize = tuneProcessor.mMicroOpBufferSize;
		mMispredictPenalty = tuneProcessor.mMispredictPenalty;
		ApplyFeature(mIs64Bit ? "+64bit-mode" : "+32bit-mode");
		if (mIs64Bit)
			ApplyFeature("+sse2");
		if (mTriple.EndsWith("x32"))
			ApplyFeature("+x32");
		if (IsWindows)
		{
			ApplyFeature("-push2pop2");
			ApplyFeature("-ppx");
		}
		if (Attribute("use-soft-float") == "true")
			ApplyFeature("+soft-float");
		for (let item in Attribute("target-features").Split(','))
			ApplyFeature(item);
		if (!mIs64Bit)
		{
			for (let name in StringView[?]("-egpr", "-push2pop2", "-ppx", "-ndd", "-ccmp", "-nf", "-cf", "-zu", "-uintr"))
				ApplyFeature(name);
		}

		// Without a machine, this only describes costs.
		if (mIs64Bit && !HasX86_64 && (mTM != null))
			CodeGenError.Fatal("64-bit code requested on a subtarget that doesn't support it!");

		if (Has(.SSE42) || Has(.SSE4A))
			ApplyFeature("-slow-unaligned-mem-16");

		if (int.Parse(Attribute("prefer-vector-width")) case .Ok(let width))
			mPreferVectorWidth = width;
		if ((mPreferVectorWidth == 0) || Attribute("prefer-vector-width").IsEmpty)
			mPreferVectorWidth = Has(.Prefer128Bit) ? 128 : Has(.Prefer256Bit) ? 256 : int32.MaxValue;
		if (int.Parse(Attribute("min-legal-vector-width")) case .Ok(let required))
			mRequiredVectorWidth = required;
	}

	/// The features of a processor for assembly source, where all of its tuning counts.
	this(StringView cpu, StringView features)
	{
		mTriple = "x86_64";
		mIs64Bit = true;
		mTuneCPU = cpu.IsEmpty ? "generic" : cpu;
		let processor = FindProcessor(mTuneCPU, null);
		mFeatures = processor.mBits;
		Merge(ref mFeatures, processor.mTuneBits);
		for (let item in features.Split(','))
			ApplyFeature(item);
	}
	/// How long an instruction without effect may be. (X86AsmBackend::getMaximumNopSize)
	public int MaxNopSize => Has(.Fast7ByteNOP) ? 7 : (Has(.Fast15ByteNOP) ? 15 : (Has(.Fast11ByteNOP) ? 11 : 10));
	public static int GetMaxNopSize(StringView cpu, StringView features) => scope X86Subtarget(cpu, features).MaxNopSize;
	/// Whether 32-bit code can have the no-ops with an operand, which 64-bit code always can.
	public static bool HasLongNops(StringView cpu, StringView features) => scope X86Subtarget(cpu, features).HasNOPL;

	static Entry FindProcessor(StringView name, AnalysisManager analyses)
	{
		if (sProcessors.TryGetValue(name, let entry))
			return entry;
		if (analyses != null)
			analyses.ReportUnsupported(scope $"processor '{name}'");
		return default;
	}

	public bool Has(X86Feature feature) => TestBit(mFeatures, feature.Underlying);

	public bool UsesAVX512Registers => Has(.AVX512) && (!Has(.VLX) || (mPreferVectorWidth >= 512) || (mRequiredVectorWidth > 256));

	public bool PromotesFloatCalls => !mIs64Bit && IsWindows && !IsTargetCygMing;

	/// Whether the processor executes past a predicted branch.
	public bool IsOutOfOrder => mMicroOpBufferSize > 1;

	// The target triple. The code generator only takes ELF for x86-64.
	public bool IsOSWindows => IsWindows;
	public bool IsTargetWin64 => Is64Bit && IsWindows;
	public bool IsTargetWin32 => !Is64Bit && IsWindows;
	public bool IsTargetUEFI => mTriple.Contains("uefi");
	public bool IsTargetUEFI64 => Is64Bit && mTriple.Contains("uefi");
	public bool IsTargetDarwin => IsDarwin;
	public bool IsTargetMachO => IsDarwin;
	public bool IsTargetELF => IsWindows ? Triple(mTriple).IsOSBinFormatELF : (!IsDarwin && !mTriple.Contains("uefi"));
	public bool IsTargetCOFF => (IsWindows && Triple(mTriple).IsOSBinFormatCOFF) || mTriple.Contains("uefi");
	public bool IsTargetLinux => mTriple.Contains("linux");
	public bool IsTargetAndroid => mTriple.Contains("android");
	public bool IsTargetGlibc => Triple(mTriple).IsOSGlibc;
	public bool IsTargetMusl => Triple(mTriple).IsMusl;
	public bool IsTargetFuchsia => mTriple.Contains("fuchsia");
	public bool IsTargetPS => mTriple.Contains("-ps4") || mTriple.Contains("-ps5") || mTriple.Contains("-scei-");
	public bool IsTargetCygMing => IsWindows && Triple(mTriple).IsCygMing;
	public bool IsTargetWindowsItanium => mTriple.Contains("windows-itanium");
	public bool IsTargetWindowsCoreCLR => IsWindows && Triple(mTriple).IsWindowsCoreCLR;
	public bool IsTargetMCU => mTriple.Contains("iamcu");
	public bool IsTargetWindowsMSVC => Triple(mTriple).IsWindowsMSVC;
	/// 64-bit mode with 32-bit pointers.
	public bool IsTarget64BitILP32 => Is64Bit && IsX32;
	public bool IsTarget64BitLP64 => Is64Bit && !IsX32;
	public X86Width Width => !mIs64Bit ? .I386 : IsX32 ? .ILP32 : .LP64;

	// What follows from several features.
	public bool CanUseCMPXCHG8B => HasCX8;
	public bool CanUseCMPXCHG16B => HasCX16 && Is64Bit;
	public bool CanUseCMOV => HasCMOV || HasSSE1 || Is64Bit;
	public bool HasInt256 => HasAVX2;
	public bool HasAnyFMA => HasFMA || HasFMA4;
	public bool HasPrefetchW => HasPRFCHW;
	public bool HasSSEPrefetch => HasSSE1 || HasPRFCHW || HasPREFETCHI;
	public bool CanUseLAHFSAHF => HasLAHFSAHF64 || !Is64Bit;
	public bool UseIndirectThunkCalls => UseRetpolineIndirectCalls || UseLVIControlFlowIntegrity;
	public bool UseIndirectThunkBranches => UseRetpolineIndirectBranches || UseLVIControlFlowIntegrity;
	public int PreferVectorWidth => mPreferVectorWidth;
	public int RequiredVectorWidth => mRequiredVectorWidth;
	public bool CanExtendTo512DQ => HasAVX512 && (!HasVLX || (mPreferVectorWidth >= 512));
	public bool CanExtendTo512BW => HasBWI && CanExtendTo512DQ;
	public bool HasNoDomainDelay => NoDomainDelay;
	public bool HasNoDomainDelayMov => NoDomainDelay || NoDomainDelayMov;
	public bool HasNoDomainDelayBlend => NoDomainDelay || NoDomainDelayBlend;
	public bool HasNoDomainDelayShuffle => NoDomainDelay || NoDomainDelayShuffle;
	public bool UseAVX512Regs => UsesAVX512Registers;
	public bool UseLight256BitInstructions => (mPreferVectorWidth >= 256) || AllowLight256Bit;
	public bool UseBWIRegs => HasBWI && UseAVX512Regs;
	public bool HasBitScanPassThrough => Is64Bit;
	public bool HasCLFLUSH => HasSSE2 || Is64Bit;
	public bool HasMFence => HasSSE2 || Is64Bit;
	public bool AvoidMFence => Is64Bit;
	/// From the module flag override-stack-alignment, or 0.
	uint64 mStackAlignOverride;
	public uint64 StackAlignment => (mStackAlignOverride != 0) ? mStackAlignOverride : ((Is64Bit || IsDarwin || IsTargetLinux) ? 16 : 4);
	public int MaxInlineSizeThreshold => 128;

	public bool IsCallingConvWin64(uint32 convention)
	{
		switch (convention)
		{
		case CallingConv.cC, CallingConv.cFast, CallingConv.cTail: return IsTargetWin64 || IsTargetUEFI64;
		// swiftcc, swifttailcc, x86_stdcallcc, x86_fastcallcc, x86_thiscallcc, x86_vectorcallcc, intel_ocl_bicc
		case 16, 20, 64, 65, 70, 80, 77: return IsTargetWin64;
		case CallingConv.cWin64: return true;
		default: return false;
		}
	}

	bool IsWindows => mTriple.Contains("windows") || mTriple.Contains("win32") || mTriple.Contains("mingw") || mTriple.Contains("cygwin");
	bool IsDarwin => mTriple.Contains("darwin") || mTriple.Contains("macos") || mTriple.Contains("-ios");

	/// Whether an instruction can have the address of a global with an offset, a base register and an index register.
	/// Assumes the small code model and the default relocation model of the target.
	public bool IsLegalAddress(GlobalValue global, int offset, bool hasBase, int scale)
	{
		if ((offset < int32.MinValue) || (offset > int32.MaxValue))
			return false;
		if (global != null)
		{
			// Leaves room for objects at the end of the 2 GB of the code model.
			if (offset >= 16 * 1024 * 1024)
				return false;
			bool isLocal = global.mDSOLocal || global.ImpliesDSOLocal;
			if (IsWindows)
				isLocal |= (global.mDLLStorage != .Import) && (global.mLinkage != .ExternalWeak);
			else if (IsDarwin)
				isLocal |= !global.IsDeclaration && !global.mLinkage.IsWeakForLinker;
			// Otherwise the address has to be loaded first. 32-bit ELF leaves everything to the linker.
			if (!isLocal && (mIs64Bit || IsWindows || IsDarwin))
				return false;
			// Position independent: relative to the instruction pointer, with nothing else in the address.
			if (mIs64Bit && (IsWindows || IsDarwin) && ((offset != 0) || (scale > 1)))
				return false;
		}
		switch (scale)
		{
		case 0, 1, 2, 4, 8: return true;
		case 3, 5, 9: return !hasBase;
		default: return false;
		}
	}

	public bool IsLegalType(EVT type)
	{
		let hasSSE2 = Has(.SSE2);
		switch (type.SimpleOrInvalid)
		{
		case .i8, .i16, .i32: return true;
		case .i64: return mIs64Bit;
		default:
		}
		if (Has(.SoftFloat))
			return false;
		switch (type.SimpleOrInvalid)
		{
		case .f32: return Has(.SSE1) || Has(.X87);
		case .f64: return hasSSE2 || Has(.X87);
		case .f80: return Has(.X87);
		case .f128: return mIs64Bit && Has(.SSE1);
		case .v4f32: return Has(.SSE1);
		case .f16, .v2f64, .v16i8, .v8i16, .v8f16, .v4i32, .v2i64: return hasSSE2;
		case .v32i8, .v16i16, .v16f16, .v8i32, .v8f32, .v4i64, .v4f64: return Has(.AVX);
		case .v1i1, .v2i1, .v4i1, .v8i1, .v16i1: return Has(.AVX512);
		case .v32i1, .v64i1: return Has(.BWI);
		case .v16i32, .v16f32, .v8i64, .v8f64, .v32i16, .v32f16, .v64i8: return UsesAVX512Registers;
		case .v8bf16, .v16bf16: return Has(.AVXNECONVERT) || Has(.BF16);
		case .v32bf16: return Has(.BF16) && UsesAVX512Registers;
		default: return false;
		}
	}

	static bool IsPowerOf2(int value) => (value & (value - 1)) == 0;

	static int NextPowerOf2(int value)
	{
		int result = 1;
		while (result < value)
			result *= 2;
		return result;
	}

	/// The next step on the way to a legal type. The step doubles the number of values if it splits.
	EVT Legalize(EVT type, out bool splits)
	{
		splits = false;
		let element = type.Scalar;
		let bits = type.ScalarBits;
		let count = type.Count;
		if (!type.IsVector)
		{
			if (type.IsFloatingPoint)
			{
				switch (type.SimpleOrInvalid)
				{
				case .f16, .bf16: return .f32;
				case .f32, .f80: return .i32;
				case .f64: return .i64;
				case .ppcf128: return IsLegalType(.f64) ? .f64 : .i128;
				default: return .i128;
				}
			}
			if (bits <= (mIs64Bit ? 64 : 32))
				return (bits <= 8) ? .i8 : .Integer(NextPowerOf2(bits));
			if (!IsPowerOf2(bits))
				return .Integer(NextPowerOf2(bits));
			splits = true;
			return .Integer(bits / 2);
		}
		if (count == 1)
			return element;
		if (!IsPowerOf2(count))
			return .Vector(element, NextPowerOf2(count));
		// Neither masks without instructions for them nor small vectors of half are widened.
		let mustSplit = ((element == .i1) && (count >= 32) && (count <= 64) && Has(.AVX512) && !Has(.BWI)) ||
			((element == .f16) && (count <= 4) && !Has(.F16C));
		if (!mustSplit)
		{
			if (type.IsInteger && (bits < 64) && !((bits >= 8) && IsPowerOf2(bits)))
			{
				for (int wider = 8; wider <= 64; wider *= 2)
				{
					if ((wider > bits) && IsLegalType(.Vector(.Integer(wider), count)))
						return .Vector(.Integer(wider), count);
				}
			}
			for (int larger = count * 2; larger <= 64; larger *= 2)
			{
				if (IsLegalType(.Vector(element, larger)))
					return .Vector(element, larger);
			}
		}
		splits = true;
		return .Vector(element, count / 2);
	}

	/// The legal type that a type ends up as, and how many operations on it stand for one on the original type.
	public (int cost, EVT type) GetLegalizationCost(EVT type)
	{
		var type;
		int cost = 1;
		while (!IsLegalType(type))
		{
			type = Legalize(type, let splits);
			if (splits)
				cost *= 2;
		}
		return (cost, type);
	}
}
