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

namespace BeefLLVM.Target;

/// The features that the port looks at so far. The order is that of cNames.
enum X86Feature
{
	SSE1, SSE2, SSE3, SSSE3, SSE41, SSE42, SSE4A, AVX, AVX2, AVX512, BWI, DQI, CDI, VLX, BITALG, VBMI, VBMI2, VPOPCNTDQ, FP16, BF16, GFNI, XOP, F16C, FMA, FMA4,
	BMI, LZCNT, POPCNT, MOVBE, CF, X87, X86_64, AVXNECONVERT, SoftFloat,
	// From here on they are about tuning.
	Prefer128Bit, Prefer256Bit, SLMArithCosts, GLMDivSqrtCosts, SlowPMULLD, SlowPMADDWD, FastMOVBE
}

/// What the processor that a function is compiled for can do, from the target triple and the attributes of the function.
class X86Subtarget
{
	const String[41] cNames = .(
		"sse", "sse2", "sse3", "ssse3", "sse4.1", "sse4.2", "sse4a", "avx", "avx2", "avx512f", "avx512bw", "avx512dq", "avx512cd", "avx512vl", "avx512bitalg",
		"avx512vbmi", "avx512vbmi2", "avx512vpopcntdq", "avx512fp16", "avx512bf16", "gfni", "xop", "f16c", "fma", "fma4",
		"bmi", "lzcnt", "popcnt", "movbe", "cf", "x87", "64bit", "avxneconvert", "soft-float",
		"prefer-128-bit", "prefer-256-bit", "use-slm-arith-costs", "use-glm-div-sqrt-costs", "slow-pmulld", "slow-pmaddwd", "fast-movbe");

	/// Features that come with others. Those not in cNames matter only for what they imply.
	const (String, String)[?] cImplied = .(
		("sse2", "sse"), ("sse3", "sse2"), ("ssse3", "sse3"), ("sse4.1", "ssse3"), ("sse4.2", "sse4.1"), ("sse4a", "sse3"), ("avx", "sse4.2"),
		("avx2", "avx"), ("avx512f", "avx2 fma f16c"), ("avx512bw", "avx512f"), ("avx512dq", "avx512f"), ("avx512cd", "avx512f"), ("avx512vl", "avx512f"),
		("avx512bitalg", "avx512bw"), ("avx512vbmi", "avx512bw"), ("avx512vbmi2", "avx512bw"), ("avx512vpopcntdq", "avx512f"), ("avx512fp16", "avx512bw"),
		("avx512bf16", "avx512bw"), ("gfni", "sse2"), ("xop", "fma4"), ("f16c", "avx"), ("avxneconvert", "avx2"), ("aes", "sse2"),
		("avx10.1", "avx512dq avx512cd avx512vl avx512bitalg avx512vbmi avx512vbmi2 avx512vpopcntdq avx512fp16 avx512bf16"),
		("avx10.1-512", "avx10.1"), ("avx10.2", "avx10.1"), ("avx10.2-512", "avx10.1"), ("avxifma", "avx2"), ("avxvnni", "avx2"), ("avxvnniint16", "avx2"),
		("avxvnniint8", "avx2"), ("fma", "avx"), ("fma4", "avx sse4a"), ("avx512ifma", "avx512f"), ("kl", "sse2"), ("pclmul", "sse2"), ("sha", "sse2"),
		("sha512", "avx2"), ("sm3", "avx"), ("sm4", "avx2"), ("vaes", "avx2"), ("avx512vnni", "avx512f"), ("avx512vp2intersect", "avx512f"),
		("vpclmulqdq", "avx"), ("widekl", "sse2"));

	/// Names of processors and their features, without those that others imply.
	const (String, String)[?] cProcessors = .(
		("generic",
			"x87 64bit"),
		("i386 i486 i586 pentium pentium-mmx pentium_mmx i686 pentiumpro pentium_pro pentium2 pentium_ii k6 k6-2 k6-3 athlon athlon-tbird geode winchip-c6 winchip2 c3",
			"x87"),
		("pentium3 pentium3m pentium_iii_no_xmm_regs pentium_iii athlon-4 athlon-xp athlon-mp c3-2",
			"sse x87"),
		("pentium_m pentium-m pentium4 pentium4m pentium_4",
			"sse2 x87"),
		("lakemont",
			""),
		("yonah prescott pentium_4_sse3",
			"sse3 x87"),
		("nocona k8-sse3 opteron-sse3 athlon64-sse3",
			"sse3 x87 64bit"),
		("core2 core_2_duo_ssse3",
			"ssse3 x87 64bit"),
		("penryn core_2_duo_sse4_1",
			"sse4.1 x87 64bit"),
		("bonnell atom",
			"ssse3 movbe x87 64bit"),
		("silvermont slm atom_sse4_2 atom_sse4_2_movbe",
			"sse4.2 popcnt movbe x87 64bit use-slm-arith-costs slow-pmulld fast-movbe"),
		("goldmont goldmont_plus goldmont-plus",
			"sse4.2 popcnt movbe x87 64bit use-glm-div-sqrt-costs fast-movbe"),
		("tremont",
			"sse4.2 gfni popcnt movbe x87 64bit use-glm-div-sqrt-costs fast-movbe"),
		("nehalem corei7 core_i7_sse4_2 westmere core_aes_pclmulqdq x86-64-v2",
			"sse4.2 popcnt x87 64bit"),
		("sandybridge corei7-avx core_2nd_gen_avx",
			"avx popcnt x87 64bit"),
		("ivybridge core-avx-i core_3rd_gen_avx",
			"f16c popcnt x87 64bit"),
		("haswell core-avx2 core_4th_gen_avx core_4th_gen_avx_tsx broadwell core_5th_gen_avx core_5th_gen_avx_tsx skylake x86-64-v3",
			"avx2 f16c fma bmi lzcnt popcnt movbe x87 64bit"),
		("knl mic_avx512",
			"avx512cd bmi lzcnt popcnt movbe x87 64bit slow-pmaddwd fast-movbe"),
		("knm",
			"avx512cd avx512vpopcntdq bmi lzcnt popcnt movbe x87 64bit slow-pmaddwd fast-movbe"),
		("skylake-avx512 skx skylake_avx512 cascadelake x86-64-v4",
			"avx512bw avx512dq avx512cd avx512vl bmi lzcnt popcnt movbe x87 64bit prefer-256-bit"),
		("cooperlake",
			"avx512dq avx512cd avx512vl avx512bf16 bmi lzcnt popcnt movbe x87 64bit prefer-256-bit"),
		("cannonlake",
			"avx512dq avx512cd avx512vl avx512vbmi bmi lzcnt popcnt movbe x87 64bit prefer-256-bit"),
		("icelake-client icelake_client rocketlake icelake-server icelake_server tigerlake",
			"avx512dq avx512cd avx512vl avx512bitalg avx512vbmi avx512vbmi2 avx512vpopcntdq gfni bmi lzcnt popcnt movbe x87 64bit prefer-256-bit"),
		("sapphirerapids emeraldrapids graniterapids graniterapids-d graniterapids_d",
			"avx512dq avx512cd avx512vl avx512bitalg avx512vbmi avx512vbmi2 avx512vpopcntdq avx512fp16 avx512bf16 gfni bmi lzcnt popcnt movbe x87 64bit prefer-256-bit"),
		("alderlake gracemont raptorlake meteorlake",
			"avx2 gfni f16c fma bmi lzcnt popcnt movbe x87 64bit"),
		("sierraforest grandridge arrowlake arrowlake-s arrowlake_s lunarlake pantherlake wildcatlake clearwaterforest",
			"gfni f16c fma bmi lzcnt popcnt movbe x87 64bit avxneconvert"),
		("novalake",
			"avx512dq avx512cd avx512vl avx512bitalg avx512vbmi avx512vbmi2 avx512vpopcntdq avx512fp16 avx512bf16 gfni bmi lzcnt popcnt movbe x87 64bit avxneconvert"),
		("diamondrapids",
			"avx512dq avx512cd avx512vl avx512bitalg avx512vbmi avx512vbmi2 avx512vpopcntdq avx512fp16 avx512bf16 gfni bmi lzcnt popcnt movbe x87 64bit prefer-256-bit avxneconvert"),
		("k8 opteron athlon64 athlon-fx x86-64",
			"sse2 x87 64bit"),
		("amdfam10 barcelona",
			"sse4a lzcnt popcnt x87 64bit"),
		("btver1",
			"ssse3 sse4a lzcnt popcnt x87 64bit"),
		("btver2",
			"sse4a f16c bmi lzcnt popcnt movbe x87 64bit fast-movbe"),
		("bdver1",
			"xop lzcnt popcnt x87 64bit"),
		("bdver2 bdver3",
			"xop f16c fma bmi lzcnt popcnt x87 64bit fast-movbe"),
		("bdver4",
			"avx2 xop f16c fma bmi lzcnt popcnt movbe x87 64bit fast-movbe"),
		("znver1 znver2 znver3",
			"sse4a avx2 f16c fma bmi lzcnt popcnt movbe x87 64bit fast-movbe"),
		("znver4 znver5",
			"sse4a avx512dq avx512cd avx512vl avx512bitalg avx512vbmi avx512vbmi2 avx512vpopcntdq avx512bf16 gfni bmi lzcnt popcnt movbe x87 64bit fast-movbe"));

	uint64 mFeatures;
	/// The processor to optimize for.
	public readonly StringView mTuneCPU;
	StringView mTriple;
	public readonly bool mIs64Bit;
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

	public this(IRFunction func, AnalysisManager analyses)
	{
		mTriple = func.mModule.mTargetTriple;
		mIs64Bit = IsArch64(Arch(mTriple));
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
		const uint64 cTuning = ~((1UL << X86Feature.Prefer128Bit.Underlying) - 1);
		mFeatures = (ProcessorFeatures(cpu, analyses) & ~cTuning) | (ProcessorFeatures(tune, analyses) & cTuning);
		if (mIs64Bit)
			mFeatures |= WithImplied("sse2");
		if (Attribute("use-soft-float") == "true")
			mFeatures |= WithImplied("soft-float");
		for (var item in Attribute("target-features").Split(','))
		{
			if (item.StartsWith('+'))
				mFeatures |= WithImplied(item.Substring(1));
			else if (item.StartsWith('-'))
			{
				// Takes along everything that needs the feature.
				let gone = item.Substring(1);
				let index = cNames.IndexOf(scope String(gone));
				if (index < 0)
					continue;
				for (int i < cNames.Count)
				{
					if ((WithImplied(cNames[i]) & (1UL << index)) != 0)
						mFeatures &= ~(1UL << i);
				}
			}
		}
		if (!mIs64Bit)
			mFeatures &= ~(1UL << X86Feature.CF.Underlying);

		if (int.Parse(Attribute("prefer-vector-width")) case .Ok(let width))
			mPreferVectorWidth = width;
		if ((mPreferVectorWidth == 0) || Attribute("prefer-vector-width").IsEmpty)
			mPreferVectorWidth = Has(.Prefer128Bit) ? 128 : Has(.Prefer256Bit) ? 256 : int32.MaxValue;
		if (int.Parse(Attribute("min-legal-vector-width")) case .Ok(let required))
			mRequiredVectorWidth = required;
	}

	static uint64 WithImplied(StringView feature)
	{
		uint64 result = 0;
		for (int i < cNames.Count)
		{
			if (cNames[i] == feature)
				result |= 1UL << i;
		}
		for (let (name, implied) in cImplied)
		{
			if (name == feature)
			{
				for (let other in implied.Split(' '))
					result |= WithImplied(other);
			}
		}
		return result;
	}

	static uint64 ProcessorFeatures(StringView cpu, AnalysisManager analyses)
	{
		for (let (names, features) in cProcessors)
		{
			for (let name in names.Split(' '))
			{
				if (name != cpu)
					continue;
				uint64 result = 0;
				for (let feature in features.Split(' '))
					result |= WithImplied(feature);
				return result;
			}
		}
		analyses.ReportUnsupported(scope $"processor '{cpu}'");
		return 0;
	}

	public bool Has(X86Feature feature) => (mFeatures & (1UL << feature.Underlying)) != 0;

	public bool UsesAVX512Registers => Has(.AVX512) && (!Has(.VLX) || (mPreferVectorWidth >= 512) || (mRequiredVectorWidth > 256));

	public bool PromotesFloatCalls => !mIs64Bit && IsWindows && !mTriple.Contains("gnu") && !mTriple.Contains("mingw") && !mTriple.Contains("cygwin");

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
