// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/TargetLibraryInfo.cpp and llvm/include/llvm/Analysis/TargetLibraryInfo.h (without vector libraries)
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.TargetParser;

namespace BeefLLVM.Analysis;

/// Which functions are those of the C and C++ libraries, and whether the target has them.
class TargetLibraryInfo : IAnalysis<TargetLibraryInfo>
{
	/// Parameter types of library functions. Same is the type of the parameter before.
	enum ArgType : uint8
	{
		Special, Void, Bool, Int16, Int32, Int, IntPlus, Long, IntX, Int64, LLong, SizeT, SSizeT, Flt, Dbl, LDbl, Floating, Ptr, Struct, Ellip, Same
	}

	class Table
	{
		public List<StringView> mNames = new .() ~ delete _;
		public Dictionary<StringView, LibFunc> mFuncs = new .() ~ delete _;
		public List<ArgType> mTypes = new .() ~ delete _;
		/// Where the types of a function start; the return type comes first.
		public List<int32> mStarts = new .() ~ delete _;
	}

	const String cData = Compiler.ReadText("data/libfuncs.txt");

	static Table sTable ~ delete _;
	static Table Functions
	{
		get
		{
			if (sTable != null)
				return sTable;
			let table = new Table();
			for (let line in cData.Split('\n', .RemoveEmptyEntries))
			{
				table.mStarts.Add((.)table.mTypes.Count);
				for (let word in line.Split(' '))
				{
					if (@word.MatchIndex == 0)
					{
						table.mFuncs[word] = (.)table.mNames.Count;
						table.mNames.Add(word);
					}
					else
						table.mTypes.Add((word == "-") ? .Special : Enum.Parse<ArgType>(word).Value);
				}
			}
			table.mStarts.Add((.)table.mTypes.Count);
			sTable = table;
			return table;
		}
	}

	bool[] mAvailable ~ delete _;
	/// Those that attributes of the function rule out.
	bool[] mOverridden ~ delete _;
	/// Names that differ from the usual ones.
	Dictionary<LibFunc, StringView> mCustomNames = new .() ~ delete _;
	Triple mTriple;
	int mSizeOfInt;

	public this(IRFunction func)
	{
		mTriple = .(func.mModule.mTargetTriple);
		mAvailable = new .[Functions.mNames.Count];
		for (var available in ref mAvailable)
			available = true;
		mOverridden = new .[Functions.mNames.Count];
		mSizeOfInt = ((mTriple.mArch == "avr") || (mTriple.mArch == "msp430")) ? 16 : 32;
		Initialize(mTriple);
		SetNoBuiltins(func);
	}

	public static TargetLibraryInfo Run(IRFunction func, AnalysisManager analyses) => new TargetLibraryInfo(func)..ReadVectorLibrary(analyses);
	public static bool DependsOnlyOnCFG => true;
	public static bool IsStateless => true;

	void SetNoBuiltins(IRFunction func)
	{
		let attributes = func.mAttributes.mFn;
		if (attributes == null)
			return;
		if (attributes.Get("no-builtins") != null)
		{
			DisableAll();
			for (var overridden in ref mOverridden)
				overridden = true;
			return;
		}
		// Single functions have an attribute no-builtin-<name>.
		for (let attr in attributes.mAttrs)
		{
			if ((attr.mKey == null) || !attr.mKey.StartsWith("no-builtin-"))
				continue;
			if (GetLibFunc(attr.mKey.Substring("no-builtin-".Length), let known))
			{
				mAvailable[(int)known] = false;
				mOverridden[(int)known] = true;
			}
		}
	}

	/// The attributes of the callee rule out no more functions than those of this one.
	public bool AreInlineCompatible(TargetLibraryInfo callee)
	{
		for (int i < mOverridden.Count)
		{
			if (callee.mOverridden[i] && !mOverridden[i])
				return false;
		}
		return true;
	}

	void Disable(params Span<LibFunc> funcs)
	{
		for (let func in funcs)
			mAvailable[(int)func] = false;
	}

	void Enable(params Span<LibFunc> funcs)
	{
		for (let func in funcs)
		{
			mAvailable[(int)func] = true;
			mCustomNames.Remove(func);
		}
	}

	void Rename(LibFunc func, StringView name)
	{
		mAvailable[(int)func] = true;
		mCustomNames[func] = name;
	}

	void DisableAll()
	{
		for (var available in ref mAvailable)
			available = false;
	}

	public bool Has(LibFunc func) => mAvailable[(int)func];

	/// The name to call the function by, or an empty one when there is no such function.
	public StringView GetName(LibFunc func)
	{
		if (!Has(func))
			return default;
		return mCustomNames.TryGetValue(func, let name) ? name : Functions.mNames[(int)func];
	}

	/// The size of a C int in bits.
	public int IntSize => mSizeOfInt;
	public int GetSizeTSize(Module module) => module.mDataLayout.IndexBits(0);
	/// Bits of wchar_t in units of bytes, or 0 when unknown.
	public int GetWCharSize(Module module)
	{
		if (let size = module.GetModuleFlag("wchar_size") as ConstantInt)
			return (int)size.ZExtValue;
		return 0;
	}

	/// Which function a name stands for, whether it is available or not.
	public static bool GetLibFunc(StringView name, out LibFunc func)
	{
		func = default;
		// \01 keeps the assembler name as it is.
		let plain = name.StartsWith('\x01') ? name.Substring(1) : name;
		return !plain.IsEmpty && Functions.mFuncs.TryGetValue(plain, out func);
	}

	/// The function has the name and type of a library function.
	public bool GetLibFunc(IRFunction func, out LibFunc known)
	{
		known = default;
		if ((func == null) || (func.mIntrinsic != null))
			return false;
		return GetLibFunc(func.Name, out known) && IsValidPrototype(func.mValueType, known, func.mModule);
	}

	/// The call goes to a library function and may be treated as such.
	public bool GetLibFunc(CallBase call, out LibFunc known)
	{
		known = default;
		return !call.IsNoBuiltin && GetLibFunc(call.CalledFunction, out known);
	}

	/// The function that stands for a frem instruction.
	public bool GetLibFunc(Opcode opcode, IRType type, out LibFunc known)
	{
		known = (type.mKind == .Double) ? .Fmod : .Fmodf;
		return (opcode == .FRem) && ((type.mKind == .Double) || (type.mKind == .Float));
	}

	static bool MatchType(ArgType wanted, IRType type, int intBits, int sizeBits)
	{
		switch (wanted)
		{
		case .Void: return type.IsVoid;
		case .Bool: return type.IsIntegerOf(8);
		case .Int16: return type.IsIntegerOf(16);
		case .Int32: return type.IsIntegerOf(32);
		case .Int: return type.IsIntegerOf(intBits);
		case .IntPlus, .Long: return type.IsInteger && (type.BitWidth >= intBits);
		case .IntX: return type.IsInteger;
		case .Int64, .LLong: return type.IsIntegerOf(64);
		case .SizeT, .SSizeT: return type.IsIntegerOf(sizeBits);
		case .Flt: return type.mKind == .Float;
		case .Dbl: return type.mKind == .Double;
		case .LDbl, .Floating: return type.IsFloatingPoint;
		case .Ptr: return type.IsPointer;
		case .Struct: return type.IsStruct;
		case .Special, .Ellip, .Same: Runtime.FatalError("Invalid type");
		}
	}

	/// The type of a function agrees with that of the library function.
	public bool IsValidPrototype(IRType type, LibFunc func, Module module)
	{
		let result = type.ReturnType;
		let sizeBits = GetSizeTSize(module);
		switch (func)
		{
		case .Cabs, .Cabsf, .Cabsl:
			// Complex numbers are passed as an array or as two numbers.
			if (!result.IsFloatingPoint || (type.NumParams == 0))
				return false;
			if (type.NumParams == 1)
				return type.GetParam(0).IsArray && (type.GetParam(0).NumElements == 2) && (type.GetParam(0).ElementType == result);
			return (type.NumParams == 2) && (type.GetParam(0) == result) && (type.GetParam(1) == result);
		case .SincospiStret, .SincospifStret:
			if (type.NumParams != 1)
				return false;
			if (result.IsStruct)
				return (result.mContained.Count == 2) && (result.mContained[0] == type.GetParam(0)) && (result.mContained[1] == type.GetParam(0));
			return result.IsFixedVector && (result.NumElements == 2) && (result.ElementType == type.GetParam(0));
		case .SizeReturningNew, .SizeReturningNewHotCold, .SizeReturningNewAligned, .SizeReturningNewAlignedHotCold:
			let isAligned = (func == .SizeReturningNewAligned) || (func == .SizeReturningNewAlignedHotCold);
			let isHotCold = (func == .SizeReturningNewHotCold) || (func == .SizeReturningNewAlignedHotCold);
			if (type.NumParams != 1 + (isAligned ? 1 : 0) + (isHotCold ? 1 : 0))
				return false;
			if (!type.GetParam(0).IsIntegerOf(sizeBits) || (isAligned && !type.GetParam(1).IsIntegerOf(sizeBits)) || (isHotCold && !type.GetParam(type.NumParams - 1).IsIntegerOf(8)))
				return false;
			return result.IsStruct && (result.mContained.Count == 2) && result.mContained[0].IsPointer && result.mContained[1].IsIntegerOf(sizeBits);
		default:
		}

		let table = Functions;
		let start = table.mStarts[(int)func];
		let count = table.mStarts[(int)func + 1] - start;
		IRType last = result;
		for (int i < count)
		{
			let wanted = table.mTypes[start + i];
			if (wanted == .Ellip)
				return type.mVarArg;
			if (i > type.NumParams)
				return false;
			let actual = (i == 0) ? result : type.GetParam(i - 1);
			if (wanted == .Same)
			{
				if (actual != last)
					return false;
			}
			else
			{
				if (!MatchType(wanted, actual, mSizeOfInt, sizeBits))
					return false;
				last = actual;
			}
		}
		return (count == type.NumParams + 1) && !type.mVarArg;
	}

	/// The attribute that int parameters need, or none.
	public AttrKind? GetExtAttrForI32Param(bool isSigned = true)
	{
		if (ExtendsInts)
			return isSigned ? .SExt : .ZExt;
		if (mTriple.IsLoongArch || mTriple.IsMIPS || mTriple.IsRISCV64)
			return .SExt;
		return null;
	}

	public AttrKind? GetExtAttrForI32Return(bool isSigned = true)
	{
		if (ExtendsInts)
			return isSigned ? .SExt : .ZExt;
		if (mTriple.IsLoongArch || mTriple.IsRISCV64)
			return .SExt;
		return null;
	}

	bool ExtendsInts => mTriple.IsPPC64 || (mTriple.mArch == "sparcv9") || (mTriple.mArch == "sparc64") || mTriple.mArch.StartsWith("s390x") || mTriple.mArch.StartsWith("systemz");

	/// The calling convention is the one of C for a function of this type.
	public static bool IsCallingConvCCompatible(uint32 convention, Triple triple, IRType type)
	{
		switch (convention)
		{
		case CallingConv.cC: return true;
		case 66, 67, 68:
			// The APCS and AAPCS conventions of ARM. iOS diverges from the standard in some cases.
			if (triple.IsIOS || !(type.ReturnType.IsPointer || type.ReturnType.IsInteger || type.ReturnType.IsVoid))
				return false;
			for (int i < type.NumParams)
			{
				if (!type.GetParam(i).IsPointer && !type.GetParam(i).IsInteger)
					return false;
			}
			return true;
		default: return false;
		}
	}

	public static bool IsCallingConvCCompatible(CallBase call) =>
		IsCallingConvCCompatible(call.mCallingConv, .(call.Module.mTargetTriple), call.mFunctionType);

	/// Only Darwin has the variants of sincospi that return a struct.
	static bool HasSinCosPiStret(Triple triple) => triple.IsDarwin && !triple.IsX86_32 && !(triple.IsMacOSX && triple.IsMacOSXVersionLT(10, 9))
		&& !(triple.IsIOS && triple.IsOSVersionLT(7, 0));

	/// POSIX dropped bcmp in 2001, but some libraries still have it.
	static bool HasBcmp(Triple triple) => triple.IsLinux ? (triple.IsGNUEnvironment || triple.IsMusl) : (triple.IsFreeBSD || triple.IsSolaris);

	/// Starts from a state where every function is available. Without a triple, the result is a sane set of defaults.
	void Initialize(Triple triple)
	{
		// Set IO unlocked variants as unavailable
		// Set them as available per system below
		Disable(.GetcUnlocked, .GetcharUnlocked, .PutcUnlocked, .PutcharUnlocked, .FputcUnlocked, .FgetcUnlocked, .FreadUnlocked, .FwriteUnlocked,
			.FputsUnlocked, .FgetsUnlocked);
		// There is really no runtime library on AMDGPU, apart from
		// __kmpc_alloc/free_shared.
		if (triple.IsAMDGPU)
		{
			DisableAll();
			Enable(.KmpcAllocShared, .KmpcFreeShared);
			return;
		}

		// DXIL does not support libcalls, and disabling them here prevents a number
		// of passes from introducing libcalls into DXIL which would otherwise
		// complicate lowering/legalization
		if (triple.IsDXIL)
		{
			DisableAll();
			return;
		}

		// memset_pattern{4,8,16} is only available on iOS 3.0 and Mac OS X 10.5 and
		// later. All versions of watchOS support it.
		if (triple.IsMacOSX)
		{
			// available IO unlocked variants on Mac OS X
			Enable(.GetcUnlocked, .GetcharUnlocked, .PutcUnlocked, .PutcharUnlocked);
			Disable(.Memrchr);
			if (triple.IsMacOSXVersionLT(10, 5))
			{
				Disable(.MemsetPattern4, .MemsetPattern8, .MemsetPattern16);
			}
		}
		else if (triple.IsIOS)
		{
			if (triple.IsOSVersionLT(3, 0))
			{
				Disable(.MemsetPattern4, .MemsetPattern8, .MemsetPattern16);
			}
		}
		else if (!triple.IsWatchOS)
		{
			Disable(.MemsetPattern4, .MemsetPattern8, .MemsetPattern16);
		}

		if (!HasSinCosPiStret(triple))
		{
			Disable(.Sinpi, .Sinpif, .Cospi, .Cospif, .SincospiStret, .SincospifStret);
		}

		if (!HasBcmp(triple))
			Disable(.Bcmp);
		if (triple.IsMacOSX && triple.IsX86_32 &&
				!triple.IsMacOSXVersionLT(10, 7))
				{
			// x86-32 OSX has a scheme where fwrite and fputs (and some other functions
			// we don't care about) have two versions; on recent OSX, the one we want
			// has a $UNIX2003 suffix. The two implementations are identical except
			// for the return value in some edge cases.  However, we don't want to
			// generate code that depends on the old symbols.
			Rename(.Fwrite, "fwrite$UNIX2003");
			Rename(.Fputs, "fputs$UNIX2003");
		}

		// iprintf and friends are only available on XCore, TCE, and Emscripten.
		if ((triple.mArch != "xcore") && (triple.mArch != "tce") &&
				!triple.IsEmscripten)
				{
			Disable(.Iprintf, .Siprintf, .Fiprintf);
		}

		// __small_printf and friends are only available on Emscripten.
		if (!triple.IsEmscripten)
		{
			Disable(.SmallPrintf, .SmallSprintf, .SmallFprintf);
		}

		if (triple.IsWindows && !triple.IsCygMing)
		{
			// XXX: The earliest documentation available at the moment is for VS2015/VC19:
			// https://docs.microsoft.com/en-us/cpp/c-runtime-library/floating-point-support?view=vs-2015
			// XXX: In order to use an MSVCRT older than VC19,
			// the specific library version must be explicit in the target triple,
			// e.g., x86_64-pc-windows-msvc18.
			let hasPartialC99 = !triple.IsWindowsMSVC || (triple.EnvironmentVersion == 0) || (triple.EnvironmentVersion >= 19);

			// Latest targets support C89 math functions, in part.
			let isARM = triple.IsAArch64 || triple.IsARM;
			let hasPartialFloat = isARM || triple.IsX86_64;

			// Win32 does not support float C89 math functions, in general.
			if (!hasPartialFloat)
			{
				Disable(.Acosf, .Asinf, .Atan2f, .Atanf, .Ceilf, .Cosf, .Coshf, .Expf, .Floorf, .Fmodf, .Hypotf, .Log10f, .Logf, .Modff, .Powf,
					.Remainderf, .Remquof, .Fdimf, .Sinf, .Sinhf, .Sqrtf, .Tanf, .Tanhf);
			}
			if (!isARM)
				Disable(.Fabsf);
			Disable(.Frexpf, .Ldexpf);
			// Win32 does not support long double C89 math functions.
			Disable(.Acosl, .Asinl, .Atan2l, .Atanl, .Ceill, .Cosl, .Coshl, .Expl, .Fabsl, .Floorl, .Fmodl, .Frexpl, .Hypotl, .Ldexpl, .Log10l,
				.Logl, .Modfl, .Powl, .Remainderl, .Remquol, .Fdiml, .Sinl, .Sinhl, .Sqrtl, .Tanl, .Tanhl);
			// Win32 does not fully support C99 math functions.
			if (!hasPartialC99)
			{
				Disable(.Acosh, .Acoshf, .Asinh, .Asinhf, .Atanh, .Atanhf);
				Rename(.Cabs, "_cabs");
				Disable(.Cabsf, .Cbrt, .Cbrtf);
				Rename(.Copysign, "_copysign");
				Rename(.Copysignf, "_copysignf");
				Disable(.Exp2, .Exp2f, .Expm1, .Expm1f, .Fmax, .Fmaxf, .Fmin, .Fminf, .Log1p, .Log1pf, .Log2, .Log2f);
				Rename(.Logb, "_logb");
				Disable(.Ilogb, .Ilogbf);
				if (hasPartialFloat)
					Rename(.Logbf, "_logbf");
				else
					Disable(.Logbf);
				Disable(.Nextafter, .Nextafterf, .Nexttoward, .Nexttowardf, .Rint, .Rintf, .Round, .Roundf, .Scalbln, .Scalblnf, .Scalblnl,
					.Scalbn, .Scalbnf, .Scalbnl, .Trunc, .Truncf);
			}

			// Win32 does not support long double C99 math functions.
			Disable(.Acoshl, .Asinhl, .Atanhl, .Cabsl, .Cbrtl, .Copysignl, .Exp2l, .Expm1l, .Fmaxl, .Fminl, .Log1pl, .Log2l, .Logbl, .Ilogbl,
				.Nearbyintl, .Nextafterl, .Nexttowardl, .Rintl, .Roundl, .Scalblnl, .Scalbnl, .Truncl);
			// Win32 does not support these functions, but
			// they are generally available on POSIX-compliant systems.
			Disable(.Access, .Chmod, .Closedir, .Fdopen, .Fileno, .Fseeko, .Fstat, .Ftello, .Gettimeofday, .Memccpy, .Mkdir, .Open, .Opendir,
				.Pclose, .Popen, .Read, .Rmdir, .Stat, .Strcasecmp, .Strncasecmp, .Unlink, .Utime, .Write);
		}

		if (triple.IsWindows && !triple.IsCygwin)
		{
			// These functions aren't available in either MSVC or MinGW environments.
			Disable(.Bcmp, .Bcopy, .Bzero, .Chown, .Ctermid, .Ffs, .Flockfile, .Fstatvfs, .Ftrylockfile, .Funlockfile, .Getitimer, .GetloginR,
				.Getpwnam, .Htonl, .Htons, .Lchown, .Lstat, .Memrchr, .Ntohl, .Ntohs, .Pread, .Pwrite, .Readlink, .Realpath, .Setitimer, .Statvfs,
				.Stpcpy, .Stpncpy, .Times, .Uname, .Unsetenv, .Utimes);
			// MinGW does have ldexpf, but it is a plain wrapper over regular ldexp.
			// Therefore it's not beneficial to transform code to use it, i.e.
			// just pretend that the function is not available.
			Disable(.Ldexpf);
		}

		// Pick just one set of new/delete variants.
		if (triple.IsMSVCRT)
		{
			// MSVC, doesn't have the Itanium new/delete.
			Disable(.ZdaPv, .ZdaPvRKSt9nothrowT, .ZdaPvSt11alignValT, .ZdaPvSt11alignValTRKSt9nothrowT, .ZdaPvj, .ZdaPvjSt11alignValT, .ZdaPvm,
				.ZdaPvmSt11alignValT, .ZdlPv, .ZdlPvRKSt9nothrowT, .ZdlPvSt11alignValT, .ZdlPvSt11alignValTRKSt9nothrowT, .ZdlPvj,
				.ZdlPvjSt11alignValT, .ZdlPvm, .ZdlPvmSt11alignValT, .Znaj, .ZnajRKSt9nothrowT, .ZnajSt11alignValT,
				.ZnajSt11alignValTRKSt9nothrowT, .Znam, .ZnamRKSt9nothrowT, .ZnamRKSt9nothrowT12HotColdT, .ZnamSt11alignValT,
				.ZnamSt11alignValTRKSt9nothrowT, .Znwj, .ZnwjRKSt9nothrowT, .ZnwjSt11alignValT, .ZnwjSt11alignValTRKSt9nothrowT, .Znwm,
				.ZnwmRKSt9nothrowT, .ZnwmRKSt9nothrowT12HotColdT, .ZnwmSt11alignValT, .ZnwmSt11alignValTRKSt9nothrowT, .Znwm12HotColdT,
				.ZnwmSt11alignValT12HotColdT, .ZnwmSt11alignValTRKSt9nothrowT12HotColdT, .Znam12HotColdT, .ZnamSt11alignValT12HotColdT,
				.ZnamSt11alignValTRKSt9nothrowT12HotColdT, .SizeReturningNew, .SizeReturningNewHotCold, .SizeReturningNewAligned,
				.SizeReturningNewAlignedHotCold);
		}
		else
		{
			// Not MSVC, assume it's Itanium.
			Disable(.MsvcNewInt, .MsvcNewIntNothrow, .MsvcNewLonglong, .MsvcNewLonglongNothrow, .MsvcDeletePtr32, .MsvcDeletePtr32Nothrow,
				.MsvcDeletePtr32Int, .MsvcDeletePtr64, .MsvcDeletePtr64Nothrow, .MsvcDeletePtr64Longlong, .MsvcNewArrayInt,
				.MsvcNewArrayIntNothrow, .MsvcNewArrayLonglong, .MsvcNewArrayLonglongNothrow, .MsvcDeleteArrayPtr32, .MsvcDeleteArrayPtr32Nothrow,
				.MsvcDeleteArrayPtr32Int, .MsvcDeleteArrayPtr64, .MsvcDeleteArrayPtr64Nothrow, .MsvcDeleteArrayPtr64Longlong);
		}

		if (triple.IsDarwin)
		{
			// The names are __exp10 and __exp10f there, since OS X 10.9 and iOS 7.0. exp10l is not available.
			Disable(.Exp10l);
			if (triple.IsMacOSX ? triple.IsMacOSXVersionLT(10, 9)
				: (!triple.IsWatchOS && (triple.IsOSVersionLT(7, 0) || (triple.IsOSVersionLT(9, 0) && triple.IsX86))))
				Disable(.Exp10, .Exp10f);
			else
			{
				Rename(.Exp10, "__exp10");
				Rename(.Exp10f, "__exp10f");
			}
		}
		else
		{
			// glibc has them, but they were very inaccurate before version 2.18.
			Disable(.Exp10, .Exp10f, .Exp10l);
		}

		if (!triple.IsDarwin && !triple.IsFreeBSD && !triple.IsLinux)
			Disable(.Ffsl, .Ffsll);

		// The following functions are available on at least FreeBSD:
		// http://svn.freebsd.org/base/head/lib/libc/string/fls.c
		// http://svn.freebsd.org/base/head/lib/libc/string/flsl.c
		// http://svn.freebsd.org/base/head/lib/libc/string/flsll.c
		if (!triple.IsFreeBSD)
		{
			Disable(.Fls, .Flsl, .Flsll);
		}

		// The following functions are only available on GNU/Linux (using glibc).
		// Linux variants without glibc (eg: bionic, musl) may have some subset.
		if (!triple.IsLinux || !triple.IsGNUEnvironment)
		{
			Disable(.DunderStrdup, .DunderStrtokR, .DunderIsoc99Scanf, .DunderIsoc99Sscanf, .UnderIOGetc, .UnderIOPutc);
			// But, Android and musl have memalign.
			if (!triple.IsAndroid && !triple.IsMusl)
				Disable(.Memalign);
			Disable(.Fopen64, .Fseeko64, .Fstat64, .Fstatvfs64, .Ftello64, .Lstat64, .Open64, .Stat64, .Statvfs64, .Tmpfile64);
			// Relaxed math functions are included in math-finite.h on Linux (GLIBC).
			// Note that math-finite.h is no longer supported by top-of-tree GLIBC,
			// so we keep these functions around just so that they're recognized by
			// the ConstantFolder.
			Disable(.AcosFinite, .AcosfFinite, .AcoslFinite, .AcoshFinite, .AcoshfFinite, .AcoshlFinite, .AsinFinite, .AsinfFinite, .AsinlFinite,
				.Atan2Finite, .Atan2fFinite, .Atan2lFinite, .AtanhFinite, .AtanhfFinite, .AtanhlFinite, .CoshFinite, .CoshfFinite, .CoshlFinite,
				.Exp10Finite, .Exp10fFinite, .Exp10lFinite, .Exp2Finite, .Exp2fFinite, .Exp2lFinite, .ExpFinite, .ExpfFinite, .ExplFinite,
				.Log10Finite, .Log10fFinite, .Log10lFinite, .Log2Finite, .Log2fFinite, .Log2lFinite, .LogFinite, .LogfFinite, .LoglFinite,
				.PowFinite, .PowfFinite, .PowlFinite, .SinhFinite, .SinhfFinite, .SinhlFinite, .SqrtFinite, .SqrtfFinite, .SqrtlFinite);
		}

		if ((triple.IsLinux && triple.IsGNUEnvironment) ||
				(triple.IsAndroid && !triple.IsAndroidVersionLT(28)))
				{
			// available IO unlocked variants on GNU/Linux and Android P or later
			Enable(.GetcUnlocked, .GetcharUnlocked, .PutcUnlocked, .PutcharUnlocked, .FputcUnlocked, .FgetcUnlocked, .FreadUnlocked,
				.FwriteUnlocked, .FputsUnlocked, .FgetsUnlocked);
		}

		if (triple.IsPS)
		{
			// PS4/PS5 do have memalign.
			Enable(.Memalign);
			// PS4/PS5 do not have new/delete with "unsigned int" size parameter;
			// they only have the "unsigned long" versions.
			Disable(.ZdaPvj, .ZdaPvjSt11alignValT, .ZdlPvj, .ZdlPvjSt11alignValT, .Znaj, .ZnajRKSt9nothrowT, .ZnajSt11alignValT,
				.ZnajSt11alignValTRKSt9nothrowT, .Znwj, .ZnwjRKSt9nothrowT, .ZnwjSt11alignValT, .ZnwjSt11alignValTRKSt9nothrowT);
			// None of the *_chk functions.
			Disable(.MemccpyChk, .MemcpyChk, .MemmoveChk, .MempcpyChk, .MemsetChk, .SnprintfChk, .SprintfChk, .StpcpyChk, .StpncpyChk, .StrcatChk,
				.StrcpyChk, .StrlcatChk, .StrlcpyChk, .StrlenChk, .StrncatChk, .StrncpyChk, .VsnprintfChk, .VsprintfChk);
			// Various Posix system functions.
			Disable(.Access, .Chmod, .Chown, .Closedir, .Ctermid, .Execl, .Execle, .Execlp, .Execv, .ExecvP, .Execve, .Execvp, .Execvpe, .Fork,
				.Fstat, .Fstatvfs, .Getenv, .Getitimer, .GetloginR, .Getpwnam, .Gettimeofday, .Lchown, .Lstat, .Mkdir, .Open, .Opendir, .Pclose,
				.Popen, .Pread, .Pvalloc, .Pwrite, .Read, .Readlink, .Realpath, .Rename, .Rmdir, .Setitimer, .Stat, .Statvfs, .System, .Times,
				.Tmpfile, .Unlink, .Uname, .Unsetenv, .Utime, .Utimes, .Valloc, .Write);
			// Miscellaneous other functions not provided.
			Disable(.AtomicLoad, .AtomicStore, .KmpcAllocShared, .KmpcFreeShared, .DunderStrndup, .Bcmp, .Bcopy, .Bzero, .Cabs, .Cabsf, .Cabsl,
				.Ffs, .Flockfile, .Fseeko, .Ftello, .Ftrylockfile, .Funlockfile, .Htonl, .Htons, .Isascii, .Memccpy, .Mempcpy, .Memrchr, .Ntohl,
				.Ntohs, .Reallocarray, .Reallocf, .Roundeven, .Roundevenf, .Roundevenl, .Stpcpy, .Stpncpy, .Strlcat, .Strlcpy, .Strndup, .Strnlen,
				.Toascii);
		}

		if (triple.IsFreeBSD)
		{
			Enable(.DunderStrtokR, .Memalign, .FputcUnlocked, .FputsUnlocked, .FreadUnlocked, .FwriteUnlocked, .GetcUnlocked, .GetcharUnlocked,
				.PutcUnlocked, .PutcharUnlocked);
			Disable(.KmpcAllocShared, .KmpcFreeShared, .DunderStrndup, .MemccpyChk, .StrlenChk, .FmaximumNum, .FmaximumNumf, .FmaximumNuml,
				.FminimumNum, .FminimumNumf, .FminimumNuml, .Roundeven, .Roundevenf, .Roundevenl);
		}

		// As currently implemented in clang, NVPTX code has no standard library to
		// speak of.  Headers provide a standard-ish library implementation, but many
		// of the signatures are wrong -- for example, many libm functions are not
		// extern "C".
		//
		// libdevice, an IR library provided by nvidia, is linked in by the front-end,
		// but only used functions are provided to llvm.  Moreover, most of the
		// functions in libdevice don't map precisely to standard library functions.
		//
		// FIXME: Having no standard library prevents e.g. many fastmath
		// optimizations, so this situation should be fixed.
		if (triple.IsNVPTX)
		{
			DisableAll();
			Enable(.NvvmReflect, .Malloc, .Free);
			// TODO: We could enable the following two according to [0] but we haven't
			//       done an evaluation wrt. the performance implications.
			// [0]
			// https://docs.nvidia.com/cuda/cuda-c-programming-guide/index.html#dynamic-global-memory-allocation-and-operations
			//
			//    TLI.setAvailable(llvm::LibFunc_memcpy);
			//    TLI.setAvailable(llvm::LibFunc_memset);

			Enable(.KmpcAllocShared, .KmpcFreeShared);
		}
		else
		{
			Disable(.NvvmReflect);
		}

		// These vec_malloc/free routines are only available on AIX.
		if (!triple.IsAIX)
		{
			Disable(.VecCalloc, .VecMalloc, .VecRealloc, .VecFree);
		}

		if (triple.IsAIX)
			Disable(.Memrchr);
	}
}
