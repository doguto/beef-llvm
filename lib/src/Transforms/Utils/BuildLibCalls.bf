// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/BuildLibCalls.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

/// Emits calls of library functions and infers attributes of their declarations.
static class BuildLibCalls
{
	/// Bits of the memory attribute: 2 for each of argument, inaccessible, errno, other and two kinds of target memory, of which the
	/// lower one is for reads.
	const uint64 cAllMemory = 0xFFF;

	static bool SetDoesNotAccessMemory(IRFunction f) => SetMemoryEffects(f, 0);

	static bool SetIsCold(IRFunction f)
	{
		if (f.HasFnAttribute(.Cold))
			return false;
		f.AddFnAttr(.Cold);
		return true;
	}

	static bool SetNoReturn(IRFunction f)
	{
		if (f.HasFnAttribute(.NoReturn))
			return false;
		f.AddFnAttr(.NoReturn);
		return true;
	}

	static bool SetMemoryEffects(IRFunction f, uint64 effects)
	{
		let old = f.mAttributes.mFn?.Get(.Memory)?.mInt ?? cAllMemory;
		if ((old & effects) == old)
			return false;
		f.AddFnAttr(.Memory, old & effects);
		return true;
	}

	static bool SetOnlyAccessesInaccessibleMemory(IRFunction f) => SetMemoryEffects(f, 0x00C);

	static bool SetOnlyReadsMemory(IRFunction f) => SetMemoryEffects(f, 0x555);

	static bool SetOnlyWritesMemory(IRFunction f) => SetMemoryEffects(f, 0xAAA);

	static bool SetOnlyAccessesArgMemory(IRFunction f) => SetMemoryEffects(f, 0x003);

	static bool SetOnlyAccessesInaccessibleMemOrArgMem(IRFunction f) => SetMemoryEffects(f, 0x00F);

	static bool SetOnlyWritesErrnoMemory(IRFunction f) => SetMemoryEffects(f, 0x020);

	static bool SetOnlyWritesArgMemOrErrnoMem(IRFunction f) => SetMemoryEffects(f, 0x022);

	static bool SetDoesNotThrow(IRFunction f)
	{
		if (f.HasFnAttribute(.NoUnwind))
			return false;
		f.AddFnAttr(.NoUnwind);
		return true;
	}

	static bool SetDoesNotCallback(IRFunction f)
	{
		if (f.HasFnAttribute(.NoCallback))
			return false;
		f.AddFnAttr(.NoCallback);
		return true;
	}

	static bool SetRetDoesNotAlias(IRFunction f)
	{
		if (f.HasRetAttribute(.NoAlias))
			return false;
		f.AddRetAttr(.NoAlias);
		return true;
	}

	static bool SetDoesNotCapture(IRFunction f, int argNo)
	{
		if (f.mAttributes.HasParam(argNo, .Captures))
			return false;
		f.AddParamAttr(argNo, .Captures);
		return true;
	}

	static bool SetDoesNotAlias(IRFunction f, int argNo)
	{
		if (f.mAttributes.HasParam(argNo, .NoAlias))
			return false;
		f.AddParamAttr(argNo, .NoAlias);
		return true;
	}

	static bool SetOnlyReadsMemory(IRFunction f, int argNo)
	{
		if (f.mAttributes.HasParam(argNo, .ReadOnly))
			return false;
		f.AddParamAttr(argNo, .ReadOnly);
		return true;
	}

	static bool SetOnlyWritesMemory(IRFunction f, int argNo)
	{
		if (f.mAttributes.HasParam(argNo, .WriteOnly))
			return false;
		f.AddParamAttr(argNo, .WriteOnly);
		return true;
	}

	static bool SetRetNoUndef(IRFunction f)
	{
		if ((!f.mValueType.ReturnType.IsVoid) && (!f.HasRetAttribute(.NoUndef)))
		{
			f.AddRetAttr(.NoUndef);
			return true;
		}
		return false;
	}

	static bool SetArgsNoUndef(IRFunction f)
	{
		bool changed = false;
		for (int argNo = 0; argNo < f.mValueType.NumParams; argNo++)
		{
			if (!f.mAttributes.HasParam(argNo, .NoUndef))
			{
				f.AddParamAttr(argNo, .NoUndef);
				changed = true;
			}
		}
		return changed;
	}

	static bool SetArgNoUndef(IRFunction f, int argNo)
	{
		if (f.mAttributes.HasParam(argNo, .NoUndef))
			return false;
		f.AddParamAttr(argNo, .NoUndef);
		return true;
	}

	static bool SetRetAndArgsNoUndef(IRFunction f)
	{
		bool undefAdded = false;
		undefAdded |= SetRetNoUndef(f);
		undefAdded |= SetArgsNoUndef(f);
		return undefAdded;
	}

	static bool SetReturnedArg(IRFunction f, int argNo)
	{
		if (f.mAttributes.HasParam(argNo, .Returned))
			return false;
		f.AddParamAttr(argNo, .Returned);
		return true;
	}

	static bool SetNonLazyBind(IRFunction f)
	{
		if (f.HasFnAttribute(.NonLazyBind))
			return false;
		f.AddFnAttr(.NonLazyBind);
		return true;
	}

	static bool SetDoesNotFreeMemory(IRFunction f)
	{
		if (f.HasFnAttribute(.NoFree))
			return false;
		f.AddFnAttr(.NoFree);
		return true;
	}

	static bool SetWillReturn(IRFunction f)
	{
		if (f.HasFnAttribute(.WillReturn))
			return false;
		f.AddFnAttr(.WillReturn);
		return true;
	}

	static bool SetAlignedAllocParam(IRFunction f, int argNo)
	{
		if (f.mAttributes.HasParam(argNo, .AllocAlign))
			return false;
		f.AddParamAttr(argNo, .AllocAlign);
		return true;
	}

	static bool SetAllocatedPointerParam(IRFunction f, int argNo)
	{
		if (f.mAttributes.HasParam(argNo, .AllocatedPointer))
			return false;
		f.AddParamAttr(argNo, .AllocatedPointer);
		return true;
	}

	static bool SetAllocSize(IRFunction f, int elemSizeArg, int? numElemsArg)
	{
		if (f.HasFnAttribute(.AllocSize))
			return false;
		f.AddFnAttr(.AllocSize, ((uint64)elemSizeArg << 32) | (uint32)(numElemsArg ?? -1));
		return true;
	}

	static bool SetAllocFamily(IRFunction f, StringView family)
	{
		if (f.HasFnAttribute("alloc-family"))
			return false;
		f.AddFnAttr("alloc-family", family);
		return true;
	}

	static bool SetAllocKind(IRFunction f, MemoryBuiltins.AllocFnKind k)
	{
		if (f.HasFnAttribute(.AllocKind))
			return false;
		f.AddFnAttr(.AllocKind, (uint64)k);
		return true;
	}

	/// Analyze the name and prototype of the given function and set any
	/// applicable attributes. Note that this merely helps optimizations on an
	/// already existing function but does not consider mandatory attributes.
	///
	/// If the library function is unavailable, this doesn't modify it.
	///
	/// Returns true if any attributes were set and false otherwise.
	public static bool InferNonMandatoryLibFuncAttrs(Module m, StringView name, TargetLibraryInfo tli)
	{
		let f = m.GetNamed(name) as IRFunction;
		if (f == null)
			return false;
		return InferNonMandatoryLibFuncAttrs(f, tli);
	}

	public static bool InferNonMandatoryLibFuncAttrs(IRFunction f, TargetLibraryInfo tli)
	{
		if (!tli.GetLibFunc(f, let theLibFunc) || !tli.Has(theLibFunc))
			return false;

		bool changed = false;

		if (GetModuleFlag(f.mModule, "RtLibUseGOT") > 0)
			changed |= SetNonLazyBind(f);

		switch (theLibFunc)
		{
		case .Nan, .Nanf, .Nanl, .Strlen, .Strnlen, .Wcslen:
			changed |= SetOnlyReadsMemory(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Strchr, .Strrchr:
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetOnlyReadsMemory(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetWillReturn(f);
		case .Strtol, .Strtod, .Strtof, .Strtoul, .Strtoll, .Strtold, .Strtoull:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Strcat, .Strncat:
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetWillReturn(f);
			changed |= SetReturnedArg(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
			changed |= SetDoesNotAlias(f, 0);
			changed |= SetDoesNotAlias(f, 1);
		case .Strcpy, .Strncpy:
			changed |= SetReturnedArg(f, 0);
			fallthrough;
		case .Stpcpy, .Stpncpy:
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyWritesMemory(f, 0);
			changed |= SetOnlyReadsMemory(f, 1);
			changed |= SetDoesNotAlias(f, 0);
			changed |= SetDoesNotAlias(f, 1);
		case .Strxfrm:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Strcmp, .Strspn, .Strncmp, .Strcspn:
			// 0,1
			// 0,1
			// 0,1
			// 0,1
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetWillReturn(f);
			changed |= SetOnlyReadsMemory(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
		case .Strcoll, .Strcasecmp, .Strncasecmp:
			// 0,1
			//
			// Those functions may depend on the locale, which may be accessed through
			// global memory.
			changed |= SetOnlyReadsMemory(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
		case .Strstr, .Strpbrk:
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetOnlyReadsMemory(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 1);
		case .Strtok, .StrtokR:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Scanf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Setbuf, .Setvbuf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Strndup:
			changed |= SetArgNoUndef(f, 1);
			fallthrough;
		case .Strdup:
			changed |= SetAllocFamily(f, "malloc");
			changed |= SetOnlyAccessesInaccessibleMemOrArgMem(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Stat, .Statvfs:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Sscanf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Sprintf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotAlias(f, 0);
			changed |= SetOnlyWritesMemory(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Snprintf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotAlias(f, 0);
			changed |= SetOnlyWritesMemory(f, 0);
			changed |= SetDoesNotCapture(f, 2);
			changed |= SetOnlyReadsMemory(f, 2);
		case .Setitimer:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetDoesNotCapture(f, 2);
			changed |= SetOnlyReadsMemory(f, 1);
		case .System:
			// May throw; "system" is a valid pthread cancellation point.
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .AlignedAlloc:
			changed |= SetAlignedAllocParam(f, 0);
			changed |= SetAllocSize(f, 1, null);
			changed |= SetAllocKind(f, (MemoryBuiltins.AllocFnKind.Alloc | MemoryBuiltins.AllocFnKind.Uninitialized) | MemoryBuiltins.AllocFnKind.Aligned);
			fallthrough;
		case .Valloc, .Malloc, .VecMalloc:
			changed |= SetAllocSize(f, 0, null);
			fallthrough;
		case .Pvalloc:
			changed |= SetAllocFamily(f, (theLibFunc == .VecMalloc) ? "vec_malloc" : "malloc");
			changed |= SetAllocKind(f, MemoryBuiltins.AllocFnKind.Alloc | MemoryBuiltins.AllocFnKind.Uninitialized);
			changed |= SetOnlyAccessesInaccessibleMemory(f);
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
			changed |= SetWillReturn(f);
		case .Memcmp:
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetOnlyReadsMemory(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
		case .Memchr, .Memrchr:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetOnlyReadsMemory(f);
			changed |= SetWillReturn(f);
		case .Modf, .Modff, .Modfl:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetWillReturn(f);
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetOnlyWritesMemory(f);
			changed |= SetDoesNotCapture(f, 1);
		case .Memcpy:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotAlias(f, 0);
			changed |= SetReturnedArg(f, 0);
			changed |= SetOnlyWritesMemory(f, 0);
			changed |= SetDoesNotAlias(f, 1);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Memmove:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetWillReturn(f);
			changed |= SetReturnedArg(f, 0);
			changed |= SetOnlyWritesMemory(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Mempcpy, .Memccpy:
			changed |= SetWillReturn(f);
			fallthrough;
		case .MemcpyChk:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetDoesNotAlias(f, 0);
			changed |= SetOnlyWritesMemory(f, 0);
			changed |= SetDoesNotAlias(f, 1);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Memalign:
			changed |= SetAllocFamily(f, "malloc");
			changed |= SetAllocKind(f, (MemoryBuiltins.AllocFnKind.Alloc | MemoryBuiltins.AllocFnKind.Aligned) | MemoryBuiltins.AllocFnKind.Uninitialized);
			changed |= SetAllocSize(f, 1, null);
			changed |= SetAlignedAllocParam(f, 0);
			changed |= SetOnlyAccessesInaccessibleMemory(f);
			changed |= SetRetNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
			changed |= SetWillReturn(f);
		case .Mkdir:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Mktime:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Realloc, .Reallocf, .VecRealloc:
			changed |= SetAllocFamily(f, (theLibFunc == .VecRealloc) ? "vec_malloc" : "malloc");
			changed |= SetAllocKind(f, .Realloc);
			changed |= SetAllocatedPointerParam(f, 0);
			changed |= SetAllocSize(f, 1, null);
			changed |= SetOnlyAccessesInaccessibleMemOrArgMem(f);
			changed |= SetRetNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetArgNoUndef(f, 1);
		case .Reallocarray:
			changed |= SetAllocFamily(f, "malloc");
			changed |= SetAllocKind(f, .Realloc);
			changed |= SetAllocatedPointerParam(f, 0);
			changed |= SetAllocSize(f, 1, 2);
			changed |= SetOnlyAccessesInaccessibleMemOrArgMem(f);
			changed |= SetRetNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetArgNoUndef(f, 1);
			changed |= SetArgNoUndef(f, 2);
		case .Read:
			// May throw; "read" is a valid pthread cancellation point.
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotCapture(f, 1);
		case .Rewind:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Rmdir, .Remove, .Realpath:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Rename:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Readlink:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Write:
			// May throw; "write" is a valid pthread cancellation point.
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Bcopy:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
			changed |= SetOnlyWritesMemory(f, 1);
			changed |= SetDoesNotCapture(f, 1);
		case .Bcmp:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetOnlyReadsMemory(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
		case .Bzero:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyWritesMemory(f, 0);
		case .Calloc, .VecCalloc:
			changed |= SetAllocFamily(f, (theLibFunc == .VecCalloc) ? "vec_malloc" : "malloc");
			changed |= SetAllocKind(f, MemoryBuiltins.AllocFnKind.Alloc | MemoryBuiltins.AllocFnKind.Zeroed);
			changed |= SetAllocSize(f, 0, 1);
			changed |= SetOnlyAccessesInaccessibleMemory(f);
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
			changed |= SetWillReturn(f);
		case .Chmod, .Chown:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Ctermid, .Clearerr, .Closedir:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Atoi, .Atol, .Atof, .Atoll:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetOnlyReadsMemory(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Access:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Fopen:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Fdopen:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Feof:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Free, .VecFree:
			changed |= SetAllocFamily(f, (theLibFunc == .VecFree) ? "vec_malloc" : "malloc");
			changed |= SetAllocKind(f, .Free);
			changed |= SetAllocatedPointerParam(f, 0);
			changed |= SetOnlyAccessesInaccessibleMemOrArgMem(f);
			changed |= SetArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Fseek, .Ftell, .Fgetc, .FgetcUnlocked, .Fseeko, .Ftello, .Fileno, .Fflush, .Fclose, .Fsetpos, .Flockfile, .Funlockfile, .Ftrylockfile:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Ferror:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f);
		case .Fputc, .FputcUnlocked, .Fstat:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 1);
		case .Frexp, .Frexpf, .Frexpl:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetWillReturn(f);
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetOnlyWritesMemory(f);
			changed |= SetDoesNotCapture(f, 1);
		case .Fstatvfs:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 1);
		case .Fgets, .FgetsUnlocked:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 2);
			changed |= SetOnlyWritesMemory(f, 0);
		case .Fread, .FreadUnlocked:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 3);
			changed |= SetOnlyWritesMemory(f, 0);
		case .Fwrite, .FwriteUnlocked:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 3);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Fputs, .FputsUnlocked:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Fscanf, .Fprintf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Fgetpos:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
		case .Getc:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
		case .GetloginR:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
		case .GetcUnlocked:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Getenv:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetOnlyReadsMemory(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Gets, .Getchar, .GetcharUnlocked:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
		case .Getitimer:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 1);
		case .Getpwnam:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Ungetc:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 1);
		case .Uname:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Unlink:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Unsetenv:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Utime, .Utimes:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Putc, .PutcUnlocked:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 1);
		case .Puts, .Printf, .Perror:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Pread:
			// May throw; "pread" is a valid pthread cancellation point.
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotCapture(f, 1);
		case .Pwrite:
			// May throw; "pwrite" is a valid pthread cancellation point.
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Putchar, .PutcharUnlocked:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
		case .Popen:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Pclose:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Vscanf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Vsscanf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Vfscanf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Vprintf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Vfprintf, .Vsprintf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Vsnprintf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 2);
			changed |= SetOnlyReadsMemory(f, 2);
		case .Open:
			// May throw; "open" is a valid pthread cancellation point.
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Opendir:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Tmpfile:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
		case .Times:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Htonl, .Htons, .Ntohl, .Ntohs:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetDoesNotAccessMemory(f);
		case .Lstat:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Lchown:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Qsort:
			// May throw/callback; places call through function pointer.
			// Cannot give undef pointer/size
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotCapture(f, 3);
		case .DunderStrndup:
			changed |= SetArgNoUndef(f, 1);
			fallthrough;
		case .DunderStrdup:
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
			changed |= SetWillReturn(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .DunderStrtokR:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
		case .UnderIOGetc:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
		case .UnderIOPutc:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 1);
		case .DunderIsoc99Scanf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Stat64, .Lstat64, .Statvfs64:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
		case .DunderIsoc99Sscanf:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Fopen64:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 0);
			changed |= SetOnlyReadsMemory(f, 1);
		case .Fseeko64, .Ftello64:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
		case .Tmpfile64:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetRetDoesNotAlias(f);
		case .Fstat64, .Fstatvfs64:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 1);
		case .Open64:
			// May throw; "open" is a valid pthread cancellation point.
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetOnlyReadsMemory(f, 0);
		case .Gettimeofday:
			// Currently some platforms have the restrict keyword on the arguments to
			// gettimeofday. To be conservative, do not add noalias to gettimeofday's
			// arguments.
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
		case .MemsetPattern4, .MemsetPattern8, .MemsetPattern16:
			changed |= SetDoesNotCapture(f, 0);
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyReadsMemory(f, 1);
			fallthrough;
		case .Memset:
			changed |= SetWillReturn(f);
			fallthrough;
		case .MemsetChk:
			changed |= SetOnlyAccessesArgMemory(f);
			changed |= SetOnlyWritesMemory(f, 0);
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
		case .Abort:
			changed |= SetIsCold(f);
			changed |= SetNoReturn(f);
			changed |= SetDoesNotThrow(f);
		case .Terminate:
			// May callback; terminate_handler may be called
			changed |= SetIsCold(f);
			changed |= SetNoReturn(f);
		case .CxaThrow:
			changed |= SetIsCold(f);
			changed |= SetNoReturn(f);
			// Don't add `nofree` on `__cxa_throw`
			return changed;
		// int __nvvm_reflect(const char *)
		case .NvvmReflect:
			changed |= SetRetAndArgsNoUndef(f);
			changed |= SetDoesNotAccessMemory(f);
			changed |= SetDoesNotThrow(f);
		case .Acos, .Acosf, .Acosh, .Acoshf, .Acoshl, .Acosl, .Asin, .Asinf, .Asinh, .Asinhf, .Asinhl, .Asinl, .Atan, .Atan2, .Atan2f, .Atan2l,
			.Atanf, .Atanh, .Atanhf, .Atanhl, .Atanl, .Cos, .Cosh, .Coshf, .Coshl, .Cosf, .Cosl, .Cospi, .Cospif, .Erf, .Erff, .Erfl, .Tgamma,
			.Tgammaf, .Tgammal, .Exp, .Expf, .Expl, .Exp2, .Exp2f, .Exp2l, .Expm1, .Expm1f, .Expm1l, .Fdim, .Fdiml, .Fdimf, .Fmod, .Fmodf, .Fmodl,
			.Hypot, .Hypotf, .Hypotl, .Ldexp, .Ldexpf, .Ldexpl, .Log, .Log10, .Log10f, .Log10l, .Log1p, .Log1pf, .Log1pl, .Log2, .Log2f, .Log2l,
			.Logb, .Logbf, .Logbl, .Ilogb, .Ilogbf, .Ilogbl, .Logf, .Logl, .Nextafter, .Nextafterf, .Nextafterl, .Nexttoward, .Nexttowardf,
			.Nexttowardl, .Pow, .Powf, .Powl, .Remainder, .Remainderf, .Remainderl, .Rint, .Rintf, .Rintl, .Scalbln, .Scalblnf, .Scalblnl, .Scalbn,
			.Scalbnf, .Scalbnl, .Sin, .SincospifStret, .Sinf, .Sinh, .Sinhf, .Sinhl, .Sinl, .Sinpi, .Sinpif, .Sqrt, .Sqrtf, .Sqrtl, .Tan, .Tanf,
			.Tanh, .Tanhf, .Tanhl, .Tanl:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetDoesNotFreeMemory(f);
			changed |= SetWillReturn(f);
			changed |= SetOnlyWritesErrnoMemory(f);
		case .Abs, .Cbrt, .Cbrtf, .Cbrtl, .Copysign, .Copysignf, .Copysignl, .Ceil, .Ceilf, .Ceill, .Fabs, .Fabsf, .Fabsl, .Ffs, .Ffsl, .Ffsll,
			.Floor, .Floorf, .Floorl, .Fls, .Flsl, .Flsll, .Fmax, .Fmaxf, .Fmaxl, .Fmin, .Fminf, .Fminl, .FmaximumNum, .FmaximumNumf, .FmaximumNuml,
			.FminimumNum, .FminimumNumf, .FminimumNuml, .Labs, .Llabs, .Nearbyint, .Nearbyintf, .Nearbyintl, .Round, .Roundf, .Roundl, .Roundeven,
			.Roundevenf, .Roundevenl, .Toascii, .Trunc, .Truncf, .Truncl:
			changed |= SetDoesNotAccessMemory(f);
			fallthrough;
		case .Isascii, .Isdigit:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetDoesNotFreeMemory(f);
			changed |= SetWillReturn(f);
		case .Sincos, .Sincosf, .Sincosl:
			changed |= SetDoesNotCapture(f, 1);
			changed |= SetOnlyWritesMemory(f, 1);
			fallthrough;
		case .Remquo, .Remquof, .Remquol:
			changed |= SetDoesNotThrow(f);
			changed |= SetDoesNotCallback(f);
			changed |= SetDoesNotFreeMemory(f);
			changed |= SetOnlyWritesMemory(f, 2);
			changed |= SetDoesNotCapture(f, 2);
			changed |= SetWillReturn(f);
			changed |= SetOnlyWritesArgMemOrErrnoMem(f);
		default:
			break;
		// FIXME: It'd be really nice to cover all the library functions we're
		// aware of here.
		}
		// We have to do this step after AllocKind has been inferred on functions so
		// we can reliably identify free-like and realloc-like functions.
		if (!MemoryBuiltins.IsLibFreeFunction(f, theLibFunc) && !IsReallocLike(f))
			changed |= SetDoesNotFreeMemory(f);
		return changed;
	}

	static void SetArgExtAttr(IRFunction f, int argNo, TargetLibraryInfo tli, bool signed = true)
	{
		AttrKind? extAttr = tli.GetExtAttrForI32Param(signed);
		if (extAttr.HasValue && (!f.mAttributes.HasParam(argNo, extAttr.Value)))
			f.AddParamAttr(argNo, extAttr.Value);
	}

	static void SetRetExtAttr(IRFunction f, TargetLibraryInfo tli, bool signed = true)
	{
		AttrKind? extAttr = tli.GetExtAttrForI32Return(signed);
		if (extAttr.HasValue && (!f.HasRetAttribute(extAttr.Value)))
			f.AddRetAttr(extAttr.Value);
	}

	// Modeled after X86TargetLowering::markLibCallAttributes.
	public static void MarkRegisterParameterAttributes(IRFunction f)
	{
		let type = f.mValueType;
		if ((type.NumParams == 0) || type.mVarArg)
			return;
		if ((f.mCallingConv != CallingConv.cC) && (f.mCallingConv != cX86StdCall))
			return;

		int n = GetModuleFlag(f.mModule, "NumRegisterParameters");
		for (int i = 0; (i < type.NumParams) && (n > 0); i++)
		{
			let t = type.GetParam(i);
			if (!t.IsInteger && !t.IsPointer)
				continue;
			let size = f.mModule.mDataLayout.AllocSize(t);
			if (size > 8)
				continue;
			int numRegs = (size > 4) ? 2 : 1;
			if (n < numRegs)
				return;
			n -= numRegs;
			f.AddParamAttr(i, .InReg);
		}
	}

	const uint32 cX86StdCall = 64;

	/// The value of an integer module flag, or 0.
	static int GetModuleFlag(Module m, StringView name)
	{
		for (let node in m.mNamedMetadata)
		{
			if (node.mName != "llvm.module.flags")
				continue;
			for (let flag in node.mOperands)
			{
				if ((flag.mOperands.Count != 3) || !(flag.mOperands[1] is MDString) || (((MDString)flag.mOperands[1]).mString != name))
					continue;
				if (let value = (flag.mOperands[2] as ValueAsMetadata)?.mValue as ConstantInt)
					return (int)value.ZExtValue;
			}
		}
		return 0;
	}

	static bool IsReallocLike(IRFunction f)
	{
		let kind = f.GetFnAttribute(.AllocKind);
		return (kind != null) && ((kind.mInt & (uint64)MemoryBuiltins.AllocFnKind.Realloc) != 0);
	}

	/// Calls getOrInsertFunction() and then makes sure to add mandatory
	/// argument attributes.
	public static IRFunction GetOrInsertLibFunc(Module m, TargetLibraryInfo tli, LibFunc theLibFunc, IRType type, AttributeSet fnAttributes = null)
	{
		// Make sure any mandatory argument attributes are added.
		// Any outgoing i32 argument should be handled with setArgExtAttr() which
		// will add an extension attribute if the target ABI requires it. Adding
		// argument extensions is typically done by the front end but when an
		// optimizer is building a library call on its own it has to take care of
		// this. Each such generated function must be handled here with sign or
		// zero extensions as needed.  The caller has to have called isLibFuncEmittable() first.
		let f = GetOrInsertFunction(m, tli.GetName(theLibFunc), type, fnAttributes);
		switch (theLibFunc)
		{
		case .Fputc, .Putchar:
			SetArgExtAttr(f, 0, tli);
		case .Ldexp, .Ldexpf, .Ldexpl, .Memchr, .Memrchr, .Strchr:
			SetArgExtAttr(f, 1, tli);
		case .Memccpy:
			SetArgExtAttr(f, 2, tli);
		// These are functions that are known to not need any argument extension
		// on any target: A size_t argument (which may be an i32 on some targets)
		// should not trigger the assert below.
		case .Bcmp:
			SetRetExtAttr(f, tli);
		case .Calloc, .Fwrite, .Malloc, .Memcmp, .MemcpyChk, .Mempcpy, .MemsetPattern16, .Snprintf, .Stpncpy, .Strlcat, .Strlcpy, .Strncat, .Strncmp,
			.Strncpy, .Vsnprintf:
			break;
		default:
			break;
		}

		MarkRegisterParameterAttributes(f);

		return f;
	}

	static IRFunction GetOrInsertFunction(Module m, StringView name, IRType type, AttributeSet fnAttributes = null)
	{
		if (let existing = m.GetNamed(name))
			return (IRFunction)existing;
		let f = m.AddFunction(name, type);
		f.mAttributes.mFn = fnAttributes;
		return f;
	}

	/// A new function gets all the attributes.
	public static IRFunction GetOrInsertLibFunc(Module m, TargetLibraryInfo tli, LibFunc theLibFunc, IRType type, AttributeList attributes)
	{
		if ((attributes != null) && (m.GetNamed(tli.GetName(theLibFunc)) == null))
			m.AddFunction(tli.GetName(theLibFunc), type).mAttributes.CopyFrom(attributes);
		return GetOrInsertLibFunc(m, tli, theLibFunc, type, (AttributeSet)null);
	}

	static IRFunction GetOrInsertLibFunc(Module m, TargetLibraryInfo tli, LibFunc theLibFunc, IRType returnType, params Span<IRType> paramTypes) =>
		GetOrInsertLibFunc(m, tli, theLibFunc, m.mContext.GetFunction(returnType, paramTypes));

	/// Check whether the library function is available on target and also that
	/// it in the current Module is a Function with the right type.
	public static bool IsLibFuncEmittable(Module m, TargetLibraryInfo tli, LibFunc theLibFunc)
	{
		if (!tli.Has(theLibFunc))
			return false;

		// Check if the Module already has a GlobalValue with the same name, in
		// which case it must be a Function with the expected type.
		if (let gv = m.GetNamed(tli.GetName(theLibFunc)))
		{
			if (let f = gv as IRFunction)
				return tli.IsValidPrototype(f.mValueType, theLibFunc, m);
			return false;
		}

		return true;
	}

	public static bool IsLibFuncEmittable(Module m, TargetLibraryInfo tli, StringView name) =>
		TargetLibraryInfo.GetLibFunc(name, let theLibFunc) && IsLibFuncEmittable(m, tli, theLibFunc);

	/// Check whether the overloaded floating point function
	/// corresponding to \a Ty is available.
	public static bool HasFloatFn(Module m, TargetLibraryInfo tli, IRType ty, LibFunc doubleFn, LibFunc floatFn, LibFunc longDoubleFn)
	{
		switch (ty.mKind)
		{
		case .Half:
			return false;
		case .Float:
			return IsLibFuncEmittable(m, tli, floatFn);
		case .Double:
			return IsLibFuncEmittable(m, tli, doubleFn);
		default:
			return IsLibFuncEmittable(m, tli, longDoubleFn);
		}
	}

	/// The overloaded floating point function corresponding to the type.
	static LibFunc GetFloatFn(IRType ty, LibFunc doubleFn, LibFunc floatFn, LibFunc longDoubleFn)
	{
		switch (ty.mKind)
		{
		case .Half: Runtime.FatalError("No name for HalfTy!");
		case .Float: return floatFn;
		case .Double: return doubleFn;
		default: return longDoubleFn;
		}
	}

	// - Emit LibCalls ------------------------------------------------------------//
	static IRType GetIntTy(FoldingBuilder b, TargetLibraryInfo tli)
	{
		return b.mContext.GetInt(tli.IntSize);
	}

	static IRType GetSizeTTy(FoldingBuilder b, TargetLibraryInfo tli)
	{
		let m = b.mBlock.mFunc.mModule;
		return b.mContext.GetInt(tli.GetSizeTSize(m));
	}

	static Value EmitLibCall(LibFunc theLibFunc, IRType returnType, Span<IRType> paramTypes, Span<Value> operands, FoldingBuilder b,
		TargetLibraryInfo tli, bool isVaArgs = false)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, theLibFunc))
			return null;

		let funcType = b.mContext.GetFunction(returnType, paramTypes, isVaArgs);
		return CallNew(GetOrInsertLibFunc(m, tli, theLibFunc, funcType), operands, b, tli);
	}

	/// Calls a function that was possibly just declared.
	static CallBase CallNew(IRFunction callee, Span<Value> operands, FoldingBuilder b, TargetLibraryInfo tli, StringView name = default,
		bool inferAttributes = true)
	{
		if (inferAttributes)
			InferNonMandatoryLibFuncAttrs(callee, tli);
		let ci = b.CreateCall(callee, operands, name.IsNull ? callee.Name : name);
		ci.mCallingConv = callee.mCallingConv;
		return ci;
	}

	/// Emit a call to the strlen function to the builder, for the specified
	/// pointer. Ptr is required to be some pointer type, and the return value has
	/// 'size_t' type.
	public static Value EmitStrLen(Value ptr, FoldingBuilder b, DataLayout dl, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Strlen, sizeTTy, scope IRType[](charPtrTy), scope Value[](ptr), b, tli);
	}

	/// Emit a call to the wcslen function to the builder, for the specified
	/// pointer. Ptr is required to be some pointer type, and the return value has
	/// 'size_t' type.
	public static Value EmitWcsLen(Value ptr, FoldingBuilder b, DataLayout dl, TargetLibraryInfo tli)
	{
		let ptrTy = b.mContext.GetPointer();
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Wcslen, sizeTTy, scope IRType[](ptrTy), scope Value[](ptr), b, tli);
	}

	/// Emit a call to the strdup function to the builder, for the specified
	/// pointer. Ptr is required to be some pointer type, and the return value has
	/// 'i8*' type.
	public static Value EmitStrDup(Value ptr, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		return EmitLibCall(.Strdup, charPtrTy, scope IRType[](charPtrTy), scope Value[](ptr), b, tli);
	}

	/// Emit a call to the strchr function to the builder, for the specified
	/// pointer and character. Ptr is required to be some pointer type, and the
	/// return value has 'i8*' type.
	public static Value EmitStrChr(Value ptr, char8 c, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		let intTy = GetIntTy(b, tli);
		return EmitLibCall(.Strchr, charPtrTy, scope IRType[](charPtrTy, intTy), scope Value[](ptr, ConstantInt.Get(intTy, (uint64)c)), b, tli);
	}

	/// Emit a call to the strncmp function to the builder.
	public static Value EmitStrNCmp(Value ptr1, Value ptr2, Value len, FoldingBuilder b, DataLayout dl, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		let intTy = GetIntTy(b, tli);
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Strncmp, intTy, scope IRType[](charPtrTy, charPtrTy, sizeTTy), scope Value[](ptr1, ptr2, len), b, tli);
	}

	/// Emit a call to the strcpy function to the builder, for the specified
	/// pointer arguments.
	public static Value EmitStrCpy(Value dst, Value src, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = dst.mType;
		return EmitLibCall(.Strcpy, charPtrTy, scope IRType[](charPtrTy, charPtrTy), scope Value[](dst, src), b, tli);
	}

	/// Emit a call to the stpcpy function to the builder, for the specified
	/// pointer arguments.
	public static Value EmitStpCpy(Value dst, Value src, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		return EmitLibCall(.Stpcpy, charPtrTy, scope IRType[](charPtrTy, charPtrTy), scope Value[](dst, src), b, tli);
	}

	/// Emit a call to the strncpy function to the builder, for the specified
	/// pointer arguments and length.
	public static Value EmitStrNCpy(Value dst, Value src, Value len, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Strncpy, charPtrTy, scope IRType[](charPtrTy, charPtrTy, sizeTTy), scope Value[](dst, src, len), b, tli);
	}

	/// Emit a call to the stpncpy function to the builder, for the specified
	/// pointer arguments and length.
	public static Value EmitStpNCpy(Value dst, Value src, Value len, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Stpncpy, charPtrTy, scope IRType[](charPtrTy, charPtrTy, sizeTTy), scope Value[](dst, src, len), b, tli);
	}

	/// Emit a call to the __memcpy_chk function to the builder. This expects that
	/// the Len and ObjSize have type 'size_t' and Dst/Src are pointers.
	public static Value EmitMemCpyChk(Value dst, Value src, Value len, Value objSize, FoldingBuilder b, DataLayout dl, TargetLibraryInfo tli)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, .MemcpyChk))
			return null;

		let nounwind = scope AttrBuilder();
		nounwind.Add(new .(.NoUnwind));
		let ptrTy = b.mContext.GetPointer();
		let sizeTTy = GetSizeTTy(b, tli);
		let type = b.mContext.GetFunction(ptrTy, scope IRType[](ptrTy, ptrTy, sizeTTy, sizeTTy));
		let memCpy = GetOrInsertLibFunc(m, tli, .MemcpyChk, type, nounwind.Build(b.mContext));
		return CallNew(memCpy, scope Value[](dst, src, len, objSize), b, tli, "", false);
	}

	/// Emit a call to the mempcpy function.
	public static Value EmitMemPCpy(Value dst, Value src, Value len, FoldingBuilder b, DataLayout dl, TargetLibraryInfo tli)
	{
		let voidPtrTy = b.mContext.GetPointer();
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Mempcpy, voidPtrTy, scope IRType[](voidPtrTy, voidPtrTy, sizeTTy), scope Value[](dst, src, len), b, tli);
	}

	/// Emit a call to the memchr function. This assumes that Ptr is a pointer,
	/// Val is an 'int' value, and Len is an 'size_t' value.
	public static Value EmitMemChr(Value ptr, Value val, Value len, FoldingBuilder b, DataLayout dl, TargetLibraryInfo tli)
	{
		let voidPtrTy = b.mContext.GetPointer();
		let intTy = GetIntTy(b, tli);
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Memchr, voidPtrTy, scope IRType[](voidPtrTy, intTy, sizeTTy), scope Value[](ptr, val, len), b, tli);
	}

	/// Emit a call to the memrchr function, analogously to emitMemChr.
	public static Value EmitMemRChr(Value ptr, Value val, Value len, FoldingBuilder b, DataLayout dl, TargetLibraryInfo tli)
	{
		let voidPtrTy = b.mContext.GetPointer();
		let intTy = GetIntTy(b, tli);
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Memrchr, voidPtrTy, scope IRType[](voidPtrTy, intTy, sizeTTy), scope Value[](ptr, val, len), b, tli);
	}

	/// Emit a call to the memcmp function.
	public static Value EmitMemCmp(Value ptr1, Value ptr2, Value len, FoldingBuilder b, DataLayout dl, TargetLibraryInfo tli)
	{
		let voidPtrTy = b.mContext.GetPointer();
		let intTy = GetIntTy(b, tli);
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Memcmp, intTy, scope IRType[](voidPtrTy, voidPtrTy, sizeTTy), scope Value[](ptr1, ptr2, len), b, tli);
	}

	/// Emit a call to the bcmp function.
	public static Value EmitBCmp(Value ptr1, Value ptr2, Value len, FoldingBuilder b, DataLayout dl, TargetLibraryInfo tli)
	{
		let voidPtrTy = b.mContext.GetPointer();
		let intTy = GetIntTy(b, tli);
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Bcmp, intTy, scope IRType[](voidPtrTy, voidPtrTy, sizeTTy), scope Value[](ptr1, ptr2, len), b, tli);
	}

	/// Emit a call to the memccpy function.
	public static Value EmitMemCCpy(Value ptr1, Value ptr2, Value val, Value len, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let voidPtrTy = b.mContext.GetPointer();
		let intTy = GetIntTy(b, tli);
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Memccpy, voidPtrTy, scope IRType[](voidPtrTy, voidPtrTy, intTy, sizeTTy), scope Value[](ptr1, ptr2, val, len), b, tli);
	}

	/// Emit a call to the snprintf function.
	public static Value EmitSNPrintf(Value dest, Value size, Value fmt, Span<Value> variadicArgs, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		let intTy = GetIntTy(b, tli);
		let sizeTTy = GetSizeTTy(b, tli);
		let args = scope List<Value>()..AddRange(scope Value[](dest, size, fmt));
		args.AddRange(variadicArgs);
		return EmitLibCall(.Snprintf, intTy, scope IRType[](charPtrTy, sizeTTy, charPtrTy), args, b, tli, true);
	}

	/// Emit a call to the sprintf function.
	public static Value EmitSPrintf(Value dest, Value fmt, Span<Value> variadicArgs, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		let intTy = GetIntTy(b, tli);
		let args = scope List<Value>()..AddRange(scope Value[](dest, fmt));
		args.AddRange(variadicArgs);
		return EmitLibCall(.Sprintf, intTy, scope IRType[](charPtrTy, charPtrTy), args, b, tli, true);
	}

	/// Emit a call to the strcat function.
	public static Value EmitStrCat(Value dest, Value src, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		return EmitLibCall(.Strcat, charPtrTy, scope IRType[](charPtrTy, charPtrTy), scope Value[](dest, src), b, tli);
	}

	/// Emit a call to the strlcpy function.
	public static Value EmitStrLCpy(Value dest, Value src, Value size, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Strlcpy, sizeTTy, scope IRType[](charPtrTy, charPtrTy, sizeTTy), scope Value[](dest, src, size), b, tli);
	}

	/// Emit a call to the strlcat function.
	public static Value EmitStrLCat(Value dest, Value src, Value size, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Strlcat, sizeTTy, scope IRType[](charPtrTy, charPtrTy, sizeTTy), scope Value[](dest, src, size), b, tli);
	}

	/// Emit a call to the strncat function.
	public static Value EmitStrNCat(Value dest, Value src, Value size, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Strncat, charPtrTy, scope IRType[](charPtrTy, charPtrTy, sizeTTy), scope Value[](dest, src, size), b, tli);
	}

	/// Emit a call to the vsnprintf function.
	public static Value EmitVSNPrintf(Value dest, Value size, Value fmt, Value vaList, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		let intTy = GetIntTy(b, tli);
		let sizeTTy = GetSizeTTy(b, tli);
		return EmitLibCall(.Vsnprintf, intTy, scope IRType[](charPtrTy, sizeTTy, charPtrTy, vaList.mType), scope Value[](dest, size, fmt, vaList), b,
			tli);
	}

	/// Emit a call to the vsprintf function.
	public static Value EmitVSPrintf(Value dest, Value fmt, Value vaList, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let charPtrTy = b.mContext.GetPointer();
		let intTy = GetIntTy(b, tli);
		return EmitLibCall(.Vsprintf, intTy, scope IRType[](charPtrTy, charPtrTy, vaList.mType), scope Value[](dest, fmt, vaList), b, tli);
	}

	/// Append a suffix to the function name according to the type of 'Op'.
	static LibFunc GetSuffixed(Value op, StringView name)
	{
		let suffixed = scope String(name);
		if (op.mType.mKind != .Double)
			suffixed.Append((op.mType.mKind == .Float) ? 'f' : 'l');
		TargetLibraryInfo.GetLibFunc(suffixed, let theLibFunc);
		return theLibFunc;
	}

	/// The attributes may have come from a speculatable intrinsic, but
	/// it is being replaced with a library call which is not allowed to be
	/// speculatable.
	static void SetCallAttributes(CallBase call, AttributeList attrs)
	{
		call.mAttributes.CopyFrom(attrs);
		call.RemoveFnAttr(.Speculatable);
	}

	static Value EmitUnaryFloatFnCall(Value op, LibFunc theLibFunc, FoldingBuilder b, AttributeList attrs, TargetLibraryInfo tli)
	{
		let callee = GetOrInsertLibFunc(b.mBlock.mFunc.mModule, tli, theLibFunc, op.mType, op.mType);
		let ci = CallNew(callee, scope Value[](op), b, tli, default, false);
		SetCallAttributes(ci, attrs);
		return ci;
	}

	/// Emit a call to the unary function named 'Name' (e.g.  'floor'). This
	/// function is known to take a single of type matching 'Op' and returns one
	/// value with the same type. If 'Op' is a long double, 'l' is added as the
	/// suffix of name, if 'Op' is a float, we add a 'f' suffix.
	public static Value EmitUnaryFloatFnCall(Value op, TargetLibraryInfo tli, StringView name, FoldingBuilder b, AttributeList attrs) =>
		EmitUnaryFloatFnCall(op, GetSuffixed(op, name), b, attrs, tli);

	/// Emit a call to the unary function DoubleFn, FloatFn or LongDoubleFn,
	/// depending of the type of Op.
	public static Value EmitUnaryFloatFnCall(Value op, TargetLibraryInfo tli, LibFunc doubleFn, LibFunc floatFn, LibFunc longDoubleFn,
		FoldingBuilder b, AttributeList attrs) => EmitUnaryFloatFnCall(op, GetFloatFn(op.mType, doubleFn, floatFn, longDoubleFn), b, attrs, tli);

	static Value EmitBinaryFloatFnCall(Value op1, Value op2, LibFunc theLibFunc, FoldingBuilder b, AttributeList attrs, TargetLibraryInfo tli)
	{
		let callee = GetOrInsertLibFunc(b.mBlock.mFunc.mModule, tli, theLibFunc, op1.mType, op1.mType, op2.mType);
		let ci = CallNew(callee, scope Value[](op1, op2), b, tli);
		SetCallAttributes(ci, attrs);
		return ci;
	}

	/// Emit a call to the binary function named 'Name' (e.g. 'fmin'). This
	/// function is known to take type matching 'Op1' and 'Op2' and return one
	/// value with the same type. If 'Op1/Op2' are long double, 'l' is added as
	/// the suffix of name, if 'Op1/Op2' are float, we add a 'f' suffix.
	public static Value EmitBinaryFloatFnCall(Value op1, Value op2, TargetLibraryInfo tli, StringView name, FoldingBuilder b, AttributeList attrs) =>
		EmitBinaryFloatFnCall(op1, op2, GetSuffixed(op1, name), b, attrs, tli);

	/// Emit a call to the binary function DoubleFn, FloatFn or LongDoubleFn,
	/// depending of the type of Op1.
	public static Value EmitBinaryFloatFnCall(Value op1, Value op2, TargetLibraryInfo tli, LibFunc doubleFn, LibFunc floatFn, LibFunc longDoubleFn,
		FoldingBuilder b, AttributeList attrs) =>
		EmitBinaryFloatFnCall(op1, op2, GetFloatFn(op1.mType, doubleFn, floatFn, longDoubleFn), b, attrs, tli);

	// Emit a call to putchar(int) with Char as the argument.  Char must have
	// the same precision as int, which need not be 32 bits.
	public static Value EmitPutChar(Value char, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, .Putchar))
			return null;

		let intTy = GetIntTy(b, tli);
		let putChar = GetOrInsertLibFunc(m, tli, .Putchar, intTy, intTy);
		return CallNew(putChar, scope Value[](char), b, tli);
	}

	/// Emit a call to the puts function. This assumes that Str is some pointer.
	public static Value EmitPutS(Value str, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, .Puts))
			return null;

		let intTy = GetIntTy(b, tli);
		let putS = GetOrInsertLibFunc(m, tli, .Puts, intTy, b.mContext.GetPointer());
		return CallNew(putS, scope Value[](str), b, tli);
	}

	/// Emit a call to the fputc function. This assumes that Char is an 'int', and
	/// File is a pointer to FILE.
	public static Value EmitFPutC(Value char, Value file, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, .Fputc))
			return null;

		let intTy = GetIntTy(b, tli);
		let f = GetOrInsertLibFunc(m, tli, .Fputc, intTy, intTy, file.mType);
			return CallNew(f, scope Value[](char, file), b, tli);
	}

	/// Emit a call to the fputs function. Str is required to be a pointer and
	/// File is a pointer to FILE.
	public static Value EmitFPutS(Value str, Value file, FoldingBuilder b, TargetLibraryInfo tli)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, .Fputs))
			return null;

		let intTy = GetIntTy(b, tli);
		let f = GetOrInsertLibFunc(m, tli, .Fputs, intTy, b.mContext.GetPointer(), file.mType);
			return CallNew(f, scope Value[](str, file), b, tli);
	}

	/// Emit a call to the fwrite function. This assumes that Ptr is a pointer,
	/// Size is an 'size_t', and File is a pointer to FILE.
	public static Value EmitFWrite(Value ptr, Value size, Value file, FoldingBuilder b, DataLayout dl, TargetLibraryInfo tli)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, .Fwrite))
			return null;

		let sizeTTy = GetSizeTTy(b, tli);
		let f = GetOrInsertLibFunc(m, tli, .Fwrite, sizeTTy, b.mContext.GetPointer(), sizeTTy, sizeTTy, file.mType);

			return CallNew(f, scope Value[](ptr, size, ConstantInt.Get(sizeTTy, 1), file), b, tli, "");
	}

	/// Emit a call to the malloc function.
	public static Value EmitMalloc(Value num, FoldingBuilder b, DataLayout dl, TargetLibraryInfo tli)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, .Malloc))
			return null;

		let sizeTTy = GetSizeTTy(b, tli);
		let malloc = GetOrInsertLibFunc(m, tli, .Malloc, b.mContext.GetPointer(), sizeTTy);
		return CallNew(malloc, scope Value[](num), b, tli);
	}

	/// Emit a call to the calloc function.
	public static Value EmitCalloc(Value num, Value size, FoldingBuilder b, TargetLibraryInfo tli, int addrSpace)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, .Calloc))
			return null;

		let sizeTTy = GetSizeTTy(b, tli);
		let calloc = GetOrInsertLibFunc(m, tli, .Calloc, b.mContext.GetPointer(addrSpace), sizeTTy, sizeTTy);
		return CallNew(calloc, scope Value[](num, size), b, tli);
	}

	public static Value EmitHotColdSizeReturningNew(Value num, FoldingBuilder b, TargetLibraryInfo tli, LibFunc sizeFeedbackNewFunc, uint8 hotCold)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, sizeFeedbackNewFunc))
			return null;

		// __sized_ptr_t struct return type { void*, size_t }
		let sizedPtrT = b.mContext.GetStruct(scope IRType[](b.mContext.GetPointer(), num.mType));
		let func = GetOrInsertFunction(m, tli.GetName(sizeFeedbackNewFunc), b.mContext.GetFunction(sizedPtrT, scope IRType[](num.mType, b.mContext.Int8Type)));
		return CallNew(func, scope Value[](num, b.mContext.GetInt(b.mContext.Int8Type, hotCold)), b, tli, "sized_ptr");
	}

	public static Value EmitHotColdSizeReturningNewAligned(Value num, Value align, FoldingBuilder b, TargetLibraryInfo tli,
		LibFunc sizeFeedbackNewFunc, uint8 hotCold)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, sizeFeedbackNewFunc))
			return null;

		// __sized_ptr_t struct return type { void*, size_t }
		let sizedPtrT = b.mContext.GetStruct(scope IRType[](b.mContext.GetPointer(), num.mType));
		let func = GetOrInsertFunction(m, tli.GetName(sizeFeedbackNewFunc), b.mContext.GetFunction(sizedPtrT, scope IRType[](num.mType, align.mType, b.mContext.Int8Type)));
		return CallNew(func, scope Value[](num, align, b.mContext.GetInt(b.mContext.Int8Type, hotCold)), b, tli, "sized_ptr");
	}

	/// Emit a call to the hot/cold operator new function.
	public static Value EmitHotColdNew(Value num, FoldingBuilder b, TargetLibraryInfo tli, LibFunc newFunc, uint8 hotCold)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, newFunc))
			return null;

		let func = GetOrInsertFunction(m, tli.GetName(newFunc), b.mContext.GetFunction(b.mContext.GetPointer(), scope IRType[](num.mType, b.mContext.Int8Type)));
		return CallNew(func, scope Value[](num, b.mContext.GetInt(b.mContext.Int8Type, hotCold)), b, tli);
	}

	public static Value EmitHotColdNewNoThrow(Value num, Value noThrow, FoldingBuilder b, TargetLibraryInfo tli, LibFunc newFunc, uint8 hotCold)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, newFunc))
			return null;

		let func = GetOrInsertFunction(m, tli.GetName(newFunc), b.mContext.GetFunction(b.mContext.GetPointer(), scope IRType[](num.mType, noThrow.mType, b.mContext.Int8Type)));
		return CallNew(func, scope Value[](num, noThrow, b.mContext.GetInt(b.mContext.Int8Type, hotCold)), b, tli);
	}

	public static Value EmitHotColdNewAligned(Value num, Value align, FoldingBuilder b, TargetLibraryInfo tli, LibFunc newFunc, uint8 hotCold)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, newFunc))
			return null;

		let func = GetOrInsertFunction(m, tli.GetName(newFunc), b.mContext.GetFunction(b.mContext.GetPointer(), scope IRType[](num.mType, align.mType, b.mContext.Int8Type)));
		return CallNew(func, scope Value[](num, align, b.mContext.GetInt(b.mContext.Int8Type, hotCold)), b, tli);
	}

	public static Value EmitHotColdNewAlignedNoThrow(Value num, Value align, Value noThrow, FoldingBuilder b, TargetLibraryInfo tli, LibFunc newFunc,
		uint8 hotCold)
	{
		let m = b.mBlock.mFunc.mModule;
		if (!IsLibFuncEmittable(m, tli, newFunc))
			return null;

		let func = GetOrInsertFunction(m, tli.GetName(newFunc), b.mContext.GetFunction(b.mContext.GetPointer(), scope IRType[](num.mType, align.mType, noThrow.mType, b.mContext.Int8Type)));
		return CallNew(func, scope Value[](num, align, noThrow, b.mContext.GetInt(b.mContext.Int8Type, hotCold)), b, tli);
	}
}
