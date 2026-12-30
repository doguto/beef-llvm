// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/MemoryBuiltins.cpp (allocation functions and sizes of whole objects; not ObjectSizeOffsetVisitor)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

/// What is known about functions that allocate and free memory.
static class MemoryBuiltins
{
	enum AllocKind : uint8
	{
		/// Never returns null.
		OpNewLike = 1,
		MallocLike = 2,
		StrDupLike = 4,
		MallocOrOpNewLike = 3,
		Any = 7
	}

	/// Bits of the allockind attribute.
	public enum AllocFnKind : uint64
	{
		Unknown = 0,
		Alloc = 1,
		Realloc = 2,
		Free = 4,
		Uninitialized = 8,
		Zeroed = 16,
		Aligned = 32
	}

	struct AllocData
	{
		public AllocKind mKind;
		/// Parameters whose product is the size, and the one with the alignment. -1 if there is none.
		public int8 mFirst, mSecond, mAlign;
		public uint8 mNumParams;
		/// Name of the function that stands for its family. Memory has to be freed by a function of the same family.
		public StringView mFamily;

		public this(AllocKind kind, int numParams, int first, int align, StringView family)
		{
			mKind = kind;
			mNumParams = (.)numParams;
			mFirst = (.)first;
			mSecond = -1;
			mAlign = (.)align;
			mFamily = family;
		}
	}

	const StringView cNew = "_Znwm", cNewAligned = "_ZnwmSt11align_val_t", cNewArray = "_Znam", cNewArrayAligned = "_ZnamSt11align_val_t";
	const StringView cMSVCNew = "??2@YAPAXI@Z", cMSVCNewArray = "??_U@YAPAXI@Z";

	static AllocData? GetAllocData(LibFunc func)
	{
		switch (func)
		{
		case .Znwj, .Znwm: return AllocData(.OpNewLike, 1, 0, -1, cNew);
		case .Znwm12HotColdT, .Znam12HotColdT: return AllocData(.OpNewLike, 2, 0, -1, cNew);
		case .ZnwjRKSt9nothrowT, .ZnwmRKSt9nothrowT: return AllocData(.MallocLike, 2, 0, -1, cNew);
		case .ZnwmRKSt9nothrowT12HotColdT, .ZnamRKSt9nothrowT12HotColdT: return AllocData(.MallocLike, 3, 0, -1, cNew);
		case .ZnwjSt11alignValT, .ZnwmSt11alignValT: return AllocData(.OpNewLike, 2, 0, 1, cNewAligned);
		case .ZnwmSt11alignValT12HotColdT, .ZnamSt11alignValT12HotColdT: return AllocData(.OpNewLike, 3, 0, 1, cNewAligned);
		case .ZnwjSt11alignValTRKSt9nothrowT, .ZnwmSt11alignValTRKSt9nothrowT: return AllocData(.MallocLike, 3, 0, 1, cNewAligned);
		case .ZnwmSt11alignValTRKSt9nothrowT12HotColdT, .ZnamSt11alignValTRKSt9nothrowT12HotColdT:
			return AllocData(.MallocLike, 4, 0, 1, cNewAligned);
		case .Znaj, .Znam: return AllocData(.OpNewLike, 1, 0, -1, cNewArray);
		case .ZnajRKSt9nothrowT, .ZnamRKSt9nothrowT: return AllocData(.MallocLike, 2, 0, -1, cNewArray);
		case .ZnajSt11alignValT, .ZnamSt11alignValT: return AllocData(.OpNewLike, 2, 0, 1, cNewArrayAligned);
		case .ZnajSt11alignValTRKSt9nothrowT, .ZnamSt11alignValTRKSt9nothrowT: return AllocData(.MallocLike, 3, 0, 1, cNewArrayAligned);
		case .MsvcNewInt, .MsvcNewLonglong: return AllocData(.OpNewLike, 1, 0, -1, cMSVCNew);
		case .MsvcNewIntNothrow, .MsvcNewLonglongNothrow: return AllocData(.MallocLike, 2, 0, -1, cMSVCNew);
		case .MsvcNewArrayInt, .MsvcNewArrayLonglong: return AllocData(.OpNewLike, 1, 0, -1, cMSVCNewArray);
		case .MsvcNewArrayIntNothrow, .MsvcNewArrayLonglongNothrow: return AllocData(.MallocLike, 2, 0, -1, cMSVCNewArray);
		case .Strdup, .DunderStrdup: return AllocData(.StrDupLike, 1, -1, -1, "malloc");
		case .Strndup, .DunderStrndup: return AllocData(.StrDupLike, 2, 1, -1, "malloc");
		case .KmpcAllocShared: return AllocData(.MallocLike, 1, 0, -1, "__kmpc_alloc_shared");
		default: return null;
		}
	}

	/// The library function called, if the call may be treated as one.
	static bool GetLibFunc(Value value, TargetLibraryInfo library, out LibFunc func)
	{
		func = default;
		let call = value as CallBase;
		return (call != null) && (library != null) && library.GetLibFunc(call, out func) && library.Has(func);
	}

	static AllocData? GetAllocData(Value value, AllocKind kind, TargetLibraryInfo library)
	{
		if (!GetLibFunc(value, library, let func))
			return null;
		let data = GetAllocData(func);
		if ((data == null) || ((data.Value.mKind & kind) != data.Value.mKind))
			return null;
		let type = ((CallBase)value).mFunctionType;
		if (!type.ReturnType.IsPointer || (type.NumParams != data.Value.mNumParams))
			return null;
		if (data.Value.mFirst >= 0)
		{
			let size = type.GetParam(data.Value.mFirst);
			if (!size.IsIntegerOf(32) && !size.IsIntegerOf(64))
				return null;
		}
		return data;
	}

	static bool HasAllocKind(Value value, AllocFnKind wanted)
	{
		let attr = GetFnAttr(value as CallBase, .AllocKind);
		return (attr != null) && ((attr.mInt & (uint64)wanted) != 0);
	}

	static IRAttribute GetFnAttr(CallBase call, AttrKind kind) => call?.mAttributes.mFn?.Get(kind) ?? call?.CalledFunction?.mAttributes.mFn?.Get(kind);

	static Value GetArgWithAttr(CallBase call, AttrKind kind)
	{
		for (int i < call.mNumArgs)
		{
			if (call.ParamHasAttr(i, kind))
				return call.GetOperand(i);
		}
		return null;
	}

	/// Allocates or reallocates.
	public static bool IsAllocation(Value value, TargetLibraryInfo library) =>
		(GetAllocData(value, .Any, library) != null) || HasAllocKind(value, .Alloc | .Realloc);
	/// Like operator new, which never returns null.
	public static bool IsNewLike(Value value, TargetLibraryInfo library) => GetAllocData(value, .OpNewLike, library) != null;
	public static bool IsMallocOrCallocLike(Value value, TargetLibraryInfo library) => GetAllocData(value, .MallocOrOpNewLike, library) != null;
	/// Allocates new memory.
	public static bool IsAllocLike(Value value, TargetLibraryInfo library) => (GetAllocData(value, .Any, library) != null) || HasAllocKind(value, .Alloc);
	public static bool IsReallocLike(Value value) => HasAllocKind(value, .Realloc);
	public static Value GetReallocatedOperand(CallBase call) => HasAllocKind(call, .Realloc) ? GetArgWithAttr(call, .AllocatedPointer) : null;
	/// The call may be removed if nothing but the matching free uses the memory.
	public static bool IsRemovableAlloc(CallBase call, TargetLibraryInfo library) => IsAllocLike(call, library);

	public static Value GetAllocAlignment(CallBase call, TargetLibraryInfo library)
	{
		let data = GetAllocData(call, .Any, library);
		return ((data != null) && (data.Value.mAlign >= 0)) ? call.GetOperand(data.Value.mAlign) : GetArgWithAttr(call, .AllocAlign);
	}

	/// Bytes a call allocates. Fails when the arguments are not constant. The mapper may replace them by constants.
	public static bool GetAllocSize(CallBase call, TargetLibraryInfo library, out APInt size, delegate Value(Value) mapper = null)
	{
		size = default;
		let width = call.Module.mDataLayout.IndexBits(call.mType.ScalarType.AddressSpace);
		int first, second = -1;
		if (let data = GetAllocData(call, .Any, library))
		{
			if (data.mKind == .StrDupLike)
			{
				size = APInt(width, ValueTracking.GetStringLength(call.GetOperand(0)));
				if (size.IsZero)
					return false;
				if (data.mFirst > 0)
				{
					let operand = call.GetOperand(data.mFirst);
					let limit = ((mapper != null) ? mapper(operand) : operand) as ConstantInt;
					if (limit == null)
						return false;
					let maxSize = limit.mValue.ZExtOrTrunc(width);
					if (size.UGt(maxSize))
						size = maxSize + APInt(width, 1);
				}
				return true;
			}
			first = data.mFirst;
		}
		else
		{
			let attr = GetFnAttr(call, .AllocSize);
			if (attr == null)
				return false;
			first = (.)(attr.mInt >> 32);
			if ((uint32)attr.mInt != uint32.MaxValue)
				second = (uint32)attr.mInt;
		}

		bool GetArg(int index, out APInt value)
		{
			value = default;
			let operand = call.GetOperand(index);
			let arg = ((mapper != null) ? mapper(operand) : operand) as ConstantInt;
			if ((arg == null) || (arg.mValue.ActiveBits > width))
				return false;
			value = arg.mValue.ZExtOrTrunc(width);
			return true;
		}
		if (!GetArg(first, out size))
			return false;
		if (second < 0)
			return true;
		if (!GetArg(second, let count))
			return false;
		size = size.UMulOv(count, let overflow);
		return !overflow;
	}

	/// What fresh memory contains, or null when that is not known.
	public static Constant GetInitialValue(Value value, TargetLibraryInfo library, IRType type)
	{
		if ((value is AllocaInst) || IsMallocOrCallocLike(value, library) || HasAllocKind(value, .Uninitialized))
			return type.mContext.GetUndef(type);
		return HasAllocKind(value, .Zeroed) ? type.mContext.GetNull(type) : null;
	}

	/// Name for the family of a function that allocates or frees, empty if it has none.
	public static StringView GetFamily(CallBase call, TargetLibraryInfo library)
	{
		if (GetLibFunc(call, library, let func))
		{
			if (let data = GetAllocData(call, .Any, library))
				return data.mFamily;
			let family = GetFreeFamily(func, ?);
			if (!family.IsEmpty)
				return family;
		}
		if (HasAllocKind(call, .Free | .Alloc | .Realloc))
			return (call.mAttributes.mFn?.Get("alloc-family") ?? call.CalledFunction?.mAttributes.mFn?.Get("alloc-family"))?.mString ?? "";
		return default;
	}

	static StringView GetFreeFamily(LibFunc func, out int numParams)
	{
		numParams = 1;
		switch (func)
		{
		case .ZdlPv: return cNew;
		case .ZdaPv: return cNewArray;
		case .MsvcDeletePtr32, .MsvcDeletePtr64: return cMSVCNew;
		case .MsvcDeleteArrayPtr32, .MsvcDeleteArrayPtr64: return cMSVCNewArray;
		default:
		}
		numParams = 2;
		switch (func)
		{
		case .ZdlPvj, .ZdlPvm, .ZdlPvRKSt9nothrowT: return cNew;
		case .ZdlPvSt11alignValT: return cNewAligned;
		case .ZdaPvj, .ZdaPvm, .ZdaPvRKSt9nothrowT: return cNewArray;
		case .ZdaPvSt11alignValT: return cNewArrayAligned;
		case .MsvcDeletePtr32Int, .MsvcDeletePtr64Longlong, .MsvcDeletePtr32Nothrow, .MsvcDeletePtr64Nothrow: return cMSVCNew;
		case .MsvcDeleteArrayPtr32Int, .MsvcDeleteArrayPtr64Longlong, .MsvcDeleteArrayPtr32Nothrow, .MsvcDeleteArrayPtr64Nothrow: return cMSVCNewArray;
		case .KmpcFreeShared: return "__kmpc_alloc_shared";
		default:
		}
		numParams = 3;
		switch (func)
		{
		case .ZdlPvSt11alignValTRKSt9nothrowT, .ZdlPvjSt11alignValT, .ZdlPvmSt11alignValT: return cNewAligned;
		case .ZdaPvSt11alignValTRKSt9nothrowT, .ZdaPvjSt11alignValT, .ZdaPvmSt11alignValT: return cNewArrayAligned;
		default: return default;
		}
	}

	/// The function, which the name says is a library function, frees its first argument.
	public static bool IsLibFreeFunction(IRFunction func, LibFunc known)
	{
		let type = func.mValueType;
		if (GetFreeFamily(known, let numParams).IsEmpty)
		{
			let kind = func.mAttributes.mFn?.Get(.AllocKind);
			return (kind != null) && ((kind.mInt & (uint64)AllocFnKind.Free) != 0);
		}
		return type.ReturnType.IsVoid && (type.NumParams == numParams) && type.GetParam(0).IsPointer;
	}

	/// The memory that a call frees, or null.
	public static Value GetFreedOperand(CallBase call, TargetLibraryInfo library)
	{
		if (GetLibFunc(call, library, let func) && IsLibFreeFunction(call.CalledFunction, func))
			return call.GetOperand(0);
		return HasAllocKind(call, .Free) ? GetArgWithAttr(call, .AllocatedPointer) : null;
	}

	/// The size of the object that a pointer is the start of. With roundToAlign it includes the padding behind it. Fails for
	/// objects of a scalable or unknown size.
	public static bool GetObjectSize(Value pointer, DataLayout layout, TargetLibraryInfo library, bool nullIsUnknownSize, bool roundToAlign, out uint64 size,
		bool isMinimum = false)
	{
		size = 0;
		bool Aligned(uint64 bytes, uint64 align, out uint64 size)
		{
			size = (roundToAlign && (align != 0)) ? MathExtras.AlignTo(bytes, align) : bytes;
			return true;
		}
		if (pointer is UndefValue)
			return true;
		if (pointer is ConstantPointerNull)
			return !nullIsUnknownSize && (pointer.mType.AddressSpace == 0);
		if (let global = pointer as GlobalVariable)
		{
			let type = global.mValueType;
			if (!type.IsSized || (global.mLinkage == .ExternalWeak) || (!isMinimum && ((global.Initializer == null) || global.IsInterposable)) || (type.IsScalable && !isMinimum))
				return false;
			return Aligned(layout.AllocSize(type), global.mAlign, out size);
		}
		if (let argument = pointer as Argument)
		{
			let type = argument.InMemoryType;
			if ((type == null) || !type.IsSized || type.IsScalable)
				return false;
			return Aligned(layout.AllocSize(type), argument.mFunc.mAttributes.GetParam(argument.mIndex)?.Get(.Alignment)?.mInt ?? 0, out size);
		}
		if (let alloca = pointer as AllocaInst)
		{
			if (!alloca.GetAllocationSize(layout, let bytes))
				return false;
			return (isMinimum || !alloca.mAllocatedType.IsScalable) && Aligned(bytes, alloca.mAlign, out size);
		}
		if (let call = pointer as CallBase)
		{
			if (!GetAllocSize(call, library, let bytes))
				return false;
			if (bytes.ActiveBits > 64)
				return false;
			size = bytes.ZExtValue;
			return true;
		}
		return false;
	}
}
