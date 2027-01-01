// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/TargetLoweringBase.cpp (the choice of library calls), LibcallLoweringInfo.cpp and llvm/lib/IR/RuntimeLibcalls.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.TargetParser;

namespace BeefLLVM.CodeGen;

extension RTLIB
{
	public const RTLIB UNKNOWN_LIBCALL = (.)uint16.MaxValue;

	static Dictionary<StringView, RTLIB> sByKey = new .() ~ delete _;

	static this()
	{
		for (int i < cCount)
			sByKey[sKeys[i]] = (.)i;
	}

	public bool IsKnown => this != UNKNOWN_LIBCALL;

	/// The names follow a pattern: what the call does, then the types or the size in bytes.
	public static RTLIB Find(StringView name) => sByKey.TryGetValue(name, let call) ? call : UNKNOWN_LIBCALL;

	static RTLIB Conversion(StringView operation, EVT from, EVT to)
	{
		if (!from.IsSimple || !to.IsSimple || from.IsVector || to.IsVector)
			return UNKNOWN_LIBCALL;
		let name = scope String()..AppendF($"{operation}_{from}_{to}");
		name.ToUpper();
		return Find(name);
	}

	/// The function for a floating-point type, such as SIN_F64.
	public static RTLIB GetFP(StringView operation, EVT type)
	{
		if (!type.IsSimple || type.IsVector)
			return UNKNOWN_LIBCALL;
		let name = scope String()..AppendF($"{operation}_{type}");
		name.ToUpper();
		return Find(name);
	}

	public static RTLIB GetFPExt(EVT from, EVT to) => Conversion("FPEXT", from, to);
	public static RTLIB GetFPRound(EVT from, EVT to) => Conversion("FPROUND", from, to);
	public static RTLIB GetFPToSInt(EVT from, EVT to) => Conversion("FPTOSINT", from, to);
	public static RTLIB GetFPToUInt(EVT from, EVT to) => Conversion("FPTOUINT", from, to);
	public static RTLIB GetSIntToFP(EVT from, EVT to) => Conversion("SINTTOFP", from, to);
	public static RTLIB GetUIntToFP(EVT from, EVT to) => Conversion("UINTTOFP", from, to);

	public static RTLIB Sized(StringView operation, uint64 bytes) => Find(scope String()..AppendF($"{operation}_{bytes}"));
	public static RTLIB GetMemcpyElementUnorderedAtomic(uint64 elementSize) => Sized("MEMCPY_ELEMENT_UNORDERED_ATOMIC", elementSize);
	public static RTLIB GetMemmoveElementUnorderedAtomic(uint64 elementSize) => Sized("MEMMOVE_ELEMENT_UNORDERED_ATOMIC", elementSize);
	public static RTLIB GetMemsetElementUnorderedAtomic(uint64 elementSize) => Sized("MEMSET_ELEMENT_UNORDERED_ATOMIC", elementSize);

	/// The functions of compiler-rt for atomic operations that choose the instructions at run time.
	public static RTLIB GetOutlineAtomic(int32 opcode, AtomicOrdering ordering, MVT type)
	{
		if (!type.IsScalarInteger)
			return UNKNOWN_LIBCALL;
		StringView operation;
		switch (opcode)
		{
		case ISD.ATOMIC_CMP_SWAP: operation = "CAS";
		case ISD.ATOMIC_SWAP: operation = "SWP";
		case ISD.ATOMIC_LOAD_ADD: operation = "LDADD";
		case ISD.ATOMIC_LOAD_OR: operation = "LDSET";
		case ISD.ATOMIC_LOAD_CLR: operation = "LDCLR";
		case ISD.ATOMIC_LOAD_XOR: operation = "LDEOR";
		default: return UNKNOWN_LIBCALL;
		}
		StringView order;
		switch (ordering)
		{
		case .Monotonic: order = "RELAX";
		case .Acquire: order = "ACQ";
		case .Release: order = "REL";
		case .AcquireRelease, .SequentiallyConsistent: order = "ACQ_REL";
		default: return UNKNOWN_LIBCALL;
		}
		return Find(scope String()..AppendF($"OUTLINE_ATOMIC_{operation}{type.Bits / 8}_{order}"));
	}

	public static RTLIB GetSync(int32 opcode, MVT type)
	{
		if (!type.IsScalarInteger)
			return UNKNOWN_LIBCALL;
		StringView operation;
		switch (opcode)
		{
		case ISD.ATOMIC_SWAP: operation = "SYNC_LOCK_TEST_AND_SET";
		case ISD.ATOMIC_CMP_SWAP: operation = "SYNC_VAL_COMPARE_AND_SWAP";
		case ISD.ATOMIC_LOAD_ADD: operation = "SYNC_FETCH_AND_ADD";
		case ISD.ATOMIC_LOAD_SUB: operation = "SYNC_FETCH_AND_SUB";
		case ISD.ATOMIC_LOAD_AND: operation = "SYNC_FETCH_AND_AND";
		case ISD.ATOMIC_LOAD_OR: operation = "SYNC_FETCH_AND_OR";
		case ISD.ATOMIC_LOAD_XOR: operation = "SYNC_FETCH_AND_XOR";
		case ISD.ATOMIC_LOAD_NAND: operation = "SYNC_FETCH_AND_NAND";
		case ISD.ATOMIC_LOAD_MAX: operation = "SYNC_FETCH_AND_MAX";
		case ISD.ATOMIC_LOAD_UMAX: operation = "SYNC_FETCH_AND_UMAX";
		case ISD.ATOMIC_LOAD_MIN: operation = "SYNC_FETCH_AND_MIN";
		case ISD.ATOMIC_LOAD_UMIN: operation = "SYNC_FETCH_AND_UMIN";
		default: return UNKNOWN_LIBCALL;
		}
		return Sized(operation, (uint64)type.Bits / 8);
	}
}

extension RTLIB
{
	/// Which conditions of the table hold, with bit 0 set. The order is that of CONDITIONS in scripts/gen/runtime_libcalls.py.
	static uint32 GetConditions(Triple triple, ExceptionModel model)
	{
		let isVisualStudio = triple.IsWindowsMSVC || triple.IsWindowsItanium;
		let hasSinCos = triple.IsGNUEnvironment || triple.mOS.StartsWith("fuchsia") || triple.IsAndroid;
		let isNative = (triple.IsWindows || triple.IsUEFI) && !triple.IsCygMing;
		let isOpenBSD = triple.mOS.StartsWith("openbsd");
		bool[?] holds = .(true,
			model != .SjLj,
			true,
			model == .SjLj,
			isVisualStudio,
			!isVisualStudio,
			!triple.IsDarwin,
			(!triple.IsWindows || triple.IsCygMing) && !triple.IsGNUEnvironment,
			hasSinCos,
			hasSinCos || triple.IsPS,
			!isOpenBSD && !isVisualStudio,
			triple.IsCygMing && !triple.IsX86_64,
			triple.IsCygMing && triple.IsX86_64,
			triple.IsGNUEnvironment,
			!triple.IsMSVCRT,
			!triple.IsWindows || triple.IsCygMing,
			!triple.IsPS,
			isOpenBSD,
			isNative && !triple.IsX86_64,
			isNative && triple.IsX86_64);
		uint32 mask = 0;
		for (int i < holds.Count)
		{
			if (holds[i])
				mask |= (uint32)1 << i;
		}
		return mask;
	}

	/// The names by call for conditions, where bit 31 stands for 64-bit targets. Empty if there is no such function.
	static Dictionary<uint32, StringView[]> sNames = new .() ~ DeleteDictionaryAndValues!(_);

	public static StringView[] GetNames(Triple triple, ExceptionModel model, bool is32Bit)
	{
		let conditions = GetConditions(triple, model);
		if (sNames.TryGetValue(conditions | (is32Bit ? 0 : (1U << 31)), let known))
			return known;
		let names = new StringView[cCount];
		for (let impl in RuntimeLibcallImpls.sImpls)
		{
			if ((((is32Bit ? impl.mask32 : impl.mask64) & conditions) != 0) && names[(int)impl.call].IsEmpty)
				names[(int)impl.call] = impl.name;
		}
		sNames[conditions | (is32Bit ? 0 : (1U << 31))] = names;
		return names;
	}
}

extension TargetLoweringBase
{
	StringView[] mLibcallNames;

	/// The symbol of a library function, or empty if the target has none.
	public virtual StringView GetLibcallName(RTLIB call)
	{
		if (!call.IsKnown)
			return "";
		if (mLibcallNames == null)
			mLibcallNames = RTLIB.GetNames(Triple((mTM == null) ? "x86_64-unknown-linux-gnu" : mTM.mTriple), (mTM == null) ? .DwarfCFI : mTM.mOptions.mExceptionModel, mIs32Bit);
		return mLibcallNames[(int)call];
	}

	public virtual uint32 GetLibcallCallingConv(RTLIB call)
	{
		// These functions of the C runtime for 32-bit Windows take their arguments off the stack.
		switch (GetLibcallName(call))
		{
		case "_allmul", "_alldiv", "_allrem", "_aulldiv", "_aullrem": return CallingConv.cX86StdCall;
		default: return CallingConv.cC;
		}
	}
	public bool HasLibcall(RTLIB call) => !GetLibcallName(call).IsEmpty;
	/// memmove stands in for memcpy where there is none.
	public RTLIB MemcpyLibcall => HasLibcall(.MEMCPY) ? .MEMCPY : .MEMMOVE;
}
