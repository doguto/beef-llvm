// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/Statepoint.h, llvm/lib/IR/{Statepoint,GCStrategy,BuiltinGCs}.cpp
using System;
using System.Collections;

namespace BeefLLVM.IR;

/// Flags of llvm.experimental.gc.statepoint.
static class StatepointFlags
{
	public const uint64 cNone = 0;
	/// Indicates that this statepoint is a transition from GC-aware code to code that is not GC-aware.
	public const uint64 cGCTransition = 1;
	/// Mark the deopt arguments associated with the statepoint as only being "live-in". By default, deopt arguments are "live-through".
	public const uint64 cDeoptLiveIn = 2;
}

/// Of llvm.experimental.gc.statepoint and the calls that use its token.
extension CallBase
{
	const int cStatepointCallArgsBegin = 5;
	/// The number of a statepoint for a call with a bundle for deoptimization that gives none.
	public const uint64 cDeoptBundleStatepointID = 0xABCDEF0F;

	static uint64 ConstantOf(Value value) => ((ConstantInt)value).ZExtValue;

	public bool IsStatepoint => IntrinsicID == .ExperimentalGcStatepoint;
	public bool IsGCRelocate => IntrinsicID == .ExperimentalGcRelocate;
	public bool IsGCResult => IntrinsicID == .ExperimentalGcResult;

	public uint64 StatepointID => ConstantOf(GetOperand(0));
	public int StatepointPatchBytes => (int)ConstantOf(GetOperand(1));
	/// What the statepoint really calls.
	public Value StatepointCallee => GetOperand(2);
	public int NumStatepointCallArgs => (int)ConstantOf(GetOperand(3));
	public uint64 StatepointFlags => ConstantOf(GetOperand(4));
	public int StatepointCallArgsBegin => cStatepointCallArgsBegin;
	public IRType StatepointReturnType => GetParamType(2, .ElementType).ReturnType;

	/// The values of a bundle. There are none without the bundle.
	public void GetBundleInputs(StringView tag, List<Value> result)
	{
		let found = GetOperandBundle(tag);
		if (found == null)
			return;
		let bundle = found.Value;
		for (int i < bundle.mCount)
			result.Add(GetBundleInput(bundle, i));
	}

	/// The relocations after a statepoint, also those on the path for exceptions.
	public void GetGCRelocates(List<CallBase> result)
	{
		void AddUsers(Value value)
		{
			for (let use in value.Uses)
			{
				let call = use.mUser as CallBase;
				if ((call != null) && call.IsGCRelocate)
					result.Add(call);
			}
		}
		AddUsers(this);
		if (mOpcode != .Invoke)
			return;
		// We need to scan through exceptional relocations if it is invoke statepoint. Search for relocations in landing pad's users.
		if (let landingPad = UnwindDest.FirstNonPHI as LandingPadInst)
			AddUsers(landingPad);
	}

	static uint64? ParseDirective(StringView text)
	{
		if (text.IsEmpty)
			return null;
		uint64 result = 0;
		for (let c in text.RawChars)
		{
			if (!c.IsDigit || (result > (uint64.MaxValue - 9) / 10))
				return null;
			result = result * 10 + (uint64)(c - '0');
		}
		return result;
	}

	/// The numbers that a frontend asks for if the call becomes a statepoint, or null.
	public void GetStatepointDirectives(out uint64? id, out int? patchBytes)
	{
		// What the callee says does not count.
		let givenID = mAttributes.mFn?.Get("statepoint-id");
		id = (givenID != null) ? ParseDirective(givenID.mString ?? "") : null;
		let givenBytes = mAttributes.mFn?.Get("statepoint-num-patch-bytes");
		let count = (givenBytes != null) ? ParseDirective(givenBytes.mString ?? "") : null;
		patchBytes = null;
		if (count.HasValue && (count.Value <= uint32.MaxValue))
			patchBytes = (int)count.Value;
	}
}

/// What the garbage collectors that are built in want.
static class GCStrategy
{
	public static bool IsKnown(StringView name)
	{
		switch (name)
		{
		case "coreclr", "erlang", "ocaml", "shadow-stack", "statepoint-example": return true;
		default: return false;
		}
	}

	/// Whether calls are statepoints rather than safe points with labels.
	public static bool UsesStatepoints(StringView name) => (name == "coreclr") || (name == "statepoint-example");

	/// Whether the collector manages what a pointer of the type refers to, or null if it does not tell.
	public static bool? IsGCManagedPointer(StringView name, IRType type)
	{
		if (!UsesStatepoints(name))
			return null;
		// For the sake of this example GC, we arbitrarily pick addrspace(1) as our GC managed heap. We know that a pointer into this heap needs to be
		// updated and that no other pointer does.
		// Vectors of pointers never count as managed.
		return type.IsPointer && (type.AddressSpace == 1);
	}

	/// Whether tables for the collector are written with the code.
	public static bool UsesMetadata(StringView name) => (name == "erlang") || (name == "ocaml");
}
