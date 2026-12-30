// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/Loads.cpp (pointers that are safe to load from).
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

static class Loads
{
	/// The memory can be read without trapping. Without a context instruction, only facts that hold everywhere count.
	public static bool IsDereferenceableAndAligned(Value pointer, uint64 align, APInt size, DataLayout layout, Instruction context = null,
		AssumptionCache assumptions = null, DominatorTree tree = null)
	{
		return IsDereferenceable(pointer, align, size, SimplifyQuery(layout, tree, assumptions, context), scope HashSet<Value>(), 16);
	}

	public static bool IsDereferenceableAndAligned(Value pointer, IRType type, uint64 align, DataLayout layout, Instruction context = null,
		AssumptionCache assumptions = null, DominatorTree tree = null)
	{
		if (!type.IsSized || type.IsScalable)
			return false;
		return IsDereferenceableAndAligned(pointer, align, APInt(layout.PointerBits(pointer.mType.AddressSpace), layout.StoreSize(type)), layout, context,
			assumptions, tree);
	}

	static bool IsDereferenceable(Value pointer, uint64 align, APInt size, SimplifyQuery query, HashSet<Value> visited, int depth)
	{
		if ((depth == 0) || !visited.Add(pointer))
			return false;
		let layout = query.mLayout;
		if (GEPOperator.Match(pointer, let gep))
		{
			var offset = APInt(layout.IndexBits(pointer.mType.AddressSpace), 0);
			if (!gep.AccumulateConstantOffset(layout, ref offset) || offset.IsNegative || !offset.URem(APInt(offset.Width, align)).IsZero)
				return false;
			return IsDereferenceable(gep.Pointer, align, offset + size.SExtOrTrunc(offset.Width), query, visited, depth - 1);
		}
		let opcode = pointer.OperatorOpcode;
		if (opcode == .BitCast)
		{
			let source = ((User)pointer).GetOperand(0);
			if (source.mType.IsPointer)
				return IsDereferenceable(source, align, size, query, visited, depth - 1);
		}
		if (opcode == .Select)
		{
			let select = (Instruction)pointer;
			return IsDereferenceable(select.GetOperand(1), align, size, query, visited, depth - 1)
				&& IsDereferenceable(select.GetOperand(2), align, size, query, visited, depth - 1);
		}
		if (IsKnownDereferenceable(pointer, size, query))
			return pointer.GetPointerAlignment(layout) >= align;
		if (let call = pointer as CallBase)
		{
			let argument = ValueTracking.GetArgumentAliasingToReturnedPointer(call, true);
			if (argument != null)
				return IsDereferenceable(argument, align, size, query, visited, depth - 1);
			// Sizes of allocations are not known yet, which loses the fact but nothing else.
		}
		if (opcode == .AddrSpaceCast)
			return IsDereferenceable(((User)pointer).GetOperand(0), align, size, query, visited, depth - 1);
		return (query.mAssumptions != null) && IsAssumedDereferenceable(pointer, align, size, query);
	}

	/// By operand bundles of llvm.assume.
	static bool IsAssumedDereferenceable(Value pointer, uint64 align, APInt size, SimplifyQuery query)
	{
		if ((query.mContext == null) || (size.ActiveBits > 64))
			return false;
		let canBeFreed = pointer.CanBeFreed;
		bool isAligned = pointer.GetPointerAlignment(query.mLayout) >= align;
		uint64 bytes = 0;
		bool isKnown = false;
		return AssumeBundles.GetKnowledgeForValue(pointer, AttrKind[?](.Dereferenceable, .Alignment), query.mAssumptions, scope [&](knowledge, assume, bundle) =>
			{
				if (!ValueTracking.IsValidAssumeForContext(assume, query.mContext, query.mTree))
					return false;
				if (knowledge.mAttrKind.Value == .Alignment)
					isAligned |= knowledge.mArgValue >= align;
				else if (!canBeFreed || ValueTracking.WillNotFreeBetween(assume, query.mContext))
				{
					isKnown = true;
					bytes = Math.Max(bytes, knowledge.mArgValue);
				}
				return isAligned && isKnown && (bytes >= size.ZExtValue);
			}).IsValid;
	}

	static bool IsKnownDereferenceable(Value pointer, APInt size, SimplifyQuery query)
	{
		let bytes = pointer.GetDereferenceableBytes(query.mLayout, let canBeNull);
		if ((size.ActiveBits > 64) || (size.ZExtValue > bytes))
			return false;
		if (canBeNull && !ValueTracking.IsKnownNonZero(pointer, query))
			return false;
		// What an instruction returns is dereferenceable from there on.
		if ((pointer is Instruction) && !(pointer is AllocaInst))
			return (query.mContext != null) && ValueTracking.IsValidAssumeForContext((.)pointer, query.mContext, query.mTree);
		return true;
	}

	static bool SuppressSpeculation(Instruction context)
	{
		let attributes = context.Func.mAttributes;
		return attributes.HasFn(.SanitizeThread) || attributes.HasFn(.SanitizeAddress) || attributes.HasFn(.SanitizeHWAddress);
	}

	/// The load must stay where it is, for a sanitizer or another thread to see.
	public static bool MustSuppressSpeculation(MemoryInst load) => load.IsVolatile || (load.mOrdering > .Unordered) || SuppressSpeculation(load);

	static bool AreEquivalentAddresses(Value a, Value b)
	{
		if (a == b)
			return true;
		let instA = a as Instruction, instB = b as Instruction;
		return (instA != null) && (instB != null) && (instA.mOpcode.IsCast || (instA.mOpcode == .PHI) || (instA.mOpcode == .GetElementPtr))
			&& instA.IsIdenticalToWhenDefined(instB);
	}

	/// The memory can be read in front of scanFrom: either always, or because the same block already accessed it.
	public static bool IsSafeToLoadUnconditionally(Value pointer, uint64 align, APInt size, DataLayout layout, Instruction scanFrom,
		AssumptionCache assumptions = null, DominatorTree tree = null)
	{
		if (IsDereferenceableAndAligned(pointer, align, size, layout, (tree != null) ? scanFrom : null, assumptions, tree)
			&& ((scanFrom == null) || !SuppressSpeculation(scanFrom)))
			return true;
		if ((scanFrom == null) || (size.Width > 64))
			return false;
		let address = pointer.StripPointerCasts();
		for (var inst = scanFrom.mPrev; inst != null; inst = inst.mPrev)
		{
			// The call may free the memory.
			if ((inst.mOpcode == .Call) && inst.MayWriteMemory && !((CallBase)inst).IsLifetimeMarker)
				return false;
			if (((inst.mOpcode != .Load) && (inst.mOpcode != .Store)) || inst.IsVolatile)
				continue;
			let access = (MemoryInst)inst;
			if (access.mAlign < align)
				continue;
			if (((access.Pointer == address) || AreEquivalentAddresses(access.Pointer.StripPointerCasts(), address))
				&& (size.ZExtValue <= layout.StoreSize(access.AccessType)))
				return true;
		}
		return false;
	}

	public static bool IsSafeToLoadUnconditionally(Value pointer, IRType type, uint64 align, DataLayout layout, Instruction scanFrom,
		AssumptionCache assumptions = null, DominatorTree tree = null)
	{
		if (type.IsScalable)
			return false;
		return IsSafeToLoadUnconditionally(pointer, align, APInt(layout.IndexBits(pointer.mType.AddressSpace), layout.StoreSize(type)), layout, scanFrom,
			assumptions, tree);
	}

	/// Whether users of from may use to instead where both are equal, in spite of their provenance.
	public static bool CanReplacePointersIfEqual(Value from, Value to, DataLayout layout)
	{
		if (!from.mType.IsPtrOrPtrVector)
			return true;
		// This is not strictly correct, but retains important optimizations.
		if (to is ConstantPointerNull)
			return true;
		if ((to is Constant) && to.mType.IsPointer && IsDereferenceableAndAligned(to, to.Context.GetInt(8), 1, layout))
			return true;
		return ValueTracking.GetUnderlyingObjectAggressive(from) == ValueTracking.GetUnderlyingObjectAggressive(to);
	}

	/// The same for one use, whose result may only depend on the address.
	public static bool CanReplacePointersInUseIfEqual(Use* use, Value to, DataLayout layout)
	{
		let type = to.mType;
		if (!type.IsPtrOrPtrVector)
			return true;
		if ((use.mUser as CallBase)?.IsLifetimeMarker == true)
			return false;
		if (CanReplacePointersIfEqual(use.mValue, to, layout))
			return true;
		let hasNonAddressBits = layout.IndexBits(type.AddressSpace) != layout.PointerBits(type.AddressSpace);
		int limit = 40;
		let worklist = scope List<User>()..Add(use.mUser);
		let visited = scope HashSet<User>();
		while (!worklist.IsEmpty && (--limit > 0))
		{
			let user = worklist.PopBack();
			if (!visited.Add(user))
				continue;
			let opcode = (user as Instruction)?.mOpcode ?? .Ret;
			if ((opcode == .ICmp) || (opcode == .PtrToAddr) || (!hasNonAddressBits && (opcode == .PtrToInt)))
				continue;
			if ((opcode != .PHI) && (opcode != .Select))
				return false;
			for (let next in user.Uses)
				worklist.Add(next.mUser);
		}
		return limit != 0;
	}
}
