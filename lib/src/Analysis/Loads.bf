// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/Loads.cpp (pointers that are safe to load from, values that are already loaded). Facts from assume bundles are not used.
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

	/// The value at a pointer that an earlier load or store or memset gives.
	static Value GetAvailableLoadStore(Instruction inst, Value pointer, IRType accessType, bool atLeastAtomic, DataLayout layout, ref bool isLoadCSE)
	{
		if ((inst.mOpcode == .Load) || (inst.mOpcode == .Store))
		{
			let access = (MemoryInst)inst;
			// We can value forward from an atomic to a non-atomic, but not the other way around.
			if (!access.IsAtomic && atLeastAtomic)
				return null;
			if (!AreEquivalentAddresses(access.Pointer.StripPointerCasts(), pointer))
				return null;
			if (inst.mOpcode == .Load)
			{
				if (!Instruction.IsBitOrNoopPointerCastable(access.mType, accessType, layout))
					return null;
				isLoadCSE = true;
				return access;
			}

			isLoadCSE = false;
			let value = access.GetOperand(0);
			if (Instruction.IsBitOrNoopPointerCastable(value.mType, accessType, layout))
				return value;
			if (TypeSize.IsKnownLE(layout.TypeSizeInBits(accessType), layout.TypeSizeInBits(value.mType)))
			{
				if (let constant = value as Constant)
					return ConstantFolding.ConstantFoldLoadFromConst(constant, accessType, layout);
			}
			return null;
		}

		if (let memset = InstCast.AsMemSetInst(inst))
		{
			// Don't forward from (non-atomic) memset to atomic load.
			if (atLeastAtomic)
				return null;
			// Only handle constant memsets.
			let value = memset.GetOperand(1) as ConstantInt;
			let length = memset.GetOperand(2) as ConstantInt;
			if ((value == null) || (length == null))
				return null;

			let storeBase = ValueTracking.GetPointerBaseWithConstantOffset(memset.GetOperand(0), let storeOffset, layout);
			let loadBase = ValueTracking.GetPointerBaseWithConstantOffset(pointer, let loadOffset, layout);
			if ((storeBase != loadBase) || (loadOffset < storeOffset))
				return null;
			isLoadCSE = false;
			let loadTypeSize = layout.TypeSizeInBits(accessType);
			if (loadTypeSize.IsScalable)
				return null;

			// Make sure the read bytes are contained in the memset.
			int loadSize = (int)loadTypeSize;
			if ((length.mValue * APInt(length.mValue.Width, 8)).ULt((uint64)(loadSize + (loadOffset - storeOffset) * 8)))
				return null;
			let splat = (loadSize >= 8) ? APInt.Splat(loadSize, value.mValue) : value.mValue.Trunc(loadSize);
			let constant = ConstantInt.Get(inst.Context.GetInt(loadSize), splat);
			return Instruction.IsBitOrNoopPointerCastable(constant.mType, accessType, layout) ? constant : null;
		}
		return null;
	}

	/// Scans backwards over a few instructions for a value that the load can use instead.
	public static Value FindAvailableLoadedValue(MemoryInst load, AAQuery analysis, ref bool isLoadCSE, int maxInstsToScan = 6)
	{
		if (load.IsVolatile || (load.mOrdering > .Unordered))
			return null;
		let layout = load.DataLayout;
		let pointer = load.Pointer.StripPointerCasts();

		// Try to find an available value first, and delay expensive alias analysis queries until later.
		Value available = null;
		let mustNotAlias = scope List<Instruction>();
		int left = maxInstsToScan;
		for (var inst = load.mPrev; inst != null; inst = inst.mPrev)
		{
			if (inst.IsDebugOrPseudoInst)
				continue;
			if (left-- == 0)
				return null;
			available = GetAvailableLoadStore(inst, pointer, load.mType, load.IsAtomic, layout, ref isLoadCSE);
			if (available != null)
				break;
			if (inst.MayWriteMemory)
				mustNotAlias.Add(inst);
		}

		if (available != null)
		{
			let location = MemoryLocation.Get(load);
			for (let inst in mustNotAlias)
			{
				if (analysis.GetModRefInfo(inst, location).IsMod)
					return null;
			}
		}
		return available;
	}

	/// Scans backwards from position, or from the end if it is null, for a value at the location. Afterwards position is where
	/// the scan stopped: the first instruction of the block if there was nothing in the way.
	public static Value FindAvailablePtrLoadStore(MemoryLocation location, IRType accessType, bool atLeastAtomic, BasicBlock block, ref Instruction position,
		int maxInstsToScan, AAQuery analysis, ref bool isLoadCSE, ref int numScanned)
	{
		static bool IsObject(Value value) => (value is AllocaInst) || (value is GlobalVariable);

		let layout = block.mFunc.DataLayout;
		let pointer = location.mPtr.StripPointerCasts();
		int left = maxInstsToScan;
		while (position != block.mFirst)
		{
			let inst = (position != null) ? position.mPrev : block.mLast;
			if (inst.IsDebugOrPseudoInst)
			{
				position = inst;
				continue;
			}
			numScanned++;
			if (left-- == 0)
				return null;
			let available = GetAvailableLoadStore(inst, pointer, accessType, atLeastAtomic, layout, ref isLoadCSE);
			if (available != null)
			{
				position = inst;
				return available;
			}
			if (inst.mOpcode == .Store)
			{
				let target = ((MemoryInst)inst).Pointer.StripPointerCasts();
				let areDifferent = IsObject(pointer) && IsObject(target) && (pointer != target);
				if (!areDifferent && analysis.GetModRefInfo(inst, location).IsMod)
					return null;
			}
			else if (inst.MayWriteMemory && analysis.GetModRefInfo(inst, location).IsMod)
				return null;
			position = inst;
		}
		return null;
	}

	/// Whether accesses at constant distances from the same object do not touch the same bytes.
	static bool AreDisjoint(Value load, IRType loadType, Value store, IRType storeType, DataLayout layout)
	{
		var loadOffset = APInt(layout.IndexBits(load.mType.AddressSpace), 0);
		var storeOffset = APInt(layout.IndexBits(store.mType.AddressSpace), 0);
		if (load.StripAndAccumulateConstantOffsets(layout, ref loadOffset, false) != store.StripAndAccumulateConstantOffsets(layout, ref storeOffset, false))
			return false;
		let loadRange = ConstantRange(loadOffset, loadOffset + APInt(loadOffset.Width, layout.StoreSize(loadType)));
		return loadRange.IntersectWith(.(storeOffset, storeOffset + APInt(storeOffset.Width, layout.StoreSize(storeType)))).IsEmptySet;
	}

	/// The same in the whole block, and with only simple rules about aliases.
	public static Value FindLoadedValueSimply(MemoryInst load)
	{
		if (load.IsVolatile || (load.mOrdering > .Unordered))
			return null;
		let layout = load.DataLayout;
		let pointer = load.Pointer.StripPointerCasts();
		static bool IsObject(Value value) => (value is AllocaInst) || (value is GlobalVariable);
		for (var inst = load.mPrev; inst != null; inst = inst.mPrev)
		{
			if (inst.IsDebugOrPseudoInst)
				continue;
			bool isLoadCSE = false;
			if (let available = GetAvailableLoadStore(inst, pointer, load.mType, load.IsAtomic, layout, ref isLoadCSE))
				return available;
			if (inst.mOpcode == .Store)
			{
				let store = (MemoryInst)inst;
				let target = store.Pointer.StripPointerCasts();
				if (IsObject(pointer) && IsObject(target) && (pointer != target))
					continue;
				if (!AreDisjoint(load.Pointer, load.mType, store.Pointer, store.GetOperand(0).mType, layout))
					return null;
			}
			else if (inst.MayWriteMemory)
				return null;
		}
		return null;
	}

	/// Pointer = base + index * scale + offset. The index is null when there is none.
	public struct LinearExpression
	{
		public Value mBasePtr;
		public Value mIndex;
		public APInt mScale;
		public APInt mOffset;
		public GEPNoWrapFlags mFlags = .All();

		public this(Value basePtr, int width)
		{
			mBasePtr = basePtr;
			mIndex = null;
			mScale = .(width, 0);
			mOffset = .(width, 0);
		}
	}

	/// Decompose a pointer into a linear expression. This may look through multiple GEPs.
	public static LinearExpression DecomposeLinearExpression(DataLayout layout, Value pointer)
	{
		let width = layout.IndexBits(pointer.mType.AddressSpace);
		var expr = LinearExpression(pointer, width);
		while (true)
		{
			let gep = InstCast.AsGEPOperator(expr.mBasePtr);
			if ((gep == null) || gep.GEPSourceType.IsScalable)
				return expr;

			Value varIndex = null;
			for (int i = 1; i < gep.NumOperands; i++)
			{
				let index = gep.GetOperand(i);
				if (index is ConstantInt)
					continue;
				// Only allow a single variable index. We do not bother to handle the
				// case of the same variable index appearing multiple times.
				if ((expr.mIndex != null) || (varIndex != null))
					return expr;
				varIndex = index;
			}

			// Don't return non-canonical indexes.
			if ((varIndex != null) && !varIndex.mType.IsIntegerOf(width))
				return expr;

			// We have verified that we can fully handle this GEP, so we can update Expr
			// members past this point.
			expr.mBasePtr = gep.GetOperand(0);
			expr.mFlags = expr.mFlags.IntersectForOffsetAdd(gep.GEPFlags);
			var step = GepTypes.GepTypeBegin(gep);
			for (int i = 1; i < gep.NumOperands; i++)
			{
				defer { step.Next(); }
				let index = gep.GetOperand(i);
				let constant = index as ConstantInt;
				if ((constant != null) && constant.mValue.IsZero)
					continue;
				if (step.IsStruct)
				{
					expr.mOffset += .(width, layout.GetStructLayout(step.StructType).mOffsets[(int)constant.ZExtValue]);
					continue;
				}
				// Truncate if type size exceeds index space.
				let size = APInt(64, step.GetSequentialElementStride(layout).KnownMinValue).ZExtOrTrunc(width);
				if (constant != null)
				{
					expr.mOffset += constant.mValue.SExtOrTrunc(width) * size;
					continue;
				}

				// FIXME: Also look through a mul/shl in the index.
				expr.mIndex = index;
				expr.mScale = size;
			}
		}
	}
}
