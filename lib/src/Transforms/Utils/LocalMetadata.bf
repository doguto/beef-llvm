// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the functions for metadata in llvm/lib/Transforms/Utils/Local.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

extension Local
{
	/// Makes the metadata of kept true for both instructions, of which kept replaces dropped. If it moves, it may no longer
	/// be where its metadata held. With onlyAliasing, the rest of its metadata stays as it is.
	static void CombineMetadata(Instruction kept, Instruction dropped, bool moves, bool onlyAliasing = false)
	{
		if (kept.mMetadata != null)
		{
			let attachments = scope List<MDAttachment>(kept.mMetadata.GetEnumerator());
			for (let attachment in attachments)
			{
				let kind = (MDKind)attachment.mKind;
				let a = attachment.mNode, b = dropped.GetMetadata(attachment.mKind);
				// Poison instead of undefined behavior does no harm where the instruction stays.
				let isStrict = !onlyAliasing && (moves || !kept.HasMetadataOf((.)MDKind.NoUndef));
				MDNode combined = a;
				switch (kind)
				{
				case .Dbg, .InvariantGroup, .Prof, .MMRA, .MemProf, .CallSite, .PreserveAccessIndex: continue;
				case .DIAssignID:
					if (!onlyAliasing)
						MergeAssignIDs(kept, dropped);
					continue;
				case .TBAA:
					if (moves)
						combined = TypeBasedAA.GetMostGeneric(b, a);
				case .AliasScope:
					if (moves)
						combined = MetadataMerge.AliasScope(b, a);
				case .NoAlias, .MemParallelLoopAccess:
					if (moves)
						combined = MetadataMerge.Intersect(b, a);
				case .AccessGroup:
					if (moves)
						combined = MetadataMerge.AccessGroups(kept, dropped);
				case .Range:
					if (isStrict)
						combined = MetadataMerge.Range(b, a);
				case .FPMath:
					if (!onlyAliasing)
						combined = MetadataMerge.FPMath(b, a);
				case .InvariantLoad:
					if (moves)
						combined = b;
				case .NonNull:
					if (isStrict)
						combined = b;
				case .CalleeType:
					if (!onlyAliasing)
						combined = MetadataMerge.CalleeType(a, b);
				case .Align:
					if (isStrict)
						combined = MetadataMerge.Smaller(b, a);
				case .Dereferenceable, .DereferenceableOrNull:
					if (!onlyAliasing && moves)
						combined = MetadataMerge.Smaller(b, a);
				case .NoUndef:
					if (!onlyAliasing && moves)
						combined = b;
				case .NonTemporal:
					if (!onlyAliasing)
						combined = b;
				case .NoAliasAddrSpace:
					if (moves)
						combined = MetadataMerge.NoAliasAddrSpace(b, a);
				case .NoSanitize: combined = b;
				case .Captures: combined = MetadataMerge.Captures(kept.Context, b, a);
				case .AllocToken: combined = (a == b) ? a : null;
				default: combined = null;
				}
				if (combined != a)
					kept.SetMetadata(attachment.mKind, combined);
			}
		}

		// These may come from the dropped instruction alone.
		if (let group = dropped.GetMetadata((.)MDKind.InvariantGroup))
		{
			if ((kept.mOpcode == .Load) || (kept.mOpcode == .Store))
				kept.SetMetadata((.)MDKind.InvariantGroup, group);
		}
		void Merge(MDKind kind, delegate MDNode(MDNode, MDNode) combine)
		{
			let a = kept.GetMetadata((.)kind), b = dropped.GetMetadata((.)kind);
			if ((a != null) || (b != null))
				kept.SetMetadata((.)kind, combine(a, b));
		}
		Merge(.MMRA, scope (a, b) => MetadataMerge.MMRA(kept.Context, b, a));
		if (onlyAliasing)
			return;
		// Upstream keeps the first of several contexts.
		Merge(.MemProf, scope (a, b) => a ?? b);
		Merge(.CallSite, scope (a, b) => a ?? b);
		Merge(.Prof, scope (a, b) => MetadataMerge.Prof(a, b, kept, dropped));
	}

	/// Debug records of both instructions refer to the same store from now on.
	static void MergeAssignIDs(Instruction kept, Instruction dropped)
	{
		let merged = dropped.GetMetadata((.)MDKind.DIAssignID);
		let old = kept.GetMetadata((.)MDKind.DIAssignID);
		if ((merged == null) || (old == null) || (merged == old))
			return;
		if (old.mDbgUsers != null)
		{
			for (let record in scope List<DbgRecord>(old.mDbgUsers.GetEnumerator()))
				record.SetArg(3, merged);
		}
		for (let block in kept.Func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.GetMetadata((.)MDKind.DIAssignID) == old)
					inst.SetMetadata((.)MDKind.DIAssignID, merged);
			}
		}
	}

	/// A new store takes the place of others: debug records of any of them refer to it from now on.
	public static void MergeDIAssignID(Instruction merged, params Span<Instruction> replaced)
	{
		MDNode node = null;
		Instruction first = null;
		for (let inst in replaced)
		{
			let current = inst.GetMetadata((.)MDKind.DIAssignID);
			if (current == null)
				continue;
			if (node == null)
			{
				node = current;
				first = inst;
				continue;
			}
			MergeAssignIDs(inst, first);
		}
		if (node != null)
			merged.SetMetadata((.)MDKind.DIAssignID, node);
	}

	/// For an instruction that replaces an equal one that it dominates.
	public static void CombineMetadataForCSE(Instruction kept, Instruction dropped, bool moves) => CombineMetadata(kept, dropped, moves);

	/// For an access that takes over the work of another one.
	public static void CombineAAMetadata(Instruction kept, Instruction dropped) => CombineMetadata(kept, dropped, true, true);

	/// Makes a value that replaces inst no more restrictive than inst was.
	public static void PatchReplacementInstruction(Instruction inst, Value value)
	{
		let replacement = value as Instruction;
		if (replacement == null)
			return;
		CallBase overflow = null;
		if (IsOverflowingBinaryOperator(replacement) && Match(inst, m_ExtractValue(m_WithOverflowInst(ref overflow))))
			replacement.DropPoisonGeneratingFlags();
		else if (inst.mOpcode != .Load)
			replacement.AndIRFlags(inst);
		if (let call = replacement as CallBase)
		{
			if (let other = inst as CallBase)
				call.TryIntersectAttributes(other);
		}
		CombineMetadataForCSE(replacement, inst, false);
	}

	/// Gives a load what nonnull metadata of a load of another type says.
	static void CopyNonNullMetadata(MemoryInst source, MDNode node, MemoryInst dest)
	{
		let type = dest.mType, context = dest.Context;
		if (type.IsPointer)
			dest.SetMetadata((.)MDKind.NonNull, node);
		else if (type.IsInteger)
		{
			let zero = ConstantExpr.PtrToInt(Constant.NullValue(source.Pointer.mType), type);
			let one = ConstantExpr.Add(zero, ConstantInt.Get(type, 1));
			dest.SetMetadata((.)MDKind.Range, context.GetTuple(context.GetValueMetadata(one), context.GetValueMetadata(zero)));
		}
	}

	static void CopyRangeMetadata(DataLayout layout, MemoryInst source, MDNode node, MemoryInst dest)
	{
		let type = dest.mType;
		if (type == source.mType)
			dest.SetMetadata((.)MDKind.Range, node);
		else if (type.IsPointer)
		{
			let width = layout.PointerBits(type.AddressSpace);
			if ((width == source.mType.ScalarSizeInBits) && !ConstantRange.GetConstantRangeFromMetadata(node).Contains(APInt(width, 0)))
				dest.SetMetadata((.)MDKind.NonNull, dest.Context.GetTuple());
		}
	}

	/// Metadata of a load for another load of the same memory as another type.
	public static void CopyMetadataForLoad(MemoryInst dest, MemoryInst source)
	{
		if (source.mMetadata == null)
			return;
		for (let attachment in source.mMetadata)
		{
			let node = attachment.mNode;
			switch ((MDKind)attachment.mKind)
			{
			case .Dbg, .TBAA, .Prof, .FPMath, .TBAAStruct, .InvariantLoad, .AliasScope, .NoAlias, .NonTemporal, .MemParallelLoopAccess, .AccessGroup,
				.NoUndef, .NoAliasAddrSpace:
				dest.SetMetadata(attachment.mKind, node);
			case .NonNull: CopyNonNullMetadata(source, node, dest);
			case .Align, .Dereferenceable, .DereferenceableOrNull:
				if (dest.mType.IsPointer)
					dest.SetMetadata(attachment.mKind, node);
			case .Range: CopyRangeMetadata(source.DataLayout, source, node, dest);
			default:
			}
		}
	}
}
