// Port of parts of llvm/lib/Transforms/Utils/Local.cpp: combineMetadata, getOrEnforceKnownAlignment
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.TargetParser;

namespace BeefLLVM.Transforms.Utils;

static class CombineMetadata
{
	/// Makes the metadata of kept hold for replaced as well. kept is moved unless it dominates the other one.
	public static void ForCSE(Instruction kept, Instruction replaced, bool isMoved) => Combine(kept, replaced, isMoved, false);

	/// The same, but only for metadata that alias analysis uses; the rest stays as it is.
	public static void ForAliasAnalysis(Instruction kept, Instruction replaced) => Combine(kept, replaced, true, true);

	static void Combine(Instruction kept, Instruction replaced, bool isMoved, bool onlyAlias)
	{
		if ((kept.mMetadata == null) && (replaced.mMetadata == null))
			return;
		let context = kept.Context;
		let isWellDefined = kept.GetMetadata((.)MDKind.NoUndef) != null;
		let kinds = scope List<int>();
		if (kept.mMetadata != null)
		{
			for (let attachment in kept.mMetadata)
				kinds.Add(attachment.mKind);
			kinds.Sort();
		}
		for (let kind in kinds)
		{
			let own = kept.GetMetadata(kind), other = replaced.GetMetadata(kind);
			switch ((MDKind)kind)
			{
			case .Dbg, .InvariantGroup, .Prof, .MMRA, .MemProf, .CallSite, .PreserveAccessIndex:
				break;
			case .DIAssignID:
				if (!onlyAlias)
					DebugInfo.MergeAssignIDs(kept, replaced);
			case .TBAA:
				if (isMoved)
					kept.SetMetadata(kind, TypeBasedAA.GetMostGeneric(other, own));
			case .AliasScope:
				if (isMoved)
					kept.SetMetadata(kind, MDNode.GetMostGenericAliasScope(other, own));
			case .NoAlias, .MemParallelLoopAccess:
				if (isMoved)
					kept.SetMetadata(kind, MDNode.Intersect(other, own));
			case .AccessGroup:
				if (isMoved)
					kept.SetMetadata(kind, MDNode.IntersectAccessGroups(kept, replaced));
			case .Range:
				if (!onlyAlias && (isMoved || !isWellDefined))
					kept.SetMetadata(kind, MDNode.GetMostGenericRange(other, own));
			case .FPMath:
				if (!onlyAlias)
					kept.SetMetadata(kind, MDNode.GetMostGenericFPMath(other, own));
			case .InvariantLoad:
				if (isMoved)
					kept.SetMetadata(kind, other);
			case .NonNull:
				if (!onlyAlias && (isMoved || !isWellDefined))
					kept.SetMetadata(kind, other);
			case .CalleeType:
				if (!onlyAlias)
					kept.SetMetadata(kind, MDNode.GetMergedCalleeType(own, other));
			case .Align:
				if (!onlyAlias && (isMoved || !isWellDefined))
					kept.SetMetadata(kind, MDNode.GetMostGenericAlignmentOrDereferenceable(other, own));
			case .Dereferenceable, .DereferenceableOrNull:
				if (!onlyAlias && isMoved)
					kept.SetMetadata(kind, MDNode.GetMostGenericAlignmentOrDereferenceable(other, own));
			case .NoUndef:
				if (!onlyAlias && isMoved)
					kept.SetMetadata(kind, other);
			case .NonTemporal:
				if (!onlyAlias)
					kept.SetMetadata(kind, other);
			case .NoAliasAddrSpace:
				if (isMoved)
					kept.SetMetadata(kind, MDNode.GetMostGenericNoAliasAddrSpace(other, own));
			case .NoSanitize:
				kept.SetMetadata(kind, other);
			case .Captures:
				let captured = CaptureComponents.FromMetadata(own) | CaptureComponents.FromMetadata(other);
				kept.SetMetadata(kind, captured.ToMetadata(context));
			case .AllocToken:
				if (own != other)
					kept.SetMetadata(kind, null);
			default:
				kept.SetMetadata(kind, null);
			}
		}

		let group = replaced.GetMetadata((.)MDKind.InvariantGroup);
		if ((group != null) && ((kept.mOpcode == .Load) || (kept.mOpcode == .Store)))
			kept.SetMetadata((.)MDKind.InvariantGroup, group);
		let ownTags = kept.GetMetadata((.)MDKind.MMRA), otherTags = replaced.GetMetadata((.)MDKind.MMRA);
		if ((ownTags != null) || (otherTags != null))
			kept.SetMetadata((.)MDKind.MMRA, MDNode.CombineMMRA(context, otherTags, ownTags));
		if (onlyAlias)
			return;
		for (let kind in MDKind[?](.MemProf, .CallSite))
		{
			let node = kept.GetMetadata((.)kind) ?? replaced.GetMetadata((.)kind);
			if (node != null)
				kept.SetMetadata((.)kind, node);
		}
		if ((kept.GetMetadata((.)MDKind.Prof) != null) || (replaced.GetMetadata((.)MDKind.Prof) != null))
			kept.SetMetadata((.)MDKind.Prof, MDNode.GetMergedProfile(kept, replaced));
	}
}

static class KnownAlignment
{
	/// Whether the alignment of the definition here decides about the final one.
	static bool CanIncrease(GlobalVariable global)
	{
		if (!global.IsStrongDefinitionForLinker || ((global.mSection != null) && (global.mAlign != 0)))
			return false;
		let triple = Triple(global.mModule.mTargetTriple);
		if (triple.IsOSBinFormatELF && !global.mDSOLocal && !global.ImpliesDSOLocal)
			return false;
		return !triple.IsAIX || (global.mAttributes?.Get("toc-data") == null);
	}

	/// Raises the alignment of an alloca or global if possible, and returns what it is then.
	static uint64 TryEnforce(Value value, uint64 wanted, DataLayout layout)
	{
		let base_ = value.StripPointerCasts();
		if (let alloca = base_ as AllocaInst)
		{
			// Do not cause a dynamic realignment of the stack.
			if ((wanted <= alloca.mAlign) || ((layout.mStackAlign != 0) && (wanted > layout.mStackAlign)))
				return alloca.mAlign;
			alloca.mAlign = wanted;
			return wanted;
		}
		if (let global = base_ as GlobalVariable)
		{
			let current = global.GetPointerAlignment(layout);
			if ((wanted <= current) || !CanIncrease(global))
				return current;
			var align = wanted;
			if (global.mThreadLocal != .None)
			{
				let limit = global.mModule.GetModuleFlag("MaxTLSAlign") as ConstantInt;
				if ((limit != null) && (limit.ZExtValue >= 8))
					align = Math.Min(align, limit.ZExtValue / 8);
			}
			global.mAlign = align;
			return align;
		}
		return 1;
	}

	/// The alignment of a pointer, raised to the wanted one where that is possible.
	public static uint64 GetOrEnforce(Value pointer, uint64 wanted, DataLayout layout, Instruction context, AssumptionCache assumptions,
		DominatorTree tree)
	{
		let known = ValueTracking.ComputeKnownBits(pointer, layout, assumptions, context, tree);
		let zeros = Math.Min(Math.Min(known.CountMinTrailingZeros, 32), known.BitWidth - 1);
		let align = (uint64)1 << zeros;
		return (wanted > align) ? Math.Max(align, TryEnforce(pointer, wanted, layout)) : align;
	}
}
