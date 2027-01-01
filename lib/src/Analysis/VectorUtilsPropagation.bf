// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/VectorUtils.cpp: what the SLP and the load/store vectorizer need of intrinsics and metadata
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

extension VectorUtils
{
	/// The intrinsic with the meaning of the call, if its vector form is obvious or it is without effect.
	public static IntrinsicID GetVectorIntrinsicIDForCall(CallBase call, TargetLibraryInfo library)
	{
		let id = ValueTracking.GetIntrinsicForCallSite(call, library);
		switch (id)
		{
		case .None, .Assume, .LifetimeEnd, .LifetimeStart, .ExperimentalNoaliasScopeDecl, .Sideeffect, .Pseudoprobe: return id;
		default: return IsTriviallyVectorizable(id) ? id : .None;
		}
	}

	/// Whether the name of the vector form has the type of an operand, or of the result for -1.
	public static bool IsVectorIntrinsicWithOverloadTypeAtArg(IntrinsicID id, int operand)
	{
		switch (id)
		{
		case .FptosiSat, .FptouiSat, .Lround, .Llround, .Lrint, .Llrint, .VpLrint, .VpLlrint, .Ucmp, .Scmp, .VectorExtract:
			return (operand == -1) || (operand == 0);
		case .Modf, .Sincos, .Sincospi, .IsFpclass, .VpIsFpclass:
			return operand == 0;
		case .Powi, .Ldexp:
			return (operand == -1) || (operand == 1);
		default:
			return operand == -1;
		}
	}

	static bool CanHaveMMRAs(Instruction inst)
	{
		let call = inst as CallBase;
		return (inst is MemoryInst) || ((call != null) && (call.MemoryEffects != 0));
	}

	/// Gives the instruction the metadata that holds for all of these instructions together.
	public static T PropagateMetadata<T>(T inst, Span<Value> values) where T : Instruction
	{
		if (values.IsEmpty)
			return inst;
		let first = (Instruction)values[0];
		if (first.mMetadata == null)
			return inst;
		let attachments = scope List<MDAttachment>(first.mMetadata.GetEnumerator());
		for (let attachment in attachments)
		{
			let kind = attachment.mKind;
			var node = attachment.mNode;
			switch ((MDKind)kind)
			{
			case .TBAA, .AliasScope, .NoAlias, .FPMath, .NonTemporal, .InvariantLoad, .AccessGroup, .MMRA:
			default: continue;
			}
			// Skip MMRA metadata if the instruction cannot have it.
			if (((MDKind)kind == .MMRA) && !CanHaveMMRAs(inst))
				continue;
			for (int i = 1; (node != null) && (i < values.Length); i++)
			{
				let other = (Instruction)values[i];
				let otherNode = other.GetMetadata(kind);
				switch ((MDKind)kind)
				{
				case .MMRA: node = MetadataMerge.MMRA(inst.Context, node, otherNode);
				case .TBAA: node = TypeBasedAA.GetMostGeneric(node, otherNode);
				case .AliasScope: node = MetadataMerge.AliasScope(node, otherNode);
				case .FPMath: node = MetadataMerge.FPMath(node, otherNode);
				case .AccessGroup: node = MetadataMerge.AccessGroups(inst, other);
				default: node = MetadataMerge.Intersect(node, otherNode);
				}
			}
			((Instruction)inst).SetMetadata(kind, node);
		}
		return inst;
	}
}
