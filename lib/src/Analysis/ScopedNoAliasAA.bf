// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ScopedNoAliasAA.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// Uses !alias.scope and !noalias: an access does not alias one whose !noalias lists, for some domain, all of its scopes.
class ScopedNoAliasAA : AliasAnalysis
{
	static MDNode GetDomain(MDNode scopeNode) => (scopeNode.mOperands.Count < 2) ? null : scopeNode.mOperands[1] as MDNode;

	public static bool MayAliasInScopes(MDNode scopes, MDNode noAlias)
	{
		if ((scopes == null) || (noAlias == null))
			return true;
		for (int i < noAlias.mOperands.Count)
		{
			let domain = GetDomain((MDNode)noAlias.mOperands[i]);
			if (domain == null)
				continue;
			// Each domain once.
			bool isKnown = false;
			for (int j < i)
				isKnown |= GetDomain((MDNode)noAlias.mOperands[j]) == domain;
			if (isKnown)
				continue;

			bool hasAny = false, hasAll = true;
			for (let node in scopes.mOperands)
			{
				if (GetDomain((MDNode)node) != domain)
					continue;
				hasAny = true;
				hasAll &= noAlias.mOperands.Contains(node);
			}
			if (hasAny && hasAll)
				return false;
		}
		return true;
	}

	public override AliasResult Alias(MemoryLocation a, MemoryLocation b, AAQuery query, Instruction context)
	{
		if (!MayAliasInScopes(a.mTags.mScope, b.mTags.mNoAlias) || !MayAliasInScopes(b.mTags.mScope, a.mTags.mNoAlias))
			return .NoAlias;
		return .MayAlias;
	}

	public override ModRefInfo GetModRefInfo(CallBase call, MemoryLocation location, AAQuery query)
	{
		if (!MayAliasInScopes(location.mTags.mScope, call.GetMetadata((.)MDKind.NoAlias))
			|| !MayAliasInScopes(call.GetMetadata((.)MDKind.AliasScope), location.mTags.mNoAlias))
			return .NoModRef;
		return .ModRef;
	}

	public override ModRefInfo GetModRefInfo(CallBase a, CallBase b, AAQuery query)
	{
		if (!MayAliasInScopes(a.GetMetadata((.)MDKind.AliasScope), b.GetMetadata((.)MDKind.NoAlias))
			|| !MayAliasInScopes(b.GetMetadata((.)MDKind.AliasScope), a.GetMetadata((.)MDKind.NoAlias)))
			return .NoModRef;
		return .ModRef;
	}
}
