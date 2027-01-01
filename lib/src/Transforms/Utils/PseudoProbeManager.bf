// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the class of this name in llvm/include/llvm/Transforms/Utils/SampleProfileLoaderBaseImpl.h
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.ProfileData;

namespace BeefLLVM.Transforms.Utils;

/// Knows the hashes of the control flow graphs at the time the probes were inserted.
class PseudoProbeManager
{
	public bool mIsProbed;
	Dictionary<uint64, uint64> mHashes = new .() ~ delete _;

	public this(Module module)
	{
		for (let named in module.mNamedMetadata)
		{
			if (named.mName != PseudoProbe.cDescriptors)
				continue;
			mIsProbed = true;
			for (let node in named.mOperands)
				mHashes.TryAdd(MDConst.Extract(node.mOperands[0]).ZExtValue, MDConst.Extract(node.mOperands[1]).ZExtValue);
		}
	}

	public uint64? GetHash(uint64 guid) => mHashes.TryGetValue(guid, let hash) ? hash : (uint64?)null;
	public uint64? GetHash(IRFunction func) => GetHash(MCPseudoProbe.GetGUID(FunctionSamples.GetCanonicalName(func)));

	/// Whether the profile is for the same control flow graph, as far as that is known.
	public bool IsValid(IRFunction func, FunctionSamples samples)
	{
		let hash = GetHash(func);
		if ((func.mLinkage == .AvailableExternally) || (hash == null))
			return !func.HasFnAttribute("profile-checksum-mismatch");
		return hash.Value == samples.mFunctionHash;
	}
}
