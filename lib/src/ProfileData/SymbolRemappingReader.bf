// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the use of llvm/lib/ProfileData/SymbolRemappingReader.cpp in llvm/lib/ProfileData/SampleProfReader.cpp, without the remapping
using System;

namespace BeefLLVM.ProfileData;

/// Finds functions whose mangled names changed in a way that a file describes. Not ported: that needs the demangler.
class SampleProfileRemapper : INameRemapper
{
	public static SampleProfError Create(StringView fileName, SampleProfileReader reader, ProfileDiagnostics diagnostics, out SampleProfileRemapper remapper)
	{
		remapper = null;
		diagnostics.Report(fileName, 0, "remapping of names is not supported yet");
		return .NotImplemented;
	}

	public void Apply() {}
	public void Insert(StringView name) {}
	public bool Exists(StringView name) => false;
	public StringView? LookUpNameInProfile(StringView name) => null;
}
