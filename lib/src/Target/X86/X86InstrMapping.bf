// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86InstrInfo.cpp and llvm/lib/Target/X86/X86CompressEVEX.cpp
using System;
using System.Collections;

namespace BeefLLVM.Target;

/// Variants of instructions that do the same.
static class X86InstrMapping
{
	/// Written by scripts/gen/x86_instr_mapping.py.
	const String cData = Compiler.ReadText("data/x86-instr-mapping.txt");

	/// Shorter encodings for registers that they can name, with the feature they need.
	static Dictionary<int32, (int32 mOpcode, X86Feature? mFeature)> sCompressed = new .() ~ delete _;
	static Dictionary<int32, int32> sWithoutFlags = new .() ~ delete _;
	static Dictionary<int32, int32> sWithoutNewDest = new .() ~ delete _;

	static this()
	{
		for (let line in cData.Split('\n'))
		{
			if (line.IsEmpty)
				continue;
			var entries = line.Split(' ');
			let name = entries.GetNext().Value;
			for (let entry in entries)
			{
				var parts = entry.Split(':');
				let from = int32.Parse(parts.GetNext()).Value;
				let to = int32.Parse(parts.GetNext()).Value;
				if (name == "CompressEVEX")
				{
					X86Feature? feature = null;
					if (let text = parts.GetNext())
						feature = Enum.Parse<X86Feature>(text).Value;
					sCompressed[from] = (to, feature);
				}
				else
					((name == "NFTransform") ? sWithoutFlags : sWithoutNewDest)[from] = to;
			}
		}
	}

	/// The opcode in a VEX or legacy encoding, or 0.
	public static int GetCompressed(int opcode, X86Subtarget features) =>
		(sCompressed.TryGetValue((.)opcode, let found) && ((found.mFeature == null) || features.Has(found.mFeature.Value))) ? found.mOpcode : 0;
	/// The opcode that leaves the flags alone, or 0.
	public static int GetWithoutFlags(int opcode) => sWithoutFlags.TryGetValue((.)opcode, let found) ? found : 0;
	/// The opcode that overwrites the first operand, or 0.
	public static int GetWithoutNewDest(int opcode) => sWithoutNewDest.TryGetValue((.)opcode, let found) ? found : 0;
}
