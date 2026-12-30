// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of CaseMapT and emitCaseMap of llvm/utils/TableGen/CodeEmitterGen.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The cases of a switch statement, where equal bodies are written once.
class CaseMap
{
	class Entry
	{
		public String mBody ~ delete _;
		public String mLabels = new .() ~ delete _;
	}

	Dictionary<String, Entry> mEntryOfBody = new .() ~ delete _;
	List<Entry> mEntries = new .() ~ DeleteContainerAndItems!(_);

	public void Add(StringView body, StringView label)
	{
		if (!mEntryOfBody.TryGetValueAlt(body, var entry))
		{
			entry = new .() { mBody = new .(body) };
			mEntries.Add(entry);
			mEntryOfBody.Add(entry.mBody, entry);
		}
		if (!entry.mLabels.IsEmpty)
			entry.mLabels.Append('\n');
		entry.mLabels.AppendF($"    case {label}:");
	}

	/// Appends the cases in the order of their bodies.
	public void Emit(String os)
	{
		mEntries.Sort(scope (a, b) => StringView.Compare(a.mBody, b.mBody, false));
		for (let entry in mEntries)
			os.AppendF($"{entry.mLabels} {{\n{entry.mBody}      break;\n    }}\n");
	}
}
