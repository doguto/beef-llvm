// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the options -start-before, -start-after, -stop-before and -stop-after in llvm/lib/CodeGen/TargetPassConfig.cpp
using System;
using System.Collections;

namespace BeefLLVM.CodeGen;

/// Which passes of code generation run. The passes ask in their order, starting anew for each function.
class PassRange
{
	public enum Limit
	{
		case StartBefore, StartAfter, StopBefore, StopAfter;
	}

	/// Null for a limit that is not set. Otherwise it is the pass with this number of all that have the name.
	String[4] mNames ~ { for (let name in _) delete name; };
	int[4] mInstances;
	int[4] mCounts;
	bool[4] mFound;
	bool mStarted = true;
	bool mStopped;
	/// Passes for the module come first. Functions go on from there.
	bool? mStartedByModule, mStoppedByModule;

	bool Has(Limit limit) => mNames[(int)limit] != null;
	/// Whether the last passes run, so that the output is assembly or an object.
	public bool IsComplete => !Has(.StopBefore) && !Has(.StopAfter);
	public bool IsStarted => mStarted;
	public bool IsStopped => mStopped;

	/// The text is the name of a pass, maybe with a comma and a number from 0 on. Returns false if it is something else.
	public bool Set(Limit limit, StringView text)
	{
		let comma = text.IndexOf(',');
		int instance = 0;
		if (comma >= 0)
		{
			if (!(int.Parse(text.Substring(comma + 1)) case .Ok(out instance)))
				return false;
		}
		if (text.IsEmpty)
			return false;
		delete mNames[(int)limit];
		mNames[(int)limit] = new .((comma >= 0) ? text.Substring(0, comma) : text);
		mInstances[(int)limit] = instance;
		return true;
	}

	/// Before the first pass of the module or of a function.
	public void Begin()
	{
		mCounts = default;
		mStarted = mStartedByModule ?? (!Has(.StartBefore) && !Has(.StartAfter));
		mStopped = mStoppedByModule ?? false;
	}

	/// Behind the passes for the module.
	public void EndModule()
	{
		mStartedByModule = mStarted;
		mStoppedByModule = mStopped;
	}

	/// Whether the next pass runs.
	public bool Takes(StringView pass)
	{
		var name = pass;
		// Variants of a pass have the same name in upstream.
		let bracket = name.IndexOf('<');
		if (bracket > 0)
			name = name.Substring(0, bracket);
		if (name.StartsWith("optional-"))
			name = name.Substring(9);
		bool Reaches(Limit limit)
		{
			let i = (int)limit;
			if ((mNames[i] == null) || (mNames[i] != name) || (mCounts[i]++ != mInstances[i]))
				return false;
			mFound[i] = true;
			return true;
		}
		if (Reaches(.StartBefore))
			mStarted = true;
		if (Reaches(.StopBefore))
			mStopped = true;
		let result = mStarted && !mStopped;
		if (Reaches(.StopAfter))
			mStopped = true;
		if (Reaches(.StartAfter))
			mStarted = true;
		return result;
	}

	/// A pass that was not there in any function, or null.
	public String Missing
	{
		get
		{
			for (int i < 4)
			{
				// The verifier is one that upstream knows but does not count, so that everything runs.
				if ((mNames[i] != null) && !mFound[i] && (mNames[i] != "machineverifier"))
					return mNames[i];
			}
			return null;
		}
	}
}
