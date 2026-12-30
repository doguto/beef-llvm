// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/CodeGen/TargetPassConfig.cpp and llvm/tools/llc/llc.cpp that run machine passes by name
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Machine passes in the order in which they run, and what they share.
class MachinePassManager
{
	/// Errors go to manager.mError.
	public function void Pass(MachineFunction func, MachinePassManager manager);

	static Dictionary<StringView, Pass> sPasses = new .() ~ delete _;

	List<(StringView mName, Pass mPass)> mPasses = new .() ~ delete _;
	public String mError = new .() ~ delete _;
	/// Whether to check the machine code after each pass.
	public bool mVerify;

	public static void Register(StringView name, Pass pass) => sPasses[name] = pass;

	/// Adds a pass by the name it has in -run-pass.
	public bool Add(StringView name)
	{
		// Does nothing, so that input is just read and printed.
		if (name == "none")
			return true;
		if (!(sPasses.TryGet(name, let known, let pass)))
		{
			mError.AppendF($"machine pass '{name}' is not supported yet");
			return false;
		}
		mPasses.Add((known, pass));
		return true;
	}

	/// Runs all passes on a function before the next function starts.
	public bool Run(MachineFunction func)
	{
		for (let (name, pass) in mPasses)
		{
			pass(func, this);
			if (!mError.IsEmpty)
				return false;
			if (mVerify && !func.Has(.FailsVerification) && !MachineVerifier.Verify(func, mError, scope $"After {name}"))
				return false;
		}
		return true;
	}
}
