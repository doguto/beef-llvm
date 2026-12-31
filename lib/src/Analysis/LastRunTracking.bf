// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/{include/llvm,lib}/Analysis/LastRunTrackingAnalysis.{h,cpp}
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// The passes that would find nothing to do because nothing has changed since they ran. Like any other result, it is dropped when a pass
/// changes something and does not preserve it.
class LastRunTracking : IAnalysis<LastRunTracking>
{
	List<Type> mPasses = new .() ~ delete _;

	public static Self Run(IRFunction func, AnalysisManager analyses) => new .();
	public static bool DependsOnlyOnCFG => false;
	public static bool IsStateless => false;

	public bool ShouldSkip(Type pass) => mPasses.Contains(pass);

	public void Update(Type pass, bool changed)
	{
		if (changed)
			mPasses.Clear();
		if (!mPasses.Contains(pass))
			mPasses.Add(pass);
	}
}
