// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveDebugValues/LiveDebugValues.cpp
using System;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen.LiveDebugValues;

/// Carries the locations of variables, which debug instructions give at single points, on to where they hold in the whole function.
static class LiveDebugValues
{
	/// Functions with more blocks and also more assignments of variables than that are left alone.
	const int cBlockLimit = 10000;
	const int cDbgValueLimit = 50000;

	public static bool Run(MachineFunction func)
	{
		if (func.mSource.Subprogram == null)
			return false;
		let emitsEntryValues = func.TargetMachine.mOptions.mDwarf.EmitsEntryValues;
		if (func.mUseDebugInstrRef || func.TargetMachine.mOptions.mDwarf.mForceInstrRefValues)
			return scope InstrRefBasedLDV().ExtendRanges(func, emitsEntryValues, cBlockLimit, cDbgValueLimit);
		return scope VarLocBasedLDV().ExtendRanges(func, emitsEntryValues, cBlockLimit, cDbgValueLimit);
	}
}
