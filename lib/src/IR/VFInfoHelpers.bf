// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/VFABIDemangler.h and llvm/lib/IR/VFABIDemangler.cpp: what a variant looks like in IR
using System;
using System.Collections;

namespace BeefLLVM.IR;

extension VFInfo
{
	public bool IsMasked
	{
		get
		{
			for (let parameter in mParameters)
			{
				if (parameter.mKind == .GlobalPredicate)
					return true;
			}
			return false;
		}
	}

	public int MaskPosition => mParameters.FindIndex(scope (parameter) => parameter.mKind == .GlobalPredicate);

	public IRType CreateFunctionType(IRType scalarType)
	{
		let context = scalarType.mContext;
		let types = scope List<IRType>();
		int index = 0;
		for (let parameter in mParameters)
		{
			if (parameter.mKind == .GlobalPredicate)
			{
				types.Add(context.GetVector(context.Int1Type, mLanes, mScalable));
				continue;
			}
			let type = scalarType.GetParam(index++);
			types.Add((parameter.mKind == .Vector) ? context.GetVector(type, mLanes, mScalable) : type);
		}
		let result = scalarType.ReturnType;
		return context.GetFunction(result.IsVoid ? result : BeefLLVM.Analysis.VectorUtils.ToVectorizedType(result, .(mLanes, mScalable)), types);
	}
}

extension ElementCount
{
	public bool IsVector => mScalable ? (mCount != 0) : (mCount > 1);
	public bool IsZero => mCount == 0;
	public Self Times(uint64 factor) => .(mCount * factor, mScalable);
	public Self DividedBy(uint64 divisor) => .(mCount / divisor, mScalable);

	// Comparisons that hold for every vscale

	public static bool IsKnownLE(Self a, Self b) => (!a.mScalable || b.mScalable) && (a.mCount <= b.mCount);
	public static bool IsKnownLT(Self a, Self b) => (!a.mScalable || b.mScalable) && (a.mCount < b.mCount);
	public static bool IsKnownGE(Self a, Self b) => IsKnownLE(b, a);
	public static bool IsKnownGT(Self a, Self b) => IsKnownLT(b, a);
}
