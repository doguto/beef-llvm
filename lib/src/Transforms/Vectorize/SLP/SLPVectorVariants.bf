// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/VectorUtils.h: VFDatabase, as far as the SLP vectorizer needs it
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Vectorize;

/// Vector variants that the attribute vector-function-abi-variant of a call names.
static class SLPVectorVariants
{
	/// The caller owns the results.
	public static void GetMappings(CallBase call, List<VFInfo> result)
	{
		let func = call.CalledFunction;
		if (func == null)
			return;
		let attribute = call.GetFnAttr("vector-function-abi-variant");
		if ((attribute == null) || (attribute.mString == null))
			return;
		let seen = scope HashSet<StringView>();
		for (let name in StringView(attribute.mString).Split(','))
		{
			if (!seen.Add(name))
				continue;
			let info = VFInfo.Demangle(name, call.mFunctionType);
			if (info == null)
				continue;
			if ((info.mScalarName == func.Name) && (call.Module.GetFunction(info.mVectorName) != null))
				result.Add(info);
			else
				delete info;
		}
	}

	public static bool HasMappings(CallBase call)
	{
		let mappings = scope List<VFInfo>();
		GetMappings(call, mappings);
		defer { ClearAndDeleteItems!(mappings); }
		return !mappings.IsEmpty;
	}

	/// The variant that takes this many lanes for every parameter and no mask.
	public static IRFunction GetVectorizedFunction(CallBase call, int lanes)
	{
		let mappings = scope List<VFInfo>();
		GetMappings(call, mappings);
		defer { ClearAndDeleteItems!(mappings); }
		for (let info in mappings)
		{
			if (info.mScalable || (info.mLanes != (.)lanes) || (info.mParameters.Count != call.mFunctionType.NumParams))
				continue;
			bool isPlain = true;
			for (let parameter in info.mParameters)
				isPlain &= parameter.mKind == .Vector;
			if (isPlain)
				return call.Module.GetFunction(info.mVectorName);
		}
		return null;
	}

	/// The first mappings of two calls of the same function are the same.
	public static bool HaveSameMappings(CallBase a, CallBase b)
	{
		let first = scope List<VFInfo>(), second = scope List<VFInfo>();
		GetMappings(a, first);
		GetMappings(b, second);
		defer { ClearAndDeleteItems!(first); ClearAndDeleteItems!(second); }
		if (first.Count != second.Count)
			return false;
		if (first.IsEmpty)
			return true;
		let x = first[0], y = second[0];
		if ((x.mISA != y.mISA) || (x.mScalarName != y.mScalarName) || (x.mVectorName != y.mVectorName) || (x.mLanes != y.mLanes) ||
			(x.mScalable != y.mScalable) || (x.mParameters.Count != y.mParameters.Count))
			return false;
		for (int i < x.mParameters.Count)
		{
			let p = x.mParameters[i], q = y.mParameters[i];
			if ((p.mKind != q.mKind) || (p.mStepOrPos != q.mStepOrPos) || (p.mAlign != q.mAlign))
				return false;
		}
		return true;
	}
}
