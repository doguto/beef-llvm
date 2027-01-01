// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/TargetLibraryInfo.cpp and llvm/lib/IR/VFABIDemangler.cpp: vector variants of functions, and VFDatabase of
// llvm/include/llvm/Analysis/VectorUtils.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// A function of a library that computes several lanes at once
struct VecDesc
{
	/// The vector name is empty for functions that are called once per lane.
	public StringView mScalarName, mVectorName;
	public int mLanes;
	public bool mIsMasked;
	public StringView mPrefix;

	public void GetMangledName(String text) => text.AppendF($"{mPrefix}_{mScalarName}({mVectorName})");
}

extension TargetLibraryInfo
{
	/// By scalar name. Null without a library.
	Dictionary<StringView, List<VecDesc>> mVectorFunctions ~ { if (_ != null) DeleteDictionaryAndValues!(_); };

	void AddVectorFunctions(StringView table)
	{
		if (mVectorFunctions == null)
			mVectorFunctions = new .();
		for (let line in table.Split('\n', .RemoveEmptyEntries))
		{
			var fields = line.Split(' ');
			VecDesc description = .();
			description.mScalarName = fields.GetNext().Value;
			let vectorName = fields.GetNext().Value;
			description.mVectorName = (vectorName == "-") ? "" : vectorName;
			description.mLanes = int.Parse(fields.GetNext().Value);
			description.mIsMasked = fields.GetNext().Value == "M";
			description.mPrefix = fields.GetNext().Value;
			if (mVectorFunctions.TryAdd(description.mScalarName, ?, let list))
				*list = new .();
			(*list).Add(description);
		}
	}

	/// Adds the functions that the option -vector-library asks for.
	void ReadVectorLibrary(AnalysisManager analyses)
	{
		let names = scope List<StringView>();
		analyses.GetOptionValues("vector-library", names);
		for (let name in names)
		{
			switch (name)
			{
			case "none":
			case "Accelerate": AddVectorFunctions(VectorFunctionTables.cAccelerate);
			case "Darwin_libsystem_m": AddVectorFunctions(VectorFunctionTables.cDarwinLibSystemM);
			case "LIBMVEC":
				if (mTriple.IsX86_32 || mTriple.IsX86_64)
					AddVectorFunctions(VectorFunctionTables.cLibMVec);
				else if (mTriple.mArch.StartsWith("aarch64"))
					analyses.ReportUnsupported("the vector library LIBMVEC for AArch64");
			case "MASSV": AddVectorFunctions(VectorFunctionTables.cMASSV);
			case "SVML": AddVectorFunctions(VectorFunctionTables.cSVML);
			case "AMDLIBM": AddVectorFunctions(VectorFunctionTables.cAMDLibM);
			default: analyses.ReportUnsupported(scope $"the vector library {name}");
			}
		}
	}

	public bool IsFunctionVectorizable(StringView name) => (mVectorFunctions != null) && mVectorFunctions.ContainsKey(name);

	public VecDesc? GetVectorMapping(StringView name, int lanes, bool isMasked)
	{
		if ((mVectorFunctions != null) && mVectorFunctions.TryGetValue(name, let list))
		{
			for (let description in list)
			{
				if ((description.mLanes == lanes) && (description.mIsMasked == isMasked))
					return description;
			}
		}
		return null;
	}

	public bool IsFunctionVectorizable(StringView name, int lanes) =>
		!(GetVectorMapping(name, lanes, false)?.mVectorName ?? "").IsEmpty || !(GetVectorMapping(name, lanes, true)?.mVectorName ?? "").IsEmpty;

	public int GetWidestLanes(StringView name)
	{
		int widest = 1;
		if ((mVectorFunctions != null) && mVectorFunctions.TryGetValue(name, let list))
		{
			for (let description in list)
				widest = Math.Max(widest, description.mLanes);
		}
		return widest;
	}
}

extension VectorUtils
{
	/// Structs become structs of vectors.
	public static IRType ToVectorizedType(IRType type, ElementCount lanes)
	{
		if (lanes.IsScalar || type.IsVoid)
			return type;
		if (!type.IsStruct)
			return type.mContext.GetVector(type, lanes.mCount, lanes.mScalable);
		let fields = scope List<IRType>();
		for (let field in type.mContained)
			fields.Add(ToVectorizedType(field, lanes));
		return type.mContext.GetStruct(fields, type.mPacked);
	}

	/// Whether values of the type can be elements of a vector. Literal structs of such types count, too.
	public static bool CanVectorizeType(IRType type)
	{
		if (!type.IsStruct)
			return type.IsVoid || IsValidElementType(type);
		if (!type.mLiteral || type.mPacked || type.mContained.IsEmpty)
			return false;
		for (let field in type.mContained)
		{
			if (!IsValidElementType(field))
				return false;
		}
		return true;
	}

	public static bool IsValidElementType(IRType type) => type.IsInteger || type.IsFloatingPoint || type.IsPointer;
}

/// The vector variants that the attribute vector-function-abi-variant of a call names
class VFDatabase
{
	public const String cAttribute = "vector-function-abi-variant";

	public CallBase mCall;
	public List<VFInfo> mMappings = new .() ~ DeleteContainerAndItems!(_);

	public this(CallBase call)
	{
		mCall = call;
		let func = call.CalledFunction;
		if (func == null)
			return;
		for (let name in GetVariantNames(call, .. scope .()))
		{
			let info = VFInfo.Demangle(name, call.mFunctionType);
			if (info.mScalarName == func.Name)
				mMappings.Add(info);
			else
				delete info;
		}
	}

	/// The mangled names of variants that exist.
	public static void GetVariantNames(CallBase call, List<StringView> names)
	{
		let attribute = call.GetFnAttr(cAttribute);
		if (attribute?.mString == null)
			return;
		for (let name in StringView(attribute.mString).Split(',', .RemoveEmptyEntries))
		{
			if (names.Contains(name))
				continue;
			let info = VFInfo.Demangle(name, call.mFunctionType);
			if (info == null)
				continue;
			if (call.Module.GetFunction(info.mVectorName) != null)
				names.Add(name);
			delete info;
		}
	}

	public static bool HasMappings(CallBase call) => (call.GetFnAttr(cAttribute) != null) && !scope VFDatabase(call).mMappings.IsEmpty;

	public static bool HasMaskedVariant(CallBase call, ElementCount? lanes = null)
	{
		if (call.GetFnAttr(cAttribute) == null)
			return false;
		for (let info in scope VFDatabase(call).mMappings)
		{
			if ((!lanes.HasValue || ((info.mLanes == lanes.Value.mCount) && (info.mScalable == lanes.Value.mScalable))) && info.IsMasked)
				return true;
		}
		return false;
	}

	public IRFunction GetFunction(VFInfo info) => mCall.Module.GetFunction(info.mVectorName);

	/// The variant that takes vectors for all parameters, and a mask behind them if wanted
	public IRFunction GetVectorizedFunction(ElementCount lanes, bool hasMask)
	{
		if (lanes.IsScalar && !hasMask)
			return mCall.CalledFunction;
		let count = mCall.mFunctionType.NumParams;
		outer: for (let info in mMappings)
		{
			if ((info.mLanes != lanes.mCount) || (info.mScalable != lanes.mScalable) || (info.mParameters.Count != count + (hasMask ? 1 : 0)))
				continue;
			for (int i < info.mParameters.Count)
			{
				if (info.mParameters[i].mKind != ((i < count) ? VFParamKind.Vector : .GlobalPredicate))
					continue outer;
			}
			return GetFunction(info);
		}
		return null;
	}
}
