// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/VFABIDemangler.cpp
using System;
using System.Collections;

namespace BeefLLVM.IR;

enum VFISAKind
{
	AdvancedSIMD,
	SVE,
	RVV,
	SSE,
	AVX,
	AVX2,
	AVX512,
	LLVM,
	Unknown
}

enum VFParamKind
{
	Vector,
	Linear,
	LinearRef,
	LinearVal,
	LinearUVal,
	/// The step is the value of another parameter.
	LinearPos,
	LinearValPos,
	LinearRefPos,
	LinearUValPos,
	Uniform,
	GlobalPredicate
}

struct VFParameter
{
	public VFParamKind mKind;
	/// The step of a linear parameter, or the position of the parameter that holds it.
	public int mStepOrPos;
	public uint64 mAlign;
}

/// A vector variant of a scalar function, as described by a name such as _ZGVbN2v_sin(vsin).
class VFInfo
{
	public VFISAKind mISA;
	public uint64 mLanes;
	public bool mScalable;
	public List<VFParameter> mParameters = new .() ~ delete _;
	public String mScalarName = new .() ~ delete _;
	public String mVectorName = new .() ~ delete _;

	static bool Eat(ref StringView text, StringView start)
	{
		if (!text.StartsWith(start))
			return false;
		text.RemoveFromStart(start.Length);
		return true;
	}

	static bool EatInteger(ref StringView text, out uint64 number)
	{
		number = 0;
		int length = 0;
		while ((length < text.Length) && text[length].IsDigit)
		{
			number = number * 10 + (uint64)(text[length] - '0');
			if (number > int32.MaxValue)
				return false;
			length++;
		}
		text.RemoveFromStart(length);
		return length > 0;
	}

	typealias TokenKind = (StringView mToken, VFParamKind mKind);

	/// Returns null at the end of the parameters. Clears isValid after a syntax error.
	static VFParameter? ParseParameter(ref StringView text, ref bool isValid)
	{
		if (Eat(ref text, "v"))
			return VFParameter() { mKind = .Vector };
		if (Eat(ref text, "u"))
			return VFParameter() { mKind = .Uniform };
		for (let (token, kind) in TokenKind[?](("ls", .LinearPos), ("Rs", .LinearRefPos), ("Ls", .LinearValPos), ("Us", .LinearUValPos)))
		{
			if (!Eat(ref text, token))
				continue;
			isValid &= EatInteger(ref text, let position);
			return VFParameter() { mKind = kind, mStepOrPos = (.)position };
		}
		for (let (token, kind) in TokenKind[?](("l", .Linear), ("R", .LinearRef), ("L", .LinearVal), ("U", .LinearUVal)))
		{
			if (!Eat(ref text, token))
				continue;
			let negate = Eat(ref text, "n");
			let step = EatInteger(ref text, let number) ? (int)number : 1;
			return VFParameter() { mKind = kind, mStepOrPos = negate ? -step : step };
		}
		return null;
	}

	/// The number of lanes that fill 128 bits, or 0 if the type has none.
	static uint64 LanesFor(IRType type)
	{
		if (type.IsIntegerOf(64) || (type.mKind == .Double) || type.IsPointer)
			return 2;
		if (type.IsIntegerOf(32) || (type.mKind == .Float))
			return 4;
		if (type.IsIntegerOf(16) || (type.mKind == .Half) || (type.mKind == .BFloat))
			return 8;
		return type.IsIntegerOf(8) ? 16 : 0;
	}

	/// The widest scalar that becomes a vector decides how many lanes a scalable variant has.
	bool FindScalableLanes(IRType functionType)
	{
		uint64 lanes = uint64.MaxValue;
		for (let parameter in mParameters)
		{
			if (parameter.mKind == .Vector)
				lanes = Math.Min(lanes, LanesFor(functionType.GetParam(@parameter.Index)));
		}
		let returnType = functionType.ReturnType;
		if (returnType.IsStruct)
		{
			if (!returnType.mLiteral || returnType.mPacked)
				return false;
			for (let field in returnType.mContained)
				lanes = Math.Min(lanes, LanesFor(field));
		}
		else if (!returnType.IsVoid)
			lanes = Math.Min(lanes, LanesFor(returnType));
		mLanes = lanes;
		return (lanes != 0) && (lanes != uint64.MaxValue);
	}

	/// Null when the name does not describe a variant of a function of this type.
	public static VFInfo Demangle(StringView mangled, IRType functionType)
	{
		let info = new VFInfo();
		if (info.Parse(mangled, functionType))
			return info;
		delete info;
		return null;
	}

	bool Parse(StringView mangled, IRType functionType)
	{
		var text = mangled;
		if (!Eat(ref text, "_ZGV") || text.IsEmpty)
			return false;
		if (Eat(ref text, "_LLVM_"))
			mISA = .LLVM;
		else
		{
			switch (text[0])
			{
			case 'n': mISA = .AdvancedSIMD;
			case 's': mISA = .SVE;
			case 'r': mISA = .RVV;
			case 'b': mISA = .SSE;
			case 'c': mISA = .AVX;
			case 'd': mISA = .AVX2;
			case 'e': mISA = .AVX512;
			default: mISA = .Unknown;
			}
			text.RemoveFromStart(1);
		}
		let isMasked = Eat(ref text, "M");
		if (!isMasked && !Eat(ref text, "N"))
			return false;
		if (Eat(ref text, "x"))
		{
			if ((mISA != .SVE) && (mISA != .RVV))
				return false;
			mScalable = true;
		}
		else if (!EatInteger(ref text, out mLanes) || (mLanes == 0))
			return false;

		bool isValid = true;
		while (true)
		{
			let found = ParseParameter(ref text, ref isValid);
			if (!isValid)
				return false;
			if (found == null)
				break;
			var parameter = found.Value;
			if (Eat(ref text, "a"))
			{
				if (!EatInteger(ref text, out parameter.mAlign) || (parameter.mAlign == 0) || ((parameter.mAlign & (parameter.mAlign - 1)) != 0))
					return false;
			}
			mParameters.Add(parameter);
		}
		if (mParameters.IsEmpty || (mParameters.Count != functionType.NumParams))
			return false;
		if (mScalable && !FindScalableLanes(functionType))
			return false;

		if (!Eat(ref text, "_"))
			return false;
		let open = text.IndexOf('(');
		mScalarName.Set((open >= 0) ? text.Substring(0, open) : text);
		if (mScalarName.IsEmpty)
			return false;
		mVectorName.Set(mangled);
		if (open >= 0)
		{
			text.RemoveFromStart(open + 1);
			if (!text.EndsWith(')') || (text.Length == 1))
				return false;
			mVectorName.Set(text.Substring(0, text.Length - 1));
		}
		if ((mISA == .LLVM) && (mVectorName == mangled))
			return false;
		if (isMasked)
			mParameters.Add(.() { mKind = .GlobalPredicate });
		return true;
	}

	[Test]
	static void Test()
	{
		let context = scope Context();
		let float = context.FloatType;
		let type = context.GetFunction(float, scope IRType[](float));
		void Check(StringView name, uint64 lanes, StringView vectorName)
		{
			let info = Demangle(name, type);
			defer delete info;
			Test.Assert((info != null) == (lanes != 0));
			if (info != null)
				Test.Assert((info.mLanes == lanes) && (info.mVectorName == vectorName));
		}
		Check("_ZGVbN4v_sinf(vsinf)", 4, "vsinf");
		Check("_ZGVbN4v_sinf", 4, "_ZGVbN4v_sinf");
		Check("_ZGVsMxv_sinf(vsinf)", 4, "vsinf");
		Check("_ZGVbN4vv_sinf(vsinf)", 0, "");
		Check("_ZGVbN0v_sinf(vsinf)", 0, "");
		Check("_ZGVbN4v_sinf()", 0, "");
		Check("_ZGV_LLVM_N4v_sinf", 0, "");
	}
}
