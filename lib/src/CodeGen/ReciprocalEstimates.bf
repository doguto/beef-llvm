// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/TargetLoweringBase.cpp: the attribute "reciprocal-estimates" of functions.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

extension TargetLoweringBase
{
	/// What a function says about estimates of 1/x and 1/sqrt(x), or that the target decides.
	public enum ReciprocalEstimate : int
	{
		case Unspecified = -1;
		case Disabled = 0;
		case Enabled = 1;
	}

	static StringView GetRecipEstimate(MachineFunction func) => func.mSource.GetFnAttribute("reciprocal-estimates")?.mString ?? "";

	/// The name of an operation as the option -mrecip of clang has it, such as "vec-divf" for a division of a vector of f32.
	static void GetReciprocalOpName(bool isSqrt, EVT type, String name)
	{
		if (type.IsVector)
			name.Append("vec-");
		name.Append(isSqrt ? "sqrt" : "div");
		// TODO: Handle other float types?
		if (type.Scalar == MVT.f64)
			name.Append('d');
		else if (type.Scalar == MVT.f16)
			name.Append('h');
		else
		{
			Runtime.Assert(type.Scalar == MVT.f32, "Unexpected FP type for reciprocal estimate");
			name.Append('f');
		}
	}

	/// Takes a number of refinement steps, as in ":2", off the end. Null if there is none.
	static int? ParseRefinementStep(ref StringView text)
	{
		let position = text.IndexOf(':');
		if (position < 0)
			return null;
		let step = text.Substring(position + 1);
		// Allow exactly one numeric character for the additional refinement
		// step parameter.
		if ((step.Length != 1) || !step[0].IsDigit)
			CodeGenError.Fatal("Invalid refinement step for -recip.");
		text = text.Substring(0, position);
		return step[0] - '0';
	}

	static ReciprocalEstimate GetOpEnabled(bool isSqrt, EVT type, StringView attribute)
	{
		if (attribute.IsEmpty)
			return .Unspecified;
		// Check if "all", "none", or "default" was specified.
		if (!attribute.Contains(','))
		{
			var general = attribute;
			ParseRefinementStep(ref general);
			if (general == "all")
				return .Enabled;
			if (general == "none")
				return .Disabled;
			if (general == "default")
				return .Unspecified;
		}
		// The attribute string may omit the size suffix ('f'/'d').
		let name = GetReciprocalOpName(isSqrt, type, .. scope .());
		let nameNoSize = StringView(name, 0, name.Length - 1);
		for (var part in attribute.Split(','))
		{
			ParseRefinementStep(ref part);
			let isDisabled = part.StartsWith('!');
			if (isDisabled)
				part = part.Substring(1);
			if ((part == name) || (part == nameNoSize))
				return isDisabled ? ReciprocalEstimate.Disabled : ReciprocalEstimate.Enabled;
		}
		return .Unspecified;
	}

	static int GetOpRefinementSteps(bool isSqrt, EVT type, StringView attribute)
	{
		if (attribute.IsEmpty)
			return (int)ReciprocalEstimate.Unspecified;
		// Check if "all", "default", or "none" was specified.
		if (!attribute.Contains(','))
		{
			var general = attribute;
			let steps = ParseRefinementStep(ref general);
			if (!steps.HasValue)
				return (int)ReciprocalEstimate.Unspecified;
			// If this is a general override, return the specified number of steps.
			if ((general == "all") || (general == "default"))
				return steps.Value;
		}
		// The attribute string may omit the size suffix ('f'/'d').
		let name = GetReciprocalOpName(isSqrt, type, .. scope .());
		let nameNoSize = StringView(name, 0, name.Length - 1);
		for (var part in attribute.Split(','))
		{
			let steps = ParseRefinementStep(ref part);
			if (steps.HasValue && ((part == name) || (part == nameNoSize)))
				return steps.Value;
		}
		return (int)ReciprocalEstimate.Unspecified;
	}

	public ReciprocalEstimate GetRecipEstimateSqrtEnabled(EVT type, MachineFunction func) => GetOpEnabled(true, type, GetRecipEstimate(func));
	public ReciprocalEstimate GetRecipEstimateDivEnabled(EVT type, MachineFunction func) => GetOpEnabled(false, type, GetRecipEstimate(func));
	/// ReciprocalEstimate.Unspecified if the function does not say.
	public int GetSqrtRefinementSteps(EVT type, MachineFunction func) => GetOpRefinementSteps(true, type, GetRecipEstimate(func));
	public int GetDivRefinementSteps(EVT type, MachineFunction func) => GetOpRefinementSteps(false, type, GetRecipEstimate(func));
}
