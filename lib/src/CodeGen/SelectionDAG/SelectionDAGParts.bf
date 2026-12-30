// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.cpp (values in several registers)
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension SelectionDAG
{
	void DiagnosePossiblyInvalidConstraint(Value value, StringView message)
	{
		let call = value as CallBase;
		if ((call != null) && (call.Callee is InlineAsm))
			mMF.mContext.ReportError(scope $"{message}, possible invalid constraint for vector type");
		else
			mMF.mContext.ReportError(message);
	}

	static int BitFloor(int value) => 1 << MathExtras.Log2((uint64)value);

	/// Puts a value together from the registers that hold its parts. With a calling convention these are the registers that it uses for the value.
	/// assertOpcode says how the value was extended if the registers are wider, or is 0.
	public SDValue GetCopyFromParts(SDLoc loc, Span<SDValue> allParts, MVT partVT, EVT valueVT, Value value, SDValue chain, uint32? convention = null, int32 assertOpcode = 0)
	{
		let joined = mTLI.JoinRegisterPartsIntoValue(this, loc, allParts, partVT, valueVT, convention);
		if (joined.IsValid)
			return joined;
		if (valueVT.IsVector)
			return GetCopyFromPartsVector(loc, allParts, partVT, valueVT, value, chain, convention);

		var result = allParts[0];
		let count = allParts.Length;
		if (count > 1)
		{
			if (valueVT.IsInteger)
			{
				let partBits = partVT.Bits;
				// The largest power of two of parts comes first.
				let roundParts = BitFloor(count);
				let roundBits = partBits * roundParts;
				let roundVT = (roundBits == valueVT.Bits) ? valueVT : EVT.Integer(roundBits);
				let halfVT = EVT.Integer(roundBits / 2);
				SDValue low, high;
				if (roundParts > 2)
				{
					low = GetCopyFromParts(loc, allParts.Slice(0, roundParts / 2), partVT, halfVT, value, chain);
					high = GetCopyFromParts(loc, allParts.Slice(roundParts / 2, roundParts / 2), partVT, halfVT, value, chain);
				}
				else
				{
					low = GetNode(ISD.BITCAST, loc, halfVT, allParts[0]);
					high = GetNode(ISD.BITCAST, loc, halfVT, allParts[1]);
				}
				if (mDataLayout.mBigEndian)
					Swap!(low, high);
				result = GetNode(ISD.BUILD_PAIR, loc, roundVT, low, high);

				if (roundParts < count)
				{
					let oddParts = count - roundParts;
					let oddVT = EVT.Integer(oddParts * partBits);
					high = GetCopyFromParts(loc, allParts.Slice(roundParts, oddParts), partVT, oddVT, value, chain, convention);
					low = result;
					if (mDataLayout.mBigEndian)
						Swap!(low, high);
					let totalVT = EVT.Integer(count * partBits);
					high = GetNode(ISD.ANY_EXTEND, loc, totalVT, high);
					high = GetNode(ISD.SHL, loc, totalVT, high, GetShiftAmountConstant((uint64)low.Bits, totalVT, loc));
					low = GetNode(ISD.ZERO_EXTEND, loc, totalVT, low);
					result = GetNode(ISD.OR, loc, totalVT, low, high);
				}
			}
			else if (partVT.IsFloatingPoint)
			{
				Runtime.Assert(valueVT == MVT.ppcf128, "only this type is split into floating-point numbers");
				let low = GetNode(ISD.BITCAST, loc, MVT.f64, allParts[0]);
				let high = GetNode(ISD.BITCAST, loc, MVT.f64, allParts[1]);
				result = GetNode(ISD.BUILD_PAIR, loc, valueVT, low, high);
			}
			else
				result = GetCopyFromParts(loc, allParts, partVT, EVT.Integer(valueVT.Bits), value, chain, convention);
		}

		// Now there is one part, which may have another type.
		var partEVT = result.Type;
		if (partEVT == valueVT)
			return result;
		if (partEVT.IsInteger && valueVT.IsFloatingPoint && valueVT.BitsLT(partEVT))
		{
			partEVT = .Integer(valueVT.Bits);
			result = GetNode(ISD.TRUNCATE, loc, partEVT, result);
		}
		if (partEVT.Bits == valueVT.Bits)
			return GetNode(ISD.BITCAST, loc, valueVT, result);
		if (partEVT.IsInteger && valueVT.IsInteger)
		{
			if (valueVT.BitsLT(partEVT))
			{
				if (assertOpcode != 0)
					result = GetNode(assertOpcode, loc, partEVT, result, GetValueType(valueVT));
				return GetNode(ISD.TRUNCATE, loc, valueVT, result);
			}
			return GetNode(ISD.ANY_EXTEND, loc, valueVT, result);
		}
		if (partEVT.IsFloatingPoint && valueVT.IsFloatingPoint)
		{
			if (valueVT.BitsLT(partEVT))
			{
				let noChange = GetTargetConstant(1, loc, mTLI.GetPointerTy(mDataLayout));
				if (Source.HasFnAttribute(.StrictFP))
					return GetNode(ISD.STRICT_FP_ROUND, loc, GetVTList(valueVT, MVT.Other), .(scope SDValue[](chain, result, noChange)));
				return GetNode(ISD.FP_ROUND, loc, valueVT, result, noChange);
			}
			return GetNode(ISD.FP_EXTEND, loc, valueVT, result);
		}
		if ((partEVT == MVT.x86mmx) && valueVT.IsInteger && valueVT.BitsLT(partEVT))
		{
			result = GetNode(ISD.BITCAST, loc, MVT.i64, result);
			return GetNode(ISD.TRUNCATE, loc, valueVT, result);
		}
		CodeGenError.Fatal("Unknown mismatch in getCopyFromParts!");
	}

	int GetBreakdown(EVT valueVT, uint32? convention, out EVT intermediate, out int numIntermediates, out MVT registerType)
	{
		if (convention.HasValue)
			return mTLI.GetVectorTypeBreakdownForCallingConv(convention.Value, valueVT, out intermediate, out numIntermediates, out registerType);
		return mTLI.GetVectorTypeBreakdown(valueVT, out intermediate, out numIntermediates, out registerType);
	}

	SDValue GetCopyFromPartsVector(SDLoc loc, Span<SDValue> parts, MVT partVT, EVT valueVT, Value value, SDValue chain, uint32? convention)
	{
		var result = parts[0];
		if (parts.Length > 1)
		{
			let numParts = GetBreakdown(valueVT, convention, let intermediate, let numIntermediates, ?);
			Runtime.Assert(numParts == parts.Length, "the vector takes another number of registers");
			let elements = scope SDValue[numIntermediates];
			let factor = numParts / numIntermediates;
			for (int i < numIntermediates)
				elements[i] = GetCopyFromParts(loc, parts.Slice(i * factor, factor), partVT, intermediate, value, chain, convention);
			let builtVT = intermediate.IsVector ? EVT.Vector(intermediate.Scalar, intermediate.Count * numParts, intermediate.IsScalableVector) :
				EVT.Vector(intermediate, numIntermediates);
			result = GetNode(intermediate.IsVector ? ISD.CONCAT_VECTORS : ISD.BUILD_VECTOR, loc, builtVT, (Span<SDValue>)elements);
		}

		var partEVT = result.Type;
		if (partEVT == valueVT)
			return result;
		if (partEVT.IsVector)
		{
			if (valueVT.Bits == partEVT.Bits)
				return GetNode(ISD.BITCAST, loc, valueVT, result);
			// The register holds more elements than the value has.
			if ((partEVT.Count != valueVT.Count) || (partEVT.IsScalableVector != valueVT.IsScalableVector))
			{
				Runtime.Assert(partEVT.Count > valueVT.Count, "the register is too small for the vector");
				partEVT = .Vector(partEVT.Scalar, valueVT.Count, valueVT.IsScalableVector);
				result = GetNode(ISD.EXTRACT_SUBVECTOR, loc, partEVT, result, GetVectorIdxConstant(0, loc));
				if (partEVT == valueVT)
					return result;
				if ((partEVT.IsInteger && valueVT.IsFloatingPoint) || (valueVT.Bits == partEVT.Bits))
					return GetNode(ISD.BITCAST, loc, valueVT, result);
			}
			return GetAnyExtOrTrunc(result, loc, valueVT);
		}

		if ((partEVT.Bits == valueVT.Bits) && mTLI.IsTypeLegal(valueVT))
			return GetNode(ISD.BITCAST, loc, valueVT, result);
		if (valueVT.Count != 1)
		{
			// Inline assembly can put a vector into a general register.
			if (valueVT.Bits == partEVT.Bits)
				return GetNode(ISD.BITCAST, loc, valueVT, result);
			if (valueVT.BitsLT(partEVT))
			{
				result = GetNode(ISD.TRUNCATE, loc, EVT.Integer(valueVT.Bits), result);
				return GetBitcast(valueVT, result);
			}
			DiagnosePossiblyInvalidConstraint(value, "non-trivial scalar-to-vector conversion");
			return GetUndef(valueVT);
		}

		let elementVT = valueVT.Scalar;
		if (elementVT != partEVT)
		{
			let bits = elementVT.Bits;
			if (bits == partEVT.Bits)
				result = GetNode(ISD.BITCAST, loc, elementVT, result);
			else if (elementVT.IsFloatingPoint && partEVT.IsInteger)
			{
				result = GetNode(ISD.TRUNCATE, loc, EVT.Integer(bits), result);
				result = GetBitcast(elementVT, result);
			}
			else
				result = valueVT.IsFloatingPoint ? GetFPExtendOrRound(result, loc, elementVT) : GetAnyExtOrTrunc(result, loc, elementVT);
		}
		return GetBuildVector(valueVT, loc, .(&result, 1));
	}

	/// Splits a value into registers and is the inverse of GetCopyFromParts.
	public void GetCopyToParts(SDLoc loc, SDValue source, Span<SDValue> parts, MVT partVT, Value inst, uint32? convention = null, int32 extendKind = ISD.ANY_EXTEND)
	{
		if (mTLI.SplitValueIntoRegisterParts(this, loc, source, parts, partVT, convention))
			return;
		var value = source;
		var valueVT = value.Type;
		if (valueVT.IsVector)
		{
			GetCopyToPartsVector(loc, value, parts, partVT, inst, convention);
			return;
		}
		var count = parts.Length;
		if (count == 0)
			return;
		if (valueVT == partVT)
		{
			Runtime.Assert(count == 1, "a register that holds the value does not need others");
			parts[0] = value;
			return;
		}

		let partBits = partVT.Bits;
		if (count * partBits > valueVT.Bits)
		{
			// The value has to be extended.
			if (partVT.IsFloatingPoint && valueVT.IsFloatingPoint)
				value = GetNode(ISD.FP_EXTEND, loc, partVT, value);
			else
			{
				if (valueVT.IsFloatingPoint)
				{
					// That takes an integer.
					valueVT = .Integer(valueVT.Bits);
					value = GetNode(ISD.BITCAST, loc, valueVT, value);
				}
				valueVT = .Integer(count * partBits);
				value = GetNode(extendKind, loc, valueVT, value);
				if (partVT == .x86mmx)
					value = GetNode(ISD.BITCAST, loc, partVT, value);
			}
		}
		else if (partBits == valueVT.Bits)
			value = GetNode(ISD.BITCAST, loc, partVT, value);
		else if (count * partBits < valueVT.Bits)
		{
			valueVT = .Integer(count * partBits);
			value = GetNode(ISD.TRUNCATE, loc, valueVT, value);
			if (partVT == .x86mmx)
				value = GetNode(ISD.BITCAST, loc, partVT, value);
		}

		// Now the sizes agree.
		valueVT = value.Type;
		if (count == 1)
		{
			if (valueVT != partVT)
			{
				DiagnosePossiblyInvalidConstraint(inst, "scalar-to-vector conversion failed");
				value = GetNode(ISD.BITCAST, loc, partVT, value);
			}
			parts[0] = value;
			return;
		}

		if ((count & (count - 1)) != 0)
		{
			// The parts beyond a power of two come from the top.
			let roundParts = BitFloor(count);
			let roundBits = roundParts * partBits;
			let oddParts = count - roundParts;
			let oddValue = GetNode(ISD.SRL, loc, valueVT, value, GetShiftAmountConstant((uint64)roundBits, valueVT, loc));
			GetCopyToParts(loc, oddValue, parts.Slice(roundParts, oddParts), partVT, inst, convention);
			if (mDataLayout.mBigEndian)
				Reverse(parts.Slice(roundParts, oddParts));
			count = roundParts;
			valueVT = .Integer(count * partBits);
			value = GetNode(ISD.TRUNCATE, loc, valueVT, value);
		}

		// Halve the value until the parts are reached.
		parts[0] = GetNode(ISD.BITCAST, loc, EVT.Integer(valueVT.Bits), value);
		for (int step = count; step > 1; step /= 2)
		{
			let bits = step * partBits / 2;
			let type = EVT.Integer(bits);
			for (int i = 0; i < count; i += step)
			{
				var high = GetNode(ISD.EXTRACT_ELEMENT, loc, type, parts[i], GetIntPtrConstant(1, loc));
				var low = GetNode(ISD.EXTRACT_ELEMENT, loc, type, parts[i], GetIntPtrConstant(0, loc));
				if ((bits == partBits) && (type != partVT))
				{
					low = GetNode(ISD.BITCAST, loc, partVT, low);
					high = GetNode(ISD.BITCAST, loc, partVT, high);
				}
				parts[i] = low;
				parts[i + step / 2] = high;
			}
		}
		if (mDataLayout.mBigEndian)
			Reverse(parts);
	}

	static void Reverse(Span<SDValue> values)
	{
		for (int i < values.Length / 2)
			Swap!(values[i], values[values.Length - 1 - i]);
	}

	/// Fills up a vector with undefined elements to the type of a register, or returns nothing if that is not all it takes.
	SDValue WidenVectorToPartType(SDValue source, SDLoc loc, EVT partVT)
	{
		if (!partVT.IsVector)
			return default;
		var value = source;
		let valueVT = value.Type;
		let partElement = partVT.Scalar;
		if ((partVT.Count <= valueVT.Count) || (partVT.IsScalableVector != valueVT.IsScalableVector))
			return default;
		if ((valueVT.Scalar == MVT.bf16) && (partElement == MVT.f16))
			value = GetNode(ISD.BITCAST, loc, valueVT.ChangeVectorElementType(MVT.f16), value);
		else if (partElement != valueVT.Scalar)
			return default;
		if (partVT.IsScalableVector)
			return GetNode(ISD.INSERT_SUBVECTOR, loc, partVT, GetUndef(partVT), value, GetVectorIdxConstant(0, loc));
		let elements = scope List<SDValue>();
		ExtractVectorElements(value, elements);
		let undef = GetUndef(partElement);
		while (elements.Count < partVT.Count)
			elements.Add(undef);
		return GetBuildVector(partVT, loc, elements);
	}

	void GetCopyToPartsVector(SDLoc loc, SDValue source, Span<SDValue> parts, MVT partVT, Value inst, uint32? convention)
	{
		var value = source;
		var valueVT = value.Type;
		if (parts.Length == 1)
		{
			let partEVT = EVT(partVT);
			if (partEVT != valueVT)
			{
				if (partVT.Bits == valueVT.Bits)
					value = GetNode(ISD.BITCAST, loc, partVT, value);
				else
				{
					let widened = WidenVectorToPartType(value, loc, partVT);
					if (widened.IsValid)
						value = widened;
					else if (partVT.IsVector && partEVT.Scalar.BitsGE(valueVT.Scalar) && (partVT.Count == valueVT.Count) && (partVT.IsScalableVector == valueVT.IsScalableVector))
						value = GetAnyExtOrTrunc(value, loc, partVT);
					else if (partVT.IsVector && (partEVT.Scalar != valueVT.Scalar) && (mTLI.GetTypeAction(valueVT) == .WidenVector))
					{
						// First more elements, then wider ones.
						let widenedVT = EVT.Vector(valueVT.Scalar, partVT.Count, partVT.IsScalableVector);
						value = GetAnyExtOrTrunc(WidenVectorToPartType(value, loc, widenedVT), loc, partVT);
					}
					else if ((valueVT.Count == 1) && !valueVT.IsScalableVector && (!valueVT.IsFloatingPoint || !partVT.IsInteger))
					{
						if (partVT.IsFloatingPoint)
						{
							value = GetBitcast(valueVT.Scalar, value);
							value = GetNode(ISD.FP_EXTEND, loc, partVT, value);
						}
						else
							value = GetNode(ISD.EXTRACT_VECTOR_ELT, loc, partVT, value, GetVectorIdxConstant(0, loc));
					}
					else
					{
						Runtime.Assert(partVT.Bits > valueVT.Bits, "the vector does not fit into the register");
						value = GetBitcast(EVT.Integer(valueVT.Bits), value);
						value = GetAnyExtOrTrunc(value, loc, partVT);
					}
				}
			}
			parts[0] = value;
			return;
		}

		let numParts = GetBreakdown(valueVT, convention, let intermediate, let numIntermediates, ?);
		Runtime.Assert(numParts == parts.Length, "the vector takes another number of registers");
		let builtVT = intermediate.IsVector ? EVT.Vector(intermediate.Scalar, intermediate.Count * numIntermediates, intermediate.IsScalableVector) :
			EVT.Vector(intermediate, numIntermediates);
		if (valueVT != builtVT)
		{
			if (valueVT.Bits == builtVT.Bits)
				value = GetNode(ISD.BITCAST, loc, builtVT, value);
			else
			{
				if (builtVT.Scalar.BitsGT(valueVT.Scalar))
				{
					valueVT = .Vector(builtVT.Scalar, valueVT.Count, valueVT.IsScalableVector);
					value = GetNode(ISD.ANY_EXTEND, loc, valueVT, value);
				}
				let widened = WidenVectorToPartType(value, loc, builtVT);
				if (widened.IsValid)
					value = widened;
			}
		}

		let elements = scope SDValue[numIntermediates];
		for (int i < numIntermediates)
		{
			if (intermediate.IsVector)
				elements[i] = GetNode(ISD.EXTRACT_SUBVECTOR, loc, intermediate, value, GetVectorIdxConstant((uint64)(i * intermediate.Count), loc));
			else
				elements[i] = GetNode(ISD.EXTRACT_VECTOR_ELT, loc, intermediate, value, GetVectorIdxConstant((uint64)i, loc));
		}
		let factor = numParts / numIntermediates;
		for (int i < numIntermediates)
			GetCopyToParts(loc, elements[i], parts.Slice(i * factor, factor), partVT, inst, convention);
	}
}
