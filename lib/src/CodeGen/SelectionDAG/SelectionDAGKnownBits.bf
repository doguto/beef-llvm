// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAG.cpp (known bits, sign bits and splats)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension SelectionDAG
{
	/// All elements of a vector. One bit stands for all of a scalable vector, and for a scalar.
	public static APInt AllElements(EVT type) => type.IsFixedLengthVector ? .AllOnes(type.Count) : .(1, 1);

	/// Whether the target knows about the node, and not this file.
	static bool IsTargetOrIntrinsic(int32 opcode) => (opcode >= ISD.BUILTIN_OP_END) || (opcode < 0) || (opcode == ISD.INTRINSIC_WO_CHAIN) ||
		(opcode == ISD.INTRINSIC_W_CHAIN) || (opcode == ISD.INTRINSIC_VOID);

	bool HasZeroOrOneBooleans(EVT type) => mTLI.GetBooleanContents(type) == .ZeroOrOne;

	// Splats

	/// Whether all demanded elements have the same value. Sets the bits of those that are undefined.
	public bool IsSplatValue(SDValue value, APInt demanded, ref APInt undefs, int depth = 0)
	{
		let opcode = value.Opcode;
		let type = value.Type;
		if (demanded.IsZero || (depth >= cMaxRecursionDepth))
			return false;
		switch (opcode)
		{
		case ISD.SPLAT_VECTOR:
			undefs = value[0].IsUndef ? APInt.AllOnes(demanded.Width) : APInt.Zero(demanded.Width);
			return true;
		case ISD.ADD, ISD.SUB, ISD.AND, ISD.XOR, ISD.OR:
			APInt left = default, right = default;
			if (IsSplatValue(value[0], demanded, ref left, depth + 1) && IsSplatValue(value[1], demanded, ref right, depth + 1) &&
				((demanded & left) == (demanded & right)))
			{
				undefs = left | right;
				return true;
			}
			return false;
		case ISD.ABS, ISD.TRUNCATE, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND:
			return IsSplatValue(value[0], demanded, ref undefs, depth + 1);
		default:
			if (IsTargetOrIntrinsic(opcode))
				return mTLI.IsSplatValueForTargetNode(value, demanded, ref undefs, this, depth);
		}
		if (type.IsScalableVector)
			return false;
		let count = type.Count;
		undefs = .Zero(count);
		switch (opcode)
		{
		case ISD.BUILD_VECTOR:
			SDValue splat = .();
			for (int i < count)
			{
				let operand = value[i];
				if (operand.IsUndef)
				{
					undefs.SetBit(i);
					continue;
				}
				if (!demanded[i])
					continue;
				if (splat.IsValid && (splat != operand))
					return false;
				splat = operand;
			}
			return true;
		case ISD.VECTOR_SHUFFLE:
			// All must come from one operand.
			var demandedLeft = APInt.Zero(count);
			var demandedRight = APInt.Zero(count);
			let mask = ((ShuffleVectorSDNode)value.mNode).Mask;
			for (int i < count)
			{
				let element = mask[i];
				if (element < 0)
					undefs.SetBit(i);
				else if (!demanded[i])
					continue;
				else if (element < count)
					demandedLeft.SetBit(element);
				else
					demandedRight.SetBit(element - count);
			}
			if (demandedLeft.IsZero == demandedRight.IsZero)
				return false;
			let source = demandedLeft.IsZero ? value[1] : value[0];
			let elements = demandedLeft.IsZero ? demandedRight : demandedLeft;
			APInt sourceUndefs = default;
			return (elements.PopCount() == 1) || (IsSplatValue(source, elements, ref sourceUndefs, depth + 1) && !elements.Intersects(sourceUndefs));
		case ISD.EXTRACT_SUBVECTOR, ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG:
			let source = value[0];
			if (source.Type.IsScalableVector)
				return false;
			let index = (opcode == ISD.EXTRACT_SUBVECTOR) ? (int)value.GetConstantOperand(1) : 0;
			APInt sourceUndefs = default;
			if (!IsSplatValue(source, demanded.ZExt(source.Type.Count).Shl(index), ref sourceUndefs, depth + 1))
				return false;
			undefs = sourceUndefs.Extract(count, index);
			return true;
		case ISD.BITCAST:
			let source = value[0];
			let sourceType = source.Type;
			let sourceBits = sourceType.ScalarBits;
			let bits = type.ScalarBits;
			if (!sourceType.IsVector || !sourceType.IsInteger || !type.IsInteger || (bits % sourceBits != 0))
				return false;
			// From smaller elements: every part of an element is a splat for itself.
			let scale = bits / sourceBits;
			let sourceCount = sourceType.Count;
			let scaled = APInt.ScaleBitMask(demanded, sourceCount);
			for (int i < scale)
			{
				APInt partUndefs = default;
				let part = APInt.Splat(sourceCount, .OneBit(scale, i)) & scaled;
				if (!IsSplatValue(source, part, ref partUndefs, depth + 1) || !partUndefs.IsZero)
					return false;
			}
			return true;
		default:
			return false;
		}
	}
	public bool IsSplatValue(SDValue value, bool allowUndefs = false)
	{
		APInt undefs = default;
		return IsSplatValue(value, AllElements(value.Type), ref undefs) && (allowUndefs || undefs.IsZero);
	}

	/// A vector and the index of its element that is repeated, or null.
	public SDValue GetSplatSourceVector(SDValue value, out int index)
	{
		index = 0;
		let source = SDPattern.PeekThroughExtractSubvectors(value);
		let type = source.Type;
		switch (source.Opcode)
		{
		case ISD.SPLAT_VECTOR:
			return source;
		case ISD.VECTOR_SHUFFLE:
			let shuffle = (ShuffleVectorSDNode)source.mNode;
			if (!shuffle.IsSplat)
				return .();
			index = shuffle.SplatIndex % type.Count;
			return source[shuffle.SplatIndex / type.Count];
		default:
			let demanded = AllElements(type);
			APInt undefs = default;
			if (!IsSplatValue(source, demanded, ref undefs))
				return .();
			if (type.IsScalableVector)
				return source;
			if (undefs.IsAllOnes)
				return GetUndef(type);
			index = undefs.CountTrailingOnes();
			return source;
		}
	}
	/// The value of all elements, or null.
	public SDValue GetSplatValue(SDValue value, bool legalTypes = false)
	{
		let source = GetSplatSourceVector(value, let index);
		if (source.IsNull)
			return .();
		let elementType = source.Type.Scalar;
		var legalType = elementType;
		if (legalTypes && !mTLI.IsTypeLegal(elementType))
		{
			if (!elementType.IsInteger)
				return .();
			legalType = mTLI.GetTypeToTransformTo(elementType);
			if (legalType.BitsLT(elementType))
				return .();
		}
		return GetExtractVectorElt(value, legalType, source, index);
	}

	// Amounts of shifts, if none is too large

	public ConstantRange? GetValidShiftAmountRange(SDValue shift, APInt demanded, int depth = 0)
	{
		let width = (uint64)shift.ScalarBits;
		if (let constant = shift[1].mNode as ConstantSDNode)
		{
			if (constant.APIntValue.UGe(width))
				return null;
			return ConstantRange(constant.APIntValue);
		}
		if (let build = shift[1].mNode as BuildVectorSDNode)
		{
			APInt? min = null, max = null;
			for (int i < build.NumOperands)
			{
				if (!demanded[i])
					continue;
				let constant = build[i].mNode as ConstantSDNode;
				if (constant == null)
				{
					min = max = null;
					break;
				}
				let amount = constant.APIntValue;
				if (amount.UGe(width))
					return null;
				if (!min.HasValue || min.Value.UGt(amount))
					min = amount;
				if (!max.HasValue || max.Value.ULt(amount))
					max = amount;
			}
			if (min.HasValue)
				return ConstantRange(min.Value, max.Value + APInt.One(max.Value.Width));
		}
		let known = ComputeKnownBits(shift[1], demanded, depth);
		if (known.MaxValue.ULt(width))
			return ConstantRange.FromKnownBits(known, false);
		return null;
	}
	public int? GetValidShiftAmount(SDValue shift, APInt demanded, int depth = 0)
	{
		if (let range = GetValidShiftAmountRange(shift, demanded, depth))
		{
			if (let amount = range.SingleElement)
				return (int)amount.ZExtValue;
		}
		return null;
	}
	public int? GetValidShiftAmount(SDValue shift, int depth = 0) => GetValidShiftAmount(shift, AllElements(shift.Type), depth);
	public int? GetValidMinimumShiftAmount(SDValue shift, APInt demanded, int depth = 0)
	{
		if (let range = GetValidShiftAmountRange(shift, demanded, depth))
			return (int)range.UnsignedMin.ZExtValue;
		return null;
	}
	public int? GetValidMinimumShiftAmount(SDValue shift, int depth = 0) => GetValidMinimumShiftAmount(shift, AllElements(shift.Type), depth);
	public int? GetValidMaximumShiftAmount(SDValue shift, APInt demanded, int depth = 0)
	{
		if (let range = GetValidShiftAmountRange(shift, demanded, depth))
			return (int)range.UnsignedMax.ZExtValue;
		return null;
	}
	public int? GetValidMaximumShiftAmount(SDValue shift, int depth = 0) => GetValidMaximumShiftAmount(shift, AllElements(shift.Type), depth);

	// Known bits

	public bool SignBitIsZero(SDValue value, int depth = 0) => ComputeKnownBits(value, depth).IsNonNegative;
	/// Also for NaN.
	public bool SignBitIsZeroFP(SDValue value, int depth = 0)
	{
		if (depth >= cMaxRecursionDepth)
			return false;
		switch (value.Opcode)
		{
		case ISD.FABS:
			return true;
		case ISD.AssertNoFPClass:
			let excluded = (FPClassTest)value.GetConstantOperand(1);
			return (excluded & (.NaN | .Negative)) == (.NaN | .Negative);
		case ISD.ARITH_FENCE:
			return SignBitIsZeroFP(value[0], depth + 1);
		case ISD.FEXP, ISD.FEXP2, ISD.FEXP10:
			return value.Flags.Has(.NoNaNs);
		case ISD.FMINNUM, ISD.FMINNUM_IEEE, ISD.FMINIMUM, ISD.FMINIMUMNUM, ISD.FMAXNUM, ISD.FMAXNUM_IEEE, ISD.FMAXIMUM, ISD.FMAXIMUMNUM:
			return SignBitIsZeroFP(value[1], depth + 1) && SignBitIsZeroFP(value[0], depth + 1);
		default:
			return false;
		}
	}
	public bool MaskedValueIsZero(SDValue value, APInt mask, int depth = 0) => mask.IsSubsetOf(ComputeKnownBits(value, depth).mZero);
	public bool MaskedValueIsZero(SDValue value, APInt mask, APInt demanded, int depth = 0) => mask.IsSubsetOf(ComputeKnownBits(value, demanded, depth).mZero);
	public bool MaskedVectorIsZero(SDValue value, APInt demanded, int depth = 0) => ComputeKnownBits(value, demanded, depth).IsZero;
	public bool MaskedValueIsAllOnes(SDValue value, APInt mask, int depth = 0) => mask.IsSubsetOf(ComputeKnownBits(value, depth).mOne);
	/// The demanded elements that are zero.
	public APInt ComputeVectorKnownZeroElements(SDValue value, APInt demanded, int depth = 0)
	{
		let count = value.Type.Count;
		var result = APInt.Zero(count);
		for (int i < count)
		{
			if (demanded[i] && MaskedVectorIsZero(value, .OneBit(count, i), depth))
				result.SetBit(i);
		}
		return result;
	}

	public KnownBits ComputeKnownBits(SDValue value, int depth = 0) => ComputeKnownBits(value, AllElements(value.Type), depth);

	/// The bits that all demanded elements have in common.
	public KnownBits ComputeKnownBits(SDValue value, APInt demanded, int depth = 0)
	{
		let width = value.ScalarBits;
		if (let bits = value.mNode.BitcastToAPInt())
			return .MakeConstant(bits);
		var known = KnownBits(width);
		if ((depth >= cMaxRecursionDepth) || demanded.IsZero)
			return known;
		let type = value.Type;
		let count = demanded.Width;
		let opcode = value.Opcode;

		mixin Get(int index)
		{
			ComputeKnownBits(value[index], demanded, depth + 1)
		}
		mixin SetBoolean(EVT operandType)
		{
			if (HasZeroOrOneBooleans(operandType) && (width > 1))
				known.mZero.SetBitsFrom(1);
		}

		switch (opcode)
		{
		case ISD.MERGE_VALUES:
			return ComputeKnownBits(value[value.mResNo], demanded, depth + 1);
		case ISD.SPLAT_VECTOR:
			known = ComputeKnownBits(value[0], depth + 1).Trunc(width);
		case ISD.SPLAT_VECTOR_PARTS:
			let partBits = value[0].ScalarBits;
			for (int i < value.NumOperands)
				known.InsertBits(ComputeKnownBits(value[i], depth + 1), partBits * i);
		case ISD.STEP_VECTOR:
			let step = value.GetConstantOperandAPInt(0);
			if (step.IsPowerOf2)
				known.mZero.SetLowBits(step.LogBase2);
			if ((width < 64) && ((type.Count >> width) != 0))
				break;
			let maxElements = ValueTracking.GetVScaleRange(Source, width).UnsignedMax.UMulOv(.(width, (uint64)type.Count), var overflow);
			if (overflow)
				break;
			let maxValue = (maxElements - APInt.One(width)).UMulOv(step, out overflow);
			if (overflow)
				break;
			known.mZero.SetHighBits(maxValue.CountLeadingZeros());
		case ISD.BUILD_VECTOR:
			known.SetAllConflict();
			for (int i < value.NumOperands)
			{
				if (!demanded[i])
					continue;
				// Operands may be wider than the elements.
				known = known.IntersectWith(ComputeKnownBits(value[i], depth + 1).Trunc(width));
				if (known.IsUnknown)
					break;
			}
		case ISD.VECTOR_COMPRESS:
			known = Get!(2);
			if (!known.IsUnknown)
				known = known.IntersectWith(ComputeKnownBits(value[0], depth + 1));
		case ISD.VECTOR_SHUFFLE:
			APInt left = default, right = default;
			if (!VectorUtils.GetShuffleDemandedElts(count, ((ShuffleVectorSDNode)value.mNode).Mask, demanded, ref left, ref right))
				break;
			known.SetAllConflict();
			if (!left.IsZero)
				known = known.IntersectWith(ComputeKnownBits(value[0], left, depth + 1));
			if (known.IsUnknown)
				break;
			if (!right.IsZero)
				known = known.IntersectWith(ComputeKnownBits(value[1], right, depth + 1));
		case ISD.VSCALE:
			known = ValueTracking.GetVScaleRange(Source, width).Multiply(.(value.GetConstantOperandAPInt(0))).ToKnownBits();
		case ISD.CONCAT_VECTORS:
			if (type.IsScalableVector)
				break;
			known.SetAllConflict();
			let partCount = value[0].Type.Count;
			for (int i < value.NumOperands)
			{
				let part = demanded.Extract(partCount, i * partCount);
				if (!part.IsZero)
					known = known.IntersectWith(ComputeKnownBits(value[i], part, depth + 1));
				if (known.IsUnknown)
					break;
			}
		case ISD.INSERT_SUBVECTOR:
			if (type.IsScalableVector)
				break;
			let index = (int)value.GetConstantOperand(2);
			let partCount = value[1].Type.Count;
			let part = demanded.Extract(partCount, index);
			var rest = demanded;
			rest.ClearBits(index, index + partCount);
			known.SetAllConflict();
			if (!part.IsZero)
			{
				known = ComputeKnownBits(value[1], part, depth + 1);
				if (known.IsUnknown)
					break;
			}
			if (!rest.IsZero)
				known = known.IntersectWith(ComputeKnownBits(value[0], rest, depth + 1));
		case ISD.EXTRACT_SUBVECTOR:
			let source = value[0];
			if (type.IsScalableVector || source.Type.IsScalableVector)
				break;
			known = ComputeKnownBits(source, demanded.ZExt(source.Type.Count).Shl((int)value.GetConstantOperand(1)), depth + 1);
		case ISD.SCALAR_TO_VECTOR:
			// Only the first element is known.
			if (type.IsScalableVector || !demanded.IsOne)
				break;
			known = ComputeKnownBits(value[0], depth + 1).Trunc(width);
		case ISD.BITCAST:
			let source = value[0];
			let sourceType = source.Type;
			if (type.IsScalableVector || (!sourceType.IsInteger && !sourceType.IsFloatingPoint))
				break;
			let sourceBits = sourceType.ScalarBits;
			if (width == sourceBits)
			{
				known = ComputeKnownBits(source, demanded, depth + 1);
				break;
			}
			let isLittleEndian = !mDataLayout.mBigEndian;
			if (width % sourceBits == 0)
			{
				// Every element is made of several ones.
				let scale = width / sourceBits;
				var parts = APInt.Zero(count * scale);
				for (int i < count)
				{
					if (demanded[i])
						parts.SetBit(i * scale);
				}
				for (int i < scale)
					known.InsertBits(ComputeKnownBits(source, parts.Shl(i), depth + 1), sourceBits * (isLittleEndian ? i : scale - 1 - i));
			}
			if (sourceBits % width == 0)
			{
				// Every element is a part of one.
				let scale = sourceBits / width;
				let knownSource = ComputeKnownBits(source, APInt.ScaleBitMask(demanded, count / scale), depth + 1);
				known.SetAllConflict();
				for (int i < count)
				{
					if (!demanded[i])
						continue;
					let shift = isLittleEndian ? i : count - 1 - i;
					known = known.IntersectWith(knownSource.ExtractBits(width, (shift % scale) * width));
					if (known.IsUnknown)
						break;
				}
			}
		case ISD.AND:
			known = Get!(1);
			known &= Get!(0);
		case ISD.OR:
			known = Get!(1);
			known |= Get!(0);
		case ISD.XOR:
			known = Get!(1);
			known ^= Get!(0);
		case ISD.MUL:
			known = Get!(1);
			let other = Get!(0);
			let isSquare = value[0] == value[1];
			known = KnownBits.Mul(known, other, isSquare && IsGuaranteedNotToBeUndefOrPoison(value[0], demanded, false, depth + 1));
			if (value.Flags.Has(.NoSignedWrap) && isSquare && !known.IsNegative)
				known.MakeNonNegative();
		case ISD.MULHU:
			known = KnownBits.Mulhu(Get!(1), Get!(0));
		case ISD.MULHS:
			known = KnownBits.Mulhs(Get!(1), Get!(0));
		case ISD.ABDU:
			known = KnownBits.Abdu(Get!(1), Get!(0));
		case ISD.ABDS:
			known = KnownBits.Abds(Get!(1), Get!(0));
			let signBits1 = ComputeNumSignBits(value[1], demanded, depth + 1);
			if (signBits1 == 1)
				break;
			known.mZero.SetHighBits(Math.Min(ComputeNumSignBits(value[0], demanded, depth + 1), signBits1) - 1);
		case ISD.UMUL_LOHI, ISD.SMUL_LOHI:
			let right = Get!(1);
			let left = Get!(0);
			known = (value.mResNo == 0) ? KnownBits.Mul(right, left, value[0] == value[1]) :
				((opcode == ISD.UMUL_LOHI) ? KnownBits.Mulhu(right, left) : KnownBits.Mulhs(right, left));
		case ISD.AVGFLOORU:
			known = KnownBits.AvgFloorU(Get!(0), Get!(1));
		case ISD.AVGCEILU:
			known = KnownBits.AvgCeilU(Get!(0), Get!(1));
		case ISD.AVGFLOORS:
			known = KnownBits.AvgFloorS(Get!(0), Get!(1));
		case ISD.AVGCEILS:
			known = KnownBits.AvgCeilS(Get!(0), Get!(1));
		case ISD.SELECT, ISD.VSELECT:
			known = Get!(2);
			if (!known.IsUnknown)
				known = known.IntersectWith(Get!(1));
		case ISD.SELECT_CC:
			known = Get!(3);
			if (!known.IsUnknown)
				known = known.IntersectWith(Get!(2));
		case ISD.SMULO, ISD.UMULO:
			if ((value.mResNo == 1) && (mTLI.GetBooleanContents(type.IsVector, false) == .ZeroOrOne) && (width > 1))
				known.mZero.SetBitsFrom(1);
		case ISD.SETCC, ISD.SETCCCARRY, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS:
			SetBoolean!(value[value.mNode.IsStrictFPOpcode ? 1 : 0].Type);
		case ISD.SHL:
			let left = Get!(0);
			let right = Get!(1);
			known = KnownBits.Shl(left, right, value.Flags.Has(.NoUnsignedWrap), value.Flags.Has(.NoSignedWrap), right.IsNonZero);
			if (let amount = GetValidMinimumShiftAmount(value, demanded, depth + 1))
				known.mZero.SetLowBits(amount);
		case ISD.SRL:
			known = KnownBits.LShr(Get!(0), Get!(1), false, value.Flags.Has(.Exact));
			if (let amount = GetValidMinimumShiftAmount(value, demanded, depth + 1))
				known.mZero.SetHighBits(amount);
		case ISD.SRA:
			known = KnownBits.AShr(Get!(0), Get!(1), false, value.Flags.Has(.Exact));
		case ISD.ROTL, ISD.ROTR:
			if (let constant = SDPattern.IsConstOrConstSplat(value[1], demanded))
			{
				var amount = APIntOps.Modulo(constant.APIntValue, width);
				known = Get!(0);
				if ((opcode == ISD.ROTL) && (amount != 0))
					amount = width - amount;
				known.mZero = known.mZero.RotR(amount);
				known.mOne = known.mOne.RotR(amount);
			}
		case ISD.FSHL, ISD.FSHR:
			if (let constant = SDPattern.IsConstOrConstSplat(value[2], demanded))
			{
				let amount = APIntOps.Modulo(constant.APIntValue, width);
				if (amount == 0)
				{
					known = ComputeKnownBits(value[(opcode == ISD.FSHL) ? 0 : 1], demanded, depth + 1);
					break;
				}
				known = Get!(0);
				var low = Get!(1);
				let left = (opcode == ISD.FSHL) ? amount : width - amount;
				known <<= left;
				low >>= width - left;
				known = known.UnionWith(low);
			}
		case ISD.SHL_PARTS, ISD.SRA_PARTS, ISD.SRL_PARTS:
			let lowBits = value[0].ScalarBits;
			let low = Get!(0);
			let both = (Get!(1)).Concat(low);
			let amount = Get!(2);
			known = (opcode == ISD.SHL_PARTS) ? KnownBits.Shl(both, amount) : ((opcode == ISD.SRA_PARTS) ? KnownBits.AShr(both, amount) : KnownBits.LShr(both, amount));
			known = (value.mResNo == 0) ? known.ExtractBits(lowBits, 0) : known.ExtractBits(value[1].ScalarBits, lowBits);
		case ISD.SIGN_EXTEND_INREG:
			known = (Get!(0)).SextInReg(((VTSDNode)value[1].mNode).mVT.ScalarBits);
		case ISD.CTTZ, ISD.CTTZ_ZERO_UNDEF:
			known.mZero.SetBitsFrom(BitWidth((Get!(0)).CountMaxTrailingZeros));
		case ISD.CTLZ, ISD.CTLZ_ZERO_UNDEF:
			known.mZero.SetBitsFrom(BitWidth((Get!(0)).CountMaxLeadingZeros));
		case ISD.CTPOP:
			known.mZero.SetBitsFrom(BitWidth((Get!(0)).CountMaxPopulation));
		case ISD.PARITY, ISD.FGETSIGN:
			known.mZero.SetBitsFrom(1);
		case ISD.MGATHER, ISD.MLOAD:
			let loadExtension = (opcode == ISD.MGATHER) ? ((MaskedGatherSDNode)value.mNode).ExtensionType : ((MaskedLoadSDNode)value.mNode).ExtensionType;
			if (loadExtension == .ZExtLoad)
				return KnownBits(((MemSDNode)value.mNode).mMemoryVT.ScalarBits).ZExt(width);
		case ISD.LOAD:
			let load = (LoadSDNode)value.mNode;
			let constant = mTLI.GetTargetConstantFromLoad(load);
			if ((load.ExtensionType == .NonExtLoad) && (constant != null))
			{
				KnownBitsOfConstant(constant, type, demanded, width, ref known);
				break;
			}
			if (value.mResNo == 0)
			{
				var memory = KnownBits(load.mMemoryVT.ScalarBits);
				if (load.Ranges != null)
					ValueTracking.ComputeKnownBitsFromRangeMetadata(load.Ranges, ref memory);
				return ExtendLoaded(memory, load.ExtensionType, width);
			}
		case ISD.ZERO_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ANY_EXTEND_VECTOR_INREG:
			if (type.IsScalableVector)
				break;
			known = ComputeKnownBits(value[0], demanded.ZExt(value[0].Type.Count), depth + 1);
			known = (opcode == ISD.ZERO_EXTEND_VECTOR_INREG) ? known.ZExt(width) : ((opcode == ISD.SIGN_EXTEND_VECTOR_INREG) ? known.SExt(width) : known.AnyExt(width));
		case ISD.ZERO_EXTEND:
			known = (Get!(0)).ZExt(width);
		case ISD.SIGN_EXTEND:
			known = (Get!(0)).SExt(width);
		case ISD.ANY_EXTEND:
			known = (Get!(0)).AnyExt(width);
		case ISD.TRUNCATE:
			known = (Get!(0)).Trunc(width);
		case ISD.AssertZext:
			known = Get!(0);
			known.mZero |= ~APInt.LowBitsSet(width, ((VTSDNode)value[1].mNode).mVT.Bits);
			known.mOne &= ~known.mZero;
		case ISD.AssertAlign:
			// Pointers are aligned, whatever they are made of.
			let zeros = APInt(64, ((AssertAlignSDNode)value.mNode).mAlign).LogBase2;
			known.mZero.SetLowBits(zeros);
			known.mOne.ClearLowBits(zeros);
		case ISD.AssertNoFPClass:
			known = Get!(0);
			let excluded = (FPClassTest)value.GetConstantOperand(1);
			if ((excluded & (.NaN | .Negative)) == (.NaN | .Negative))
				known.MakeNonNegative();
			if ((excluded & (.NaN | .Positive)) == (.NaN | .Positive))
				known.MakeNegative();
		case ISD.ADD, ISD.SUB:
			known = KnownBits.ComputeForAddSub(opcode == ISD.ADD, value.Flags.Has(.NoSignedWrap), value.Flags.Has(.NoUnsignedWrap), Get!(0), Get!(1));
		case ISD.USUBO, ISD.SSUBO, ISD.USUBO_CARRY, ISD.SSUBO_CARRY, ISD.SUBC:
			if ((value.mResNo == 1) && (opcode != ISD.SUBC))
			{
				SetBoolean!(value[0].Type);
				break;
			}
			var borrow = KnownBits(1);
			if ((opcode == ISD.USUBO_CARRY) || (opcode == ISD.SSUBO_CARRY))
				borrow = (Get!(2)).Trunc(1);
			else
				borrow.SetAllZero();
			known = KnownBits.ComputeForSubBorrow(Get!(0), Get!(1), borrow);
		case ISD.UADDO, ISD.SADDO, ISD.UADDO_CARRY, ISD.SADDO_CARRY, ISD.ADDC, ISD.ADDE:
			if ((value.mResNo == 1) && (opcode != ISD.ADDC) && (opcode != ISD.ADDE))
			{
				SetBoolean!(value[0].Type);
				break;
			}
			var carry = KnownBits(1);
			if ((opcode == ISD.UADDO_CARRY) || (opcode == ISD.SADDO_CARRY))
				carry = (Get!(2)).Trunc(1);
			else if (opcode != ISD.ADDE)
				carry.SetAllZero();
			known = KnownBits.ComputeForAddCarry(Get!(0), Get!(1), carry);
		case ISD.UDIV:
			known = KnownBits.UDiv(Get!(0), Get!(1), value.Flags.Has(.Exact));
		case ISD.SDIV:
			known = KnownBits.SDiv(Get!(0), Get!(1), value.Flags.Has(.Exact));
		case ISD.SREM:
			known = KnownBits.SRem(Get!(0), Get!(1));
		case ISD.UREM:
			known = KnownBits.URem(Get!(0), Get!(1));
		case ISD.EXTRACT_ELEMENT:
			known = ComputeKnownBits(value[0], depth + 1).ExtractBits(value.Bits, (int)value.GetConstantOperand(1) * value.Bits);
		case ISD.EXTRACT_VECTOR_ELT:
			let vector = value[0];
			let vectorType = vector.Type;
			if (vectorType.IsScalableVector)
				break;
			// The result may be wider than the element, with any bits above it.
			known = ComputeKnownBits(vector, DemandedByIndex(vectorType, value[1]), depth + 1);
			if (width > vectorType.ScalarBits)
				known = known.AnyExt(width);
		case ISD.INSERT_VECTOR_ELT:
			if (type.IsScalableVector)
				break;
			var isInserted = true;
			var rest = demanded;
			let index = value[2].mNode as ConstantSDNode;
			if ((index != null) && index.APIntValue.ULt((uint64)count))
			{
				isInserted = demanded[(int)index.ZExtValue];
				rest.ClearBit((int)index.ZExtValue);
			}
			known.SetAllConflict();
			if (isInserted)
				known = known.IntersectWith(ComputeKnownBits(value[1], depth + 1).ZExtOrTrunc(width));
			if (!rest.IsZero)
				known = known.IntersectWith(ComputeKnownBits(value[0], rest, depth + 1));
		case ISD.BITREVERSE:
			known = (Get!(0)).ReverseBits();
		case ISD.BSWAP:
			known = (Get!(0)).ByteSwap();
		case ISD.ABS:
			known = (Get!(0)).Abs();
			known.mZero.SetHighBits(ComputeNumSignBits(value[0], demanded, depth + 1) - 1);
		case ISD.USUBSAT:
			known = KnownBits.UsubSat(Get!(0), Get!(1));
		case ISD.UMIN:
			known = KnownBits.UMin(Get!(0), Get!(1));
		case ISD.UMAX:
			known = KnownBits.UMax(Get!(0), Get!(1));
		case ISD.SMIN, ISD.SMAX:
			let isMax = opcode == ISD.SMAX;
			let limit = SDPattern.IsConstOrConstSplat(value[1], demanded);
			if (GetClamp(value, demanded, let low, let high))
			{
				let signBits = Math.Min(low.NumSignBits, high.NumSignBits);
				if (low.IsNegative && high.IsNegative)
				{
					known.mOne.SetHighBits(signBits);
					break;
				}
				if (!low.IsNegative && !high.IsNegative)
				{
					known.mZero.SetHighBits(signBits);
					break;
				}
			}
			known = isMax ? KnownBits.SMax(Get!(0), Get!(1)) : KnownBits.SMin(Get!(0), Get!(1));
			// At least a number that is not negative: the sign bits of the other one are zero then.
			if (isMax && (limit != null) && !limit.APIntValue.IsNegative)
				known.mZero.SetHighBits(Math.Min(ComputeNumSignBits(value[0], depth + 1), limit.APIntValue.NumSignBits));
		case ISD.UINT_TO_FP:
			known.MakeNonNegative();
		case ISD.SINT_TO_FP:
			let source = Get!(0);
			if (source.IsNonNegative)
				known.MakeNonNegative();
			else if (source.IsNegative)
				known.MakeNegative();
		case ISD.FP_TO_UINT_SAT:
			known.mZero.SetBitsFrom(((VTSDNode)value[1].mNode).mVT.ScalarBits);
		case ISD.ATOMIC_LOAD:
			if (value.mResNo != 0)
				break;
			let atomic = (AtomicSDNode)value.mNode;
			var memory = KnownBits(atomic.mMemoryVT.ScalarBits);
			if (atomic.Ranges != null)
				ValueTracking.ComputeKnownBitsFromRangeMetadata(atomic.Ranges, ref memory);
			var loadExtension = atomic.ExtensionType;
			if (loadExtension == .ExtLoad)
			{
				if (mTLI.ExtendForAtomicOps == ISD.ZERO_EXTEND)
					loadExtension = .ZExtLoad;
				else if (mTLI.ExtendForAtomicOps == ISD.SIGN_EXTEND)
					loadExtension = .SExtLoad;
			}
			known = ExtendLoaded(memory, loadExtension, width);
		case ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS, ISD.ATOMIC_CMP_SWAP, ISD.ATOMIC_SWAP, ISD.ATOMIC_LOAD_ADD, ISD.ATOMIC_LOAD_SUB, ISD.ATOMIC_LOAD_AND, ISD.ATOMIC_LOAD_CLR,
			ISD.ATOMIC_LOAD_OR, ISD.ATOMIC_LOAD_XOR, ISD.ATOMIC_LOAD_NAND, ISD.ATOMIC_LOAD_MIN, ISD.ATOMIC_LOAD_MAX, ISD.ATOMIC_LOAD_UMIN, ISD.ATOMIC_LOAD_UMAX:
			if ((opcode == ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS) && (value.mResNo == 1))
			{
				if ((mTLI.GetBooleanContents(type.IsVector, false) == .ZeroOrOne) && (width > 1))
					known.mZero.SetBitsFrom(1);
			}
			else if ((value.mResNo == 0) && (mTLI.ExtendForAtomicOps == ISD.ZERO_EXTEND))
				known.mZero.SetBitsFrom(((AtomicSDNode)value.mNode).mMemoryVT.ScalarBits);
		case ISD.FrameIndex, ISD.TargetFrameIndex:
			mTLI.ComputeKnownBitsForFrameIndex(((FrameIndexSDNode)value.mNode).mIndex, ref known, mMF);
		default:
			// A scalable vector has no elements to demand.
			if (IsTargetOrIntrinsic(opcode) && !type.IsScalableVector)
				mTLI.ComputeKnownBitsForTargetNode(value, ref known, demanded, this, depth);
		}
		return known;
	}

	/// Bits needed for the number.
	static int BitWidth(int value) => APInt(64, (uint64)value).ActiveBits;

	static KnownBits ExtendLoaded(KnownBits memory, LoadExtType loadExtension, int width)
	{
		switch (loadExtension)
		{
		case .ZExtLoad: return memory.ZExt(width);
		case .SExtLoad: return memory.SExt(width);
		case .ExtLoad: return memory.AnyExt(width);
		default: return memory;
		}
	}

	/// The element for a constant index, or all.
	static APInt DemandedByIndex(EVT vectorType, SDValue index)
	{
		let constant = index.mNode as ConstantSDNode;
		let count = vectorType.Count;
		return ((constant != null) && constant.APIntValue.ULt((uint64)count)) ? .OneBit(count, (int)constant.ZExtValue) : .AllOnes(count);
	}

	/// The limits of smax(smin(x, high), low), or the other way round.
	static bool GetClamp(SDValue value, APInt demanded, out APInt low, out APInt high)
	{
		low = high = default;
		let isMax = value.Opcode == ISD.SMAX;
		let outer = SDPattern.IsConstOrConstSplat(value[1], demanded);
		if ((outer == null) || (value[0].Opcode != (isMax ? ISD.SMIN : ISD.SMAX)))
			return false;
		let inner = SDPattern.IsConstOrConstSplat(value[0][1], demanded);
		if (inner == null)
			return false;
		low = (isMax ? outer : inner).APIntValue;
		high = (isMax ? inner : outer).APIntValue;
		return low.SLe(high);
	}

	static APInt? BitsOfConstant(Constant constant)
	{
		if (let integer = constant as ConstantInt)
			return integer.mValue;
		if (let number = constant as ConstantFP)
			return number.mValue.mBits;
		return null;
	}

	/// The bits of a constant that is loaded as a value of the type.
	void KnownBitsOfConstant(Constant loaded, EVT type, APInt demanded, int width, ref KnownBits known)
	{
		var constant = loaded;
		if (type.IsScalableVector || (demanded.Width * width != constant.mType.PrimitiveSizeInBits))
			return;
		if (constant.mType.IsVector)
		{
			if (let splat = constant.GetSplatValue())
				constant = splat;
		}
		if (constant.mType.IsVector && (width == constant.mType.ScalarSizeInBits))
		{
			known.SetAllConflict();
			for (int i < demanded.Width)
			{
				if (!demanded[i])
					continue;
				let element = constant.GetAggregateElement(i);
				let bits = (element != null) ? BitsOfConstant(element) : null;
				if (!bits.HasValue)
				{
					known.ResetAll();
					return;
				}
				known.mOne &= bits.Value;
				known.mZero &= ~bits.Value;
			}
		}
		else if (width == constant.mType.PrimitiveSizeInBits)
		{
			if (let bits = BitsOfConstant(constant))
				known = .MakeConstant(bits);
		}
	}

	// Sign bits

	public int ComputeNumSignBits(SDValue value, int depth = 0) => ComputeNumSignBits(value, AllElements(value.Type), depth);

	/// How many bits at the top are the same as the sign bit, with the sign bit itself.
	public int ComputeNumSignBits(SDValue value, APInt demanded, int depth = 0)
	{
		let type = value.Type;
		let width = type.ScalarBits;
		let count = demanded.Width;
		if (let constant = value.mNode as ConstantSDNode)
			return constant.APIntValue.NumSignBits;
		if ((depth >= cMaxRecursionDepth) || demanded.IsZero)
			return 1;
		let opcode = value.Opcode;
		int firstAnswer = 1;

		mixin Get(int index)
		{
			ComputeNumSignBits(value[index], demanded, depth + 1)
		}
		mixin ReturnSmaller(int first, int second)
		{
			let firstBits = Get!(first);
			if (firstBits == 1)
				return 1;
			return Math.Min(firstBits, Get!(second));
		}
		// Of a source with more bits, of which only the low ones are left.
		mixin TruncatedSignBits(int sourceSignBits, int sourceBits)
		{
			Math.Max(sourceSignBits - (sourceBits - width), 1)
		}

		switch (opcode)
		{
		case ISD.AssertSext:
			return width - ((VTSDNode)value[1].mNode).mVT.Bits + 1;
		case ISD.AssertZext:
			return width - ((VTSDNode)value[1].mNode).mVT.Bits;
		case ISD.FREEZE:
			if (IsGuaranteedNotToBeUndefOrPoison(value[0], demanded, false))
				return Get!(0);
		case ISD.MERGE_VALUES:
			return Get!(value.mResNo);
		case ISD.SPLAT_VECTOR:
			let sourceSignBits = ComputeNumSignBits(value[0], depth + 1);
			let extra = value[0].Bits - width;
			if (sourceSignBits > extra)
				return sourceSignBits - extra;
		case ISD.BUILD_VECTOR:
			int result = width;
			for (int i = 0; (i < value.NumOperands) && (result > 1); i++)
			{
				if (!demanded[i])
					continue;
				let operand = value[i];
				if (let constant = operand.mNode as ConstantSDNode)
					result = Math.Min(result, constant.APIntValue.Trunc(width).NumSignBits);
				else
					result = Math.Min(result, TruncatedSignBits!(ComputeNumSignBits(operand, depth + 1), operand.Bits));
			}
			return result;
		case ISD.VECTOR_COMPRESS:
			let passThru = Get!(2);
			return (passThru == 1) ? 1 : Math.Min(passThru, ComputeNumSignBits(value[0], depth + 1));
		case ISD.VECTOR_SHUFFLE:
			APInt left = default, right = default;
			if (!VectorUtils.GetShuffleDemandedElts(count, ((ShuffleVectorSDNode)value.mNode).Mask, demanded, ref left, ref right))
				return 1;
			int result = int.MaxValue;
			if (!left.IsZero)
				result = ComputeNumSignBits(value[0], left, depth + 1);
			if (!right.IsZero)
				result = Math.Min(result, ComputeNumSignBits(value[1], right, depth + 1));
			if (result != 1)
				return result;
		case ISD.BITCAST:
			let source = value[0];
			let sourceType = source.Type;
			if (type.IsScalableVector || (!sourceType.IsInteger && !sourceType.IsFloatingPoint))
				break;
			let sourceBits = sourceType.ScalarBits;
			if (width == sourceBits)
				return ComputeNumSignBits(source, demanded, depth + 1);
			if (sourceBits % width == 0)
			{
				let scale = sourceBits / width;
				let sourceSignBits = ComputeNumSignBits(source, APInt.ScaleBitMask(demanded, count / scale), depth + 1);
				if (sourceSignBits == sourceBits)
					return width;
				int result = width;
				for (int i < count)
				{
					if (!demanded[i])
						continue;
					// The part at the top has the sign bits first.
					let part = i % scale;
					let offset = (mDataLayout.mBigEndian ? part : scale - 1 - part) * width;
					if (sourceSignBits <= offset)
						return 1;
					result = Math.Min(result, sourceSignBits - offset);
				}
				return result;
			}
		case ISD.FP_TO_SINT_SAT:
			return width - ((VTSDNode)value[1].mNode).mVT.ScalarBits + 1;
		case ISD.SIGN_EXTEND:
			return Get!(0) + width - value[0].ScalarBits;
		case ISD.SIGN_EXTEND_INREG:
			return Math.Max(width - ((VTSDNode)value[1].mNode).mVT.ScalarBits + 1, Get!(0));
		case ISD.SIGN_EXTEND_VECTOR_INREG:
			if (type.IsScalableVector)
				break;
			let source = value[0];
			return ComputeNumSignBits(source, demanded.ZExt(source.Type.Count), depth + 1) + width - source.ScalarBits;
		case ISD.SRA:
			let shifted = Get!(0);
			if (let amount = GetValidMinimumShiftAmount(value, demanded, depth + 1))
				return Math.Min(shifted + amount, width);
			return shifted;
		case ISD.SHL:
			if (let range = GetValidShiftAmountRange(value, demanded, depth + 1))
			{
				let max = (int)range.UnsignedMax.ZExtValue;
				let min = (int)range.UnsignedMin.ZExtValue;
				// If all bits of the loadExtension are shifted out, only the narrow value matters.
				if (SDPattern.IsExtOpcode(value[0].Opcode))
				{
					let narrow = value[0][0];
					let difference = value[0].ScalarBits - narrow.ScalarBits;
					if (difference <= min)
					{
						let signBits = difference + ComputeNumSignBits(narrow, demanded, depth + 1);
						if (max < signBits)
							return signBits - max;
					}
				}
				let signBits = Get!(0);
				if (max < signBits)
					return signBits - max;
			}
		case ISD.AND, ISD.OR, ISD.XOR:
			let signBits = Get!(0);
			// Known bits may tell more.
			if (signBits != 1)
				firstAnswer = Math.Min(signBits, Get!(1));
		case ISD.SELECT, ISD.VSELECT:
			ReturnSmaller!(1, 2);
		case ISD.SELECT_CC:
			ReturnSmaller!(2, 3);
		case ISD.SMIN, ISD.SMAX:
			if (GetClamp(value, demanded, let low, let high))
				return Math.Min(low.NumSignBits, high.NumSignBits);
			ReturnSmaller!(0, 1);
		case ISD.UMIN, ISD.UMAX, ISD.AVGCEILS, ISD.AVGFLOORS:
			ReturnSmaller!(0, 1);
		case ISD.SSUBO_CARRY, ISD.USUBO_CARRY, ISD.SADDO, ISD.UADDO, ISD.SADDO_CARRY, ISD.UADDO_CARRY, ISD.SSUBO, ISD.USUBO, ISD.SMULO, ISD.UMULO:
			// The difference of equal values is only the borrow: all zeros or all ones.
			if (((opcode == ISD.SSUBO_CARRY) || (opcode == ISD.USUBO_CARRY)) && (value.mResNo == 0) && (value[0] == value[1]))
				return width;
			if ((value.mResNo == 1) && (mTLI.GetBooleanContents(type.IsVector, false) == .ZeroOrNegativeOne))
				return width;
		case ISD.SETCC, ISD.SETCCCARRY, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS:
			if (mTLI.GetBooleanContents(value[value.mNode.IsStrictFPOpcode ? 1 : 0].Type) == .ZeroOrNegativeOne)
				return width;
		case ISD.ROTL, ISD.ROTR:
			let signBits = Get!(0);
			if (signBits == width)
				return width;
			if (let constant = SDPattern.IsConstOrConstSplat(value[1], demanded))
			{
				var amount = APIntOps.Modulo(constant.APIntValue, width);
				if (opcode == ISD.ROTR)
					amount = (width - amount) % width;
				if (signBits > amount + 1)
					return signBits - amount;
			}
		case ISD.ADD, ISD.ADDC:
			let left = Get!(0);
			if (left == 1)
				return 1;
			let constant = SDPattern.IsConstOrConstSplat(value[1], demanded);
			if ((constant != null) && constant.IsAllOnes)
			{
				let known = ComputeKnownBits(value[0], demanded, depth + 1);
				// 0 or 1 less 1, and no overflow for numbers that are not negative.
				if ((known.mZero | 1).IsAllOnes)
					return width;
				if (known.IsNonNegative)
					return left;
			}
			let right = Get!(1);
			return (right == 1) ? 1 : Math.Min(left, right) - 1;
		case ISD.SUB:
			let right = Get!(1);
			if (right == 1)
				return 1;
			let constant = SDPattern.IsConstOrConstSplat(value[0], demanded);
			if ((constant != null) && constant.IsZero)
			{
				let known = ComputeKnownBits(value[1], demanded, depth + 1);
				if ((known.mZero | 1).IsAllOnes)
					return width;
				if (known.IsNonNegative)
					return right;
			}
			let left = Get!(0);
			return (left == 1) ? 1 : Math.Min(left, right) - 1;
		case ISD.MUL:
			let left = ComputeNumSignBits(value[0], depth + 1);
			if (left == 1)
				break;
			let right = ComputeNumSignBits(value[1], depth + 1);
			if (right == 1)
				break;
			let validBits = (width - left + 1) + (width - right + 1);
			return (validBits > width) ? 1 : width - validBits + 1;
		case ISD.SREM:
			return Get!(0);
		case ISD.TRUNCATE:
			let sourceSignBits = ComputeNumSignBits(value[0], depth + 1);
			let extra = value[0].ScalarBits - width;
			if (sourceSignBits > extra)
				return sourceSignBits - extra;
		case ISD.EXTRACT_ELEMENT:
			if (type.IsScalableVector)
				break;
			let parts = value[0].Bits / value.Bits;
			let above = parts - 1 - (int)value.GetConstantOperand(1);
			return Math.Clamp(ComputeNumSignBits(value[0], depth + 1) - above * value.Bits, 1, value.Bits);
		case ISD.INSERT_VECTOR_ELT:
			if (type.IsScalableVector)
				break;
			var isInserted = true;
			var rest = demanded;
			let index = value[2].mNode as ConstantSDNode;
			if ((index != null) && index.APIntValue.ULt((uint64)count))
			{
				isInserted = demanded[(int)index.ZExtValue];
				rest.ClearBit((int)index.ZExtValue);
			}
			int result = int.MaxValue;
			if (isInserted)
			{
				if (value[1].ScalarBits != width)
					break;
				result = ComputeNumSignBits(value[1], depth + 1);
			}
			if (!rest.IsZero)
				result = Math.Min(result, ComputeNumSignBits(value[0], rest, depth + 1));
			return result;
		case ISD.EXTRACT_VECTOR_ELT:
			let vectorType = value[0].Type;
			if (vectorType.IsScalableVector || (value.Bits != vectorType.ScalarBits))
				break;
			return ComputeNumSignBits(value[0], DemandedByIndex(vectorType, value[1]), depth + 1);
		case ISD.EXTRACT_SUBVECTOR:
			let source = value[0];
			if (source.Type.IsScalableVector)
				break;
			return ComputeNumSignBits(source, demanded.ZExt(source.Type.Count).Shl((int)value.GetConstantOperand(1)), depth + 1);
		case ISD.CONCAT_VECTORS:
			if (type.IsScalableVector)
				break;
			int result = int.MaxValue;
			let partCount = value[0].Type.Count;
			for (int i = 0; (i < value.NumOperands) && (result > 1); i++)
			{
				let part = demanded.Extract(partCount, i * partCount);
				if (!part.IsZero)
					result = Math.Min(result, ComputeNumSignBits(value[i], part, depth + 1));
			}
			return result;
		case ISD.INSERT_SUBVECTOR:
			if (type.IsScalableVector)
				break;
			let index = (int)value.GetConstantOperand(2);
			let partCount = value[1].Type.Count;
			let part = demanded.Extract(partCount, index);
			var rest = demanded;
			rest.ClearBits(index, index + partCount);
			int result = int.MaxValue;
			if (!part.IsZero)
			{
				result = ComputeNumSignBits(value[1], part, depth + 1);
				if (result == 1)
					return 1;
			}
			if (!rest.IsZero)
				result = Math.Min(result, ComputeNumSignBits(value[0], rest, depth + 1));
			return result;
		case ISD.LOAD:
			if (value.mResNo != 0)
				break;
			let load = (LoadSDNode)value.mNode;
			if (load.Ranges != null)
			{
				if (!demanded.IsOne)
					break;
				var range = ConstantRange.GetConstantRangeFromMetadata(load.Ranges);
				if (width > range.BitWidth)
				{
					if (load.ExtensionType == .SExtLoad)
						range = range.SignExtend(width);
					else if (load.ExtensionType == .ZExtLoad)
						range = range.ZeroExtend(width);
				}
				if (width != range.BitWidth)
					break;
				return Math.Min(range.SignedMin.NumSignBits, range.SignedMax.NumSignBits);
			}
			switch (load.ExtensionType)
			{
			case .SExtLoad: return width - load.mMemoryVT.ScalarBits + 1;
			case .ZExtLoad: return width - load.mMemoryVT.ScalarBits;
			case .NonExtLoad:
				let constant = mTLI.GetTargetConstantFromLoad(load);
				if ((constant == null) || !constant.mType.IsVector || type.IsScalableVector || (count * width != constant.mType.PrimitiveSizeInBits) ||
					(width != constant.mType.ScalarSizeInBits))
					break;
				int result = width;
				for (int i < count)
				{
					if (!demanded[i])
						continue;
					let element = constant.GetAggregateElement(i);
					let bits = (element != null) ? BitsOfConstant(element) : null;
					if (!bits.HasValue)
						return 1;
					result = Math.Min(result, bits.Value.NumSignBits);
				}
				return result;
			default:
			}
		case ISD.ATOMIC_CMP_SWAP, ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS, ISD.ATOMIC_SWAP, ISD.ATOMIC_LOAD_ADD, ISD.ATOMIC_LOAD_SUB, ISD.ATOMIC_LOAD_AND, ISD.ATOMIC_LOAD_CLR,
			ISD.ATOMIC_LOAD_OR, ISD.ATOMIC_LOAD_XOR, ISD.ATOMIC_LOAD_NAND, ISD.ATOMIC_LOAD_MIN, ISD.ATOMIC_LOAD_MAX, ISD.ATOMIC_LOAD_UMIN, ISD.ATOMIC_LOAD_UMAX,
			ISD.ATOMIC_LOAD:
			if (value.mResNo != 0)
				break;
			let atomic = (AtomicSDNode)value.mNode;
			let memoryBits = atomic.mMemoryVT.ScalarBits;
			if (memoryBits == width)
				return 1;
			let loadExtension = (opcode == ISD.ATOMIC_LOAD) ? atomic.ExtensionType : LoadExtType.NonExtLoad;
			if (loadExtension == .SExtLoad)
				return width - memoryBits + 1;
			if (loadExtension == .ZExtLoad)
				return width - memoryBits;
			if (mTLI.ExtendForAtomicOps == ISD.SIGN_EXTEND)
				return width - memoryBits + 1;
			if (mTLI.ExtendForAtomicOps == ISD.ZERO_EXTEND)
				return width - memoryBits;
		default:
			if (IsTargetOrIntrinsic(opcode) && !type.IsScalableVector)
				firstAnswer = Math.Max(firstAnswer, mTLI.ComputeNumSignBitsForTargetNode(value, demanded, this, depth));
		}
		return Math.Max(firstAnswer, ComputeKnownBits(value, demanded, depth).CountMinSignBits);
	}

	/// The bits that a signed number needs.
	public int ComputeMaxSignificantBits(SDValue value, int depth = 0) => value.ScalarBits - ComputeNumSignBits(value, depth) + 1;
	public int ComputeMaxSignificantBits(SDValue value, APInt demanded, int depth = 0) => value.ScalarBits - ComputeNumSignBits(value, demanded, depth) + 1;

	// Overflow

	public enum OverflowKind
	{
		Never,
		Sometime,
		Always
	}

	static OverflowKind MapOverflowResult(ConstantRange.OverflowResult result)
	{
		switch (result)
		{
		case .MayOverflow: return .Sometime;
		case .NeverOverflows: return .Never;
		default: return .Always;
		}
	}
	ConstantRange KnownRange(SDValue value, bool isSigned) => ConstantRange.FromKnownBits(ComputeKnownBits(value), isSigned);

	public OverflowKind ComputeOverflowForAdd(bool isSigned, SDValue a, SDValue b) => isSigned ? ComputeOverflowForSignedAdd(a, b) : ComputeOverflowForUnsignedAdd(a, b);
	public OverflowKind ComputeOverflowForSub(bool isSigned, SDValue a, SDValue b) => isSigned ? ComputeOverflowForSignedSub(a, b) : ComputeOverflowForUnsignedSub(a, b);
	public OverflowKind ComputeOverflowForMul(bool isSigned, SDValue a, SDValue b) => isSigned ? ComputeOverflowForSignedMul(a, b) : ComputeOverflowForUnsignedMul(a, b);

	public OverflowKind ComputeOverflowForSignedAdd(SDValue a, SDValue b) =>
		(SDPattern.IsNullConstant(b) || ((ComputeNumSignBits(a) > 1) && (ComputeNumSignBits(b) > 1))) ? .Never : .Sometime;
	public OverflowKind ComputeOverflowForUnsignedAdd(SDValue a, SDValue b)
	{
		if (SDPattern.IsNullConstant(b))
			return .Never;
		// The high half of a product is never the largest number.
		let knownB = ComputeKnownBits(b);
		if ((a.Opcode == ISD.UMUL_LOHI) && (a.mResNo == 1) && knownB.MaxValue.ULt((uint64)2))
			return .Never;
		let knownA = ComputeKnownBits(a);
		if ((b.Opcode == ISD.UMUL_LOHI) && (b.mResNo == 1) && knownA.MaxValue.ULt((uint64)2))
			return .Never;
		return MapOverflowResult(ConstantRange.FromKnownBits(knownA, false).UnsignedAddMayOverflow(.FromKnownBits(knownB, false)));
	}
	public OverflowKind ComputeOverflowForSignedSub(SDValue a, SDValue b)
	{
		if (SDPattern.IsNullConstant(b) || ((ComputeNumSignBits(a) > 1) && (ComputeNumSignBits(b) > 1)))
			return .Never;
		return MapOverflowResult(KnownRange(a, true).SignedSubMayOverflow(KnownRange(b, true)));
	}
	public OverflowKind ComputeOverflowForUnsignedSub(SDValue a, SDValue b) =>
		SDPattern.IsNullConstant(b) ? .Never : MapOverflowResult(KnownRange(a, false).UnsignedSubMayOverflow(KnownRange(b, false)));
	public OverflowKind ComputeOverflowForUnsignedMul(SDValue a, SDValue b) =>
		(SDPattern.IsNullConstant(b) || SDPattern.IsOneConstant(b)) ? .Never : MapOverflowResult(KnownRange(a, false).UnsignedMulMayOverflow(KnownRange(b, false)));
	public OverflowKind ComputeOverflowForSignedMul(SDValue a, SDValue b)
	{
		if (SDPattern.IsNullConstant(b) || SDPattern.IsOneConstant(b))
			return .Never;
		let width = a.ScalarBits;
		let signBits = ComputeNumSignBits(a) + ComputeNumSignBits(b);
		if (signBits > width + 1)
			return .Never;
		// Only the product of the two smallest numbers overflows.
		if ((signBits == width + 1) && (ComputeKnownBits(a).IsNonNegative || ComputeKnownBits(b).IsNonNegative))
			return .Never;
		return .Sometime;
	}
	public bool WillNotOverflowAdd(bool isSigned, SDValue a, SDValue b) => ComputeOverflowForAdd(isSigned, a, b) == .Never;
	public bool WillNotOverflowSub(bool isSigned, SDValue a, SDValue b) => ComputeOverflowForSub(isSigned, a, b) == .Never;
	public bool WillNotOverflowMul(bool isSigned, SDValue a, SDValue b) => ComputeOverflowForMul(isSigned, a, b) == .Never;
}
