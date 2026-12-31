// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAG.cpp (undefined values, powers of two, NaN and zero)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension SelectionDAG
{
	// Undefined values and poison

	/// With poisonOnly, undefined values that are not poison are fine.
	public bool IsGuaranteedNotToBeUndefOrPoison(SDValue value, bool poisonOnly = false, int depth = 0) =>
		(value.Opcode == ISD.FREEZE) || IsGuaranteedNotToBeUndefOrPoison(value, AllElements(value.Type), poisonOnly, depth);
	/// The value itself if the wanted elements cannot be poison (or, without poisonOnly, undef) anyway.
	public SDValue GetFreeze(SDValue value, APInt demanded, bool poisonOnly) =>
		IsGuaranteedNotToBeUndefOrPoison(value, demanded, poisonOnly) ? value : GetFreeze(value);

	public bool IsGuaranteedNotToBePoison(SDValue value, int depth = 0) => IsGuaranteedNotToBeUndefOrPoison(value, true, depth);
	public bool IsGuaranteedNotToBePoison(SDValue value, APInt demanded, int depth = 0) => IsGuaranteedNotToBeUndefOrPoison(value, demanded, true, depth);

	public bool IsGuaranteedNotToBeUndefOrPoison(SDValue value, APInt demanded, bool poisonOnly = false, int depth = 0)
	{
		let opcode = value.Opcode;
		if (opcode == ISD.FREEZE)
			return true;
		if (depth >= cMaxRecursionDepth)
			return false;
		if ((value.mNode is ConstantSDNode) || (value.mNode is ConstantFPSDNode))
			return true;

		switch (opcode)
		{
		case ISD.CONDCODE, ISD.VALUETYPE, ISD.FrameIndex, ISD.TargetFrameIndex, ISD.CopyFromReg:
			return true;
		case ISD.POISON:
			return false;
		case ISD.UNDEF:
			return poisonOnly;
		case ISD.BUILD_VECTOR:
			for (int i < value.NumOperands)
			{
				if (demanded[i] && !IsGuaranteedNotToBeUndefOrPoison(value[i], poisonOnly, depth + 1))
					return false;
			}
			return true;
		case ISD.EXTRACT_SUBVECTOR:
			let source = value[0];
			if (source.Type.IsScalableVector)
				break;
			return IsGuaranteedNotToBeUndefOrPoison(source, demanded.ZExt(source.Type.Count).Shl((int)value.GetConstantOperand(1)), poisonOnly, depth + 1);
		case ISD.INSERT_SUBVECTOR:
			if (value.Type.IsScalableVector)
				break;
			let index = (int)value.GetConstantOperand(2);
			let partCount = value[1].Type.Count;
			let part = demanded.Extract(partCount, index);
			var rest = demanded;
			rest.ClearBits(index, index + partCount);
			return (part.IsZero || IsGuaranteedNotToBeUndefOrPoison(value[1], part, poisonOnly, depth + 1)) &&
				(rest.IsZero || IsGuaranteedNotToBeUndefOrPoison(value[0], rest, poisonOnly, depth + 1));
		case ISD.EXTRACT_VECTOR_ELT:
			let vectorType = value[0].Type;
			let index = value[1].mNode as ConstantSDNode;
			if (vectorType.IsFixedLengthVector && (index != null) && index.APIntValue.ULt((uint64)vectorType.Count))
				return IsGuaranteedNotToBeUndefOrPoison(value[0], .OneBit(vectorType.Count, (int)index.ZExtValue), poisonOnly, depth + 1);
		case ISD.INSERT_VECTOR_ELT:
			let vectorType = value[0].Type;
			let constant = value[2].mNode as ConstantSDNode;
			if (!vectorType.IsFixedLengthVector || (constant == null) || !constant.APIntValue.ULt((uint64)vectorType.Count))
				break;
			let index = (int)constant.ZExtValue;
			if (demanded[index] && !IsGuaranteedNotToBeUndefOrPoison(value[1], poisonOnly, depth + 1))
				return false;
			let rest = demanded.WithBit(index, false);
			return rest.IsZero || IsGuaranteedNotToBeUndefOrPoison(SDPattern.PeekThroughInsertVectorElt(value[0], rest), rest, poisonOnly, depth + 1);
		case ISD.SCALAR_TO_VECTOR:
			// Elements after the first are undefined.
			if (demanded.UGt((uint64)1) && !poisonOnly)
				return false;
			return !demanded[0] || IsGuaranteedNotToBeUndefOrPoison(value[0], poisonOnly, depth + 1);
		case ISD.SPLAT_VECTOR:
			return IsGuaranteedNotToBeUndefOrPoison(value[0], poisonOnly, depth + 1);
		case ISD.VECTOR_SHUFFLE:
			APInt left = default, right = default;
			if (!VectorUtils.GetShuffleDemandedElts(demanded.Width, ((ShuffleVectorSDNode)value.mNode).Mask, demanded, ref left, ref right))
				return false;
			return (left.IsZero || IsGuaranteedNotToBeUndefOrPoison(value[0], left, poisonOnly, depth + 1)) &&
				(right.IsZero || IsGuaranteedNotToBeUndefOrPoison(value[1], right, poisonOnly, depth + 1));
		case ISD.SHL, ISD.SRL, ISD.SRA:
			// Amounts that may be undefined are too large, which CanCreateUndefOrPoison checks.
			return !CanCreateUndefOrPoison(value, demanded, poisonOnly, true, depth) && IsGuaranteedNotToBeUndefOrPoison(value[0], demanded, poisonOnly, depth + 1);
		case ISD.BSWAP, ISD.CTPOP, ISD.BITREVERSE, ISD.AND, ISD.OR, ISD.XOR, ISD.ADD, ISD.SUB, ISD.MUL, ISD.SADDSAT, ISD.UADDSAT, ISD.SSUBSAT, ISD.USUBSAT, ISD.SSHLSAT,
			ISD.USHLSAT, ISD.SMIN, ISD.SMAX, ISD.UMIN, ISD.UMAX, ISD.ZERO_EXTEND, ISD.SIGN_EXTEND, ISD.ANY_EXTEND, ISD.TRUNCATE, ISD.VSELECT:
			// Every element depends on the same one of the operands.
			if (CanCreateUndefOrPoison(value, demanded, poisonOnly, true, depth))
				return false;
			for (let operand in value.mNode.Operands)
			{
				if (!IsGuaranteedNotToBeUndefOrPoison(operand, demanded, poisonOnly, depth + 1))
					return false;
			}
			return true;
		default:
			if (IsTargetOrIntrinsic(opcode))
				return mTLI.IsGuaranteedNotToBeUndefOrPoisonForTargetNode(value, demanded, this, poisonOnly, depth);
		}

		if (CanCreateUndefOrPoison(value, poisonOnly, true, depth))
			return false;
		for (let operand in value.mNode.Operands)
		{
			if (!IsGuaranteedNotToBeUndefOrPoison(operand, poisonOnly, depth + 1))
				return false;
		}
		return true;
	}

	/// Whether the operation can have an undefined result for defined operands.
	public bool CanCreateUndefOrPoison(SDValue value, bool poisonOnly = false, bool considerFlags = true, int depth = 0) =>
		CanCreateUndefOrPoison(value, AllElements(value.Type), poisonOnly, considerFlags, depth);
	public bool CanCreateUndefOrPoison(SDValue value, APInt demanded, bool poisonOnly = false, bool considerFlags = true, int depth = 0)
	{
		if (considerFlags && value.mNode.HasPoisonGeneratingFlags)
			return true;
		let opcode = value.Opcode;
		switch (opcode)
		{
		case ISD.AssertSext, ISD.AssertZext, ISD.AssertAlign, ISD.AssertNoFPClass:
			return true;
		case ISD.FREEZE, ISD.CONCAT_VECTORS, ISD.INSERT_SUBVECTOR, ISD.EXTRACT_SUBVECTOR, ISD.SADDSAT, ISD.UADDSAT, ISD.SSUBSAT, ISD.USUBSAT, ISD.MULHU, ISD.MULHS,
			ISD.AVGFLOORS, ISD.AVGFLOORU, ISD.AVGCEILS, ISD.AVGCEILU, ISD.ABDU, ISD.ABDS, ISD.SMIN, ISD.SMAX, ISD.SCMP, ISD.UMIN, ISD.UMAX, ISD.UCMP, ISD.AND, ISD.XOR,
			ISD.ROTL, ISD.ROTR, ISD.FSHL, ISD.FSHR, ISD.BSWAP, ISD.CTTZ, ISD.CTLZ, ISD.CTLS, ISD.CTPOP, ISD.BITREVERSE, ISD.PARITY, ISD.SIGN_EXTEND, ISD.TRUNCATE,
			ISD.SIGN_EXTEND_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG, ISD.BITCAST, ISD.BUILD_VECTOR, ISD.BUILD_PAIR, ISD.SPLAT_VECTOR, ISD.FABS,
			ISD.ABS:
			return false;
		case ISD.ADDC, ISD.SUBC, ISD.ADDE, ISD.SUBE, ISD.SADDO, ISD.SSUBO, ISD.SMULO, ISD.SADDO_CARRY, ISD.SSUBO_CARRY, ISD.UADDO, ISD.USUBO, ISD.UMULO, ISD.UADDO_CARRY,
			ISD.USUBO_CARRY:
			return false;
		case ISD.SELECT_CC, ISD.SETCC:
			if (value[0].Type.IsInteger)
				return false;
			// Conditions that do not say what holds for unordered operands.
			return ((int)((CondCodeSDNode)value[(opcode == ISD.SETCC) ? 2 : 4].mNode).mCondition & 0x10) != 0;
		case ISD.OR, ISD.ZERO_EXTEND, ISD.SELECT, ISD.VSELECT, ISD.ADD, ISD.SUB, ISD.MUL, ISD.FNEG, ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV, ISD.FREM, ISD.FCOPYSIGN, ISD.FMA,
			ISD.FMAD, ISD.FMULADD, ISD.FP_EXTEND, ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			// Only flags make poison.
			return false;
		case ISD.SHL, ISD.SRL, ISD.SRA:
			return !GetValidMaximumShiftAmount(value, demanded, depth + 1).HasValue;
		case ISD.CTTZ_ZERO_UNDEF, ISD.CTLZ_ZERO_UNDEF:
			return !IsKnownNeverZero(value[0], depth + 1);
		case ISD.SCALAR_TO_VECTOR:
			return !poisonOnly && demanded.UGt((uint64)1);
		case ISD.INSERT_VECTOR_ELT, ISD.EXTRACT_VECTOR_ELT:
			let index = ComputeKnownBits(value[(opcode == ISD.INSERT_VECTOR_ELT) ? 2 : 1], depth + 1);
			return index.MaxValue.UGe((uint64)value[0].Type.Count);
		case ISD.VECTOR_SHUFFLE:
			let mask = ((ShuffleVectorSDNode)value.mNode).Mask;
			for (int i < mask.Length)
			{
				if ((mask[i] < 0) && demanded[i])
					return true;
			}
			return false;
		case ISD.VECTOR_COMPRESS:
			return false;
		default:
			return !IsTargetOrIntrinsic(opcode) || mTLI.CanCreateUndefOrPoisonForTargetNode(value, demanded, this, poisonOnly, considerFlags, depth);
		}
	}

	// Numbers

	/// An OR or XOR that is the same as an addition.
	public bool IsADDLike(SDValue value, bool noWrap = false)
	{
		if (value.Opcode == ISD.OR)
			return value.Flags.Has(.Disjoint) || HaveNoCommonBitsSet(value[0], value[1]);
		return (value.Opcode == ISD.XOR) && !noWrap && SDPattern.IsMinSignedConstant(value[1]);
	}
	public bool IsBaseWithConstantOffset(SDValue value) => (value.NumOperands == 2) && (value[1].mNode is ConstantSDNode) && (value.IsAnyAdd || IsADDLike(value));

	public bool IsKnownToBeAPowerOfTwo(SDValue value, int depth = 0)
	{
		if (depth >= cMaxRecursionDepth)
			return false;
		let width = value.ScalarBits;
		bool IsPower(ConstantSDNode constant) => (constant != null) && constant.APIntValue.ZExtOrTrunc(width).IsPowerOf2;
		if (SDPattern.MatchUnaryPredicate(value, scope (constant) => (constant != null) && constant.APIntValue.ZExtOrTrunc(width).IsPowerOf2))
			return true;
		switch (value.Opcode)
		{
		case ISD.SHL, ISD.SRL:
			// The bit may not be shifted out.
			let constant = SDPattern.IsConstOrConstSplat(value[0]);
			if ((constant != null) && ((value.Opcode == ISD.SHL) ? constant.APIntValue.IsOne : constant.APIntValue.IsSignedMin))
				return true;
			return IsKnownToBeAPowerOfTwo(value[0], depth + 1) && IsKnownNeverZero(value, depth);
		case ISD.ROTL, ISD.ROTR:
			return IsKnownToBeAPowerOfTwo(value[0], depth + 1);
		case ISD.BUILD_VECTOR:
			for (let operand in value.mNode.Operands)
			{
				if (!IsPower(operand.mNode as ConstantSDNode))
					return false;
			}
			return true;
		case ISD.SPLAT_VECTOR:
			return IsPower(value[0].mNode as ConstantSDNode);
		case ISD.VSCALE:
			return mTLI.IsVScaleKnownToBeAPowerOfTwo && IsKnownToBeAPowerOfTwo(value[0], depth + 1);
		case ISD.SMIN, ISD.SMAX, ISD.UMIN, ISD.UMAX:
			return IsKnownToBeAPowerOfTwo(value[1], depth + 1) && IsKnownToBeAPowerOfTwo(value[0], depth + 1);
		case ISD.SELECT, ISD.VSELECT:
			return IsKnownToBeAPowerOfTwo(value[2], depth + 1) && IsKnownToBeAPowerOfTwo(value[1], depth + 1);
		case ISD.AND:
			// x & -x
			for (int i < 2)
			{
				let negated = value[1 - i];
				if ((negated.Opcode == ISD.SUB) && SDPattern.IsZeroOrZeroSplat(negated[0]) && (negated[1] == value[i]))
					return IsKnownNeverZero(value[i], depth);
			}
			return false;
		case ISD.ZERO_EXTEND:
			return IsKnownToBeAPowerOfTwo(value[0], depth + 1);
		default:
			return false;
		}
	}
	/// Of a number whose absolute value is a power of two that is an integer.
	public bool IsKnownToBeAPowerOfTwoFP(SDValue value, int depth = 0)
	{
		if (let constant = SDPattern.IsConstOrConstSplatFP(value, true))
			return constant.APFValue.ExactLog2Abs() >= 0;
		return ((value.Opcode == ISD.UINT_TO_FP) || (value.Opcode == ISD.SINT_TO_FP)) && IsKnownToBeAPowerOfTwo(value[0], depth + 1);
	}

	public bool IsKnownNeverNaN(SDValue value, bool isSignaling = false, int depth = 0) => IsKnownNeverNaN(value, AllElements(value.Type), isSignaling, depth);
	public bool IsKnownNeverSNaN(SDValue value, int depth = 0) => IsKnownNeverNaN(value, true, depth);
	public bool IsKnownNeverSNaN(SDValue value, APInt demanded, int depth = 0) => IsKnownNeverNaN(value, demanded, true, depth);
	/// With isSignaling, quiet NaNs are fine.
	public bool IsKnownNeverNaN(SDValue value, APInt demanded, bool isSignaling = false, int depth = 0)
	{
		if (mTLI.mTM.mOptions.mNoNaNsFPMath || value.Flags.Has(.NoNaNs))
			return true;
		if (depth >= cMaxRecursionDepth)
			return false;
		if (let constant = value.mNode as ConstantFPSDNode)
			return !constant.IsNaN || (isSignaling && !constant.APFValue.IsSignaling);
		switch (value.Opcode)
		{
		case ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV, ISD.FREM, ISD.FSIN, ISD.FCOS, ISD.FTAN, ISD.FASIN, ISD.FACOS, ISD.FATAN, ISD.FATAN2, ISD.FSINH, ISD.FCOSH, ISD.FTANH,
			ISD.FMA, ISD.FMULADD, ISD.FMAD, ISD.FSQRT, ISD.FLOG, ISD.FLOG2, ISD.FLOG10, ISD.FPOWI, ISD.FPOW:
			return isSignaling;
		case ISD.FCANONICALIZE, ISD.FEXP, ISD.FEXP2, ISD.FEXP10, ISD.FTRUNC, ISD.FFLOOR, ISD.FCEIL, ISD.FROUND, ISD.FROUNDEVEN, ISD.LROUND, ISD.LLROUND, ISD.FRINT, ISD.LRINT,
			ISD.LLRINT, ISD.FNEARBYINT, ISD.FLDEXP, ISD.FP_EXTEND, ISD.FP_ROUND:
			return isSignaling || IsKnownNeverNaN(value[0], demanded, isSignaling, depth + 1);
		case ISD.FABS, ISD.FNEG, ISD.FCOPYSIGN:
			return IsKnownNeverNaN(value[0], demanded, isSignaling, depth + 1);
		case ISD.SELECT:
			return IsKnownNeverNaN(value[1], demanded, isSignaling, depth + 1) && IsKnownNeverNaN(value[2], demanded, isSignaling, depth + 1);
		case ISD.SINT_TO_FP, ISD.UINT_TO_FP:
			return true;
		case ISD.FMINNUM, ISD.FMAXNUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM:
			// The other operand is the result if one is NaN.
			return IsKnownNeverNaN(value[0], demanded, isSignaling, depth + 1) || IsKnownNeverNaN(value[1], demanded, isSignaling, depth + 1);
		case ISD.FMINNUM_IEEE, ISD.FMAXNUM_IEEE:
			if (isSignaling)
				return true;
			// Signaling ones make a quiet NaN.
			return (IsKnownNeverNaN(value[0], demanded, false, depth + 1) && IsKnownNeverSNaN(value[1], demanded, depth + 1)) ||
				(IsKnownNeverNaN(value[1], demanded, false, depth + 1) && IsKnownNeverSNaN(value[0], demanded, depth + 1));
		case ISD.FMINIMUM, ISD.FMAXIMUM:
			return IsKnownNeverNaN(value[0], demanded, isSignaling, depth + 1) && IsKnownNeverNaN(value[1], demanded, isSignaling, depth + 1);
		case ISD.EXTRACT_VECTOR_ELT:
			let source = value[0];
			return source.Type.IsFixedLengthVector ? IsKnownNeverNaN(source, DemandedByIndex(source.Type, value[1]), isSignaling, depth + 1) :
				IsKnownNeverNaN(source, isSignaling, depth + 1);
		case ISD.EXTRACT_SUBVECTOR:
			let source = value[0];
			return source.Type.IsFixedLengthVector ?
				IsKnownNeverNaN(source, demanded.ZExt(source.Type.Count).Shl((int)value.GetConstantOperand(1)), isSignaling, depth + 1) :
				IsKnownNeverNaN(source, isSignaling, depth + 1);
		case ISD.INSERT_SUBVECTOR:
			if (!value[0].Type.IsFixedLengthVector)
				return IsKnownNeverNaN(value[0], isSignaling, depth + 1) && IsKnownNeverNaN(value[1], isSignaling, depth + 1);
			let index = (int)value.GetConstantOperand(2);
			let partCount = value[1].Type.Count;
			let part = demanded.Extract(partCount, index);
			var rest = demanded;
			rest.ClearBits(index, index + partCount);
			return (rest.IsZero || IsKnownNeverNaN(value[0], rest, isSignaling, depth + 1)) && (part.IsZero || IsKnownNeverNaN(value[1], part, isSignaling, depth + 1));
		case ISD.BUILD_VECTOR:
			for (int i < value.NumOperands)
			{
				if (demanded[i] && !IsKnownNeverNaN(value[i], isSignaling, depth + 1))
					return false;
			}
			return true;
		case ISD.AssertNoFPClass:
			let excluded = (FPClassTest)value.GetConstantOperand(1);
			if (((excluded & .NaN) == .NaN) || (isSignaling && ((excluded & .SNaN) == .SNaN)))
				return true;
			return IsKnownNeverNaN(value[0], demanded, isSignaling, depth + 1);
		default:
			return IsTargetOrIntrinsic(value.Opcode) && mTLI.IsKnownNeverNaNForTargetNode(value, demanded, this, isSignaling, depth);
		}
	}

	public bool IsKnownNeverZeroFloat(SDValue value) => SDPattern.MatchUnaryFPPredicate(value, scope (constant) => !constant.IsZero);

	public bool IsKnownNeverZero(SDValue value, int depth = 0)
	{
		if (depth >= cMaxRecursionDepth)
			return false;
		if (SDPattern.MatchUnaryPredicate(value, scope (constant) => !constant.IsZero))
			return true;
		let flags = value.Flags;
		switch (value.Opcode)
		{
		case ISD.OR, ISD.UADDSAT, ISD.UMAX:
			return IsKnownNeverZero(value[1], depth + 1) || IsKnownNeverZero(value[0], depth + 1);
		case ISD.VSELECT, ISD.SELECT:
			return IsKnownNeverZero(value[1], depth + 1) && IsKnownNeverZero(value[2], depth + 1);
		case ISD.SHL:
			if (flags.Has(.NoWrap))
				return IsKnownNeverZero(value[0], depth + 1);
			let known = ComputeKnownBits(value[0], depth + 1);
			// The lowest bit stays for all amounts that are allowed.
			if (known.mOne[0])
				return true;
			let max = ComputeKnownBits(value[1], depth + 1).MaxValue;
			if (max.ULt((uint64)known.BitWidth) && !known.mOne.Shl(max).IsZero)
				return true;
		case ISD.SMAX, ISD.SMIN:
			let isMax = value.Opcode == ISD.SMAX;
			let right = ComputeKnownBits(value[1], depth + 1);
			if (isMax ? right.IsStrictlyPositive : right.IsNegative)
				return true;
			let left = ComputeKnownBits(value[0], depth + 1);
			if (isMax ? left.IsStrictlyPositive : left.IsNegative)
				return true;
			if (right.IsNonZero && left.IsNonZero)
				return true;
			return IsKnownNeverZero(value[1], depth + 1) && IsKnownNeverZero(value[0], depth + 1);
		case ISD.UMIN:
			return IsKnownNeverZero(value[1], depth + 1) && IsKnownNeverZero(value[0], depth + 1);
		case ISD.ROTL, ISD.ROTR, ISD.BITREVERSE, ISD.BSWAP, ISD.CTPOP, ISD.ABS, ISD.ZERO_EXTEND, ISD.SIGN_EXTEND:
			return IsKnownNeverZero(value[0], depth + 1);
		case ISD.SRA, ISD.SRL:
			if (flags.Has(.Exact))
				return IsKnownNeverZero(value[0], depth + 1);
			let known = ComputeKnownBits(value[0], depth + 1);
			// The sign bit stays for all amounts that are allowed.
			if (known.IsNegative)
				return true;
			let max = ComputeKnownBits(value[1], depth + 1).MaxValue;
			if (max.ULt((uint64)known.BitWidth) && !known.mOne.LShr(max).IsZero)
				return true;
		case ISD.UDIV, ISD.SDIV:
			if (flags.Has(.Exact))
				return IsKnownNeverZero(value[0], depth + 1);
		case ISD.ADD:
			if (flags.Has(.NoUnsignedWrap) && (IsKnownNeverZero(value[1], depth + 1) || IsKnownNeverZero(value[0], depth + 1)))
				return true;
		case ISD.SUB:
			if (SDPattern.IsNullConstant(value[0]))
				return IsKnownNeverZero(value[1], depth + 1);
			return KnownBits.Ne(ComputeKnownBits(value[0], depth + 1), ComputeKnownBits(value[1], depth + 1)) == true;
		case ISD.MUL:
			if (flags.Has(.NoWrap) && IsKnownNeverZero(value[1], depth + 1) && IsKnownNeverZero(value[0], depth + 1))
				return true;
		case ISD.VSCALE:
			let range = ValueTracking.GetVScaleRange(Source, value.ScalarBits).Multiply(.(value.GetConstantOperandAPInt(0)));
			if (!range.Contains(APInt.Zero(range.BitWidth)))
				return true;
		default:
		}
		return ComputeKnownBits(value, depth).IsNonZero;
	}

	/// Whether the value is not less than zero. It may be NaN.
	public bool CannotBeOrderedNegativeFP(SDValue value)
	{
		if (let constant = SDPattern.IsConstOrConstSplatFP(value, true))
			return !constant.IsNegative;
		return (value.Opcode == ISD.FABS) || (value.Opcode == ISD.FEXP) || (value.Opcode == ISD.FEXP2) || (value.Opcode == ISD.FEXP10);
	}

	/// Whether the user does the same for zeros of both signs.
	public bool CanIgnoreSignBitOfZero(SDUse* use)
	{
		switch (use.mUser.mOpcode)
		{
		case ISD.SETCC, ISD.FABS, ISD.FP_TO_SINT, ISD.FP_TO_UINT: return true;
		case ISD.FCOPYSIGN: return use.OperandNo == 0;
		case ISD.FADD, ISD.FSUB: return IsKnownNeverZeroFloat(use.mUser[1 - use.OperandNo]);
		default: return false;
		}
	}
	public bool CanIgnoreSignBitOfZero(SDValue value)
	{
		if (value.mNode.UseCount > 2)
			return false;
		for (let use in value.mNode.Uses)
		{
			if (!CanIgnoreSignBitOfZero(use))
				return false;
		}
		return true;
	}

	/// Whether the values are equal, also as zeros of different signs.
	public bool IsEqualTo(SDValue a, SDValue b) =>
		(a == b) || (((a.mNode as ConstantFPSDNode)?.IsZero == true) && ((b.mNode as ConstantFPSDNode)?.IsZero == true));

	/// The value whose complement this is, at least in the bits of the mask.
	public static SDValue GetBitwiseNotOperand(SDValue value, SDValue mask, bool allowUndefs)
	{
		if (SDPattern.IsBitwiseNot(value, allowUndefs))
			return value[0];
		let constant = SDPattern.IsConstOrConstSplat(mask);
		if ((constant == null) || (value.Opcode != ISD.ANY_EXTEND))
			return .();
		let narrow = value[0];
		if ((narrow.ScalarBits >= constant.APIntValue.ActiveBits) && SDPattern.IsBitwiseNot(narrow, allowUndefs) && (narrow[0].Opcode == ISD.TRUNCATE) &&
			(narrow[0][0].Type == value.Type))
			return narrow[0][0];
		return .();
	}

	static bool HaveNoCommonBitsSetCommutative(SDValue first, SDValue second)
	{
		SDValue Peek(SDValue value) => ((value.Opcode == ISD.ZERO_EXTEND) || (value.Opcode == ISD.TRUNCATE)) ? value[0] : value;
		// (~x & mask) and x or (x & y)
		bool Match(SDValue inverted, SDValue mask, SDValue other)
		{
			var source = GetBitwiseNotOperand(inverted, mask, true);
			if (source.IsNull)
				return false;
			source = Peek(source);
			return (other == source) || ((other.Opcode == ISD.AND) && ((source == other[0]) || (source == other[1])));
		}
		let a = Peek(first);
		let b = Peek(second);
		return (a.Opcode == ISD.AND) && (Match(a[0], a[1], b) || Match(a[1], a[0], b));
	}
	public bool HaveNoCommonBitsSet(SDValue a, SDValue b) => HaveNoCommonBitsSetCommutative(a, b) || HaveNoCommonBitsSetCommutative(b, a) ||
		KnownBits.HaveNoCommonBitsSet(ComputeKnownBits(a), ComputeKnownBits(b));

	// Constants

	/// Also for addresses whose offset the linker adds.
	public bool IsConstantIntBuildVectorOrConstantInt(SDValue original, bool allowOpaques = true)
	{
		let value = SDPattern.PeekThroughBitcasts(original);
		if (let constant = value.mNode as ConstantSDNode)
			return allowOpaques || !constant.IsOpaque;
		if (SDPattern.IsBuildVectorOfConstants(value.mNode))
			return true;
		if (value.Opcode == ISD.GlobalAddress)
			return mTLI.IsOffsetFoldingLegal((GlobalAddressSDNode)value.mNode);
		return (value.Opcode == ISD.SPLAT_VECTOR) && (value[0].mNode is ConstantSDNode);
	}
	public bool IsConstantFPBuildVectorOrConstantFP(SDValue value) => (value.mNode is ConstantFPSDNode) || SDPattern.IsBuildVectorOfConstantFPs(value.mNode) ||
		((value.Opcode == ISD.SPLAT_VECTOR) && (value[0].mNode is ConstantFPSDNode));
	public bool IsConstantValueOfAnyType(SDValue value) => IsConstantIntBuildVectorOrConstantInt(value) || IsConstantFPBuildVectorOrConstantFP(value);

	/// The truth value of a constant, as the target has them for the type.
	public bool? IsBoolConstant(SDValue value)
	{
		let constant = SDPattern.IsConstOrConstSplat(value, false, true);
		if (constant == null)
			return null;
		let bits = constant.APIntValue.Trunc(value.ScalarBits);
		switch (mTLI.GetBooleanContents(value.Type))
		{
		case .Undefined:
			return bits[0];
		case .ZeroOrOne:
			if (bits.IsOne)
				return true;
		case .ZeroOrNegativeOne:
			if (bits.IsAllOnes)
				return true;
		}
		if (bits.IsZero)
			return false;
		return null;
	}
}
