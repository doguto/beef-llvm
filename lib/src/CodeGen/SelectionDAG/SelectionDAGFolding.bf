// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAG.cpp (constant folding)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

extension SelectionDAG
{
	/// The result of an operation on two integers, if it is known and defined.
	static APInt? FoldValue(int32 opcode, APInt a, APInt b)
	{
		switch (opcode)
		{
		case ISD.ADD: return a + b;
		case ISD.SUB: return a - b;
		case ISD.MUL: return a * b;
		case ISD.AND: return a & b;
		case ISD.OR: return a | b;
		case ISD.XOR: return a ^ b;
		case ISD.SHL: return a.Shl(b);
		case ISD.SRL: return a.LShr(b);
		case ISD.SRA: return a.AShr(b);
		case ISD.ROTL: return a.RotL(APIntOps.Modulo(b, a.Width));
		case ISD.ROTR: return a.RotR(APIntOps.Modulo(b, a.Width));
		case ISD.SMIN: return APInt.SMin(a, b);
		case ISD.SMAX: return APInt.SMax(a, b);
		case ISD.UMIN: return APInt.UMin(a, b);
		case ISD.UMAX: return APInt.UMax(a, b);
		case ISD.SADDSAT: return a.SAddSat(b);
		case ISD.UADDSAT: return a.UAddSat(b);
		case ISD.SSUBSAT: return a.SSubSat(b);
		case ISD.USUBSAT: return a.USubSat(b);
		case ISD.SSHLSAT: return a.SShlSat(b);
		case ISD.USHLSAT: return a.UShlSat(b);
		case ISD.UDIV, ISD.UREM, ISD.SDIV, ISD.SREM:
			if (b.IsZero)
				return null;
			return (opcode == ISD.UDIV) ? a.UDiv(b) : ((opcode == ISD.UREM) ? a.URem(b) : ((opcode == ISD.SDIV) ? a.SDiv(b) : a.SRem(b)));
		case ISD.AVGFLOORS: return APIntOps.AvgFloorS(a, b);
		case ISD.AVGFLOORU: return APIntOps.AvgFloorU(a, b);
		case ISD.AVGCEILS: return APIntOps.AvgCeilS(a, b);
		case ISD.AVGCEILU: return APIntOps.AvgCeilU(a, b);
		case ISD.ABDS: return APIntOps.Abds(a, b);
		case ISD.ABDU: return APIntOps.Abdu(a, b);
		case ISD.MULHS: return APIntOps.MulHS(a, b);
		case ISD.MULHU: return APIntOps.MulHU(a, b);
		case ISD.CLMUL: return APIntOps.ClMul(a, b);
		case ISD.CLMULR: return APIntOps.ClMulR(a, b);
		case ISD.CLMULH: return APIntOps.ClMulH(a, b);
		default: return null;
		}
	}

	static APInt? FoldValueWithUndef(int32 opcode, APInt a, bool isUndefA, APInt b, bool isUndefB)
	{
		if (!isUndefA && !isUndefB)
			return FoldValue(opcode, a, b);
		// An undefined value may be zero.
		if ((opcode == ISD.AND) || (opcode == ISD.MUL))
			return APInt.Zero(a.Width);
		return null;
	}

	SDValue FoldSymbolOffset(int32 opcode, EVT type, SDNode address, SDNode offset)
	{
		if (address.mOpcode != ISD.GlobalAddress)
			return .();
		let global = (GlobalAddressSDNode)address;
		let constant = offset as ConstantSDNode;
		if ((constant == null) || !mTLI.IsOffsetFoldingLegal(global))
			return .();
		if ((opcode != ISD.ADD) && (opcode != ISD.PTRADD) && (opcode != ISD.SUB))
			return .();
		let value = constant.SExtValue;
		return GetGlobalAddress(global.mGlobal, SDLoc(constant), type, (opcode == ISD.SUB) ? global.mOffset &- value : global.mOffset &+ value);
	}

	/// Divisions by zero or an undefined value.
	static bool IsUndefinedOperation(int32 opcode, Span<SDValue> operands)
	{
		if ((opcode != ISD.SDIV) && (opcode != ISD.UDIV) && (opcode != ISD.SREM) && (opcode != ISD.UREM))
			return false;
		let divisor = operands[1];
		if (SDPattern.IsNullConstantOrUndef(divisor))
			return true;
		if (!SDPattern.IsBuildVectorOfConstants(divisor.mNode))
			return false;
		for (let element in divisor.mNode.Operands)
		{
			if (SDPattern.IsNullConstantOrUndef(element))
				return true;
		}
		return false;
	}

	SDValue FoldUnaryInteger(int32 opcode, SDLoc loc, EVT type, ConstantSDNode constant)
	{
		let value = constant.APIntValue;
		let sourceType = constant.GetType(0);
		SDValue Make(APInt result) => GetConstant(result, loc, type, constant.IsTargetOpcode, constant.IsOpaque);
		switch (opcode)
		{
		case ISD.SIGN_EXTEND:
			return Make(value.SExtOrTrunc(type.Bits));
		case ISD.TRUNCATE:
			return constant.IsOpaque ? .() : Make(value.ZExtOrTrunc(type.Bits));
		case ISD.ZERO_EXTEND:
			return Make(value.ZExtOrTrunc(type.Bits));
		case ISD.ANY_EXTEND:
			return Make(mTLI.IsSExtCheaperThanZExt(sourceType, type) ? value.SExtOrTrunc(type.Bits) : value.ZExtOrTrunc(type.Bits));
		case ISD.ABS:
			return Make(value.Abs());
		case ISD.BITREVERSE:
			return Make(value.ReverseBits());
		case ISD.BSWAP:
			return Make(value.ByteSwap());
		case ISD.CTPOP:
			return Make(APInt(type.Bits, (uint64)value.PopCount()));
		case ISD.CTLZ, ISD.CTLZ_ZERO_UNDEF:
			return Make(APInt(type.Bits, (uint64)value.CountLeadingZeros()));
		case ISD.CTTZ, ISD.CTTZ_ZERO_UNDEF:
			return Make(APInt(type.Bits, (uint64)value.CountTrailingZeros()));
		case ISD.UINT_TO_FP, ISD.SINT_TO_FP:
			return GetConstantFP(APFloat.FromInt(type.FloatKind, value, opcode == ISD.SINT_TO_FP), loc, type);
		case ISD.FP16_TO_FP, ISD.BF16_TO_FP:
			return GetConstantFP(APFloat((opcode == ISD.FP16_TO_FP) ? .Half : .BFloat, value.Trunc(16)).Convert(type.FloatKind), loc, type);
		case ISD.STEP_VECTOR:
			return constant.IsZero ? GetConstant(0, loc, type) : .();
		case ISD.BITCAST:
			if (((type == MVT.f16) && (sourceType == MVT.i16)) || ((type == MVT.f32) && (sourceType == MVT.i32)) || ((type == MVT.f64) && (sourceType == MVT.i64)) ||
				((type == MVT.f128) && (sourceType == MVT.i128)))
				return GetConstantFP(APFloat(type.FloatKind, value), loc, type);
			return .();
		default:
			return .();
		}
	}

	SDValue FoldUnaryFloat(int32 opcode, SDLoc loc, EVT type, ConstantFPSDNode constant)
	{
		let value = constant.APFValue;
		let sourceType = constant.GetType(0);
		SDValue Round(RoundingMode mode)
		{
			// Signaling NaNs raise an exception.
			if (value.IsSignaling)
				return .();
			return GetConstantFP(value.RoundToIntegral(mode), loc, type);
		}
		switch (opcode)
		{
		case ISD.FNEG:
			return GetConstantFP(-value, loc, type);
		case ISD.FABS:
			return GetConstantFP(value.Abs(), loc, type);
		case ISD.FCEIL:
			return Round(.TowardPositive);
		case ISD.FTRUNC:
			return Round(.TowardZero);
		case ISD.FFLOOR:
			return Round(.TowardNegative);
		case ISD.FP_EXTEND:
			return GetConstantFP(value.Convert(type.FloatKind), loc, type);
		case ISD.FP_TO_SINT, ISD.FP_TO_UINT:
			if (value.ToInt(type.Bits, opcode == ISD.FP_TO_SINT) case .Ok(let result))
				return GetConstant(result, loc, type);
			return .();
		case ISD.FP_TO_FP16, ISD.FP_TO_BF16:
			return GetConstant(value.Convert((opcode == ISD.FP_TO_FP16) ? .Half : .BFloat).mBits.ZExtValue, loc, type);
		case ISD.BITCAST:
			if (((type == MVT.i16) && ((sourceType == MVT.f16) || (sourceType == MVT.bf16))) || ((type == MVT.i32) && (sourceType == MVT.f32)) ||
				((type == MVT.i64) && (sourceType == MVT.f64)))
				return GetConstant(value.mBits, loc, type);
			return .();
		default:
			return .();
		}
	}

	SDValue FoldSignExtendInReg(SDLoc loc, EVT type, SDValue value, EVT narrowType)
	{
		let bits = narrowType.ScalarBits;
		SDValue Extend(ConstantSDNode constant, EVT constantType)
		{
			let shift = constant.APIntValue.Width - bits;
			return GetConstant(constant.APIntValue.Shl(shift).AShr(shift), loc, constantType);
		}
		if (let constant = value.mNode as ConstantSDNode)
			return Extend(constant, type);
		if (SDPattern.IsBuildVectorOfConstants(value.mNode))
		{
			let elementType = value[0].Type;
			let elements = scope List<SDValue>();
			for (let element in value.mNode.Operands)
				elements.Add(element.IsUndef ? GetUndef(elementType) : Extend((ConstantSDNode)element.mNode, elementType));
			return GetBuildVector(type, loc, elements);
		}
		if ((value.Opcode == ISD.SPLAT_VECTOR) && (value[0].mNode is ConstantSDNode))
			return GetNode(ISD.SPLAT_VECTOR, loc, type, Extend((ConstantSDNode)value[0].mNode, value[0].Type));
		return .();
	}

	/// Folds an operation on vectors of constants that were cast from other element types.
	SDValue FoldBitcastBuildVectors(int32 opcode, SDLoc loc, EVT type, SDValue first, SDValue second)
	{
		let sourceA = SDPattern.PeekThroughBitcasts(first);
		let sourceB = SDPattern.PeekThroughBitcasts(second);
		let vectorA = sourceA.mNode as BuildVectorSDNode;
		let vectorB = sourceB.mNode as BuildVectorSDNode;
		if ((vectorA == null) || (vectorB == null) || !sourceA.Type.IsInteger || !sourceB.Type.IsInteger)
			return .();
		let isLittleEndian = !mDataLayout.mBigEndian;
		let bitsA = scope List<APInt>();
		let bitsB = scope List<APInt>();
		let undefsA = scope List<bool>();
		let undefsB = scope List<bool>();
		if (!vectorA.GetConstantRawBits(isLittleEndian, type.ScalarBits, bitsA, undefsA) || !vectorB.GetConstantRawBits(isLittleEndian, type.ScalarBits, bitsB, undefsB))
			return .();
		let results = scope List<APInt>();
		let noUndefs = scope List<bool>();
		for (int i < type.Count)
		{
			let result = FoldValueWithUndef(opcode, bitsA[i], undefsA[i], bitsB[i], undefsB[i]);
			if (!result.HasValue)
				return .();
			results.Add(result.Value);
			noUndefs.Add(false);
		}
		// Of the type of an operand, which is legal.
		let model = (sourceA.Type == type) ? sourceA : sourceB;
		let elementType = model[0].Type;
		let resultBits = scope List<APInt>();
		let undefs = scope List<bool>();
		BuildVectorSDNode.RecastRawBits(isLittleEndian, model.ScalarBits, resultBits, results, undefs, noUndefs);
		let elements = scope List<SDValue>();
		for (int i < resultBits.Count)
			elements.Add(undefs[i] ? GetUndef(elementType) : GetConstant(resultBits[i].SExt(elementType.Bits), loc, elementType));
		return GetBitcast(type, GetBuildVector(model.Type, loc, elements));
	}

	/// The result for constant operands, or null.
	public SDValue FoldConstantArithmetic(int32 opcode, SDLoc loc, EVT type, Span<SDValue> operands, SDNodeFlags flags = .None)
	{
		if ((opcode >= ISD.BUILTIN_OP_END) || (opcode < 0) || (opcode == ISD.CONCAT_VECTORS) || operands.IsEmpty)
			return .();
		if (IsUndefinedOperation(opcode, operands))
			return GetUndef(type);

		if (operands.Length == 1)
		{
			SDValue folded = .();
			if (let constant = operands[0].mNode as ConstantSDNode)
				folded = FoldUnaryInteger(opcode, loc, type, constant);
			else if (let constant = operands[0].mNode as ConstantFPSDNode)
				folded = FoldUnaryFloat(opcode, loc, type, constant);
			if (folded.IsValid || (opcode == ISD.BITCAST))
				return folded;
		}
		else if (operands.Length == 2)
		{
			let first = operands[0];
			let second = operands[1];
			let folded = FoldConstantFPMath(opcode, loc, type, first, second);
			if (folded.IsValid)
				return folded;
			let constantA = first.mNode as ConstantSDNode;
			let constantB = second.mNode as ConstantSDNode;
			if ((constantA != null) && (constantB != null))
			{
				if (constantA.IsOpaque || constantB.IsOpaque)
					return .();
				let result = FoldValue(opcode, constantA.APIntValue, constantB.APIntValue);
				return result.HasValue ? GetConstant(result.Value, loc, type) : .();
			}
			if (first.mNode is GlobalAddressSDNode)
				return FoldSymbolOffset(opcode, type, first.mNode, second.mNode);
			if ((second.mNode is GlobalAddressSDNode) && mTLI.IsCommutativeBinOp(opcode))
				return FoldSymbolOffset(opcode, type, second.mNode, first.mNode);
			if (opcode == ISD.SIGN_EXTEND_INREG)
			{
				let extended = FoldSignExtendInReg(loc, type, first, ((VTSDNode)second.mNode).mVT);
				if (extended.IsValid)
					return extended;
			}
		}
		if ((opcode == ISD.FSHL) || (opcode == ISD.FSHR))
		{
			let a = operands[0].mNode as ConstantSDNode;
			let b = operands[1].mNode as ConstantSDNode;
			let c = operands[2].mNode as ConstantSDNode;
			if ((a != null) && (b != null) && (c != null))
			{
				if (a.IsOpaque || b.IsOpaque || c.IsOpaque)
					return .();
				return GetConstant((opcode == ISD.FSHL) ? APIntOps.FShl(a.APIntValue, b.APIntValue, c.APIntValue) : APIntOps.FShr(a.APIntValue, b.APIntValue, c.APIntValue), loc, type);
			}
		}
		if ((opcode == ISD.FMA) || (opcode == ISD.FMAD) || (opcode == ISD.FMULADD))
		{
			let a = operands[0].mNode as ConstantFPSDNode;
			let b = operands[1].mNode as ConstantFPSDNode;
			let c = operands[2].mNode as ConstantFPSDNode;
			if ((a != null) && (b != null) && (c != null))
				return GetConstantFP((opcode == ISD.FMA) ? a.APFValue.FusedMulAdd(b.APFValue, c.APFValue) : a.APFValue.Mul(b.APFValue).Add(c.APFValue), loc, type);
		}

		// Element by element.
		if (!type.IsVector)
			return .();
		if ((operands.Length == 2) && type.IsFixedLengthVector && type.IsInteger && (operands[0].Type == type) && (operands[1].Type == type) &&
			((operands[0].Opcode == ISD.BITCAST) || (operands[1].Opcode == ISD.BITCAST)))
		{
			let folded = FoldBitcastBuildVectors(opcode, loc, type, operands[0], operands[1]);
			if (folded.IsValid)
				return folded;
		}
		if (((opcode == ISD.MUL) || (opcode == ISD.SHL)) && (operands[0].Opcode == ISD.STEP_VECTOR) && SDPattern.IsConstantSplatVector(operands[1].mNode, let factor))
		{
			let step = operands[0].GetConstantOperandAPInt(0);
			return GetStepVector(loc, type, (opcode == ISD.MUL) ? step * factor : step.Shl(factor));
		}
		for (let operand in operands)
		{
			if (!operand.IsUndef && (operand.Opcode != ISD.CONDCODE) && (operand.Opcode != ISD.BUILD_VECTOR) && (operand.Opcode != ISD.SPLAT_VECTOR))
				return .();
			if (operand.Type.IsVector && !HaveSameShape(operand.Type, type))
				return .();
		}

		// A comparison has a result of i1 for elements, which is extended to what the target has in vectors.
		let elementType = (opcode == ISD.SETCC) ? (EVT)MVT.i1 : type.Scalar;
		let extendOpcode = ((opcode == ISD.SETCC) && (elementType != type.Scalar)) ? TargetLoweringBase.GetExtendForContent(mTLI.GetBooleanContents(type)) : ISD.SIGN_EXTEND;
		var legalType = type.Scalar;
		if (mNewNodesMustHaveLegalTypes && legalType.IsInteger)
		{
			legalType = mTLI.GetTypeToTransformTo(legalType);
			if (legalType.BitsLT(type.Scalar))
				return .();
		}
		let results = scope List<SDValue>();
		let scalars = scope List<SDValue>();
		for (int i < (type.IsScalableVector ? 1 : type.Count))
		{
			scalars.Clear();
			for (let operand in operands)
			{
				let operandType = operand.Type.Scalar;
				if ((operand.Opcode != ISD.BUILD_VECTOR) && (operand.Opcode != ISD.SPLAT_VECTOR))
				{
					scalars.Add(operand.IsUndef ? GetUndef(operandType) : operand);
					continue;
				}
				var scalar = operand[(operand.Opcode == ISD.SPLAT_VECTOR) ? 0 : i];
				if (scalar.Type.IsInteger && scalar.Type.BitsGT(operandType))
				{
					// A truncation to a type that is not legal is only fine for a constant.
					if (mNewNodesMustHaveLegalTypes && !scalar.IsUndef && !(scalar.mNode is ConstantSDNode) && (mTLI.GetTypeAction(operandType) != .Legal))
						return .();
					scalar = GetNode(ISD.TRUNCATE, loc, operandType, scalar);
				}
				scalars.Add(scalar);
			}
			var result = GetNode(opcode, loc, elementType, scalars, flags);
			if (!result.IsUndef && (result.Opcode != ISD.Constant) && (result.Opcode != ISD.ConstantFP))
				return .();
			if (legalType != elementType)
				result = GetNode(extendOpcode, loc, legalType, result);
			results.Add(result);
		}
		return type.IsScalableVector ? GetSplatVector(type, loc, results[0]) : GetBuildVector(type, loc, results);
	}

	SDValue FoldConstantFPMath(int32 opcode, SDLoc loc, EVT type, SDValue a, SDValue b)
	{
		let constantA = SDPattern.IsConstOrConstSplatFP(a);
		let constantB = SDPattern.IsConstOrConstSplatFP(b);
		if ((constantA != null) && (constantB != null))
		{
			let left = constantA.APFValue;
			let right = constantB.APFValue;
			SDValue Make(APFloat result) => GetConstantFP(result, loc, type);
			switch (opcode)
			{
			case ISD.FADD: return Make(left.Add(right));
			case ISD.FSUB: return Make(left.Sub(right));
			case ISD.FMUL: return Make(left.Mul(right));
			case ISD.FDIV: return Make(left.Div(right));
			case ISD.FREM: return Make(left.Rem(right));
			case ISD.FCOPYSIGN: return Make(left.CopySign(right));
			case ISD.FMINNUM, ISD.FMAXNUM:
				if (left.IsSignaling || right.IsSignaling)
					return .();
				return Make((opcode == ISD.FMINNUM) ? APFloat.MinNum(left, right) : APFloat.MaxNum(left, right));
			case ISD.FMINIMUM: return Make(APFloat.Minimum(left, right));
			case ISD.FMAXIMUM: return Make(APFloat.Maximum(left, right));
			case ISD.FMINIMUMNUM: return Make(APFloat.MinimumNum(left, right));
			case ISD.FMAXIMUMNUM: return Make(APFloat.MaximumNum(left, right));
			default:
			}
		}
		if ((constantA != null) && (opcode == ISD.FP_ROUND))
			return GetConstantFP(constantA.APFValue.Convert(type.FloatKind), loc, type);

		switch (opcode)
		{
		case ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV, ISD.FREM:
			// -0.0 - undef is a negation.
			if ((opcode == ISD.FSUB) && b.IsUndef)
			{
				let zero = SDPattern.IsConstOrConstSplatFP(a, true);
				if ((zero != null) && zero.IsZero && zero.IsNegative)
					return GetUndef(type);
			}
			if (a.IsUndef && b.IsUndef)
				return GetUndef(type);
			// The undefined operand may be NaN.
			if (a.IsUndef || b.IsUndef)
				return GetConstantFP(APFloat.QuietNaN(type.Scalar.FloatKind), loc, type);
		default:
		}
		return .();
	}

	/// The same bits as a vector with other elements.
	public SDValue FoldConstantBuildVector(BuildVectorSDNode vector, SDLoc loc, EVT elementType)
	{
		let sourceType = vector.GetType(0).Scalar;
		if (sourceType == elementType)
			return vector.Value();
		let elements = scope List<SDValue>();
		if (sourceType.Bits == elementType.Bits)
		{
			for (let operand in vector.Operands)
				elements.Add(GetBitcast(elementType, (operand.Type == sourceType) ? operand : GetNode(ISD.TRUNCATE, loc, sourceType, operand)));
			return GetBuildVector(EVT.Vector(elementType, vector.GetType(0).Count), loc, elements);
		}
		// By way of integers.
		if (sourceType.IsFloatingPoint || elementType.IsFloatingPoint)
		{
			let integers = FoldConstantBuildVector(vector, loc, EVT.Integer(sourceType.IsFloatingPoint ? sourceType.Bits : elementType.Bits));
			return integers.IsValid ? FoldConstantBuildVector((BuildVectorSDNode)integers.mNode, loc, elementType) : .();
		}
		let bits = scope List<APInt>();
		let undefs = scope List<bool>();
		if (!vector.GetConstantRawBits(!mDataLayout.mBigEndian, elementType.Bits, bits, undefs))
			return .();
		for (int i < bits.Count)
			elements.Add(undefs[i] ? GetUndef(elementType) : GetConstant(bits[i], loc, elementType));
		return GetBuildVector(EVT.Vector(elementType, elements.Count), loc, elements);
	}

	public SDValue GetAssertAlign(SDLoc loc, SDValue value, uint64 alignment)
	{
		if (alignment == 1)
			return value;
		SDValue[?] operands = .(value);
		return Intern(new:mAlloc AssertAlignSDNode(loc, GetVTList(value.Type), alignment), operands, loc).Value();
	}

	static CmpPredicate IntegerPredicate(CondCode condition)
	{
		switch (condition)
		{
		case .SETEQ: return .IEQ;
		case .SETNE: return .INE;
		case .SETLE: return .ISLE;
		case .SETULE: return .IULE;
		case .SETGE: return .ISGE;
		case .SETUGE: return .IUGE;
		case .SETLT: return .ISLT;
		case .SETULT: return .IULT;
		case .SETGT: return .ISGT;
		case .SETUGT: return .IUGT;
		default: Runtime.FatalError("not a comparison of integers");
		}
	}

	/// The result of a comparison that is known, or one with a constant on the right.
	public SDValue FoldSetCC(EVT type, SDValue a, SDValue b, CondCode condition, SDLoc loc)
	{
		let operandType = a.Type;
		SDValue Undefined() => ((type.Scalar == MVT.i1) || (mTLI.GetBooleanContents(operandType) == .Undefined)) ? GetUndef(type) : GetConstant(0, loc, type);
		SDValue Known(bool value) => GetBoolConstant(value, loc, type, operandType);

		switch (condition)
		{
		case .SETFALSE, .SETFALSE2: return Known(false);
		case .SETTRUE, .SETTRUE2: return Known(true);
		default:
		}

		if (operandType.IsInteger)
		{
			let isUndefA = a.IsUndef;
			let isUndefB = b.IsUndef;
			if ((isUndefA || isUndefB) && condition.IsIntEquality)
				return Undefined();
			if (isUndefA && isUndefB)
				return Undefined();
			// An undefined operand may be the same as the other one.
			if (isUndefA || isUndefB || (a == b))
				return Known(condition.IsTrueWhenEqual);
		}
		{
			let left = a.mNode as ConstantSDNode;
			let right = b.mNode as ConstantSDNode;
			if ((left != null) && (right != null))
				return Known(ConstantFold.CompareIntegers(IntegerPredicate(condition), left.APIntValue, right.APIntValue));
		}

		let left = a.mNode as ConstantFPSDNode;
		let right = b.mNode as ConstantFPSDNode;
		if ((left != null) && (right != null))
		{
			let order = left.APFValue.Compare(right.APFValue);
			let isUnordered = order == .Unordered;
			// Conditions that do not say what holds for unordered operands.
			if (isUnordered && (condition.UnorderedFlavor == 2))
				return Undefined();
			// The lowest bits of a condition say for which orders it holds.
			let bits = (int)condition;
			bool isTrue;
			switch (order)
			{
			case .Equal: isTrue = (bits & 1) != 0;
			case .Greater: isTrue = (bits & 2) != 0;
			case .Less: isTrue = (bits & 4) != 0;
			case .Unordered: isTrue = (bits & 8) != 0;
			}
			return Known(isTrue);
		}
		if ((left != null) && operandType.IsSimple && !b.IsUndef)
		{
			let swapped = condition.Swapped;
			return mTLI.IsCondCodeLegal(swapped, operandType.Simple) ? GetSetCC(loc, type, b, a, swapped) : .();
		}
		if (((right != null) && right.IsNaN) || (operandType.IsFloatingPoint && (a.IsUndef || b.IsUndef)))
		{
			switch (condition.UnorderedFlavor)
			{
			case 0: return Known(false);
			case 1: return Known(true);
			default: return Undefined();
			}
		}
		return .();
	}

	// Simplifications that also hold for operands that are not constant

	public SDValue SimplifySelect(SDValue condition, SDValue ifTrue, SDValue ifFalse)
	{
		if (condition.IsUndef)
			return IsConstantValueOfAnyType(ifTrue) ? ifTrue : ifFalse;
		if (ifTrue.IsUndef)
			return IsGuaranteedNotToBePoison(ifFalse) ? ifFalse : GetFreeze(ifFalse);
		if (ifFalse.IsUndef)
			return IsGuaranteedNotToBePoison(ifTrue) ? ifTrue : GetFreeze(ifTrue);
		if (let isTrue = IsBoolConstant(condition))
			return isTrue ? ifTrue : ifFalse;
		return (ifTrue == ifFalse) ? ifTrue : .();
	}

	public SDValue SimplifyShift(SDValue value, SDValue amount)
	{
		if (value.IsUndef)
			return GetConstant(0, value, value.Type);
		if (amount.IsUndef)
			return GetUndef(value.Type);
		if (SDPattern.IsNullOrNullSplat(value) || SDPattern.IsNullOrNullSplat(amount))
			return value;
		let width = (uint64)value.ScalarBits;
		if (SDPattern.MatchUnaryPredicate(amount, scope (constant) => (constant == null) || constant.APIntValue.UGe(width), true))
			return GetUndef(value.Type);
		// An i1 can only be shifted by zero.
		return (value.Type.Scalar == MVT.i1) ? value : .();
	}

	public SDValue SimplifyFPBinOp(int32 opcode, SDValue a, SDValue b, SDNodeFlags flags)
	{
		let left = SDPattern.IsConstOrConstSplatFP(a, true);
		let right = SDPattern.IsConstOrConstSplatFP(b, true);
		let hasUndef = a.IsUndef || b.IsUndef;
		if (flags.Has(.NoNaNs) && (hasUndef || (left?.IsNaN == true) || (right?.IsNaN == true)))
			return GetUndef(a.Type);
		if (flags.Has(.NoInfs) && (hasUndef || (left?.IsInfinity == true) || (right?.IsInfinity == true)))
			return GetUndef(a.Type);
		if (right == null)
			return .();
		switch (opcode)
		{
		case ISD.FADD:
			if (right.IsZero && right.IsNegative)
				return a;
		case ISD.FSUB:
			if (right.IsZero && !right.IsNegative)
				return a;
		case ISD.FMUL, ISD.FDIV:
			if (right.IsExactlyValue(1.0))
				return a;
			if ((opcode == ISD.FMUL) && flags.Has(.NoNaNs) && flags.Has(.NoSignedZeros) && right.IsZero)
				return GetConstantFP(0.0, b, b.Type);
		default:
		}
		return .();
	}
}
