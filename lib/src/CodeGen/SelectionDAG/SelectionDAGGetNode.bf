// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAG.cpp (getNode)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

extension SelectionDAG
{
	SDNodeFlags DefaultFlags => (mFlagInserter != null) ? mFlagInserter.mFlags : .None;

	SDValue MakeNode(int32 opcode, SDLoc loc, SDVTList types, Span<SDValue> operands, SDNodeFlags flags)
	{
		let node = (opcode == ISD.BUILD_VECTOR) ? new:mAlloc BuildVectorSDNode(loc, types) : new:mAlloc SDNode(opcode, loc, types);
		node.mFlags = flags;
		let result = Intern(node, operands, loc);
		if (result !== node)
			result.mFlags &= flags;
		return result.Value();
	}

	/// What is wrong here is a mistake of the caller, not of the input.
	static void Check(bool isValid, String message)
	{
		if (!isValid)
			Runtime.FatalError(message);
	}

	/// The same number of elements, or both scalars.
	static bool HaveSameShape(EVT a, EVT b) => (a.IsVector == b.IsVector) && (!a.IsVector || ((a.Count == b.Count) && (a.IsScalableVector == b.IsScalableVector)));

	static bool AreAllUndef(Span<SDValue> values)
	{
		for (let value in values)
		{
			if (!value.IsUndef)
				return false;
		}
		return true;
	}

	/// The vector whose elements are taken out and put together again in the same order.
	static SDValue FindIdentitySource(EVT type, Span<SDValue> operands, int32 extractOpcode, int step)
	{
		SDValue source = .();
		for (int i < operands.Length)
		{
			let operand = operands[i];
			if ((operand.Opcode != extractOpcode) || (operand[0].Type != type) || (source.IsValid && (operand[0] != source)))
				return .();
			let index = operand[1].mNode as ConstantSDNode;
			if ((index == null) || !index.APIntValue.IsValue((uint64)(i * step)))
				return .();
			source = operand[0];
		}
		return source;
	}

	SDValue FoldBuildVector(EVT type, Span<SDValue> operands)
	{
		Check(!type.IsScalableVector && (type.Count == operands.Length), "BUILD_VECTOR has a wrong number of elements");
		if (AreAllUndef(operands))
			return GetUndef(type);
		return FindIdentitySource(type, operands, ISD.EXTRACT_VECTOR_ELT, 1);
	}

	SDValue FoldConcatVectors(SDLoc loc, EVT type, Span<SDValue> operands)
	{
		let partType = operands[0].Type;
		Check(partType.Count * operands.Length == type.Count, "CONCAT_VECTORS has a wrong number of elements");
		if (operands.Length == 1)
			return operands[0];
		if (AreAllUndef(operands))
			return GetUndef(type);
		let identity = FindIdentitySource(type, operands, ISD.EXTRACT_SUBVECTOR, partType.Count);
		if (identity.IsValid)
			return identity;
		if (type.IsScalableVector)
			return .();

		// One BUILD_VECTOR for several ones.
		var elementType = type.Scalar;
		let elements = scope List<SDValue>();
		for (let operand in operands)
		{
			if (operand.IsUndef)
			{
				let undef = GetUndef(elementType);
				for (int i < partType.Count)
					elements.Add(undef);
			}
			else if (operand.Opcode == ISD.BUILD_VECTOR)
			{
				for (let element in operand.mNode.Operands)
					elements.Add(element);
			}
			else if ((operand.Opcode == ISD.INSERT_VECTOR_ELT) && (partType.Count == 1) && SDPattern.IsNullConstant(operand[2]))
				elements.Add(operand[1]);
			else
				return .();
		}
		// The elements may be wider than their type, but all the same.
		for (let element in elements)
		{
			if (elementType.BitsLT(element.Type))
				elementType = element.Type;
		}
		if (elementType.BitsGT(type.Scalar))
		{
			for (var element in ref elements)
			{
				if (element.IsUndef)
					element = GetUndef(elementType);
				else
					element = mTLI.IsZExtFree(element.Type, elementType) ? GetZExtOrTrunc(element, loc, elementType) : GetSExtOrTrunc(element, loc, elementType);
			}
		}
		return GetBuildVector(type, loc, elements);
	}

	// Without flags, a node gets those of the SDFlagInserter.

	public SDValue GetNode(int32 opcode, SDLoc loc, EVT type) => MakeNode(opcode, loc, GetVTList(type), .(), .None);

	public SDValue GetNode(int32 opcode, SDLoc loc, EVT type, SDValue a, SDNodeFlags? nodeFlags = null)
	{
		let flags = nodeFlags ?? DefaultFlags;
		SDValue[?] operands = .(a);
		switch (opcode)
		{
		case ISD.FNEG, ISD.FABS, ISD.FCEIL, ISD.FTRUNC, ISD.FFLOOR, ISD.FP_EXTEND, ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.FP_TO_FP16, ISD.FP_TO_BF16, ISD.TRUNCATE, ISD.ANY_EXTEND,
			ISD.ZERO_EXTEND, ISD.SIGN_EXTEND, ISD.UINT_TO_FP, ISD.SINT_TO_FP, ISD.FP16_TO_FP, ISD.BF16_TO_FP, ISD.BITCAST, ISD.ABS, ISD.BITREVERSE, ISD.BSWAP, ISD.CTLZ,
			ISD.CTLZ_ZERO_UNDEF, ISD.CTTZ, ISD.CTTZ_ZERO_UNDEF, ISD.CTPOP, ISD.STEP_VECTOR:
			let folded = FoldConstantArithmetic(opcode, loc, type, operands);
			if (folded.IsValid)
				return folded;
		default:
		}

		let sourceType = a.Type;
		let source = a.Opcode;
		let isBool = sourceType.Scalar == MVT.i1;
		// zext nneg stays that.
		SDNodeFlags extendFlags = (source == ISD.ZERO_EXTEND) ? (a.Flags & .NonNeg) : .None;
		switch (opcode)
		{
		case ISD.STEP_VECTOR:
			Check(type.IsScalableVector && (source == ISD.TargetConstant) && (type.Scalar == sourceType), "STEP_VECTOR has a wrong operand");
		case ISD.FREEZE:
			Check(type == sourceType, "FREEZE changes the type");
			if (IsGuaranteedNotToBeUndefOrPoison(a, false))
				return a;
		case ISD.TokenFactor, ISD.MERGE_VALUES, ISD.CONCAT_VECTORS:
			return a;
		case ISD.BUILD_VECTOR:
			let folded = FoldBuildVector(type, operands);
			if (folded.IsValid)
				return folded;
		case ISD.FP_ROUND:
			Runtime.FatalError("FP_ROUND needs two operands");
		case ISD.FP_EXTEND:
			Check(type.IsFloatingPoint && sourceType.IsFloatingPoint, "FP_EXTEND of a value that is not a floating point number");
			if (sourceType == type)
				return a;
			Check(HaveSameShape(type, sourceType) && sourceType.BitsLT(type), "FP_EXTEND to a type that is not wider");
			if (a.IsUndef)
				return GetUndef(type);
		case ISD.FP_TO_SINT, ISD.FP_TO_UINT:
			if (a.IsUndef)
				return GetUndef(type);
		case ISD.SINT_TO_FP, ISD.UINT_TO_FP:
			// The result is a number that exists, so not everything is allowed.
			if (a.IsUndef)
				return GetConstantFP(0.0, loc, type);
		case ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.ANY_EXTEND:
			Check(type.IsInteger && sourceType.IsInteger && (type.IsVector == sourceType.IsVector), "extension of a value that is not an integer");
			if (sourceType == type)
				return a;
			Check(HaveSameShape(type, sourceType) && sourceType.BitsLT(type), "extension to a type that is not wider");
			// ext(ext(x)) with the inner one, if that decides the bits.
			if ((source == ISD.ZERO_EXTEND) || ((source == ISD.SIGN_EXTEND) && (opcode != ISD.ZERO_EXTEND)) || ((source == ISD.ANY_EXTEND) && (opcode == ISD.ANY_EXTEND)))
			{
				let result = GetNode(source, loc, type, a[0], extendFlags);
				if (opcode != ISD.ANY_EXTEND)
					TransferDbgValues(a, result);
				return result;
			}
			if (opcode == ISD.ANY_EXTEND)
			{
				if (a.IsUndef)
					return GetUndef(type);
				if ((source == ISD.TRUNCATE) && (a[0].Type == type))
				{
					TransferDbgValues(a, a[0]);
					return a[0];
				}
				break;
			}
			if (source == ISD.POISON)
				return GetPoison(type);
			// The upper bits are zero or the same.
			if (a.IsUndef)
				return GetConstant(0, loc, type);
			// ext(trunc(x)) if the bits that are cut off are what the extension makes.
			if ((source == ISD.TRUNCATE) && (a[0].Type == type))
			{
				let wide = a[0];
				let cut = type.ScalarBits - sourceType.ScalarBits;
				let isSame = (opcode == ISD.SIGN_EXTEND) ? (ComputeNumSignBits(wide) > cut) :
					((wide.Opcode != ISD.AND) && MaskedValueIsZero(wide, .HighBitsSet(type.ScalarBits, cut)));
				if (isSame)
				{
					TransferDbgValues(a, wide);
					return wide;
				}
			}
		case ISD.TRUNCATE:
			Check(type.IsInteger && sourceType.IsInteger && (type.IsVector == sourceType.IsVector), "truncation of a value that is not an integer");
			if (sourceType == type)
				return a;
			Check(HaveSameShape(type, sourceType) && sourceType.BitsGT(type), "truncation to a type that is not narrower");
			if (source == ISD.TRUNCATE)
				return GetNode(ISD.TRUNCATE, loc, type, a[0]);
			if (SDPattern.IsExtOpcode(source))
			{
				let narrow = a[0];
				if (narrow.Type.Scalar.BitsLT(type.Scalar))
					return GetNode(source, loc, type, narrow, extendFlags);
				return narrow.Type.BitsGT(type) ? GetNode(ISD.TRUNCATE, loc, type, narrow) : narrow;
			}
			if (a.IsUndef)
				return GetUndef(type);
			if ((source == ISD.VSCALE) && !mNewNodesMustHaveLegalTypes)
				return GetVScale(loc, type, a.GetConstantOperandAPInt(0).Trunc(type.Bits));
		case ISD.ANY_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG:
			Check(type.IsVector && sourceType.BitsLE(type) && (type.Count < sourceType.Count), "extension of some elements with wrong types");
		case ISD.ABS:
			Check(type.IsInteger && (type == sourceType), "ABS with wrong types");
			if (a.IsUndef)
				return GetConstant(0, loc, type);
		case ISD.BSWAP:
			Check(type.IsInteger && (type == sourceType) && (type.ScalarBits % 16 == 0), "BSWAP with wrong types");
			if (a.IsUndef)
				return GetUndef(type);
			if (source == ISD.BSWAP)
				return a[0];
		case ISD.BITREVERSE:
			Check(type.IsInteger && (type == sourceType), "BITREVERSE with wrong types");
			if (a.IsUndef)
				return GetUndef(type);
		case ISD.BITCAST:
			Check((type.Bits == sourceType.Bits) && (type.IsScalableVector == sourceType.IsScalableVector), "BITCAST between types of different sizes");
			if (type == sourceType)
				return a;
			if (source == ISD.BITCAST)
				return GetNode(ISD.BITCAST, loc, type, a[0]);
			if (a.IsUndef)
				return GetUndef(type);
		case ISD.SCALAR_TO_VECTOR:
			Check(type.IsVector && !sourceType.IsVector && ((type.Scalar == sourceType) || (type.Scalar.IsInteger && sourceType.IsInteger && type.Scalar.BitsLE(sourceType))),
				"SCALAR_TO_VECTOR with wrong types");
			if (a.IsUndef)
				return GetUndef(type);
			// The other elements are undefined, so that the source is as good.
			if ((source == ISD.EXTRACT_VECTOR_ELT) && SDPattern.IsNullConstant(a[1]) && (a[0].Type == type))
				return a[0];
		case ISD.FNEG:
			if (a.IsUndef)
				return GetUndef(type);
			if (source == ISD.FNEG)
				return a[0];
		case ISD.FABS:
			if (source == ISD.FNEG)
				return GetNode(ISD.FABS, loc, type, a[0]);
		case ISD.VSCALE:
			Check(type == sourceType, "VSCALE with wrong types");
		case ISD.CTPOP:
			if (isBool)
				return a;
		case ISD.CTLZ, ISD.CTTZ:
			if (isBool)
				return GetNot(loc, a, sourceType);
		case ISD.VECREDUCE_ADD:
			if (isBool)
				return GetNode(ISD.VECREDUCE_XOR, loc, type, a);
		case ISD.VECREDUCE_SMIN, ISD.VECREDUCE_UMAX:
			if (isBool)
				return GetNode(ISD.VECREDUCE_OR, loc, type, a);
		case ISD.VECREDUCE_SMAX, ISD.VECREDUCE_UMIN:
			if (isBool)
				return GetNode(ISD.VECREDUCE_AND, loc, type, a);
		case ISD.SPLAT_VECTOR:
			Check(type.IsVector && ((type.Scalar == sourceType) || (type.IsFloatingPoint && (sourceType == MVT.i32)) ||
				(type.Scalar.IsInteger && sourceType.IsInteger && type.Scalar.BitsLE(sourceType))), "SPLAT_VECTOR with wrong types");
		default:
		}
		return MakeNode(opcode, loc, GetVTList(type), operands, flags);
	}

	/// Puts constants last.
	void CanonicalizeCommutativeBinOp(int32 opcode, ref SDValue a, ref SDValue b)
	{
		if (!mTLI.IsCommutativeBinOp(opcode))
			return;
		if ((IsConstantIntBuildVectorOrConstantInt(a) && !IsConstantIntBuildVectorOrConstantInt(b)) ||
			(IsConstantFPBuildVectorOrConstantFP(a) && !IsConstantFPBuildVectorOrConstantFP(b)) ||
			((a.Opcode == ISD.SPLAT_VECTOR) && (b.Opcode == ISD.STEP_VECTOR)))
			Swap!(a, b);
	}

	static void CheckIntegerBinOp(EVT type, SDValue a, SDValue b) => Check(type.IsInteger && (a.Type == type) && (b.Type == type), "integer operation with wrong types");

	public SDValue GetNode(int32 opcode, SDLoc loc, EVT type, SDValue first, SDValue second, SDNodeFlags? nodeFlags = null)
	{
		let flags = nodeFlags ?? DefaultFlags;
		var a = first;
		var b = second;
		CanonicalizeCommutativeBinOp(opcode, ref a, ref b);
		let constantA = a.mNode as ConstantSDNode;
		let constantB = b.mNode as ConstantSDNode;
		let splatB = SDPattern.IsConstOrConstSplat(b, false, true);
		let isBool = type.Scalar == MVT.i1;
		let isZeroB = (splatB != null) && splatB.IsZero;

		switch (opcode)
		{
		case ISD.TokenFactor:
			Check((type == MVT.Other) && (a.Type == MVT.Other) && (b.Type == MVT.Other), "TokenFactor of a value that is not a chain");
			if (a.Opcode == ISD.EntryToken)
				return b;
			if ((b.Opcode == ISD.EntryToken) || (a == b))
				return a;
		case ISD.BUILD_VECTOR, ISD.CONCAT_VECTORS:
			SDValue[?] operands = .(a, b);
			let folded = (opcode == ISD.BUILD_VECTOR) ? FoldBuildVector(type, operands) : FoldConcatVectors(loc, type, operands);
			if (folded.IsValid)
				return folded;
		case ISD.AND:
			CheckIntegerBinOp(type, a, b);
			if (isZeroB)
				return b;
			if ((splatB != null) && splatB.IsAllOnes)
				return a;
		case ISD.OR, ISD.XOR, ISD.ADD, ISD.PTRADD, ISD.SUB:
			CheckIntegerBinOp(type, a, b);
			if (isZeroB)
				return a;
			if (((opcode == ISD.ADD) || (opcode == ISD.SUB)) && isBool)
				return GetNode(ISD.XOR, loc, type, a, b);
			if ((opcode == ISD.ADD) && (a.Opcode == ISD.VSCALE) && (b.Opcode == ISD.VSCALE))
				return GetVScale(loc, type, a.GetConstantOperandAPInt(0) + b.GetConstantOperandAPInt(0));
		case ISD.MUL:
			CheckIntegerBinOp(type, a, b);
			if (isBool)
				return GetNode(ISD.AND, loc, type, a, b);
			if (isZeroB)
				return b;
			if ((constantB != null) && (a.Opcode == ISD.VSCALE) && flags.Has(.NoSignedWrap))
				return GetVScale(loc, type, a.GetConstantOperandAPInt(0) * constantB.APIntValue);
		case ISD.UDIV, ISD.UREM, ISD.MULHU, ISD.MULHS, ISD.SDIV, ISD.SREM, ISD.SADDSAT, ISD.SSUBSAT, ISD.UADDSAT, ISD.USUBSAT:
			CheckIntegerBinOp(type, a, b);
			if (isBool)
			{
				if ((opcode == ISD.SADDSAT) || (opcode == ISD.UADDSAT))
					return GetNode(ISD.OR, loc, type, a, b);
				if ((opcode == ISD.SSUBSAT) || (opcode == ISD.USUBSAT))
					return GetNode(ISD.AND, loc, type, a, GetNot(loc, b, type));
			}
		case ISD.SCMP, ISD.UCMP:
			Check((a.Type == b.Type) && HaveSameShape(a.Type, type), "SCMP or UCMP with wrong types");
		case ISD.AVGFLOORS, ISD.AVGFLOORU, ISD.AVGCEILS, ISD.AVGCEILU:
			CheckIntegerBinOp(type, a, b);
		case ISD.ABDS, ISD.ABDU:
			CheckIntegerBinOp(type, a, b);
			if (isBool)
				return GetNode(ISD.XOR, loc, type, a, b);
		case ISD.SMIN, ISD.UMAX:
			CheckIntegerBinOp(type, a, b);
			if (isBool)
				return GetNode(ISD.OR, loc, type, a, b);
		case ISD.SMAX, ISD.UMIN:
			CheckIntegerBinOp(type, a, b);
			if (isBool)
				return GetNode(ISD.AND, loc, type, a, b);
		case ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV, ISD.FREM:
			Check(type.IsFloatingPoint && (a.Type == type) && (b.Type == type), "floating point operation with wrong types");
			let folded = SimplifyFPBinOp(opcode, a, b, flags);
			if (folded.IsValid)
				return folded;
		case ISD.FCOPYSIGN:
			Check((a.Type == type) && type.IsFloatingPoint && b.Type.IsFloatingPoint, "FCOPYSIGN with wrong types");
		case ISD.SHL, ISD.SRA, ISD.SRL, ISD.ROTL, ISD.ROTR, ISD.SSHLSAT, ISD.USHLSAT:
			if ((opcode == ISD.SHL) && (constantB != null) && (a.Opcode == ISD.VSCALE) && flags.Has(.NoSignedWrap))
				return GetVScale(loc, type, a.GetConstantOperandAPInt(0).Shl(constantB.APIntValue));
			if ((opcode == ISD.SHL) || (opcode == ISD.SRA) || (opcode == ISD.SRL))
			{
				let folded = SimplifyShift(a, b);
				if (folded.IsValid)
					return folded;
			}
			Check((type == a.Type) && type.IsInteger && b.Type.IsInteger && (!type.IsVector || (type == b.Type)), "shift with wrong types");
			Check(((int)1 << Math.Min(b.ScalarBits, 62)) >= type.ScalarBits, "the type of the amount cannot hold all amounts of the shift");
			// An i1 can only be shifted by zero.
			if ((type == MVT.i1) || isZeroB)
				return a;
		case ISD.FP_ROUND:
			Check(type.IsFloatingPoint && a.Type.IsFloatingPoint && type.BitsLE(a.Type) && (b.Opcode == ISD.TargetConstant) && (constantB.GetLimitedValue() <= 1), "FP_ROUND with wrong types");
			if (a.Type == type)
				return a;
		case ISD.AssertNoFPClass:
			Check(a.Type.IsFloatingPoint && (constantB != null), "AssertNoFPClass with wrong operands");
		case ISD.AssertSext, ISD.AssertZext:
			let assertedType = ((VTSDNode)b.mNode).mVT;
			Check((type == a.Type) && type.IsInteger && assertedType.IsInteger && !assertedType.IsVector && assertedType.BitsLE(type.Scalar), "AssertSext or AssertZext with wrong types");
			if (type.Scalar == assertedType)
				return a;
		case ISD.SIGN_EXTEND_INREG:
			let narrowType = ((VTSDNode)b.mNode).mVT;
			Check((type == a.Type) && type.IsInteger && narrowType.IsInteger && HaveSameShape(type, narrowType) && narrowType.BitsLE(type), "SIGN_EXTEND_INREG with wrong types");
			if (narrowType == type)
				return a;
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			let limitType = ((VTSDNode)b.mNode).mVT;
			Check(type.IsInteger && limitType.IsInteger && a.Type.IsFloatingPoint && HaveSameShape(type, a.Type) && !limitType.IsVector && limitType.BitsLE(type.Scalar),
				"FP_TO_SINT_SAT or FP_TO_UINT_SAT with wrong types");
		case ISD.EXTRACT_VECTOR_ELT:
			let folded = FoldExtractVectorElt(loc, type, a, b, constantB);
			if (folded.IsValid)
				return folded;
		case ISD.EXTRACT_ELEMENT:
			Check((constantB != null) && (constantB.GetLimitedValue() < 2) && !a.Type.IsVector && !type.IsVector && (a.Type.IsInteger == type.IsInteger) && (a.Type != type),
				"EXTRACT_ELEMENT with wrong operands");
			if (a.Opcode == ISD.BUILD_PAIR)
				return a[(int)constantB.ZExtValue];
			if (constantA != null)
				return GetConstant(constantA.APIntValue.Extract(type.Bits, type.Bits * (int)constantB.ZExtValue), loc, type);
		case ISD.EXTRACT_SUBVECTOR:
			let vectorType = a.Type;
			Check(type.IsVector && vectorType.IsVector && (type.Scalar == vectorType.Scalar) && (type.IsFixedLengthVector || vectorType.IsScalableVector), "EXTRACT_SUBVECTOR with wrong types");
			Check((constantB != null) && (constantB.APIntValue.Width == mTLI.GetVectorIdxTy(mDataLayout).Bits), "EXTRACT_SUBVECTOR with a wrong index");
			let index = (int)constantB.ZExtValue;
			Check((index % type.Count == 0) && ((type.IsScalableVector != vectorType.IsScalableVector) || (index + type.Count <= vectorType.Count)), "EXTRACT_SUBVECTOR out of range");
			if (type == vectorType)
				return a;
			if (a.IsUndef)
				return GetUndef(type);
			if ((a.Opcode == ISD.CONCAT_VECTORS) && (type == a[0].Type))
				return a[index / type.Count];
			if ((a.Opcode == ISD.INSERT_SUBVECTOR) && (b == a[2]) && (type == a[1].Type))
				return a[1];
		default:
		}

		if ((a.Opcode == ISD.POISON) || (b.Opcode == ISD.POISON))
		{
			switch (opcode)
			{
			case ISD.XOR, ISD.ADD, ISD.PTRADD, ISD.SUB, ISD.SIGN_EXTEND_INREG, ISD.UDIV, ISD.SDIV, ISD.UREM, ISD.SREM, ISD.MUL, ISD.AND, ISD.SSUBSAT, ISD.USUBSAT, ISD.UMIN,
				ISD.OR, ISD.SADDSAT, ISD.UADDSAT, ISD.UMAX, ISD.SMAX, ISD.SMIN:
				return (b.Opcode == ISD.POISON) ? b : a;
			default:
			}
		}

		if ((a.Opcode == ISD.UNDEF) && (b.Opcode != ISD.UNDEF))
		{
			if (mTLI.IsCommutativeBinOp(opcode))
				Swap!(a, b);
			else
			{
				switch (opcode)
				{
				case ISD.PTRADD, ISD.SUB:
					return a;
				case ISD.SIGN_EXTEND_INREG, ISD.UDIV, ISD.SDIV, ISD.UREM, ISD.SREM, ISD.SSUBSAT, ISD.USUBSAT:
					return GetConstant(0, loc, type);
				default:
				}
			}
		}
		if (b.Opcode == ISD.UNDEF)
		{
			let bothUndef = a.Opcode == ISD.UNDEF;
			switch (opcode)
			{
			case ISD.XOR:
				// x ^ x is used for zero.
				return bothUndef ? GetConstant(0, loc, type) : b;
			case ISD.ADD, ISD.PTRADD, ISD.SUB:
				return b;
			case ISD.UDIV, ISD.SDIV, ISD.UREM, ISD.SREM:
				return GetPoison(type);
			case ISD.MUL, ISD.AND, ISD.SSUBSAT, ISD.USUBSAT, ISD.UMIN:
				return bothUndef ? b : GetConstant(0, loc, type);
			case ISD.OR, ISD.SADDSAT, ISD.UADDSAT, ISD.UMAX:
				return bothUndef ? b : GetAllOnesConstant(loc, type);
			case ISD.SMAX:
				return bothUndef ? b : GetConstant(APInt.SignedMax(type.ScalarBits), loc, type);
			case ISD.SMIN:
				return bothUndef ? b : GetConstant(APInt.SignedMin(type.ScalarBits), loc, type);
			default:
			}
		}

		SDValue[?] operands = .(a, b);
		let folded = FoldConstantArithmetic(opcode, loc, type, operands, flags);
		if (folded.IsValid)
			return folded;
		return MakeNode(opcode, loc, GetVTList(type), operands, flags);
	}

	SDValue FoldExtractVectorElt(SDLoc loc, EVT type, SDValue vector, SDValue index, ConstantSDNode constant)
	{
		let vectorType = vector.Type;
		Check(type.Bits >= vectorType.ScalarBits, "EXTRACT_VECTOR_ELT with a result that is too narrow");
		if (vector.IsUndef || index.IsUndef)
			return GetUndef(type);
		// Out of range.
		if ((constant != null) && vectorType.IsFixedLengthVector && constant.APIntValue.UGe((uint64)vectorType.Count))
			return GetUndef(type);
		if ((constant != null) && (vector.Opcode == ISD.CONCAT_VECTORS) && vector[0].Type.IsFixedLengthVector)
		{
			let partCount = vector[0].Type.Count;
			return GetExtractVectorElt(loc, type, vector[(int)constant.ZExtValue / partCount], (int)constant.ZExtValue % partCount);
		}
		if ((constant != null) && ((vector.Opcode == ISD.BUILD_VECTOR) || (vector.Opcode == ISD.SPLAT_VECTOR)))
		{
			let element = vector[(vector.Opcode == ISD.BUILD_VECTOR) ? (int)constant.ZExtValue : 0];
			// Elements may be wider than their type after legalization.
			return (element.Type == type) ? element : GetAnyExtOrTrunc(element, loc, type);
		}
		if (vector.Opcode == ISD.INSERT_VECTOR_ELT)
		{
			let inserted = vector[2].mNode as ConstantSDNode;
			if ((inserted != null) && (constant != null))
			{
				if (inserted.ZExtValue != constant.ZExtValue)
					return GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, vector[0], index);
				let element = vector[1];
				if (element.Type == type)
					return element;
				return type.IsFloatingPoint ? GetFPExtendOrRound(element, loc, type) : GetSExtOrTrunc(element, loc, type);
			}
		}
		// The only element has the index of the part.
		if ((vector.Opcode == ISD.EXTRACT_SUBVECTOR) && vectorType.IsFixedLengthVector && (vectorType.Count == 1))
			return GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, vector[0], vector[1]);
		return .();
	}

	public SDValue GetNode(int32 opcode, SDLoc loc, EVT type, SDValue a, SDValue b, SDValue c, SDNodeFlags? nodeFlags = null)
	{
		let flags = nodeFlags ?? DefaultFlags;
		SDValue[?] operands = .(a, b, c);
		SDValue folded = .();
		switch (opcode)
		{
		case ISD.BUILD_VECTOR:
			folded = FoldBuildVector(type, operands);
		case ISD.CONCAT_VECTORS:
			folded = FoldConcatVectors(loc, type, operands);
		case ISD.SETCC:
			Check(type.IsInteger && (a.Type == b.Type) && HaveSameShape(type, a.Type), "SETCC with wrong types");
			folded = FoldSetCC(type, a, b, ((CondCodeSDNode)c.mNode).mCondition, loc);
		case ISD.SELECT, ISD.VSELECT:
			folded = SimplifySelect(a, b, c);
		case ISD.VECTOR_SHUFFLE:
			Runtime.FatalError("VECTOR_SHUFFLE needs a mask");
		case ISD.VECTOR_SPLICE_LEFT:
			if (SDPattern.IsNullConstant(c))
				return a;
		case ISD.VECTOR_SPLICE_RIGHT:
			if (SDPattern.IsNullConstant(c))
				return b;
		case ISD.INSERT_VECTOR_ELT:
			Check(type.IsVector && (type == a.Type) && (type.IsFloatingPoint == b.Type.IsFloatingPoint) &&
				(type.IsFloatingPoint ? (type.Scalar == b.Type) : (type.ScalarBits <= b.ScalarBits)), "INSERT_VECTOR_ELT with wrong types");
			let index = c.mNode as ConstantSDNode;
			// Out of range.
			if (((index != null) && type.IsFixedLengthVector && index.APIntValue.UGe((uint64)type.Count)) || c.IsUndef)
				return GetUndef(type);
			if (b.Opcode == ISD.POISON)
				return a;
			if ((b.Opcode == ISD.UNDEF) && a.IsUndef)
				return GetUndef(type);
			// An undefined value may be the old element, if that is not poison.
			if (b.IsUndef && (((index != null) && type.IsFixedLengthVector) ? IsGuaranteedNotToBePoison(a, .OneBit(type.Count, (int)index.ZExtValue)) : IsGuaranteedNotToBePoison(a)))
				return a;
		case ISD.INSERT_SUBVECTOR:
			folded = FoldInsertSubvector(type, a, b, c);
		case ISD.BITCAST, ISD.VP_TRUNCATE, ISD.VP_SIGN_EXTEND, ISD.VP_ZERO_EXTEND:
			if (a.Type == type)
				return a;
		case ISD.VECTOR_COMPRESS:
			Check((type == a.Type) && (type == c.Type) && HaveSameShape(type, b.Type), "VECTOR_COMPRESS with wrong types");
			if (a.IsUndef || b.IsUndef)
				return c;
		case ISD.PARTIAL_REDUCE_UMLA, ISD.PARTIAL_REDUCE_SMLA, ISD.PARTIAL_REDUCE_SUMLA, ISD.PARTIAL_REDUCE_FMLA:
			Check(b.Type.IsVector && (b.Type == c.Type) && type.IsVector && (type == a.Type) && (b.Type.Count % type.Count == 0) && (b.ScalarBits <= a.ScalarBits),
				"partial reduction with wrong types");
		default:
		}
		if (folded.IsValid)
			return folded;
		switch (opcode)
		{
		case ISD.FMA, ISD.FMAD, ISD.SETCC, ISD.FSHL, ISD.FSHR:
			folded = FoldConstantArithmetic(opcode, loc, type, operands, flags);
			if (folded.IsValid)
				return folded;
		default:
		}
		return MakeNode(opcode, loc, GetVTList(type), operands, flags);
	}

	SDValue FoldInsertSubvector(EVT type, SDValue vector, SDValue part, SDValue indexValue)
	{
		if (part.Opcode == ISD.POISON)
			return vector;
		if ((part.Opcode == ISD.UNDEF) && vector.IsUndef)
			return GetUndef(type);
		let partType = part.Type;
		Check((type == vector.Type) && type.IsVector && partType.IsVector && (type.Scalar == partType.Scalar) && (type.IsScalableVector || partType.IsFixedLengthVector),
			"INSERT_SUBVECTOR with wrong types");
		let constant = indexValue.mNode as ConstantSDNode;
		Check((constant != null) && (constant.APIntValue.Width == mTLI.GetVectorIdxTy(mDataLayout).Bits), "INSERT_SUBVECTOR with a wrong index");
		let index = (int)constant.ZExtValue;
		Check((type.IsScalableVector != partType.IsScalableVector) || (index + partType.Count <= type.Count), "INSERT_SUBVECTOR out of range");
		if (type == partType)
			return part;
		// Back into an undefined vector at the same place: the source of the part is as good, if its other elements are not poison.
		if (vector.IsUndef && (part.Opcode == ISD.EXTRACT_SUBVECTOR) && (part[1] == indexValue) && (part[0].Type == type))
		{
			let source = part[0];
			if (vector.Opcode == ISD.POISON)
				return source;
			if ((type.IsFixedLengthVector && partType.IsFixedLengthVector) ? IsGuaranteedNotToBePoison(source, ~APInt.BitsSet(type.Count, index, index + partType.Count)) :
				IsGuaranteedNotToBePoison(source))
				return source;
		}
		if (part.IsUndef && (type.IsFixedLengthVector ? IsGuaranteedNotToBePoison(vector, .BitsSet(type.Count, index, index + partType.Count)) : IsGuaranteedNotToBePoison(vector)))
			return vector;
		return .();
	}

	public SDValue GetNode(int32 opcode, SDLoc loc, EVT type, SDValue a, SDValue b, SDValue c, SDValue d, SDNodeFlags? flags = null)
	{
		SDValue[?] operands = .(a, b, c, d);
		return GetNode(opcode, loc, type, operands, flags);
	}
	public SDValue GetNode(int32 opcode, SDLoc loc, EVT type, SDValue a, SDValue b, SDValue c, SDValue d, SDValue e, SDNodeFlags? flags = null)
	{
		SDValue[?] operands = .(a, b, c, d, e);
		return GetNode(opcode, loc, type, operands, flags);
	}

	public SDValue GetNode(int32 originalOpcode, SDLoc loc, EVT type, Span<SDValue> operands, SDNodeFlags? nodeFlags = null)
	{
		var opcode = originalOpcode;
		let flags = nodeFlags ?? DefaultFlags;
		switch (operands.Length)
		{
		case 0: return GetNode(opcode, loc, type);
		case 1: return GetNode(opcode, loc, type, operands[0], flags);
		case 2: return GetNode(opcode, loc, type, operands[0], operands[1], flags);
		case 3: return GetNode(opcode, loc, type, operands[0], operands[1], operands[2], flags);
		default:
		}
		switch (opcode)
		{
		case ISD.BUILD_VECTOR, ISD.CONCAT_VECTORS:
			let folded = (opcode == ISD.BUILD_VECTOR) ? FoldBuildVector(type, operands) : FoldConcatVectors(loc, type, operands);
			if (folded.IsValid)
				return folded;
		case ISD.SELECT_CC:
			Check((operands.Length == 5) && (operands[0].Type == operands[1].Type) && (operands[2].Type == operands[3].Type) && (operands[2].Type == type) &&
				(!operands[0].Type.IsVector || HaveSameShape(operands[0].Type, type)), "SELECT_CC with wrong types");
		case ISD.BR_CC:
			Check((operands.Length == 5) && (operands[2].Type == operands[3].Type), "BR_CC with wrong types");
		default:
			// Operations on single bits.
			if (type.Scalar != MVT.i1)
				break;
			switch (opcode)
			{
			case ISD.VP_ADD, ISD.VP_SUB: opcode = ISD.VP_XOR;
			case ISD.VP_MUL: opcode = ISD.VP_AND;
			default:
				if (type != MVT.i1)
					break;
				switch (opcode)
				{
				case ISD.VP_REDUCE_MUL, ISD.VP_REDUCE_SMAX, ISD.VP_REDUCE_UMIN: opcode = ISD.VP_REDUCE_AND;
				case ISD.VP_REDUCE_ADD: opcode = ISD.VP_REDUCE_XOR;
				case ISD.VP_REDUCE_SMIN, ISD.VP_REDUCE_UMAX: opcode = ISD.VP_REDUCE_OR;
				default:
				}
			}
		}
		return MakeNode(opcode, loc, GetVTList(type), operands, flags);
	}

	/// With the operands of another node.
	public SDValue GetNode(int32 opcode, SDLoc loc, EVT type, SDOperandEnumerator operands, SDNodeFlags? flags = null) =>
		GetNode(opcode, loc, type, scope List<SDValue>(operands), flags);
	public SDValue GetNode(int32 opcode, SDLoc loc, Span<EVT> types, Span<SDValue> operands, SDNodeFlags? nodeFlags = null) =>
		GetNode(opcode, loc, GetVTList(types), operands, nodeFlags);
	public SDValue GetNode(int32 opcode, SDLoc loc, SDVTList types, SDValue a, SDNodeFlags? flags = null)
	{
		SDValue[1] operands = .(a);
		return GetNode(opcode, loc, types, operands, flags);
	}
	public SDValue GetNode(int32 opcode, SDLoc loc, SDVTList types, SDValue a, SDValue b, SDNodeFlags? flags = null)
	{
		SDValue[2] operands = .(a, b);
		return GetNode(opcode, loc, types, operands, flags);
	}
	public SDValue GetNode(int32 opcode, SDLoc loc, SDVTList types, SDValue a, SDValue b, SDValue c, SDNodeFlags? flags = null)
	{
		SDValue[3] operands = .(a, b, c);
		return GetNode(opcode, loc, types, operands, flags);
	}
	public SDValue GetNode(int32 opcode, SDLoc loc, SDVTList types, SDValue a, SDValue b, SDValue c, SDValue d, SDNodeFlags? flags = null)
	{
		SDValue[4] operands = .(a, b, c, d);
		return GetNode(opcode, loc, types, operands, flags);
	}
	public SDValue GetNode(int32 opcode, SDLoc loc, SDVTList types, Span<SDValue> operands, SDNodeFlags? nodeFlags = null)
	{
		let flags = nodeFlags ?? DefaultFlags;
		if (types.mCount == 1)
			return GetNode(opcode, loc, types[0], operands, flags);

		mixin Merge(SDValue first, SDValue second)
		{
			SDValue[?] results = .(first, second);
			return GetNode(ISD.MERGE_VALUES, loc, types, results, flags);
		}
		switch (opcode)
		{
		case ISD.SADDO, ISD.UADDO, ISD.SSUBO, ISD.USUBO:
			Check((types.mCount == 2) && (operands.Length == 2) && types[0].IsInteger && types[1].IsInteger && (operands[0].Type == types[0]) && (operands[1].Type == types[0]),
				"operation with overflow with wrong types");
			var a = operands[0];
			var b = operands[1];
			CanonicalizeCommutativeBinOp(opcode, ref a, ref b);
			let constant = SDPattern.IsConstOrConstSplat(b, false, true);
			if ((constant != null) && constant.IsZero)
				Merge!(a, GetConstant(0, loc, types[1]));
			if ((types[0].Scalar == MVT.i1) && (types[1].Scalar == MVT.i1))
			{
				a = GetFreeze(a);
				b = GetFreeze(b);
				let isAdd = (opcode == ISD.UADDO) || (opcode == ISD.SADDO);
				let carry = isAdd ? a : GetNot(loc, a, types[0]);
				Merge!(GetNode(ISD.XOR, loc, types[0], a, b), GetNode(ISD.AND, loc, types[1], carry, b));
			}
		case ISD.SADDO_CARRY, ISD.UADDO_CARRY, ISD.SSUBO_CARRY, ISD.USUBO_CARRY:
			Check((types.mCount == 2) && (operands.Length == 3) && types[0].IsInteger && types[1].IsInteger && (operands[0].Type == types[0]) && (operands[1].Type == types[0]) &&
				(operands[2].Type == types[1]), "operation with carry with wrong types");
		case ISD.SMUL_LOHI, ISD.UMUL_LOHI:
			Check((types.mCount == 2) && (operands.Length == 2) && types[0].IsInteger && (types[0] == types[1]) && (operands[0].Type == types[0]) && (operands[1].Type == types[0]),
				"multiplication with a double result with wrong types");
			let left = operands[0].mNode as ConstantSDNode;
			let right = operands[1].mNode as ConstantSDNode;
			if ((left != null) && (right != null))
			{
				let width = types[0].ScalarBits;
				let isSigned = opcode == ISD.SMUL_LOHI;
				let a = left.APIntValue;
				let b = right.APIntValue;
				let product = isSigned ? a.SExt(width * 2) * b.SExt(width * 2) : a.ZExt(width * 2) * b.ZExt(width * 2);
				Merge!(GetConstant(product.Trunc(width), loc, types[0]), GetConstant(product.Extract(width, width), loc, types[0]));
			}
		case ISD.FFREXP:
			Check((types.mCount == 2) && (operands.Length == 1) && types[0].IsFloatingPoint && types[1].IsInteger && (operands[0].Type == types[0]), "FFREXP with wrong types");
			if (let constant = operands[0].mNode as ConstantFPSDNode)
			{
				let fraction = constant.APFValue.Frexp(let exponent);
				Merge!(GetConstantFP(fraction, loc, types[0]), GetSignedConstant(fraction.IsFinite ? exponent : 0, loc, types[1]));
			}
		case ISD.STRICT_FP_EXTEND:
			Check((types.mCount == 2) && (operands.Length == 2) && types[0].IsFloatingPoint && operands[1].Type.IsFloatingPoint && HaveSameShape(types[0], operands[1].Type) &&
				operands[1].Type.BitsLT(types[0]), "STRICT_FP_EXTEND with wrong types");
		case ISD.STRICT_FP_ROUND:
			Check((types.mCount == 2) && (operands.Length == 3) && types[0].IsFloatingPoint && operands[1].Type.IsFloatingPoint && HaveSameShape(types[0], operands[1].Type) &&
				types[0].BitsLT(operands[1].Type) && (operands[2].Opcode == ISD.TargetConstant) && (operands[2].mNode.AsZExtValue <= 1), "STRICT_FP_ROUND with wrong types");
		default:
		}
		return MakeNode(opcode, loc, types, operands, flags);
	}
}
