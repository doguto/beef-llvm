// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAG.cpp and llvm/include/llvm/CodeGen/SelectionDAG.h: what only the combiner needs.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using static BeefLLVM.CodeGen.SDPattern;

namespace BeefLLVM.CodeGen;

extension SelectionDAG
{
	/// Whether a division or remainder is undefined because the divisor, or an element of it, is zero or undef.
	public static bool IsUndef(int32 opcode, SDValue divisor)
	{
		if ((opcode != ISD.SDIV) && (opcode != ISD.UDIV) && (opcode != ISD.SREM) && (opcode != ISD.UREM))
			return false;
		if (divisor.IsUndef || SDPattern.IsNullConstant(divisor))
			return true;
		return SDPattern.IsBuildVectorOfConstants(divisor.mNode) &&
			Algorithms.AnyOf(divisor.mNode.Operands, scope (element) => element.IsUndef || SDPattern.IsNullConstant(element));
	}

	/// A simpler value for an operation on floating point numbers, if there is one that needs no new operation.
	public SDValue SimplifyFPBinop(int32 opcode, SDValue x, SDValue y, SDNodeFlags flags)
	{
		// If this operation has 'nnan' or 'ninf' and at least 1 disallowed operand
		// (an undef operand can be chosen to be Nan/Inf), then the result of this
		// operation is poison. That result can be relaxed to undef.
		let xc = IsConstOrConstSplatFP(x, true);
		let yc = IsConstOrConstSplatFP(y, true);
		let hasNan = ((xc != null) && xc.APFValue.IsNaN) || ((yc != null) && yc.APFValue.IsNaN);
		let hasInf = ((xc != null) && xc.APFValue.IsInfinity) || ((yc != null) && yc.APFValue.IsInfinity);
		if (flags.Has(.NoNaNs) && (hasNan || x.IsUndef || y.IsUndef))
			return GetUndef(x.Type);
		if (flags.Has(.NoInfs) && (hasInf || x.IsUndef || y.IsUndef))
			return GetUndef(x.Type);
		if (yc == null)
			return default;
		// X + -0.0 --> X
		if ((opcode == ISD.FADD) && yc.APFValue.IsNegZero)
			return x;
		// X - +0.0 --> X
		if ((opcode == ISD.FSUB) && yc.APFValue.IsPosZero)
			return x;
		// X * 1.0 --> X
		// X / 1.0 --> X
		if (((opcode == ISD.FMUL) || (opcode == ISD.FDIV)) && yc.APFValue.IsExactlyValue(1.0))
			return x;
		// X * 0.0 --> 0.0
		if ((opcode == ISD.FMUL) && flags.Has(.NoNaNs) && flags.Has(.NoSignedZeros) && yc.APFValue.IsZero)
			return GetConstantFP(0.0, y, y.Type);
		return default;
	}

	/// The value is a boolean as the target represents it.
	public SDValue GetLogicalNOT(SDLoc loc, SDValue value, EVT type) => GetNode(ISD.XOR, loc, type, value, GetBoolConstant(true, loc, type, type));

	public DenormalMode GetDenormalMode(EVT type) => mMF.mSource.GetDenormalMode(type.FloatKind);

	public static int32 GetExtendOpcode(int32 opcode)
	{
		switch (opcode)
		{
		case ISD.ANY_EXTEND, ISD.ANY_EXTEND_VECTOR_INREG: return ISD.ANY_EXTEND;
		case ISD.ZERO_EXTEND, ISD.ZERO_EXTEND_VECTOR_INREG: return ISD.ZERO_EXTEND;
		case ISD.SIGN_EXTEND, ISD.SIGN_EXTEND_VECTOR_INREG: return ISD.SIGN_EXTEND;
		default: Runtime.FatalError("Unknown opcode");
		}
	}

	/// Whether an operation has no undefined behavior, whatever its operands are.
	public bool IsSafeToSpeculativelyExecute(int32 opcode)
	{
		switch (opcode)
		{
		case ISD.SDIV, ISD.SREM, ISD.SDIVREM, ISD.UDIV, ISD.UREM, ISD.UDIVREM: return false;
		default: return true;
		}
	}

	/// Whether a node can be computed where its result may not be needed.
	public bool IsSafeToSpeculativelyExecuteNode(SDNode node) => (node.mOpcode == ISD.UDIV) ? IsKnownNeverZero(node[1]) : IsSafeToSpeculativelyExecute(node.mOpcode);
}

extension ISD
{
	public static bool IsBitwiseLogicOp(int32 opcode) => (opcode == ISD.AND) || (opcode == ISD.OR) || (opcode == ISD.XOR);
}

extension SDPattern
{
	public static bool IsIntOrFPConstant(SDValue value) => (value.mNode is ConstantSDNode) || (value.mNode is ConstantFPSDNode);
}

extension SDOperandEnumerator
{
	public bool Contains(SDValue value)
	{
		for (let operand in this)
		{
			if (operand == value)
				return true;
		}
		return false;
	}

}
