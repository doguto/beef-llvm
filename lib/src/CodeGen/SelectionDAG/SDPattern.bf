// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAG.cpp (questions about single nodes)
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// Finds constants, splats and the like.
static class SDPattern
{
	/// Neither indexed nor extending.
	public static bool IsNormalLoad(SDNode node) => (node is LoadSDNode) && (((LoadSDNode)node).ExtensionType == .NonExtLoad) && ((LoadSDNode)node).IsUnindexed;
	static bool IsLoad(SDNode node, LoadExtType type) => (node is LoadSDNode) && (((LoadSDNode)node).ExtensionType == type);
	public static bool IsNonExtLoad(SDNode node) => IsLoad(node, .NonExtLoad);
	public static bool IsExtLoad(SDNode node) => IsLoad(node, .ExtLoad);
	public static bool IsSExtLoad(SDNode node) => IsLoad(node, .SExtLoad);
	public static bool IsZExtLoad(SDNode node) => IsLoad(node, .ZExtLoad);
	public static bool IsUnindexedLoad(SDNode node) => (node is LoadSDNode) && ((LoadSDNode)node).IsUnindexed;
	/// Neither indexed nor truncating.
	public static bool IsNormalStore(SDNode node) => (node is StoreSDNode) && !((StoreSDNode)node).IsTruncatingStore && ((StoreSDNode)node).IsUnindexed;
	public static bool IsUnindexedStore(SDNode node) => (node is StoreSDNode) && ((StoreSDNode)node).IsUnindexed;
	public static bool IsNormalMaskedLoad(SDNode node) => (node is MaskedLoadSDNode) && (((MaskedLoadSDNode)node).ExtensionType == .NonExtLoad) &&
		((MaskedLoadSDNode)node).IsUnindexed;
	public static bool IsNormalMaskedStore(SDNode node) => (node is MaskedStoreSDNode) && !((MaskedStoreSDNode)node).IsTruncatingStore && ((MaskedStoreSDNode)node).IsUnindexed;

	public static bool IsNullConstant(SDValue value) => (value.mNode as ConstantSDNode)?.IsZero == true;
	public static bool IsNullConstantOrUndef(SDValue value) => value.IsUndef || IsNullConstant(value);
	public static bool IsAllOnesConstant(SDValue value) => (value.mNode as ConstantSDNode)?.IsAllOnes == true;
	public static bool IsOneConstant(SDValue value) => (value.mNode as ConstantSDNode)?.IsOne == true;
	public static bool IsMinSignedConstant(SDValue value) => (value.mNode as ConstantSDNode)?.IsMinSignedValue == true;
	/// Only positive zero.
	public static bool IsNullFPConstant(SDValue value)
	{
		let constant = value.mNode as ConstantFPSDNode;
		return (constant != null) && constant.IsZero && !constant.IsNegative;
	}

	public static SDValue PeekThroughBitcasts(SDValue value)
	{
		var value;
		while (value.Opcode == ISD.BITCAST)
			value = value[0];
		return value;
	}
	public static SDValue PeekThroughOneUseBitcasts(SDValue value)
	{
		var value;
		while ((value.Opcode == ISD.BITCAST) && value[0].HasOneUse)
			value = value[0];
		return value;
	}
	public static SDValue PeekThroughExtractSubvectors(SDValue value)
	{
		var value;
		while (value.Opcode == ISD.EXTRACT_SUBVECTOR)
			value = value[0];
		return value;
	}
	public static SDValue PeekThroughTruncates(SDValue value)
	{
		var value;
		while (value.Opcode == ISD.TRUNCATE)
			value = value[0];
		return value;
	}
	/// Skips insertions of elements that are not demanded.
	public static SDValue PeekThroughInsertVectorElt(SDValue value, APInt demanded)
	{
		var value;
		while (value.Opcode == ISD.INSERT_VECTOR_ELT)
		{
			let index = value[2].mNode as ConstantSDNode;
			let type = value[0].Type;
			if ((index == null) || !type.IsFixedLengthVector || (index.GetLimitedValue() >= (uint64)type.Count) || demanded[(int)index.ZExtValue])
				break;
			value = value[0];
		}
		return value;
	}

	static APInt AllElements(EVT type) => type.IsFixedLengthVector ? .AllOnes(type.Count) : .(1, 1);

	/// The constant, or that of all elements. With allowTruncation, it may be wider than the elements, whose value are the low bits.
	public static ConstantSDNode IsConstOrConstSplat(SDValue value, bool allowUndefs = false, bool allowTruncation = false) =>
		IsConstOrConstSplat(value, AllElements(value.Type), allowUndefs, allowTruncation);
	public static ConstantSDNode IsConstOrConstSplat(SDValue value, APInt demanded, bool allowUndefs = false, bool allowTruncation = false)
	{
		if (let constant = value.mNode as ConstantSDNode)
			return constant;
		if (value.Opcode == ISD.SPLAT_VECTOR)
		{
			let constant = value[0].mNode as ConstantSDNode;
			if ((constant != null) && (allowTruncation || (constant.GetType(0) == value.Type.Scalar)))
				return constant;
		}
		if (let build = value.mNode as BuildVectorSDNode)
		{
			let undefs = scope List<bool>();
			let constant = build.GetConstantSplatNode(demanded, undefs);
			if ((constant != null) && (allowUndefs || !undefs.Contains(true)) && (allowTruncation || (constant.GetType(0) == value.Type.Scalar)))
				return constant;
		}
		return null;
	}
	public static ConstantFPSDNode IsConstOrConstSplatFP(SDValue value, bool allowUndefs = false) => IsConstOrConstSplatFP(value, AllElements(value.Type), allowUndefs);
	public static ConstantFPSDNode IsConstOrConstSplatFP(SDValue value, APInt demanded, bool allowUndefs = false)
	{
		if (let constant = value.mNode as ConstantFPSDNode)
			return constant;
		if (let build = value.mNode as BuildVectorSDNode)
		{
			let undefs = scope List<bool>();
			let constant = build.GetConstantFPSplatNode(demanded, undefs);
			if ((constant != null) && (allowUndefs || !undefs.Contains(true)))
				return constant;
		}
		return (value.Opcode == ISD.SPLAT_VECTOR) ? (value[0].mNode as ConstantFPSDNode) : null;
	}

	public static bool IsNullOrNullSplat(SDValue value, bool allowUndefs = false) => IsConstOrConstSplat(value, allowUndefs, true)?.IsZero == true;
	public static bool IsOneOrOneSplat(SDValue value, bool allowUndefs = false) => IsConstOrConstSplat(value, allowUndefs, true)?.IsOne == true;
	public static bool IsOneOrOneSplatFP(SDValue value, bool allowUndefs = false) => IsConstOrConstSplatFP(value, allowUndefs)?.IsExactlyValue(1.0) == true;
	public static bool IsAllOnesOrAllOnesSplat(SDValue value, bool allowUndefs = false)
	{
		let source = PeekThroughBitcasts(value);
		let constant = IsConstOrConstSplat(source, allowUndefs);
		return (constant != null) && constant.IsAllOnes && (constant.GetType(0).Bits == source.ScalarBits);
	}
	/// Unlike IsOneOrOneSplat, the constant must not be wider than the elements.
	public static bool IsOnesOrOnesSplat(SDValue value, bool allowUndefs = false) => IsConstOrConstSplat(value, allowUndefs)?.IsOne == true;
	public static bool IsZeroOrZeroSplat(SDValue value, bool allowUndefs = false) => IsConstOrConstSplat(PeekThroughBitcasts(value), allowUndefs, true)?.IsZero == true;
	/// Of either sign.
	public static bool IsZeroOrZeroSplatFP(SDValue value, bool allowUndefs = false) => IsConstOrConstSplatFP(value, allowUndefs)?.IsZero == true;

	/// Whether this is an XOR with all ones.
	public static bool IsBitwiseNot(SDValue value, bool allowUndefs = false)
	{
		if (value.Opcode != ISD.XOR)
			return false;
		let mask = PeekThroughBitcasts(value[1]);
		let constant = IsConstOrConstSplat(mask, allowUndefs, true);
		return (constant != null) && (constant.APIntValue.CountTrailingOnes() >= mask.ScalarBits);
	}

	/// Whether an operand that is the constant does not change the result of the operation.
	public static bool IsNeutralConstant(int32 opcode, SDNodeFlags flags, SDValue value, int operandNo)
	{
		if (let node = IsConstOrConstSplat(value, false, true))
		{
			let constant = node.APIntValue.Trunc(value.ScalarBits);
			switch (opcode)
			{
			case ISD.ADD, ISD.OR, ISD.XOR, ISD.UMAX: return constant.IsZero;
			case ISD.MUL: return constant.IsOne;
			case ISD.AND, ISD.UMIN: return constant.IsAllOnes;
			case ISD.SMAX: return constant.IsSignedMin;
			case ISD.SMIN: return constant.IsSignedMax;
			case ISD.SUB, ISD.SHL, ISD.SRA, ISD.SRL: return (operandNo == 1) && constant.IsZero;
			case ISD.UDIV, ISD.SDIV: return (operandNo == 1) && constant.IsOne;
			default: return false;
			}
		}
		if (let constant = IsConstOrConstSplatFP(value))
		{
			switch (opcode)
			{
			case ISD.FADD: return constant.IsZero && (flags.Has(.NoSignedZeros) || constant.IsNegative);
			case ISD.FSUB: return (operandNo == 1) && constant.IsZero && (flags.Has(.NoSignedZeros) || !constant.IsNegative);
			case ISD.FMUL: return constant.IsExactlyValue(1.0);
			case ISD.FDIV: return (operandNo == 1) && constant.IsExactlyValue(1.0);
			case ISD.FMINNUM, ISD.FMAXNUM:
				let kind = value.Type.Scalar.FloatKind;
				let isNegative = opcode == ISD.FMAXNUM;
				return constant.IsExactlyValue(!flags.Has(.NoNaNs) ? APFloat.QuietNaN(kind, isNegative) :
					(!flags.Has(.NoInfs) ? APFloat.Infinity(kind, isNegative) : APFloat.Largest(kind, isNegative)));
			default: return false;
			}
		}
		return false;
	}

	// Vectors of constants

	/// The value of all elements.
	public static bool IsConstantSplatVector(SDNode node, out APInt splat)
	{
		splat = APInt(1, 0);
		if (node.mOpcode == ISD.SPLAT_VECTOR)
		{
			if (let bits = node[0].mNode.BitcastToAPInt())
			{
				splat = bits.Trunc(node.GetType(0).ScalarBits);
				return true;
			}
		}
		let build = node as BuildVectorSDNode;
		if (build == null)
			return false;
		let elementBits = node.GetType(0).ScalarBits;
		return build.IsConstantSplat(out splat, ?, let splatBits, ?, elementBits, false) && (splatBits == elementBits);
	}
	public static bool IsConstantSplatVectorAllOnes(SDNode node, bool buildVectorOnly = false)
	{
		var node;
		while (node.mOpcode == ISD.BITCAST)
			node = node[0].mNode;
		if (!buildVectorOnly && (node.mOpcode == ISD.SPLAT_VECTOR))
			return IsConstantSplatVector(node, let splat) && splat.IsAllOnes;
		if (node.mOpcode != ISD.BUILD_VECTOR)
			return false;
		SDValue first = .();
		for (let operand in node.Operands)
		{
			if (operand.IsUndef)
				continue;
			if (first.IsNull)
			{
				// Elements may be wider than their type, then only the low bits count.
				let bits = operand.mNode.BitcastToAPInt();
				if (!bits.HasValue || (bits.Value.CountTrailingOnes() < node.GetType(0).ScalarBits))
					return false;
				first = operand;
			}
			else if (operand != first)
				return false;
		}
		return first.IsValid;
	}
	public static bool IsConstantSplatVectorAllZeros(SDNode node, bool buildVectorOnly = false)
	{
		var node;
		while (node.mOpcode == ISD.BITCAST)
			node = node[0].mNode;
		if (!buildVectorOnly && (node.mOpcode == ISD.SPLAT_VECTOR))
			return IsConstantSplatVector(node, let splat) && splat.IsZero;
		if (node.mOpcode != ISD.BUILD_VECTOR)
			return false;
		bool allUndef = true;
		for (let operand in node.Operands)
		{
			if (operand.IsUndef)
				continue;
			allUndef = false;
			let bits = operand.mNode.BitcastToAPInt();
			if (!bits.HasValue || (bits.Value.CountTrailingZeros() < node.GetType(0).ScalarBits))
				return false;
		}
		return !allUndef;
	}
	public static bool IsBuildVectorAllOnes(SDNode node) => IsConstantSplatVectorAllOnes(node, true);
	public static bool IsBuildVectorAllZeros(SDNode node) => IsConstantSplatVectorAllZeros(node, true);

	static bool IsBuildVectorOf<T>(SDNode node) where T : SDNode
	{
		if (node.mOpcode != ISD.BUILD_VECTOR)
			return false;
		for (let operand in node.Operands)
		{
			if (!operand.IsUndef && !(operand.mNode is T))
				return false;
		}
		return true;
	}
	public static bool IsBuildVectorOfConstants(SDNode node) => IsBuildVectorOf<ConstantSDNode>(node);
	public static bool IsBuildVectorOfConstantFPs(SDNode node) => IsBuildVectorOf<ConstantFPSDNode>(node);

	/// Whether the elements keep their values when they are made narrower and extended again.
	public static bool IsVectorShrinkable(SDNode node, int elementBits, bool isSigned)
	{
		let oldBits = node.GetType(0).ScalarBits;
		if (oldBits <= elementBits)
			return false;
		if (node.mOpcode == ISD.ZERO_EXTEND)
			return !isSigned && (node[0].ScalarBits <= elementBits);
		if (node.mOpcode == ISD.SIGN_EXTEND)
			return isSigned && (node[0].ScalarBits <= elementBits);
		if (!IsBuildVectorOfConstants(node))
			return false;
		for (let operand in node.Operands)
		{
			if (operand.IsUndef)
				continue;
			let value = operand.mNode.AsAPIntValue.Trunc(oldBits);
			let narrow = value.Trunc(elementBits);
			if ((isSigned ? narrow.SExt(oldBits) : narrow.ZExt(oldBits)) != value)
				return false;
		}
		return true;
	}

	public static bool AllOperandsUndef(SDNode node)
	{
		for (let operand in node.Operands)
		{
			if (!operand.IsUndef)
				return false;
		}
		return node.mNumOperands != 0;
	}
	public static bool IsFreezeUndef(SDNode node) => (node.mOpcode == ISD.FREEZE) && node[0].IsUndef;

	/// Whether the constant, or all elements of a vector of constants, satisfy the predicate. It gets null for undefined ones if they are allowed.
	public static bool MatchUnaryPredicate(SDValue value, delegate bool(ConstantSDNode) match, bool allowUndefs = false, bool allowTruncation = false) =>
		MatchUnary<ConstantSDNode>(value, match, allowUndefs, allowTruncation);
	public static bool MatchUnaryFPPredicate(SDValue value, delegate bool(ConstantFPSDNode) match, bool allowUndefs = false) =>
		MatchUnary<ConstantFPSDNode>(value, match, allowUndefs, false);
	static bool MatchUnary<T>(SDValue value, delegate bool(T) match, bool allowUndefs, bool allowTruncation) where T : SDNode
	{
		if (let constant = value.mNode as T)
			return match(constant);
		if ((value.Opcode != ISD.BUILD_VECTOR) && (value.Opcode != ISD.SPLAT_VECTOR))
			return false;
		for (let operand in value.mNode.Operands)
		{
			if (allowUndefs && operand.IsUndef)
			{
				if (!match(null))
					return false;
				continue;
			}
			let constant = operand.mNode as T;
			if ((constant == null) || (!allowTruncation && (operand.Type != value.Type.Scalar)) || !match(constant))
				return false;
		}
		return true;
	}
	/// Like MatchUnaryPredicate for pairs of elements.
	public static bool MatchBinaryPredicate(SDValue lhs, SDValue rhs, delegate bool(ConstantSDNode, ConstantSDNode) match, bool allowUndefs = false, bool allowTypeMismatch = false)
	{
		if (!allowTypeMismatch && (lhs.Type != rhs.Type))
			return false;
		{
			let left = lhs.mNode as ConstantSDNode;
			let right = rhs.mNode as ConstantSDNode;
			if ((left != null) && (right != null))
				return match(left, right);
		}
		if ((lhs.Opcode != rhs.Opcode) || ((lhs.Opcode != ISD.BUILD_VECTOR) && (lhs.Opcode != ISD.SPLAT_VECTOR)))
			return false;
		for (int i < lhs.NumOperands)
		{
			let leftValue = lhs[i];
			let rightValue = rhs[i];
			let left = leftValue.mNode as ConstantSDNode;
			let right = rightValue.mNode as ConstantSDNode;
			if (((left == null) && !(allowUndefs && leftValue.IsUndef)) || ((right == null) && !(allowUndefs && rightValue.IsUndef)))
				return false;
			if (!allowTypeMismatch && ((leftValue.Type != lhs.Type.Scalar) || (leftValue.Type != rightValue.Type)))
				return false;
			if (!match(left, right))
				return false;
		}
		return true;
	}

	// Opcodes

	public static int32 GetInverseMinMaxOpcode(int32 opcode)
	{
		switch (opcode)
		{
		case ISD.UMIN: return ISD.UMAX;
		case ISD.UMAX: return ISD.UMIN;
		case ISD.SMIN: return ISD.SMAX;
		case ISD.SMAX: return ISD.SMIN;
		default: Runtime.FatalError("not a minimum or maximum");
		}
	}
	/// The operation that a reduction does with the elements.
	public static int32 GetVecReduceBaseOpcode(int32 opcode)
	{
		switch (opcode)
		{
		case ISD.VECREDUCE_FADD, ISD.VECREDUCE_SEQ_FADD, ISD.VP_REDUCE_FADD, ISD.VP_REDUCE_SEQ_FADD: return ISD.FADD;
		case ISD.VECREDUCE_FMUL, ISD.VECREDUCE_SEQ_FMUL, ISD.VP_REDUCE_FMUL, ISD.VP_REDUCE_SEQ_FMUL: return ISD.FMUL;
		case ISD.VECREDUCE_ADD, ISD.VP_REDUCE_ADD: return ISD.ADD;
		case ISD.VECREDUCE_MUL, ISD.VP_REDUCE_MUL: return ISD.MUL;
		case ISD.VECREDUCE_AND, ISD.VP_REDUCE_AND: return ISD.AND;
		case ISD.VECREDUCE_OR, ISD.VP_REDUCE_OR: return ISD.OR;
		case ISD.VECREDUCE_XOR, ISD.VP_REDUCE_XOR: return ISD.XOR;
		case ISD.VECREDUCE_SMAX, ISD.VP_REDUCE_SMAX: return ISD.SMAX;
		case ISD.VECREDUCE_SMIN, ISD.VP_REDUCE_SMIN: return ISD.SMIN;
		case ISD.VECREDUCE_UMAX, ISD.VP_REDUCE_UMAX: return ISD.UMAX;
		case ISD.VECREDUCE_UMIN, ISD.VP_REDUCE_UMIN: return ISD.UMIN;
		case ISD.VECREDUCE_FMAX, ISD.VP_REDUCE_FMAX: return ISD.FMAXNUM;
		case ISD.VECREDUCE_FMIN, ISD.VP_REDUCE_FMIN: return ISD.FMINNUM;
		case ISD.VECREDUCE_FMAXIMUM, ISD.VP_REDUCE_FMAXIMUM: return ISD.FMAXIMUM;
		case ISD.VECREDUCE_FMINIMUM, ISD.VP_REDUCE_FMINIMUM: return ISD.FMINIMUM;
		default: Runtime.FatalError("not a reduction");
		}
	}
	public static bool IsVPReduction(int32 opcode)
	{
		switch (opcode)
		{
		case ISD.VP_REDUCE_ADD, ISD.VP_REDUCE_MUL, ISD.VP_REDUCE_AND, ISD.VP_REDUCE_OR, ISD.VP_REDUCE_XOR, ISD.VP_REDUCE_SMAX, ISD.VP_REDUCE_SMIN, ISD.VP_REDUCE_UMAX,
			ISD.VP_REDUCE_UMIN, ISD.VP_REDUCE_FMAX, ISD.VP_REDUCE_FMIN, ISD.VP_REDUCE_FMAXIMUM, ISD.VP_REDUCE_FMINIMUM, ISD.VP_REDUCE_FADD, ISD.VP_REDUCE_FMUL,
			ISD.VP_REDUCE_SEQ_FADD, ISD.VP_REDUCE_SEQ_FMUL:
			return true;
		default:
			return false;
		}
	}
	public static int32 GetExtForLoadExtType(bool isFloat, LoadExtType extType)
	{
		switch (extType)
		{
		case .ExtLoad: return isFloat ? ISD.FP_EXTEND : ISD.ANY_EXTEND;
		case .SExtLoad: return ISD.SIGN_EXTEND;
		case .ZExtLoad: return ISD.ZERO_EXTEND;
		default: Runtime.FatalError("the load does not extend");
		}
	}
	public static bool IsExtOpcode(int32 opcode) => (opcode == ISD.ANY_EXTEND) || (opcode == ISD.ZERO_EXTEND) || (opcode == ISD.SIGN_EXTEND);
	public static bool IsExtVecInRegOpcode(int32 opcode) => (opcode == ISD.ANY_EXTEND_VECTOR_INREG) || (opcode == ISD.ZERO_EXTEND_VECTOR_INREG) || (opcode == ISD.SIGN_EXTEND_VECTOR_INREG);

	/// Whether nothing between the chains writes memory.
	public static bool ReachesChainWithoutSideEffects(SDValue from, SDValue to, int depth = 2)
	{
		if (from == to)
			return true;
		if (depth == 0)
			return false;
		if (from.Opcode == ISD.TokenFactor)
		{
			// If this is the only use, nothing else can come between.
			if (to.IsOperandOf(from.mNode) && to.HasOneUse)
				return true;
			for (let operand in from.mNode.Operands)
			{
				if (!ReachesChainWithoutSideEffects(operand, to, depth - 1))
					return false;
			}
			return true;
		}
		let load = from.mNode as LoadSDNode;
		return (load != null) && load.mMMO.IsUnordered && ReachesChainWithoutSideEffects(load.Chain, to, depth - 1);
	}
}
