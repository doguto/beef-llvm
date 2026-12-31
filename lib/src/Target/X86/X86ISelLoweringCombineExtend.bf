// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (combines of extensions and gathers)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	static SDValue GetInvertedVectorForFMA(SDValue v, SelectionDAG dag)
	{
		// Check if we can eliminate V. We assume if a value is only used in FMAs, we
		// can eliminate it. Since this function is invoked for each FMA with this
		// vector.
		bool IsNotFMA(SDNode user) => (user.mOpcode != ISD.FMA) && (user.mOpcode != ISD.STRICT_FMA);
		if (AnyOf(v.mNode.Users, scope => IsNotFMA))
			return default;
		let ops = scope List<SDValue>();
		let type = v.Type;
		let eltVT = type.Scalar;
		for (let op in v.mNode.Operands)
		{
			if (let cst = op.mNode as ConstantFPSDNode)
				ops.Add(dag.GetConstantFP(-cst.APFValue, op, eltVT));
			else
				ops.Add(dag.GetUndef(eltVT));
		}
		let nv = dag.GetNodeIfExists(ISD.BUILD_VECTOR, dag.GetVTList(type), ops);
		if (nv == null)
			return default;
		// If an inverted version cannot be eliminated, choose it instead of the
		// original version.
		if (AnyOf(nv.Users, scope => IsNotFMA))
			return SDValue(nv, 0);
		// If the inverted version also can be eliminated, we have to consistently
		// prefer one of the values. We prefer a constant with a negative value on
		// the first place.
		// N.B. We need to skip undefs that may precede a value.
		for (let op in v.mNode.Operands)
		{
			if (let cst = op.mNode as ConstantFPSDNode)
			{
				if (cst.IsNegative)
					return default;
				break;
			}
		}
		return SDValue(nv, 0);
	}

	static SDValue CombineFMA(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		let tsi = dag.mTSI;
		let isStrict = n.IsTargetOpcode ? tsi.IsTargetStrictFPOpcode(n.mOpcode) : n.IsStrictFPOpcode;
		// Let legalize expand this if it isn't a legal type yet.
		let tli = dag.mTLI;
		if (!tli.IsTypeLegal(type))
			return default;
		var a = n[isStrict ? 1 : 0];
		var b = n[isStrict ? 2 : 1];
		var c = n[isStrict ? 3 : 2];
		// If the operation allows fast-math and the target does not support FMA,
		// split this into mul+add to avoid libcall(s).
		let flags = n.mFlags;
		if (!isStrict && flags.Has(.AllowReassociation) && tli.IsOperationExpand(ISD.FMA, type))
		{
			let fmul = dag.GetNode(ISD.FMUL, loc, type, a, b, flags);
			return dag.GetNode(ISD.FADD, loc, type, fmul, c, flags);
		}
		let scalarVT = type.Scalar;
		if ((((scalarVT != MVT.f32) && (scalarVT != MVT.f64)) || !subtarget.HasAnyFMA) && !((scalarVT == MVT.f16) && subtarget.HasFP16) &&
			!((scalarVT == MVT.bf16) && subtarget.HasAVX10_2))
			return default;
		bool InvertIfNegative(ref SDValue v)
		{
			let codeSize = dag.mMF.mSource.HasOptSize;
			let legalOperations = !dci.IsBeforeLegalizeOps;
			let negV = tli.GetCheaperNegatedExpression(v, dag, legalOperations, codeSize);
			if (negV.IsValid)
			{
				v = negV;
				return true;
			}
			// Look through extract_vector_elts. If it comes from an FNEG, create a
			// new extract from the FNEG input.
			if ((v.Opcode == ISD.EXTRACT_VECTOR_ELT) && SDPattern.IsNullConstant(v[1]))
			{
				let vec = v[0];
				let negV = tli.GetCheaperNegatedExpression(vec, dag, legalOperations, codeSize);
				if (negV.IsValid)
				{
					v = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, v, v.Type, negV, v[1]);
					return true;
				}
			}
			// Lookup if there is an inverted version of constant vector V in DAG.
			if (SDPattern.IsBuildVectorOfConstantFPs(v.mNode))
			{
				let negV = GetInvertedVectorForFMA(v, dag);
				if (negV.IsValid)
				{
					v = negV;
					return true;
				}
			}
			return false;
		}
		// Do not convert the passthru input of scalar intrinsics.
		// FIXME: We could allow negations of the lower element only.
		let negA = InvertIfNegative(ref a);
		// Create a dummy use for A so that in the process of negating B or C
		// recursively, it is not deleted.
		let negAHandle = scope HandleSDNode(a);
		let negB = InvertIfNegative(ref b);
		// Similar to A, get a handle on B.
		let negBHandle = scope HandleSDNode(b);
		let negC = InvertIfNegative(ref c);
		if (!negA && !negB && !negC)
			return default;
		int32 newOpcode = NegateFMAOpcode(n.mOpcode, negA != negB, negC, false);
		// Propagate fast-math-flags to new FMA node.
		let flagsInserter = scope SDFlagInserter(dag, flags);
		if (isStrict)
			return dag.GetNode(newOpcode, loc, EVT[?](type, MVT.Other), SDValue[?](n[0], a, b, c));
		else
		{
			if (n.NumOperands == 4)
				return dag.GetNode(newOpcode, loc, type, a, b, c, n[3]);
			return dag.GetNode(newOpcode, loc, type, a, b, c);
		}
	}

	/// Combine FMADDSUB(A, B, FNEG(C)) -> FMSUBADD(A, B, C)
	/// Combine FMSUBADD(A, B, FNEG(C)) -> FMADDSUB(A, B, C)
	static SDValue CombineFMADDSUB(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		let tli = dag.mTLI;
		let codeSize = dag.mMF.mSource.HasOptSize;
		let legalOperations = !dci.IsBeforeLegalizeOps;
		let n2 = n[2];
		let negN2 = tli.GetCheaperNegatedExpression(n2, dag, legalOperations, codeSize);
		if (!negN2.IsValid)
			return default;
		int32 newOpcode = NegateFMAOpcode(n.mOpcode, false, true, false);
		if (n.NumOperands == 4)
			return dag.GetNode(newOpcode, loc, type, n[0], n[1], negN2, n[3]);
		return dag.GetNode(newOpcode, loc, type, n[0], n[1], negN2);
	}

	/// Try to widen the build vector and bitcast it to the type of zext.
	/// This is a special case for the 128-bit vector types. Intention is to remove
	/// the zext and replace it with a bitcast the wider type. While lowering
	/// the bitcast is removed and extra commutation due to zext is avoided.
	/// For example:
	/// zext v4i16 ( v4i8 build_vector (x, y, z, w)) -> bitcast v4i16 ( v8i8
	/// build_vector (x, 0, y, 0, z, w, 0)
	static SDValue WidenBuildVec(SDNode extend, SelectionDAG dag)
	{
		if (extend.mOpcode != ISD.ZERO_EXTEND)
			return default;
		let extendVT = extend.GetType(0);
		let bv = extend[0];
		if ((bv.Opcode != ISD.BUILD_VECTOR) || !bv.HasOneUse)
			return default;
		if (AnyOf(bv.mNode.Operands, scope (op) => op.IsUndef))
		{
			// If the build vector has undef elements, we cannot widen it.
			// The widening would create a vector with more undef elements, which
			// is not valid.
			return default;
		}
		if (!AllOf(bv.mNode.Operands, scope (op) => op.Opcode == ISD.LOAD))
		{
			// If the build vector any element other than \ISD::LOAD, we cannot widen
			// it.
			return default;
		}
		SDLoc loc = bv;
		let type = bv.Type;
		let eltVT = bv[0].Type;
		let numElts = type.Count;
		let tli = dag.mTLI;
		if (tli.GetTypeAction(type) != LegalizeTypeAction.WidenVector)
			return default;
		let widenVT = tli.GetTypeToTransformTo(type);
		let widenNumElts = widenVT.Count;
		let newOps = scope List<SDValue>(bv.mNode.Operands);
		// Fill the new elements with Zero.
		newOps.Resize(newOps.Count + (widenNumElts - numElts), (.)(dag.GetConstant(0, loc, eltVT)));
		// Compute the step to place the elements in the right place and control the
		// iteration.
		int step = widenNumElts / numElts;
		if (widenVT.Is128BitVector)
		{
			if ((step > 1) && (extend.GetType(0).Bits == widenVT.Bits))
			{
				int j = widenNumElts - step;
				for (int i = numElts - 1; i > 0; i--, j -= step)
				{
					let temp = newOps[i];
					newOps[i] = newOps[j];
					newOps[j] = temp;
				}
				// Create new build vector with WidenVT and NewOps
				let newBV = dag.GetBuildVector(widenVT, loc, newOps);
				// Replace the old build vector with the new one. Bitcast the
				// new build vector to the type of the zext.
				let newBVBitcast = dag.GetBitcast(extendVT, newBV);
				dag.ReplaceAllUsesOfValueWith(SDValue(extend, 0), newBVBitcast);
				return newBV;
			}
		}
		return default;
	}

	static SDValue CombineZext(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		SDLoc loc = n;
		let n0 = n[0];
		let type = n.GetType(0);
		// (i32 (aext (i8 (x86isd::setcc_carry)))) -> (i32 (x86isd::setcc_carry))
		// FIXME: Is this needed? We don't seem to have any tests for it.
		if (!dci.IsBeforeLegalizeOps && (n.mOpcode == ISD.ANY_EXTEND) && (n0.Opcode == X86ISD.SETCC_CARRY))
		{
			let setcc = dag.GetNode(X86ISD.SETCC_CARRY, loc, type, n0.mNode[0], n0.mNode[1]);
			let replaceOtherUses = !n0.HasOneUse;
			dci.CombineTo(n, setcc);
			// Replace other uses with a truncate of the widened setcc_carry.
			if (replaceOtherUses)
			{
				let trunc = dag.GetNode(ISD.TRUNCATE, n0, n0.Type, setcc);
				dci.CombineTo(n0.mNode, trunc);
			}
			return SDValue(n, 0);
		}
		let newCMov = CombineToExtendCMOV(n, dag);
		if (newCMov.IsValid)
			return newCMov;
		if (dci.IsBeforeLegalizeOps)
		{
			let v = CombineExtSetcc(n, dag, subtarget);
			if (v.IsValid)
				return v;
		}
		let v = CombineToExtendBoolVectorInReg(n.mOpcode, loc, type, n0, dag, dci, subtarget);
		if (v.IsValid)
			return v;
		if (type.IsVector)
		{
			let r = PromoteMaskArithmetic(SDValue(n, 0), loc, dag, subtarget);
			if (r.IsValid)
				return r;
		}
		let newAdd = PromoteExtBeforeAdd(n, dag, subtarget);
		if (newAdd.IsValid)
			return newAdd;
		let r = CombineOrCmpEqZeroToCtlzSrl(n, dag, dci, subtarget);
		if (r.IsValid)
			return r;
		// TODO: Combine with any target/faux shuffle.
		if ((n0.Opcode == X86ISD.PACKUS) && (n0.Bits == 128) && (type.ScalarBits == n0[0].ScalarBits))
		{
			let n00 = n0[0];
			let n01 = n0[1];
			int numSrcEltBits = n00.ScalarBits;
			let zeroMask = APInt.HighBitsSet(numSrcEltBits, numSrcEltBits / 2);
			if ((n00.IsUndef || dag.MaskedValueIsZero(n00, zeroMask)) && (n01.IsUndef || dag.MaskedValueIsZero(n01, zeroMask)))
				return ConcatSubVectors(n00, n01, dag, loc);
		}
		let v = WidenBuildVec(n, dag);
		if (v.IsValid)
			return v;
		return default;
	}

	/// If we have AVX512, but not BWI and this is a vXi16/vXi8 setcc, just
	/// pre-promote its result type since vXi1 vectors don't get promoted
	/// during type legalization.
	static SDValue TruncateAVX512SetCCNoBWI(EVT type, EVT opVT, SDValue lhs, SDValue rhs, CondCode cc, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		if (subtarget.HasAVX512 && !subtarget.HasBWI && type.IsVector && (type.Scalar == MVT.i1) && ((opVT.Scalar == MVT.i8) || (opVT.Scalar == MVT.i16)))
		{
			let setcc = dag.GetSetCC(loc, opVT, lhs, rhs, cc);
			return dag.GetNode(ISD.TRUNCATE, loc, type, setcc);
		}
		return default;
	}

	/// The pattern (setcc (and (broadcast x), (2^n, 2^{n+1}, ...)), (0, 0, ...),
	/// eq/ne) is generated when using an integer as a mask. Instead of generating a
	/// broadcast + vptest, we can directly move the integer to a mask register.
	static SDValue CombineAVX512SetCCToKMOV(EVT type, SDValue op0, CondCode cc, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		if ((cc != CondCode.SETNE) && (cc != CondCode.SETEQ))
			return default;
		if (!subtarget.HasAVX512)
			return default;
		if (op0.Opcode != ISD.AND)
			return default;
		let broadcast = op0[0];
		if ((broadcast.Opcode != X86ISD.VBROADCAST) && (broadcast.Opcode != X86ISD.VBROADCAST_LOAD))
			return default;
		let load = op0[1];
		let loadVT = load.SimpleType;
		APInt undefElts = default;
		let eltBits = scope List<APInt>();
		if (!GetTargetConstantBitsFromNode(load, loadVT.ScalarBits, ref undefElts, eltBits, true, false) || undefElts[0] || !eltBits[0].IsPowerOf2 ||
			(undefElts.Width > 16))
			return default;
		// Check if the constant pool contains only powers of 2 starting from some
		// 2^N. The table may also contain undefs because of widening of vector
		// operands.
		let n = eltBits[0].LogBase2;
		let len = undefElts.Width;
		for (int i = 1; i != len; ++i)
		{
			if (undefElts[i])
			{
				if (!(undefElts.Extract(len - (i + 1), i + 1).IsAllOnes))
					return default;
				break;
			}
			if ((eltBits[i].Width <= (n + i)) || !eltBits[i].IsOneBitSet(n + i))
				return default;
		}
		let broadcastOpVT = broadcast.SimpleType.Scalar;
		SDValue broadcastOp = default;
		if (broadcast.Opcode != X86ISD.VBROADCAST)
			broadcastOp = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, broadcastOpVT, broadcast, dag.GetVectorIdxConstant(0, loc));
		else
		{
			broadcastOp = broadcast[0];
			if (broadcastOp.Type.IsVector)
				return default;
		}
		var masked = broadcastOp;
		if (n != 0)
		{
			int broadcastOpBitWidth = broadcastOpVT.Bits;
			let numDefinedElts = undefElts.CountTrailingZeros();
			if (numDefinedElts > broadcastOpBitWidth)
				return default;
			let mask = APInt.LowBitsSet(broadcastOpBitWidth, numDefinedElts);
			let shiftedValue = dag.GetNode(ISD.SRL, loc, broadcastOpVT, broadcastOp, dag.GetConstant((uint64)n, loc, broadcastOpVT));
			masked = dag.GetNode(ISD.AND, loc, broadcastOpVT, shiftedValue, dag.GetConstant(mask, loc, broadcastOpVT));
		}
		// We can't extract more than 16 bits using this pattern, because 2^{17} will
		// not fit in an i16 and a vXi32 where X > 16 is more than 512 bits.
		let trunc = dag.GetAnyExtOrTrunc(masked, loc, MVT.i16);
		var bitcast = dag.GetNode(ISD.BITCAST, loc, MVT.v16i1, trunc);
		if (cc == CondCode.SETEQ)
			bitcast = dag.GetNot(loc, bitcast, MVT.v16i1);
		if (type != MVT.v16i1)
			return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, bitcast, dag.GetVectorIdxConstant(0, loc));
		return bitcast;
	}

	static SDValue CombineSetCC(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let cc = ((CondCodeSDNode)n[2].mNode).mCondition;
		let lhs = n[0];
		let rhs = n[1];
		let type = n.GetType(0);
		let opVT = lhs.Type;
		SDLoc loc = n;
		if ((cc == CondCode.SETNE) || (cc == CondCode.SETEQ))
		{
			let v = CombineVectorSizedSetCCEquality(type, lhs, rhs, cc, loc, dag, subtarget);
			if (v.IsValid)
				return v;
		}
		if (type == MVT.i1)
		{
			int x86cc = 0;
			let v = MatchVectorAllEqualTest(lhs, rhs, cc, loc, subtarget, dag, ref x86cc);
			if (v.IsValid)
				return dag.GetNode(ISD.TRUNCATE, loc, type, GetSetCC(x86cc, v, loc, dag));
		}
		if ((cc == CondCode.SETNE) || (cc == CondCode.SETEQ))
		{
			if (opVT.IsScalarInteger)
			{
				// cmpeq(or(X,Y),X) --> cmpeq(and(~X,Y),0)
				// cmpne(or(X,Y),X) --> cmpne(and(~X,Y),0)
				SDValue MatchOrCmpEq(SDValue n0, SDValue n1)
				{
					if ((n0.Opcode == ISD.OR) && n0.mNode.HasOneUse)
					{
						if (n0[0] == n1)
							return dag.GetNode(ISD.AND, loc, opVT, dag.GetNot(loc, n1, opVT), n0[1]);
						if (n0[1] == n1)
							return dag.GetNode(ISD.AND, loc, opVT, dag.GetNot(loc, n1, opVT), n0[0]);
					}
					return default;
				}
				let andN = MatchOrCmpEq(lhs, rhs);
				if (andN.IsValid)
					return dag.GetSetCC(loc, type, andN, dag.GetConstant(0, loc, opVT), cc);
				let andN = MatchOrCmpEq(rhs, lhs);
				if (andN.IsValid)
					return dag.GetSetCC(loc, type, andN, dag.GetConstant(0, loc, opVT), cc);
				// cmpeq(and(X,Y),Y) --> cmpeq(and(~X,Y),0)
				// cmpne(and(X,Y),Y) --> cmpne(and(~X,Y),0)
				SDValue MatchAndCmpEq(SDValue n0, SDValue n1)
				{
					if ((n0.Opcode == ISD.AND) && n0.mNode.HasOneUse)
					{
						if (n0[0] == n1)
							return dag.GetNode(ISD.AND, loc, opVT, n1, dag.GetNot(loc, n0[1], opVT));
						if (n0[1] == n1)
							return dag.GetNode(ISD.AND, loc, opVT, n1, dag.GetNot(loc, n0[0], opVT));
					}
					return default;
				}
				let andN = MatchAndCmpEq(lhs, rhs);
				if (andN.IsValid)
					return dag.GetSetCC(loc, type, andN, dag.GetConstant(0, loc, opVT), cc);
				let andN = MatchAndCmpEq(rhs, lhs);
				if (andN.IsValid)
					return dag.GetSetCC(loc, type, andN, dag.GetConstant(0, loc, opVT), cc);
				// If we're performing a bit test on a larger than legal type, attempt
				// to (aligned) shift down the value to the bottom 32-bits and then
				// perform the bittest on the i32 value.
				// ICMP_ZERO(AND(X,SHL(1,IDX)))
				// --> ICMP_ZERO(AND(TRUNC(SRL(X,AND(IDX,-32))),SHL(1,AND(IDX,31))))
				if (SDPattern.IsNullConstant(rhs) && (opVT.ScalarBits > (subtarget.Is64Bit ? 64 : 32)))
				{
					SDValue x = default;
					SDValue shAmt = default;
					if (SDMatch(lhs, m_OneUse(m_And(m_Value(ref x), m_Shl(m_One(), m_Value(ref shAmt))))))
					{
						// Only attempt this if the shift amount is known to be in bounds.
						let knownAmt = dag.ComputeKnownBits(shAmt);
						if (knownAmt.MaxValue.ULt((uint64)opVT.ScalarBits))
						{
							let amtVT = shAmt.Type;
							let alignAmt = dag.GetNode(ISD.AND, loc, amtVT, shAmt, dag.GetSignedConstant(-32, loc, amtVT));
							let moduloAmt = dag.GetNode(ISD.AND, loc, amtVT, shAmt, dag.GetConstant(31, loc, amtVT));
							let mask = dag.GetNode(ISD.SHL, loc, MVT.i32, dag.GetConstant(1, loc, MVT.i32), dag.GetZExtOrTrunc(moduloAmt, loc, MVT.i8));
							x = dag.GetNode(ISD.SRL, loc, opVT, x, alignAmt);
							x = dag.GetNode(ISD.TRUNCATE, loc, MVT.i32, x);
							x = dag.GetNode(ISD.AND, loc, MVT.i32, x, mask);
							return dag.GetSetCC(loc, type, x, dag.GetConstant(0, loc, MVT.i32), cc);
						}
					}
				}
				// cmpeq(trunc(x),C) --> cmpeq(x,C)
				// cmpne(trunc(x),C) --> cmpne(x,C)
				// iff x upper bits are zero.
				if ((lhs.Opcode == ISD.TRUNCATE) && (lhs[0].ScalarBits >= 32) && (rhs.mNode is ConstantSDNode) && !dci.IsBeforeLegalize)
				{
					let srcVT = lhs[0].Type;
					let upperBits = APInt.BitsSetFrom(srcVT.ScalarBits, opVT.ScalarBits);
					let tli = dag.mTLI;
					if (dag.MaskedValueIsZero(lhs[0], upperBits) && tli.IsTypeLegal(lhs[0].Type))
						return dag.GetSetCC(loc, type, lhs[0], dag.GetZExtOrTrunc(rhs, loc, srcVT), cc);
				}
				// With C as a power of 2 and C != 0 and C != INT_MIN:
				//    icmp eq Abs(X) C ->
				//        (icmp eq A, C) | (icmp eq A, -C)
				//    icmp ne Abs(X) C ->
				//        (icmp ne A, C) & (icmp ne A, -C)
				// Both of these patterns can be better optimized in
				// DAGCombiner::foldAndOrOfSETCC. Note this only applies for scalar
				// integers which is checked above.
				if ((lhs.Opcode == ISD.ABS) && lhs.HasOneUse)
				{
					if (let c = rhs.mNode as ConstantSDNode)
					{
						let cInt = c.APIntValue;
						// We can better optimize this case in DAGCombiner::foldAndOrOfSETCC.
						if (cInt.IsPowerOf2 && !cInt.IsSignedMin)
						{
							let baseOp = lhs[0];
							let setcc0 = dag.GetSetCC(loc, type, baseOp, rhs, cc);
							let setcc1 = dag.GetSetCC(loc, type, baseOp, dag.GetConstant(-cInt, loc, opVT), cc);
							return dag.GetNode((cc == CondCode.SETEQ) ? ISD.OR : ISD.AND, loc, type, setcc0, setcc1);
						}
					}
				}
			}
		}
		if (type.IsVector && (type.Scalar == MVT.i1) && ((cc == CondCode.SETNE) || (cc == CondCode.SETEQ) || cc.IsSignedInt))
		{
			// Using temporaries to avoid messing up operand ordering for later
			// transformations if this doesn't work.
			var op0 = lhs;
			var op1 = rhs;
			var tmpCC = cc;
			// Put build_vector on the right.
			if (op0.Opcode == ISD.BUILD_VECTOR)
			{
				Swap!(ref op0, ref op1);
				tmpCC = tmpCC.Swapped;
			}
			let isSEXT0 = (op0.Opcode == ISD.SIGN_EXTEND) && (op0[0].Type.Scalar == MVT.i1);
			let isVZero1 = SDPattern.IsBuildVectorAllZeros(op1.mNode);
			if (isSEXT0 && isVZero1)
			{
				if (tmpCC == CondCode.SETGT)
					return dag.GetConstant(0, loc, type);
				if (tmpCC == CondCode.SETLE)
					return dag.GetConstant(1, loc, type);
				if ((tmpCC == CondCode.SETEQ) || (tmpCC == CondCode.SETGE))
					return dag.GetNot(loc, op0[0], type);
				return op0[0];
			}
			if (isVZero1)
			{
				let v = CombineAVX512SetCCToKMOV(type, op0, tmpCC, loc, dag, subtarget);
				if (v.IsValid)
					return v;
			}
		}
		// Try and make unsigned vector comparison signed. On pre AVX512 targets there
		// only are unsigned comparisons (`PCMPGT`) and on AVX512 its often better to
		// use `PCMPGT` if the result is mean to stay in a vector (and if its going to
		// a mask, there are signed AVX512 comparisons).
		if (type.IsVector && opVT.IsVector && opVT.IsInteger)
		{
			var canMakeSigned = false;
			if (cc.IsUnsignedInt)
			{
				let cmpKnown = dag.ComputeKnownBits(lhs).IntersectWith(dag.ComputeKnownBits(rhs));
				// If we know LHS/RHS share the same sign bit at each element we can
				// make this signed.
				// NOTE: `computeKnownBits` on a vector type aggregates common bits
				// across all lanes. So a pattern where the sign varies from lane to
				// lane, but at each lane Sign(LHS) is known to equal Sign(RHS), will be
				// missed. We could get around this by demanding each lane
				// independently, but this isn't the most important optimization and
				// that may eat into compile time.
				canMakeSigned = cmpKnown.mZero.IsNegative || cmpKnown.mOne.IsNegative;
			}
			if (canMakeSigned || cc.IsSignedInt)
			{
				var lhsOut = lhs;
				var rhsOut = rhs;
				var newCC = cc;
				switch (cc)
				{
				case CondCode.SETGE, CondCode.SETUGE:
					let newLHS = IncDecVectorConstant(lhs, dag, true, true);
					if (newLHS.IsValid)
						lhsOut = newLHS;
					else
					{
						let newRHS = IncDecVectorConstant(rhs, dag, false, true);
						if (newRHS.IsValid)
							rhsOut = newRHS;
						else
							break;
					}
					fallthrough;
				case CondCode.SETUGT:
					newCC = CondCode.SETGT;
				case CondCode.SETLE, CondCode.SETULE:
					let newLHS = IncDecVectorConstant(lhs, dag, false, true);
					if (newLHS.IsValid)
						lhsOut = newLHS;
					else
					{
						let newRHS = IncDecVectorConstant(rhs, dag, true, true);
						if (newRHS.IsValid)
							rhsOut = newRHS;
						else
							break;
					}
					fallthrough;
				case CondCode.SETULT:
					newCC = CondCode.SETLT;
				default:
					break;
				}
				if (newCC != cc)
				{
					let r = TruncateAVX512SetCCNoBWI(type, opVT, lhsOut, rhsOut, newCC, loc, dag, subtarget);
					if (r.IsValid)
						return r;
					return dag.GetSetCC(loc, type, lhsOut, rhsOut, newCC);
				}
			}
		}
		let r = TruncateAVX512SetCCNoBWI(type, opVT, lhs, rhs, cc, loc, dag, subtarget);
		if (r.IsValid)
			return r;
		// In the middle end transforms:
		//    `(or (icmp eq X, C), (icmp eq X, C+1))`
		//        -> `(icmp ult (add x, -C), 2)`
		// Likewise inverted cases with `ugt`.
		// Since x86, pre avx512, doesn't have unsigned vector compares, this results
		// in worse codegen. So, undo the middle-end transform and go back to `(or
		// (icmp eq), (icmp eq))` form.
		// Also skip AVX1 with ymm vectors, as the umin approach combines better than
		// the xmm approach.
		// NB: We don't handle the similiar simplication of `(and (icmp ne), (icmp
		// ne))` as it doesn't end up instruction positive.
		// TODO: We might want to do this for avx512 as well if we `sext` the result.
		if (type.IsVector && opVT.IsVector && opVT.IsInteger && cc.IsUnsignedInt && (lhs.Opcode == ISD.ADD) && !subtarget.HasAVX512 &&
			((opVT.Bits <= 128) || !subtarget.HasAVX || subtarget.HasAVX2) && lhs.HasOneUse)
		{
			APInt cmpC = default;
			let addC = lhs[1];
			if (SDPattern.IsConstantSplatVector(rhs.mNode, out cmpC) && dag.IsConstantIntBuildVectorOrConstantInt(addC))
			{
				// See which form we have depending on the constant/condition.
				SDValue c0 = default;
				SDValue c1 = default;
				// If we had `(add x, -1)` and can lower with `umin`, don't transform as
				// we will end up generating an additional constant. Keeping in the
				// current form has a slight latency cost, but it probably worth saving a
				// constant.
				if (SDPattern.IsConstantSplatVectorAllOnes(addC.mNode) && dag.mTLI.IsOperationLegal(ISD.UMIN, opVT))
				{
					// Pass
				}
				else if (((cc == CondCode.SETULT) && (cmpC == 2)) || ((cc == CondCode.SETULE) && (cmpC == 1)))
				{
					// These will constant fold.
					c0 = dag.GetNegative(addC, loc, opVT);
					c1 = dag.GetNode(ISD.SUB, loc, opVT, c0, dag.GetAllOnesConstant(loc, opVT));
				}
				else if (((cc == CondCode.SETUGT) && (-cmpC == 3)) || ((cc == CondCode.SETUGE) && (-cmpC == 2)))
				{
					// These will constant fold.
					c0 = dag.GetNot(loc, addC, opVT);
					c1 = dag.GetNode(ISD.ADD, loc, opVT, c0, dag.GetAllOnesConstant(loc, opVT));
				}
				if (c0.IsValid && c1.IsValid)
				{
					let newLHS = dag.GetSetCC(loc, type, lhs[0], c0, CondCode.SETEQ);
					let newRHS = dag.GetSetCC(loc, type, lhs[0], c1, CondCode.SETEQ);
					return dag.GetNode(ISD.OR, loc, type, newLHS, newRHS);
				}
			}
		}
		// For an SSE1-only target, lower a comparison of v4f32 to X86ISD::CMPP early
		// to avoid scalarization via legalization because v4i32 is not a legal type.
		if (subtarget.HasSSE1 && !subtarget.HasSSE2 && (type == MVT.v4i32) && (lhs.Type == MVT.v4f32))
			return LowerVSETCC(SDValue(n, 0), subtarget, dag);
		// X pred 0.0 --> X pred -X
		// If the negation of X already exists, use it in the comparison. This removes
		// the need to materialize 0.0 and allows matching to SSE's MIN/MAX
		// instructions in patterns with a 'select' node.
		if (IsNullFPScalarOrVectorConst(rhs))
		{
			let fNegVT = dag.GetVTList(opVT);
			let fNeg = dag.GetNodeIfExists(ISD.FNEG, fNegVT, SDValue[?](lhs));
			if (fNeg != null)
				return dag.GetSetCC(loc, type, lhs, SDValue(fNeg, 0), cc);
		}
		return default;
	}

	static SDValue CombineMOVMSK(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let src = n[0];
		let srcVT = src.SimpleType;
		let type = n.GetSimpleType(0);
		int numBits = type.ScalarBits;
		let numElts = srcVT.Count;
		int numBitsPerElt = srcVT.ScalarBits;
		// Perform constant folding.
		APInt undefElts = default;
		let eltBits = scope List<APInt>();
		if (GetTargetConstantBitsFromNode(src, numBitsPerElt, ref undefElts, eltBits, true, true))
		{
			var imm = APInt(32, 0);
			for (int idx = 0; idx != numElts; ++idx)
			{
				if (!undefElts[idx] && eltBits[idx].IsNegative)
					imm.SetBit(idx);
			}
			return dag.GetConstant(imm, n, type);
		}
		// Look through int->fp bitcasts that don't change the element width.
		int eltWidth = srcVT.ScalarBits;
		if (subtarget.HasSSE2 && (src.Opcode == ISD.BITCAST) && (src[0].ScalarBits == eltWidth))
			return dag.GetNode(X86ISD.MOVMSK, n, type, src[0]);
		// Fold movmsk(not(x)) -> not(movmsk(x)) to improve folding of movmsk results
		// with scalar comparisons.
		var notSrc = IsNOT(src, dag);
		if (notSrc.IsValid)
		{
			SDLoc loc = n;
			let notMask = APInt.LowBitsSet(numBits, numElts);
			notSrc = dag.GetBitcast(srcVT, notSrc);
			return dag.GetNode(ISD.XOR, loc, type, dag.GetNode(X86ISD.MOVMSK, loc, type, notSrc), dag.GetConstant(notMask, loc, type));
		}
		// Fold movmsk(icmp_sgt(x,-1)) -> not(movmsk(x)) to improve folding of movmsk
		// results with scalar comparisons.
		if ((src.Opcode == X86ISD.PCMPGT) && SDPattern.IsBuildVectorAllOnes(src[1].mNode))
		{
			SDLoc loc = n;
			let notMask = APInt.LowBitsSet(numBits, numElts);
			return dag.GetNode(ISD.XOR, loc, type, dag.GetNode(X86ISD.MOVMSK, loc, type, src[0]), dag.GetConstant(notMask, loc, type));
		}
		// Fold movmsk(icmp_eq(and(x,c1),c1)) -> movmsk(shl(x,c2))
		// Fold movmsk(icmp_eq(and(x,c1),0)) -> movmsk(not(shl(x,c2)))
		// iff pow2splat(c1).
		// Use KnownBits to determine if only a single bit is non-zero
		// in each element (pow2 or zero), and shift that bit to the msb.
		if (src.Opcode == X86ISD.PCMPEQ)
		{
			let knownLHS = dag.ComputeKnownBits(src[0]);
			let knownRHS = dag.ComputeKnownBits(src[1]);
			let shiftAmt = knownLHS.CountMinLeadingZeros;
			if ((knownLHS.CountMaxPopulation == 1) && (knownRHS.IsZero || ((knownRHS.CountMaxPopulation == 1) && (shiftAmt == knownRHS.CountMinLeadingZeros))))
			{
				SDLoc loc = n;
				var shiftVT = srcVT;
				var shiftLHS = src[0];
				var shiftRHS = src[1];
				if (shiftVT.Scalar == MVT.i8)
				{
					// vXi8 shifts - we only care about the signbit so can use PSLLW.
					shiftVT = MVT.Vector(MVT.i16, numElts / 2);
					shiftLHS = dag.GetBitcast(shiftVT, shiftLHS);
					shiftRHS = dag.GetBitcast(shiftVT, shiftRHS);
				}
				shiftLHS = GetTargetVShiftByConstNode(X86ISD.VSHLI, loc, shiftVT, shiftLHS, (uint64)shiftAmt, dag);
				shiftRHS = GetTargetVShiftByConstNode(X86ISD.VSHLI, loc, shiftVT, shiftRHS, (uint64)shiftAmt, dag);
				shiftLHS = dag.GetBitcast(srcVT, shiftLHS);
				shiftRHS = dag.GetBitcast(srcVT, shiftRHS);
				let res = dag.GetNode(ISD.XOR, loc, srcVT, shiftLHS, shiftRHS);
				return dag.GetNode(X86ISD.MOVMSK, loc, type, dag.GetNot(loc, res, srcVT));
			}
		}
		// Fold movmsk(logic(X,C)) -> logic(movmsk(X),C)
		if (n.IsOnlyUserOf(src.mNode))
		{
			let srcBC = SDPattern.PeekThroughOneUseBitcasts(src);
			if (ISD.IsBitwiseLogicOp(srcBC.Opcode))
			{
				APInt undefElts = default;
				let eltBits = scope List<APInt>();
				if (GetTargetConstantBitsFromNode(srcBC[1], numBitsPerElt, ref undefElts, eltBits))
				{
					var mask = APInt.Zero(numBits);
					for (int idx = 0; idx != numElts; ++idx)
					{
						if (!undefElts[idx] && eltBits[idx].IsNegative)
							mask.SetBit(idx);
					}
					SDLoc loc = n;
					let newSrc = dag.GetBitcast(srcVT, srcBC[0]);
					let newMovMsk = dag.GetNode(X86ISD.MOVMSK, loc, type, newSrc);
					return dag.GetNode(srcBC.Opcode, loc, type, newMovMsk, dag.GetConstant(mask, loc, type));
				}
			}
		}
		// Simplify the inputs.
		let tli = dag.mTLI;
		let demandedMask = APInt.AllOnes(numBits);
		if (tli.SimplifyDemandedBits(SDValue(n, 0), demandedMask, dci))
			return SDValue(n, 0);
		return default;
	}

	static SDValue CombineTESTP(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let type = n.GetSimpleType(0);
		int numBits = type.ScalarBits;
		// Simplify the inputs.
		let tli = dag.mTLI;
		let demandedMask = APInt.AllOnes(numBits);
		if (tli.SimplifyDemandedBits(SDValue(n, 0), demandedMask, dci))
			return SDValue(n, 0);
		return default;
	}

	static SDValue CombineX86GatherScatter(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		let memOp = (MemIntrinsicSDNode)n;
		let mask = memOp[2];
		// With vector masks we only demand the upper bit of the mask.
		if (mask.ScalarBits != 1)
		{
			let tli = dag.mTLI;
			let demandedMask = APInt.SignedMin(mask.ScalarBits);
			if (tli.SimplifyDemandedBits(mask, demandedMask, dci))
			{
				if (n.mOpcode != ISD.DELETED_NODE)
					dci.AddToWorklist(n);
				return SDValue(n, 0);
			}
		}
		return default;
	}

	static SDValue RebuildGatherScatter(MaskedGatherScatterSDNode gorS, SDValue index, SDValue baseValue, SDValue scale, SelectionDAG dag)
	{
		SDLoc loc = gorS;
		if (let gather = gorS as MaskedGatherSDNode)
		{
			SDValue[?] ops = .(gather.Chain, gather.PassThru, gather.Mask, baseValue, index, scale);
			return dag.GetMaskedGather(gather.mTypes, gather.mMemoryVT, loc, ops, gather.mMMO, gather.IndexType, gather.ExtensionType);
		}
		let scatter = (MaskedScatterSDNode)gorS;
		SDValue[?] ops = .(scatter.Chain, scatter.Val, scatter.Mask, baseValue, index, scale);
		return dag.GetMaskedScatter(scatter.mTypes, scatter.mMemoryVT, loc, ops, scatter.mMMO, scatter.IndexType, scatter.IsTruncatingStore);
	}

	static SDValue CombineGatherScatter(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		SDLoc loc = n;
		let gorS = (MaskedGatherScatterSDNode)n;
		var index = gorS.Index;
		let baseValue = gorS.BasePtr;
		let scale = gorS.Scale;
		var indexVT = index.Type;
		let indexSVT = indexVT.Scalar;
		int indexWidth = index.ScalarBits;
		let tli = dag.mTLI;
		let ptrVT = tli.GetPointerTy(dag.mDataLayout);
		if (dci.IsBeforeLegalize)
		{
			// Attempt to move shifted index into the address scale, allows further
			// index truncation below.
			if ((index.Opcode == ISD.SHL) && (indexSVT == ptrVT) && (scale.mNode is ConstantSDNode))
			{
				int scaleAmt = (int)scale.mNode.AsZExtValue;
				let log2ScaleAmt = MathExtras.Log2((uint32)scaleAmt);
				int maskBits = indexWidth - log2ScaleAmt;
				let demandedBits = APInt.LowBitsSet(indexWidth, maskBits);
				if (tli.SimplifyDemandedBits(index, demandedBits, dci))
				{
					if (n.mOpcode != ISD.DELETED_NODE)
						dci.AddToWorklist(n);
					return SDValue(n, 0);
				}
				let minShAmt = dag.GetValidMinimumShiftAmount(index);
				if (minShAmt.HasValue)
				{
					if ((minShAmt.Value >= 1) && (log2ScaleAmt < 3) && (dag.ComputeNumSignBits(index[0]) > 1))
					{
						let shAmt = index[1];
						let newShAmt = dag.GetNode(ISD.SUB, loc, shAmt.Type, shAmt, dag.GetConstant(1, loc, shAmt.Type));
						let newIndex = dag.GetNode(ISD.SHL, loc, index.Type, index[0], newShAmt);
						let newScale = dag.GetConstant((uint64)(scaleAmt * 2), loc, scale.Type);
						return RebuildGatherScatter(gorS, newIndex, baseValue, newScale, dag);
					}
				}
			}
			// Shrink indices if they are larger than 32-bits.
			// Only do this before legalize types since v2i64 could become v2i32.
			// FIXME: We could check that the type is legal if we're after legalize
			// types, but then we would need to construct test cases where that happens.
			if ((indexWidth > 32) && (dag.ComputeNumSignBits(index) > (indexWidth - 32)))
			{
				let newVT = indexVT.ChangeVectorElementType(MVT.i32);
				// FIXME: We could support more than just constant fold, but we need to
				// careful with costing. A truncate that can be optimized out would be
				// fine. Otherwise we might only want to create a truncate if it avoids
				// a split.
				let truncIndex = dag.FoldConstantArithmetic(ISD.TRUNCATE, loc, newVT, SDValue[?](index));
				if (truncIndex.IsValid)
					return RebuildGatherScatter(gorS, truncIndex, baseValue, scale, dag);
				// Shrink any sign/zero extends from 32 or smaller to larger than 32 if
				// there are sufficient sign bits. Only do this before legalize types to
				// avoid creating illegal types in truncate.
				if (((index.Opcode == ISD.SIGN_EXTEND) || (index.Opcode == ISD.ZERO_EXTEND)) && (index[0].ScalarBits <= 32))
				{
					index = dag.GetNode(ISD.TRUNCATE, loc, newVT, index);
					return RebuildGatherScatter(gorS, index, baseValue, scale, dag);
				}
				// Shrink if we remove an illegal type.
				if (!tli.IsTypeLegal(index.Type) && tli.IsTypeLegal(newVT))
				{
					index = dag.GetNode(ISD.TRUNCATE, loc, newVT, index);
					return RebuildGatherScatter(gorS, index, baseValue, scale, dag);
				}
			}
		}
		// Try to move splat adders from the index operand to the base
		// pointer operand. Taking care to multiply by the scale. We can only do
		// this when index element type is the same as the pointer type.
		// Otherwise we need to be sure the math doesn't wrap before the scale.
		if ((index.Opcode == ISD.ADD) && (indexSVT == ptrVT) && (scale.mNode is ConstantSDNode))
		{
			let scaleAmt = scale.mNode.AsZExtValue;
			for (int i = 0; i != 2; ++i)
			{
				if (let bv = index[i].mNode as BuildVectorSDNode)
				{
					let undefElts = scope List<bool>();
					var splat = bv.GetSplatValue(undefElts);
					if (splat.IsValid)
					{
						if (!undefElts.Contains(true))
						{
							// If the splat value is constant we can add the scaled splat value
							// to the existing base.
							if (let c = splat.mNode as ConstantSDNode)
							{
								let adder = c.APIntValue * APInt(c.APIntValue.Width, (uint64)scaleAmt);
								let newBase = dag.GetNode(ISD.ADD, loc, ptrVT, baseValue, dag.GetConstant(adder, loc, ptrVT));
								let newIndex = index[1 - i];
								return RebuildGatherScatter(gorS, newIndex, newBase, scale, dag);
							}
							// For non-constant cases, limit this to non-scaled cases.
							if (scaleAmt == 1)
							{
								let newBase = dag.GetNode(ISD.ADD, loc, ptrVT, baseValue, splat);
								let newIndex = index[1 - i];
								return RebuildGatherScatter(gorS, newIndex, newBase, scale, dag);
							}
						}
					}
					// It's also possible base is just a constant. In that case, just
					// replace it with 0 and move the displacement into the index.
					if ((scaleAmt == 1) && bv.IsConstant && (baseValue.mNode is ConstantSDNode))
					{
						var splat = dag.GetSplatBuildVector(indexVT, loc, baseValue);
						// Combine the constant build_vector and the constant base.
						splat = dag.GetNode(ISD.ADD, loc, indexVT, index[i], splat);
						// Add to the other half of the original Index add.
						let newIndex = dag.GetNode(ISD.ADD, loc, indexVT, index[1 - i], splat);
						let newBase = dag.GetConstant(0, loc, ptrVT);
						return RebuildGatherScatter(gorS, newIndex, newBase, scale, dag);
					}
				}
			}
		}
		if (dci.IsBeforeLegalizeOps)
		{
			// Make sure the index is either i32 or i64
			if ((indexWidth != 32) && (indexWidth != 64))
			{
				let eltVT = (indexWidth > 32) ? MVT.i64 : MVT.i32;
				indexVT = indexVT.ChangeVectorElementType(eltVT);
				index = dag.GetSExtOrTrunc(index, loc, indexVT);
				return RebuildGatherScatter(gorS, index, baseValue, scale, dag);
			}
		}
		// With vector masks we only demand the upper bit of the mask.
		let mask = gorS.Mask;
		if (mask.ScalarBits != 1)
		{
			let demandedMask = APInt.SignedMin(mask.ScalarBits);
			if (tli.SimplifyDemandedBits(mask, demandedMask, dci))
			{
				if (n.mOpcode != ISD.DELETED_NODE)
					dci.AddToWorklist(n);
				return SDValue(n, 0);
			}
		}
		return default;
	}

	/// Optimize  RES = X86ISD::SETCC CONDCODE, EFLAG_INPUT
	static SDValue CombineX86SetCC(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		SDLoc loc = n;
		var cc = (int)n.GetConstantOperand(0);
		let eflags = n[1];
		// Try to simplify the EFLAGS and condition code operands.
		let flags = CombineSetCCEFLAGS(eflags, ref cc, dag, subtarget);
		if (flags.IsValid)
			return GetSetCC(cc, flags, loc, dag);
		return default;
	}

	/// Optimize branch condition evaluation.
	static SDValue CombineBrCond(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		SDLoc loc = n;
		let eflags = n[3];
		var cc = (int)n.GetConstantOperand(2);
		// Try to simplify the EFLAGS and condition code operands.
		// Make sure to not keep references to operands, as combineSetCCEFLAGS can
		// RAUW them under us.
		let flags = CombineSetCCEFLAGS(eflags, ref cc, dag, subtarget);
		if (flags.IsValid)
		{
			let cond = dag.GetTargetConstant((uint64)cc, loc, MVT.i8);
			return dag.GetNode(X86ISD.BRCOND, loc, n.mTypes, n[0], n[1], cond, flags);
		}
		return default;
	}

	/// TODO: Could we move this to DAGCombine?
	static SDValue CombineVectorCompareAndMaskUnaryOp(SDNode n, SelectionDAG dag)
	{
		// Take advantage of vector comparisons (etc.) producing 0 or -1 in each lane
		// to optimize away operation when it's from a constant.
		// The general transformation is:
		//    UNARYOP(AND(VECTOR_CMP(x,y), constant)) -->
		//       AND(VECTOR_CMP(x,y), constant2)
		//    constant2 = UNARYOP(constant)
		// Early exit if this isn't a vector operation, the operand of the
		// unary operation isn't a bitwise AND, or if the sizes of the operations
		// aren't the same.
		let type = n.GetType(0);
		let isStrict = n.IsStrictFPOpcode;
		int numEltBits = type.ScalarBits;
		let op0 = n[isStrict ? 1 : 0];
		if (!type.IsVector || (op0.Opcode != ISD.AND) || (dag.ComputeNumSignBits(op0[0]) != numEltBits) || (type.Bits != op0.Bits))
			return default;
		// Now check that the other operand of the AND is a constant. We could
		// make the transformation for non-constant splats as well, but it's unclear
		// that would be a benefit as it would not eliminate any operations, just
		// perform one more step in scalar code before moving to the vector unit.
		if (let bv = op0[1].mNode as BuildVectorSDNode)
		{
			// Bail out if the vector isn't a constant.
			if (!bv.IsConstant)
				return default;
			// Everything checks out. Build up the new and improved node.
			SDLoc loc = n;
			let intVT = bv.GetType(0);
			// Create a new constant of the appropriate type for the transformed
			// DAG.
			SDValue sourceConst = default;
			if (isStrict)
				sourceConst = dag.GetNode(n.mOpcode, loc, EVT[?](type, MVT.Other), SDValue[?](n[0], SDValue(bv, 0)));
			else
				sourceConst = dag.GetNode(n.mOpcode, loc, type, SDValue(bv, 0));
			// The AND node needs bitcasts to/from an integer vector type around it.
			let maskConst = dag.GetBitcast(intVT, sourceConst);
			let newAnd = dag.GetNode(ISD.AND, loc, intVT, op0.mNode[0], maskConst);
			let res = dag.GetBitcast(type, newAnd);
			if (isStrict)
				return dag.GetMergeValues(SDValue[?](res, sourceConst.GetValue(1)), loc);
			return res;
		}
		return default;
	}

	/// If we are converting a value to floating-point, try to replace scalar
	/// truncate of an extracted vector element with a bitcast. This tries to keep
	/// the sequence on XMM registers rather than moving between vector and GPRs.
	static SDValue CombineToFPTruncExtElt(SDNode n, SelectionDAG dag)
	{
		// TODO: This is currently only used by combineSIntToFP, but it is generalized
		//       to allow being called by any similar cast opcode.
		// TODO: Consider merging this into lowering: vectorizeExtractedCast().
		let trunc = n[0];
		if (!trunc.HasOneUse || (trunc.Opcode != ISD.TRUNCATE))
			return default;
		let extElt = trunc[0];
		if (!extElt.HasOneUse || (extElt.Opcode != ISD.EXTRACT_VECTOR_ELT) || !SDPattern.IsNullConstant(extElt[1]))
			return default;
		let truncVT = trunc.Type;
		let srcVT = extElt.Type;
		int destWidth = truncVT.Bits;
		int srcWidth = srcVT.Bits;
		if ((srcWidth % destWidth) != 0)
			return default;
		// inttofp (trunc (extelt X, 0)) --> inttofp (extelt (bitcast X), 0)
		let srcVecVT = extElt[0].Type;
		int vecWidth = srcVecVT.Bits;
		int numElts = vecWidth / destWidth;
		let bitcastVT = EVT.Vector(truncVT, numElts);
		let bitcastVec = dag.GetBitcast(bitcastVT, extElt[0]);
		SDLoc loc = n;
		let newExtElt = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, truncVT, bitcastVec, extElt[1]);
		return dag.GetNode(n.mOpcode, loc, n.GetType(0), newExtElt);
	}

	static SDValue CombineUIntToFP(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let isStrict = n.IsStrictFPOpcode;
		let op0 = n[isStrict ? 1 : 0];
		let type = n.GetType(0);
		let inVT = op0.Type;
		// Using i16 as an intermediate type is a bad idea, unless we have HW support
		// for it. Therefore for type sizes equal or smaller than 32 just go with i32.
		// if hasFP16 support:
		//   UINT_TO_FP(vXi1~15)  -> SINT_TO_FP(ZEXT(vXi1~15  to vXi16))
		//   UINT_TO_FP(vXi17~31) -> SINT_TO_FP(ZEXT(vXi17~31 to vXi32))
		// else
		//   UINT_TO_FP(vXi1~31) -> SINT_TO_FP(ZEXT(vXi1~31 to vXi32))
		// UINT_TO_FP(vXi33~63) -> SINT_TO_FP(ZEXT(vXi33~63 to vXi64))
		if (inVT.IsVector && (type.Scalar == MVT.f16))
		{
			int scalarSize = inVT.ScalarBits;
			if (((scalarSize == 16) && subtarget.HasFP16) || (scalarSize == 32) || (scalarSize >= 64))
				return default;
			SDLoc loc = n;
			let dstVT = EVT.Vector(((subtarget.HasFP16 && (scalarSize < 16)) ? MVT.i16 : ((scalarSize < 32) ? MVT.i32 : MVT.i64)), inVT.Count);
			let p = dag.GetNode(ISD.ZERO_EXTEND, loc, dstVT, op0);
			if (isStrict)
				return dag.GetNode(ISD.STRICT_SINT_TO_FP, loc, EVT[?](type, MVT.Other), SDValue[?](n[0], p));
			return dag.GetNode(ISD.SINT_TO_FP, loc, type, p);
		}
		// UINT_TO_FP(vXi1) -> SINT_TO_FP(ZEXT(vXi1 to vXi32))
		// UINT_TO_FP(vXi8) -> SINT_TO_FP(ZEXT(vXi8 to vXi32))
		// UINT_TO_FP(vXi16) -> SINT_TO_FP(ZEXT(vXi16 to vXi32))
		if (inVT.IsVector && (inVT.ScalarBits < 32) && (type.Scalar != MVT.f16))
		{
			SDLoc loc = n;
			let dstVT = inVT.ChangeVectorElementType(MVT.i32);
			let p = dag.GetNode(ISD.ZERO_EXTEND, loc, dstVT, op0);
			// UINT_TO_FP isn't legal without AVX512 so use SINT_TO_FP.
			if (isStrict)
				return dag.GetNode(ISD.STRICT_SINT_TO_FP, loc, EVT[?](type, MVT.Other), SDValue[?](n[0], p));
			return dag.GetNode(ISD.SINT_TO_FP, loc, type, p);
		}
		// Since UINT_TO_FP is legal (it's marked custom), dag combiner won't
		// optimize it to a SINT_TO_FP when the sign bit is known zero. Perform
		// the optimization here.
		let flags = n.mFlags;
		if (flags.Has(.NonNeg) || dag.SignBitIsZero(op0))
		{
			if (isStrict)
				return dag.GetNode(ISD.STRICT_SINT_TO_FP, n, EVT[?](type, MVT.Other), SDValue[?](n[0], op0));
			return dag.GetNode(ISD.SINT_TO_FP, n, type, op0);
		}
		return default;
	}

	static SDValue CombineSIntToFP(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		// First try to optimize away the conversion entirely when it's
		// conditionally from a constant. Vectors only.
		let isStrict = n.IsStrictFPOpcode;
		let res = CombineVectorCompareAndMaskUnaryOp(n, dag);
		if (res.IsValid)
			return res;
		// Now move on to more general possibilities.
		let op0 = n[isStrict ? 1 : 0];
		let type = n.GetType(0);
		let inVT = op0.Type;
		// Using i16 as an intermediate type is a bad idea, unless we have HW support
		// for it. Therefore for type sizes equal or smaller than 32 just go with i32.
		// if hasFP16 support:
		//   SINT_TO_FP(vXi1~15)  -> SINT_TO_FP(SEXT(vXi1~15  to vXi16))
		//   SINT_TO_FP(vXi17~31) -> SINT_TO_FP(SEXT(vXi17~31 to vXi32))
		// else
		//   SINT_TO_FP(vXi1~31) -> SINT_TO_FP(ZEXT(vXi1~31 to vXi32))
		// SINT_TO_FP(vXi33~63) -> SINT_TO_FP(SEXT(vXi33~63 to vXi64))
		if (inVT.IsVector && (type.Scalar == MVT.f16))
		{
			int scalarSize = inVT.ScalarBits;
			if (((scalarSize == 16) && subtarget.HasFP16) || (scalarSize == 32) || (scalarSize >= 64))
				return default;
			SDLoc loc = n;
			let dstVT = EVT.Vector(((subtarget.HasFP16 && (scalarSize < 16)) ? MVT.i16 : ((scalarSize < 32) ? MVT.i32 : MVT.i64)), inVT.Count);
			let p = dag.GetNode(ISD.SIGN_EXTEND, loc, dstVT, op0);
			if (isStrict)
				return dag.GetNode(ISD.STRICT_SINT_TO_FP, loc, EVT[?](type, MVT.Other), SDValue[?](n[0], p));
			return dag.GetNode(ISD.SINT_TO_FP, loc, type, p);
		}
		// SINT_TO_FP(vXi1) -> SINT_TO_FP(SEXT(vXi1 to vXi32))
		// SINT_TO_FP(vXi8) -> SINT_TO_FP(SEXT(vXi8 to vXi32))
		// SINT_TO_FP(vXi16) -> SINT_TO_FP(SEXT(vXi16 to vXi32))
		if (inVT.IsVector && (inVT.ScalarBits < 32) && (type.Scalar != MVT.f16))
		{
			SDLoc loc = n;
			let dstVT = inVT.ChangeVectorElementType(MVT.i32);
			let p = dag.GetNode(ISD.SIGN_EXTEND, loc, dstVT, op0);
			if (isStrict)
				return dag.GetNode(ISD.STRICT_SINT_TO_FP, loc, EVT[?](type, MVT.Other), SDValue[?](n[0], p));
			return dag.GetNode(ISD.SINT_TO_FP, loc, type, p);
		}
		// Without AVX512DQ we only support i64 to float scalar conversion. For both
		// vectors and scalars, see if we know that the upper bits are all the sign
		// bit, in which case we can truncate the input to i32 and convert from that.
		if ((inVT.ScalarBits > 32) && !subtarget.HasDQI)
		{
			int bitWidth = inVT.ScalarBits;
			let numSignBits = dag.ComputeNumSignBits(op0);
			if (numSignBits >= (bitWidth - 31))
			{
				var truncVT = MVT.i32;
				if (inVT.IsVector)
					truncVT = inVT.ChangeVectorElementType(truncVT).Simple;
				SDLoc loc = n;
				if (dci.IsBeforeLegalize || (truncVT != MVT.v2i32))
				{
					let trunc = dag.GetNode(ISD.TRUNCATE, loc, truncVT, op0);
					if (isStrict)
						return dag.GetNode(ISD.STRICT_SINT_TO_FP, loc, EVT[?](type, MVT.Other), SDValue[?](n[0], trunc));
					return dag.GetNode(ISD.SINT_TO_FP, loc, type, trunc);
				}
				// If we're after legalize and the type is v2i32 we need to shuffle and
				// use CVTSI2P.
				let cast = dag.GetBitcast(MVT.v4i32, op0);
				let shuf = dag.GetVectorShuffle(MVT.v4i32, loc, cast, cast, int32[?](0, 2, -1, -1));
				if (isStrict)
					return dag.GetNode(X86ISD.STRICT_CVTSI2P, loc, EVT[?](type, MVT.Other), SDValue[?](n[0], shuf));
				return dag.GetNode(X86ISD.CVTSI2P, loc, type, shuf);
			}
		}
		// Transform (SINT_TO_FP (i64 ...)) into an x87 operation if we have
		// a 32-bit target where SSE doesn't support i64->FP operations.
		if (!subtarget.UseSoftFloat && subtarget.HasX87 && (op0.Opcode == ISD.LOAD))
		{
			let ld = (LoadSDNode)op0.mNode;
			// This transformation is not supported if the result type is f16 or f128.
			if ((type == MVT.f16) || (type == MVT.f128))
				return default;
			// If we have AVX512DQ we can use packed conversion instructions unless
			// the VT is f80.
			if (subtarget.HasDQI && (type != MVT.f80))
				return default;
			if (ld.IsSimple && !type.IsVector && SDPattern.IsNormalLoad(op0.mNode) && op0.HasOneUse && !subtarget.Is64Bit && (inVT == MVT.i64))
			{
				let tmp = ((X86TargetLowering)dag.mTLI).BuildFILD(type, inVT, n, ld.Chain, ld.BasePtr, ld.PointerInfo, ld.BaseAlign, dag);
				dag.ReplaceAllUsesOfValueWith(op0.GetValue(1), tmp.1);
				return tmp.0;
			}
		}
		if (isStrict)
			return default;
		let v = CombineToFPTruncExtElt(n, dag);
		if (v.IsValid)
			return v;
		return default;
	}

	static SDValue CombineFPToSInt(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		let src = n[0];
		if (subtarget.HasSSE2 && (src.Opcode == ISD.FRINT) && (type.Scalar == MVT.i32) && src.HasOneUse)
			return dag.GetNode(ISD.LRINT, n, type, src[0]);
		return default;
	}

	/// Custom handling for VCVTTPS2QQS/VCVTTPS2UQQS
	static SDValue CombineFPTOXINTSAT(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		if (!subtarget.HasAVX10_2)
			return default;
		let isSigned = n.mOpcode == ISD.FP_TO_SINT_SAT;
		let srcVT = n[0].Type;
		let dstVT = n.GetType(0);
		SDLoc loc = n;
		if ((srcVT == MVT.v2f32) && (dstVT == MVT.v2i64))
		{
			let v2F32Value = dag.GetUndef(srcVT);
			// Concatenate the original v2f32 input and V2F32Value to create v4f32
			let newSrc = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4f32, n[0], v2F32Value);
			// Select the FP_TO_SINT_SAT/FP_TO_UINT_SAT node
			if (isSigned)
				return dag.GetNode(X86ISD.FP_TO_SINT_SAT, loc, MVT.v2i64, newSrc);
			return dag.GetNode(X86ISD.FP_TO_UINT_SAT, loc, MVT.v2i64, newSrc);
		}
		return default;
	}

	/// Combiner: turn uniform-constant splat funnel shifts into VSHLD/VSHRD
	static SDValue CombineFunnelShift(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		SDLoc loc = n;
		var op0 = n[0];
		var op1 = n[1];
		let amt = n[2];
		let type = op0.Type;
		if (!type.IsVector)
			return default;
		// Only combine if the operation is legal for this type.
		// This ensures we don't try to convert types that need to be
		// widened/promoted.
		if (!dag.mTLI.IsOperationLegal(n.mOpcode, type))
			return default;
		int eltSize = type.ScalarBits;
		APInt shiftVal = default;
		if (!IsConstantSplat(amt, ref shiftVal))
			return default;
		let modAmt = shiftVal.URem((uint64)eltSize);
		let imm = dag.GetTargetConstant(modAmt, loc, MVT.i8);
		let isFSHR = n.mOpcode == ISD.FSHR;
		if (isFSHR)
			Swap!(ref op0, ref op1);
		int32 opcode = isFSHR ? X86ISD.VSHRD : X86ISD.VSHLD;
		return dag.GetNode(opcode, loc, type, SDValue[?](op0, op1, imm));
	}
}
