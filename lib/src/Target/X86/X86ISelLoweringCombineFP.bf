// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (combines of floating-point operations)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	static SDValue CombineTruncate(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		let src = n[0];
		let srcVT = src.Type;
		SDLoc loc = n;
		// Attempt to pre-truncate inputs to arithmetic ops instead.
		let v = CombineTruncatedArithmetic(n, dag, subtarget, loc);
		if (v.IsValid)
			return v;
		// Try to detect PMADD
		let pmAdd = DetectPMADDUBSW(src, type, dag, subtarget, loc);
		if (pmAdd.IsValid)
			return pmAdd;
		// Try to combine truncation with signed/unsigned saturation.
		let val = CombineTruncateWithSat(src, type, loc, dag, subtarget);
		if (val.IsValid)
			return val;
		// Try to combine PMULHUW/PMULHW for vXi16.
		let v = CombinePMULH(src, type, loc, dag, subtarget);
		if (v.IsValid)
			return v;
		// Fold trunc(srl(load(p),amt)) -> load(p+amt/8)
		// If we're shifting down byte aligned bit chunks from a larger load for
		// truncation, see if we can convert the shift into a pointer offset instead.
		// Limit this to normal (non-ext) scalar integer loads.
		if (srcVT.IsScalarInteger && (src.Opcode == ISD.SRL) && src.HasOneUse && SDPattern.IsNormalLoad(src[0].mNode) &&
			(src[0].HasOneUse || !dag.mTLI.IsOperationLegal(ISD.LOAD, srcVT)))
		{
			let ld = (LoadSDNode)src[0].mNode;
			if (ld.IsSimple && type.IsByteSized && MathExtras.IsPowerOf2((uint64)type.Bits))
			{
				let shAmt = src[1];
				let knownAmt = dag.ComputeKnownBits(shAmt);
				// Check the shift amount is byte aligned.
				// Check the truncation doesn't use any shifted in (zero) top bits.
				// Check the shift amount doesn't depend on the original load chain.
				if ((knownAmt.CountMinTrailingZeros >= 3) && knownAmt.MaxValue.ULe((uint64)(srcVT.Bits - type.Bits)) &&
					NoneOf(ld.Uses, scope (use) => (use.mValue.mResNo == 1) && use.mUser.IsPredecessorOf(shAmt.mNode)))
				{
					let ptrVT = ld.BasePtr.Type;
					let ptrBitOfs = dag.GetZExtOrTrunc(shAmt, loc, ptrVT);
					let ptrByteOfs = dag.GetNode(ISD.SRL, loc, ptrVT, ptrBitOfs, dag.GetShiftAmountConstant(3, ptrVT, loc));
					let newPtr = dag.GetMemBasePlusOffset(ld.BasePtr, ptrByteOfs, loc, .NoUnsignedWrap);
					let newLoad = dag.GetLoad(type, loc, ld.Chain, newPtr, MachinePointerInfo.Unknown(ld.PointerInfo.mAddressSpace), 0, ld.mMMO.mFlags);
					dag.MakeEquivalentMemoryOrdering(ld, newLoad);
					return newLoad;
				}
			}
		}
		// The bitcast source is a direct mmx result.
		// Detect bitcasts between i32 to x86mmx
		if ((src.Opcode == ISD.BITCAST) && (type == MVT.i32))
		{
			let bcSrc = src[0];
			if (bcSrc.Type == MVT.x86mmx)
				return dag.GetNode(X86ISD.MMX_MOVD2W, loc, MVT.i32, bcSrc);
		}
		return default;
	}

	static SDValue CombineVTRUNC(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		let type = n.GetType(0);
		let inValue = n[0];
		SDLoc loc = n;
		let sSatVal = DetectSSatPattern(inValue, type);
		if (sSatVal.IsValid)
			return dag.GetNode(X86ISD.VTRUNCS, loc, type, sSatVal);
		let uSatVal = DetectUSatPattern(inValue, type, dag, loc);
		if (uSatVal.IsValid)
			return dag.GetNode(X86ISD.VTRUNCUS, loc, type, uSatVal);
		let tli = dag.mTLI;
		let demandedMask = APInt.AllOnes(type.ScalarBits);
		if (tli.SimplifyDemandedBits(SDValue(n, 0), demandedMask, dci))
			return SDValue(n, 0);
		return default;
	}

	/// Returns the negated value if the node \p N flips sign of FP value.
	/// FP-negation node may have different forms: FNEG(x), FXOR (x, 0x80000000)
	/// or FSUB(0, x)
	/// AVX512F does not have FXOR, so FNEG is lowered as
	/// (bitcast (xor (bitcast x), (bitcast ConstantFP(0x80000000)))).
	/// In this case we go though all bitcasts.
	/// This also recognizes splat of a negated value and returns the splat of that
	/// value.
	static SDValue IsFNEG(SelectionDAG dag, SDNode n, int depth = 0)
	{
		if (n.mOpcode == ISD.FNEG)
			return n[0];
		// Don't recurse exponentially.
		if (depth > SelectionDAG.cMaxRecursionDepth)
			return default;
		int scalarSize = n.GetType(0).ScalarBits;
		var op = SDPattern.PeekThroughBitcasts(SDValue(n, 0));
		let type = op.mNode.GetType(0);
		// Make sure the element size doesn't change.
		if (type.ScalarBits != scalarSize)
			return default;
		int32 opc = op.Opcode;
		switch (opc)
		{
		case ISD.VECTOR_SHUFFLE:
			// For a VECTOR_SHUFFLE(VEC1, VEC2), if the VEC2 is undef, then the negate
			// of this is VECTOR_SHUFFLE(-VEC1, UNDEF).  The mask can be anything here.
			if (!op[1].IsUndef)
				return default;
			let negOp0 = IsFNEG(dag, op[0].mNode, depth + 1);
			if (negOp0.IsValid)
			{
				if (negOp0.Type == type)
					return dag.GetVectorShuffle(type, op, negOp0, dag.GetUndef(type), ((ShuffleVectorSDNode)op.mNode).Mask);
			}
		case ISD.CONCAT_VECTORS:
			// Limited to FNEG to ensure we don't create orphan nodes via isFNEG.
			let subOps = scope List<SDValue>();
			if (CollectConcatOps(n, subOps, dag) && AllOf(subOps, scope (subOp) => subOp.Opcode == ISD.FNEG))
			{
				for (var subOp in ref subOps)
					subOp = subOp[0];
				return dag.GetNode(ISD.CONCAT_VECTORS, op, type, subOps);
			}
		case ISD.INSERT_VECTOR_ELT:
			// Negate of INSERT_VECTOR_ELT(UNDEF, V, INDEX) is INSERT_VECTOR_ELT(UNDEF,
			// -V, INDEX).
			let insVector = op[0];
			let insVal = op[1];
			if (!insVector.IsUndef)
				return default;
			let negInsVal = IsFNEG(dag, insVal.mNode, depth + 1);
			if (negInsVal.IsValid)
			{
				if (negInsVal.Type == type.Scalar)
					return dag.GetNode(ISD.INSERT_VECTOR_ELT, op, type, insVector, negInsVal, op[2]);
			}
		case ISD.FSUB, ISD.XOR, X86ISD.FXOR:
			var op1 = op[1];
			var op0 = op[0];
			// For XOR and FXOR, we want to check if constant
			// bits of Op1 are sign bit masks. For FSUB, we
			// have to check if constant bits of Op0 are sign
			// bit masks and hence we swap the operands.
			if (opc == ISD.FSUB)
				Swap!(ref op0, ref op1);
			APInt undefElts = default;
			let eltBits = scope List<APInt>();
			// Extract constant bits and see if they are all
			// sign bit masks. Ignore the undef elements.
			if (GetTargetConstantBitsFromNode(op1, scalarSize, ref undefElts, eltBits, true, false))
			{
				for (int i < eltBits.Count)
				{
					if (!undefElts[i] && !eltBits[i].IsSignedMin)
						return default;
				}
				// Only allow bitcast from correctly-sized constant.
				op0 = SDPattern.PeekThroughBitcasts(op0);
				if (op0.ScalarBits == scalarSize)
					return op0;
			}
		// case
		}
		// switch
		return default;
	}

	static int32 NegateFMAOpcode(int32 opcode, bool negMul, bool negAcc, bool negRes)
	{
		var opcode;
		if (negMul)
		{
			switch (opcode)
			{
			case ISD.FMA:
				opcode = X86ISD.FNMADD;
			case ISD.STRICT_FMA:
				opcode = X86ISD.STRICT_FNMADD;
			case X86ISD.FMADD_RND:
				opcode = X86ISD.FNMADD_RND;
			case X86ISD.FMSUB:
				opcode = X86ISD.FNMSUB;
			case X86ISD.STRICT_FMSUB:
				opcode = X86ISD.STRICT_FNMSUB;
			case X86ISD.FMSUB_RND:
				opcode = X86ISD.FNMSUB_RND;
			case X86ISD.FNMADD:
				opcode = ISD.FMA;
			case X86ISD.STRICT_FNMADD:
				opcode = ISD.STRICT_FMA;
			case X86ISD.FNMADD_RND:
				opcode = X86ISD.FMADD_RND;
			case X86ISD.FNMSUB:
				opcode = X86ISD.FMSUB;
			case X86ISD.STRICT_FNMSUB:
				opcode = X86ISD.STRICT_FMSUB;
			case X86ISD.FNMSUB_RND:
				opcode = X86ISD.FMSUB_RND;
			// clang-format off
			default:
				Runtime.FatalError("Unexpected opcode");
			// clang-format on
			}
		}
		if (negAcc)
		{
			switch (opcode)
			{
			case ISD.FMA:
				opcode = X86ISD.FMSUB;
			case ISD.STRICT_FMA:
				opcode = X86ISD.STRICT_FMSUB;
			case X86ISD.FMADD_RND:
				opcode = X86ISD.FMSUB_RND;
			case X86ISD.FMSUB:
				opcode = ISD.FMA;
			case X86ISD.STRICT_FMSUB:
				opcode = ISD.STRICT_FMA;
			case X86ISD.FMSUB_RND:
				opcode = X86ISD.FMADD_RND;
			case X86ISD.FNMADD:
				opcode = X86ISD.FNMSUB;
			case X86ISD.STRICT_FNMADD:
				opcode = X86ISD.STRICT_FNMSUB;
			case X86ISD.FNMADD_RND:
				opcode = X86ISD.FNMSUB_RND;
			case X86ISD.FNMSUB:
				opcode = X86ISD.FNMADD;
			case X86ISD.STRICT_FNMSUB:
				opcode = X86ISD.STRICT_FNMADD;
			case X86ISD.FNMSUB_RND:
				opcode = X86ISD.FNMADD_RND;
			case X86ISD.FMADDSUB:
				opcode = X86ISD.FMSUBADD;
			case X86ISD.FMADDSUB_RND:
				opcode = X86ISD.FMSUBADD_RND;
			case X86ISD.FMSUBADD:
				opcode = X86ISD.FMADDSUB;
			case X86ISD.FMSUBADD_RND:
				opcode = X86ISD.FMADDSUB_RND;
			// clang-format off
			default:
				Runtime.FatalError("Unexpected opcode");
			// clang-format on
			}
		}
		if (negRes)
		{
			switch (opcode)
			{
			case ISD.FMA:
				opcode = X86ISD.FNMSUB;
			case X86ISD.FMADD_RND:
				opcode = X86ISD.FNMSUB_RND;
			case X86ISD.FMSUB:
				opcode = X86ISD.FNMADD;
			case X86ISD.FMSUB_RND:
				opcode = X86ISD.FNMADD_RND;
			case X86ISD.FNMADD:
				opcode = X86ISD.FMSUB;
			case X86ISD.FNMADD_RND:
				opcode = X86ISD.FMSUB_RND;
			case X86ISD.FNMSUB:
				opcode = ISD.FMA;
			case X86ISD.FNMSUB_RND:
				opcode = X86ISD.FMADD_RND;
			// For accuracy reason, we never combine fneg and fma under strict FP.
			// clang-format off
			default:
				Runtime.FatalError("Unexpected opcode");
			// clang-format on
			}
		}
		return opcode;
	}

	/// Do target-specific dag combines on floating point negations.
	static SDValue CombineFneg(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let origVT = n.GetType(0);
		let arg = IsFNEG(dag, n);
		if (!arg.IsValid)
			return default;
		let tli = dag.mTLI;
		let type = arg.Type;
		let svt = type.Scalar;
		SDLoc loc = n;
		// Let legalize expand this if it isn't a legal type yet.
		if (!tli.IsTypeLegal(type))
			return default;
		// If we're negating a FMUL node on a target with FMA, then we can avoid the
		// use of a constant by performing (-0 - A*B) instead.
		// FIXME: Check rounding control flags as well once it becomes available.
		if ((arg.Opcode == ISD.FMUL) && ((svt == MVT.f32) || (svt == MVT.f64)) && arg.mNode.mFlags.Has(.NoSignedZeros) && subtarget.HasAnyFMA)
		{
			let zero = dag.GetConstantFP(0.0, loc, type);
			let newNode = dag.GetNode(X86ISD.FNMSUB, loc, type, arg[0], arg[1], zero);
			return dag.GetBitcast(origVT, newNode);
		}
		let codeSize = dag.mMF.mSource.HasOptSize;
		let legalOperations = !dci.IsBeforeLegalizeOps;
		let negArg = tli.GetNegatedExpression(arg, dag, legalOperations, codeSize);
		if (negArg.IsValid)
			return dag.GetBitcast(origVT, negArg);
		return default;
	}

	public override SDValue GetNegatedExpression(SDValue op, SelectionDAG dag, bool legalOperations, bool forCodeSize, ref NegatibleCost cost, int depth)
	{
		// fneg patterns are removable even if they have multiple uses.
		let arg = IsFNEG(dag, op.mNode, depth);
		if (arg.IsValid)
		{
			cost = NegatibleCost.Cheaper;
			return dag.GetBitcast(op.Type, arg);
		}
		let type = op.Type;
		let svt = type.Scalar;
		int32 opc = op.Opcode;
		let flags = op.mNode.mFlags;
		switch (opc)
		{
		case ISD.FMA, X86ISD.FMSUB, X86ISD.FNMADD, X86ISD.FNMSUB, X86ISD.FMADD_RND, X86ISD.FMSUB_RND, X86ISD.FNMADD_RND, X86ISD.FNMSUB_RND:
			if (!op.HasOneUse || !mSubtarget.HasAnyFMA || !IsTypeLegal(type) || !((svt == MVT.f32) || (svt == MVT.f64)) || !IsOperationLegal(ISD.FMA, type))
				break;
			// Don't fold (fneg (fma (fneg x), y, (fneg z))) to (fma x, y, z)
			// if it may have signed zeros.
			if (!flags.Has(.NoSignedZeros))
				break;
			// Because getCheaperNegatedExpression can delete nodes we need a handle to
			// keep temporary nodes alive.
			let handles = scope List<HandleSDNode>();
			// This is always negatible for free but we might be able to remove some
			// extra operand negations as well.
			let newOps = scope List<SDValue>()..Resize(op.NumOperands, SDValue());
			for (int i = 0; i != 3; ++i)
			{
				newOps[i] = GetCheaperNegatedExpression(op[i], dag, legalOperations, forCodeSize, depth + 1);
				if (newOps[i].IsValid)
					handles.Add(scope:: HandleSDNode(newOps[i]));
			}
			let negA = newOps[0].IsValid;
			let negB = newOps[1].IsValid;
			let negC = newOps[2].IsValid;
			int32 newOpc = NegateFMAOpcode(opc, negA != negB, negC, true);
			cost = (negA || negB || negC) ? NegatibleCost.Cheaper : NegatibleCost.Neutral;
			// Fill in the non-negated ops with the original values.
			let e = op.NumOperands;
			for (int i = 0; i != e; ++i)
			{
				if (!newOps[i].IsValid)
					newOps[i] = op[i];
			}
			return dag.GetNode(newOpc, op, type, newOps);
		case X86ISD.FRCP:
			let negOp0 = GetNegatedExpression(op[0], dag, legalOperations, forCodeSize, ref cost, depth + 1);
			if (negOp0.IsValid)
				return dag.GetNode(opc, op, type, negOp0);
		}
		return base.GetNegatedExpression(op, dag, legalOperations, forCodeSize, ref cost, depth);
	}

	static SDValue LowerX86FPLogicOp(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetSimpleType(0);
		// If we have integer vector types available, use the integer opcodes.
		if (!type.IsVector || !subtarget.HasSSE2)
			return default;
		SDLoc loc = n;
		let intVT = type.ChangeTypeToInteger();
		let op0 = dag.GetBitcast(intVT, n[0]);
		let op1 = dag.GetBitcast(intVT, n[1]);
		int32 intOpcode = 0;
		switch (n.mOpcode)
		{
		case X86ISD.FOR:
			intOpcode = ISD.OR;
		case X86ISD.FXOR:
			intOpcode = ISD.XOR;
		case X86ISD.FAND:
			intOpcode = ISD.AND;
		case X86ISD.FANDN:
			intOpcode = X86ISD.ANDNP;
		// clang-format off
		default:
			Runtime.FatalError("Unexpected FP logic op");
		// clang-format on
		}
		let intOp = dag.GetNode(intOpcode, loc, intVT, op0, op1);
		return dag.GetBitcast(type, intOp);
	}

	/// Fold a xor(setcc cond, val), 1 --> setcc (inverted(cond), val)
	static SDValue FoldXor1SetCC(SDNode n, SDLoc loc, SelectionDAG dag)
	{
		if (n.mOpcode != ISD.XOR)
			return default;
		let lhs = n[0];
		if (!SDPattern.IsOneConstant(n[1]) || (lhs.mNode.mOpcode != X86ISD.SETCC))
			return default;
		let newCC = X86InstrInfo.GetOppositeCondition((int)lhs.mNode.GetConstantOperand(0));
		return GetSetCC(newCC, lhs.mNode[1], loc, dag);
	}

	static SDValue CombineXorSubCTLZ(SDNode n, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		if (subtarget.HasFastLZCNT)
			return default;
		let type = n.GetType(0);
		if ((type != MVT.i8) && (type != MVT.i16) && (type != MVT.i32) && ((type != MVT.i64) || !subtarget.Is64Bit))
			return default;
		let n0 = n[0];
		let n1 = n[1];
		if ((n0.Opcode != ISD.CTLZ_ZERO_UNDEF) && (n1.Opcode != ISD.CTLZ_ZERO_UNDEF))
			return default;
		SDValue opCTLZ = default;
		SDValue opSizeTM1 = default;
		if (n1.Opcode == ISD.CTLZ_ZERO_UNDEF)
		{
			opCTLZ = n1;
			opSizeTM1 = n0;
		}
		else if (n.mOpcode == ISD.SUB)
			return default;
		else
		{
			opCTLZ = n0;
			opSizeTM1 = n1;
		}
		if (!opCTLZ.HasOneUse)
			return default;
		let c = opSizeTM1.mNode as ConstantSDNode;
		if (c == null)
			return default;
		if (c.ZExtValue != (uint64)(opCTLZ.Bits - 1))
			return default;
		var opVT = type;
		var op = opCTLZ[0];
		if (type == MVT.i8)
		{
			// Zero extend to i32 since there is not an i8 bsr.
			opVT = MVT.i32;
			op = dag.GetNode(ISD.ZERO_EXTEND, loc, opVT, op);
		}
		let vts = dag.GetVTList(opVT, MVT.i32);
		op = dag.GetNode(X86ISD.BSR, loc, vts, dag.GetUndef(opVT), op);
		if (type == MVT.i8)
			op = dag.GetNode(ISD.TRUNCATE, loc, MVT.i8, op);
		return op;
	}

	static SDValue CombineXor(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let n0 = n[0];
		var n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		// If this is SSE1 only convert to FXOR to avoid scalarization.
		if (subtarget.HasSSE1 && !subtarget.HasSSE2 && (type == MVT.v4i32))
			return dag.GetBitcast(MVT.v4i32, dag.GetNode(X86ISD.FXOR, loc, MVT.v4f32, dag.GetBitcast(MVT.v4f32, n0), dag.GetBitcast(MVT.v4f32, n1)));
		let cmp = FoldVectorXorShiftIntoCmp(n, dag, subtarget);
		if (cmp.IsValid)
			return cmp;
		let r = CombineBitOpWithMOVMSK(n.mOpcode, loc, n0, n1, dag);
		if (r.IsValid)
			return r;
		let r = CombineBitOpWithShift(n.mOpcode, loc, type, n0, n1, dag);
		if (r.IsValid)
			return r;
		let r = CombineBitOpWithPACK(n.mOpcode, loc, type, n0, n1, dag);
		if (r.IsValid)
			return r;
		let fpLogic = ConvertIntLogicToFPLogic(n.mOpcode, loc, type, n0, n1, dag, dci, subtarget);
		if (fpLogic.IsValid)
			return fpLogic;
		let r = CombineXorSubCTLZ(n, loc, dag, subtarget);
		if (r.IsValid)
			return r;
		if (dci.IsBeforeLegalizeOps)
			return default;
		let setCC = FoldXor1SetCC(n, loc, dag);
		if (setCC.IsValid)
			return setCC;
		let r = CombineOrXorWithSETCC(n.mOpcode, loc, type, n0, n1, dag);
		if (r.IsValid)
			return r;
		let rv = FoldXorTruncShiftIntoCmp(n, loc, dag);
		if (rv.IsValid)
			return rv;
		// Fold not(iX bitcast(vXi1)) -> (iX bitcast(not(vec))) for legal boolvecs.
		let tli = dag.mTLI;
		if (SDPattern.IsAllOnesConstant(n1) && (n0.Opcode == ISD.BITCAST) && n0[0].Type.IsVector && (n0[0].Type.Scalar == MVT.i1) &&
			tli.IsTypeLegal(n0[0].Type) && n0.HasOneUse)
			return dag.GetBitcast(type, dag.GetNot(loc, n0[0], n0[0].Type));
		// Handle AVX512 mask widening.
		// Fold not(insert_subvector(undef,sub)) -> insert_subvector(undef,not(sub))
		if (SDPattern.IsBuildVectorAllOnes(n1.mNode) && type.IsVector && (type.Scalar == MVT.i1) && (n0.Opcode == ISD.INSERT_SUBVECTOR) && n0[0].IsUndef &&
			tli.IsTypeLegal(n0[1].Type))
			return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, type, n0[0], dag.GetNot(loc, n0[1], n0[1].Type), n0[2]);
		// Fold xor(zext(xor(x,c1)),c2) -> xor(zext(x),xor(zext(c1),c2))
		// Fold xor(truncate(xor(x,c1)),c2) -> xor(truncate(x),xor(truncate(c1),c2))
		// TODO: Under what circumstances could this be performed in DAGCombine?
		if (((n0.Opcode == ISD.TRUNCATE) || (n0.Opcode == ISD.ZERO_EXTEND)) && (n0[0].Opcode == n.mOpcode))
		{
			let truncExtSrc = n0[0];
			let n1c = n1.mNode as ConstantSDNode;
			let n001c = truncExtSrc[1].mNode as ConstantSDNode;
			if ((n1c != null) && !n1c.IsOpaque && (n001c != null) && !n001c.IsOpaque)
			{
				let lhs = dag.GetZExtOrTrunc(truncExtSrc[0], loc, type);
				let rhs = dag.GetZExtOrTrunc(truncExtSrc[1], loc, type);
				return dag.GetNode(ISD.XOR, loc, type, lhs, dag.GetNode(ISD.XOR, loc, type, rhs, n1));
			}
		}
		let r = CombineBMILogicOp(n, dag, subtarget);
		if (r.IsValid)
			return r;
		return CombineFneg(n, dag, dci, subtarget);
	}

	static SDValue CombineBITREVERSE(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		// Convert a (iX bitreverse(bitcast(vXi1 X))) -> (iX bitcast(shuffle(X)))
		if (type.IsInteger && (n0.Opcode == ISD.BITCAST) && n0.HasOneUse)
		{
			let src = n0[0];
			let srcVT = src.Type;
			if (srcVT.IsVector && (srcVT.Scalar == MVT.i1) && (dci.IsBeforeLegalize || dag.mTLI.IsTypeLegal(srcVT)) && subtarget.HasSSSE3)
			{
				let numElts = srcVT.Count;
				let reverseMask = scope List<int32>()..Resize(numElts);
				for (int i = 0; i != numElts; ++i)
					reverseMask[i] = (int32)((numElts - 1) - i);
				let rev = dag.GetVectorShuffle(srcVT, n, src, src, reverseMask);
				return dag.GetBitcast(type, rev);
			}
		}
		return default;
	}

	/// Various combines to try to convert to avgceilu.
	static SDValue CombineAVG(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		int32 opcode = n.mOpcode;
		var n0 = n[0];
		var n1 = n[1];
		let type = n.GetType(0);
		let svt = type.Scalar;
		SDLoc loc = n;
		// avgceils(x,y) -> flipsign(avgceilu(flipsign(x),flipsign(y)))
		// Only useful on vXi8 which doesn't have good SRA handling.
		if ((opcode == ISD.AVGCEILS) && type.IsVector && (svt == MVT.i8))
		{
			let signBit = APInt.SignedMin(type.ScalarBits);
			let signMask = dag.GetConstant(signBit, loc, type);
			n0 = dag.GetNode(ISD.XOR, loc, type, n0, signMask);
			n1 = dag.GetNode(ISD.XOR, loc, type, n1, signMask);
			return dag.GetNode(ISD.XOR, loc, type, dag.GetNode(ISD.AVGCEILU, loc, type, n0, n1), signMask);
		}
		return default;
	}

	static SDValue CombineBEXTR(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		int numBits = type.Bits;
		// TODO - Constant Folding.
		// Simplify the inputs.
		let tli = dag.mTLI;
		let demandedMask = APInt.AllOnes(numBits);
		if (tli.SimplifyDemandedBits(SDValue(n, 0), demandedMask, dci))
			return SDValue(n, 0);
		return default;
	}

	static bool IsNullFPScalarOrVectorConst(SDValue v) => SDPattern.IsNullFPConstant(v) || SDPattern.IsBuildVectorAllZeros(v.mNode);

	/// If a value is a scalar FP zero or a vector FP zero (potentially including
	/// undefined elements), return a zero constant that may be used to fold away
	/// that value. In the case of a vector, the returned constant will not contain
	/// undefined elements even if the input parameter does. This makes it suitable
	/// to be used as a replacement operand with operations (eg, bitwise-and) where
	/// an undef should not propagate.
	static SDValue GetNullFPConstForNullVal(SDValue v, SelectionDAG dag, X86Subtarget subtarget)
	{
		if (!IsNullFPScalarOrVectorConst(v))
			return default;
		if (v.Type.IsVector)
			return GetZeroVector(v.SimpleType, subtarget, dag, v);
		return v;
	}

	static SDValue CombineFAndFNotToFAndn(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		// Vector types are handled in combineANDXORWithAllOnesIntoANDNP().
		if (!(((type == MVT.f32) && subtarget.HasSSE1) || ((type == MVT.f64) && subtarget.HasSSE2) || ((type == MVT.v4f32) && subtarget.HasSSE1 &&
			!subtarget.HasSSE2)))
			return default;
		bool IsAllOnesConstantFP(SDValue v)
		{
			var v;
			if (v.SimpleType.IsVector)
				return SDPattern.IsBuildVectorAllOnes(v.mNode);
			let c = v.mNode as ConstantFPSDNode;
			return (c != null) && c.mValue.IsAllOnesValue;
		}
		// fand (fxor X, -1), Y --> fandn X, Y
		if ((n0.Opcode == X86ISD.FXOR) && IsAllOnesConstantFP(n0[1]))
			return dag.GetNode(X86ISD.FANDN, loc, type, n0[0], n1);
		// fand X, (fxor Y, -1) --> fandn Y, X
		if ((n1.Opcode == X86ISD.FXOR) && IsAllOnesConstantFP(n1[1]))
			return dag.GetNode(X86ISD.FANDN, loc, type, n1[0], n0);
		return default;
	}

	/// Do target-specific dag combines on X86ISD::FAND nodes.
	static SDValue CombineFAnd(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		// FAND(0.0, x) -> 0.0
		let v = GetNullFPConstForNullVal(n[0], dag, subtarget);
		if (v.IsValid)
			return v;
		// FAND(x, 0.0) -> 0.0
		let v = GetNullFPConstForNullVal(n[1], dag, subtarget);
		if (v.IsValid)
			return v;
		let v = CombineFAndFNotToFAndn(n, dag, subtarget);
		if (v.IsValid)
			return v;
		return LowerX86FPLogicOp(n, dag, subtarget);
	}

	/// Do target-specific dag combines on X86ISD::FANDN nodes.
	static SDValue CombineFAndn(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		// FANDN(0.0, x) -> x
		if (IsNullFPScalarOrVectorConst(n[0]))
			return n[1];
		// FANDN(x, 0.0) -> 0.0
		let v = GetNullFPConstForNullVal(n[1], dag, subtarget);
		if (v.IsValid)
			return v;
		return LowerX86FPLogicOp(n, dag, subtarget);
	}

	/// Do target-specific dag combines on X86ISD::FOR and X86ISD::FXOR nodes.
	static SDValue CombineFOr(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		// F[X]OR(0.0, x) -> x
		if (IsNullFPScalarOrVectorConst(n[0]))
			return n[1];
		// F[X]OR(x, 0.0) -> x
		if (IsNullFPScalarOrVectorConst(n[1]))
			return n[0];
		let newVal = CombineFneg(n, dag, dci, subtarget);
		if (newVal.IsValid)
			return newVal;
		return LowerX86FPLogicOp(n, dag, subtarget);
	}

	/// Do target-specific dag combines on X86ISD::FMIN and X86ISD::FMAX nodes.
	static SDValue CombineFMinFMax(SDNode n, SelectionDAG dag)
	{
		// FMIN/FMAX are commutative if no NaNs and no negative zeros are allowed.
		if ((!dag.mTLI.mTM.mOptions.mNoNaNsFPMath) || (!dag.mTLI.mTM.mOptions.mNoSignedZerosFPMath))
			return default;
		// If we run in unsafe-math mode, then convert the FMAX and FMIN nodes
		// into FMINC and FMAXC, which are Commutative operations.
		int32 newOp = 0;
		switch (n.mOpcode)
		{
		case X86ISD.FMIN:
			newOp = X86ISD.FMINC;
		case X86ISD.FMAX:
			newOp = X86ISD.FMAXC;
		default:
			Runtime.FatalError("unknown opcode");
		}
		return dag.GetNode(newOp, n, n.GetType(0), n[0], n[1]);
	}

	static SDValue CombineFMinNumFMaxNum(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		if (subtarget.UseSoftFloat || IsSoftF16(type, subtarget))
			return default;
		let tli = dag.mTLI;
		bool IsMinMaxLegal(EVT type)
		{
			if (!tli.IsTypeLegal(type))
				return false;
			return (type.Scalar != MVT.f16) || (subtarget.HasFP16 && ((type == MVT.v32f16) || subtarget.HasVLX));
		}
		if (!((subtarget.HasSSE1 && (type == MVT.f32)) || (subtarget.HasSSE2 && (type == MVT.f64)) || (subtarget.HasFP16 &&
			(type == MVT.f16)) || (type.IsVector && IsMinMaxLegal(type))))
			return default;
		let op0 = n[0];
		let op1 = n[1];
		SDLoc loc = n;
		int32 minMaxOp = (n.mOpcode == ISD.FMAXNUM) ? X86ISD.FMAX : X86ISD.FMIN;
		// If we don't have to respect NaN inputs, this is a direct translation to x86
		// min/max instructions.
		if ((dag.mTLI.mTM.mOptions.mNoNaNsFPMath) || n.mFlags.Has(.NoNaNs))
			return dag.GetNode(minMaxOp, loc, type, op0, op1, n.mFlags);
		// If one of the operands is known non-NaN use the native min/max instructions
		// with the non-NaN input as second operand.
		if (dag.IsKnownNeverNaN(op1))
			return dag.GetNode(minMaxOp, loc, type, op0, op1, n.mFlags);
		if (dag.IsKnownNeverNaN(op0))
			return dag.GetNode(minMaxOp, loc, type, op1, op0, n.mFlags);
		// If we have to respect NaN inputs, this takes at least 3 instructions.
		// Favor a library call when operating on a scalar and minimizing code size.
		if (!type.IsVector && dag.mMF.mSource.HasMinSize)
			return default;
		let setCCType = tli.GetSetCCResultType(dag.mDataLayout, type);
		// There are 4 possibilities involving NaN inputs, and these are the required
		// outputs:
		//                   Op1
		//               Num     NaN
		//       Num  |  Max  |  Op0 |
		// Op0        ----------------
		//       NaN  |  Op1  |  NaN |
		// The SSE FP max/min instructions were not designed for this case, but rather
		// to implement:
		//   Min = Op1 < Op0 ? Op1 : Op0
		//   Max = Op1 > Op0 ? Op1 : Op0
		// So they always return Op0 if either input is a NaN. However, we can still
		// use those instructions for fmaxnum by selecting away a NaN input.
		// If either operand is NaN, the 2nd source operand (Op0) is passed through.
		let minOrMax = dag.GetNode(minMaxOp, loc, type, op1, op0);
		let isOp0Nan = dag.GetSetCC(loc, setCCType, op0, op0, CondCode.SETUO);
		// If Op0 is a NaN, select Op1. Otherwise, select the max. If both operands
		// are NaN, the NaN value of Op1 is the result.
		return dag.GetSelect(loc, type, isOp0Nan, op1, minOrMax);
	}

	static SDValue CombineX86INTTOFP(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		let type = n.GetType(0);
		let tli = dag.mTLI;
		let demandedElts = APInt.AllOnes(type.Count);
		if (tli.SimplifyDemandedVectorElts(SDValue(n, 0), demandedElts, dci))
			return SDValue(n, 0);
		// Convert a full vector load into vzload when not all bits are needed.
		let inValue = n[0];
		let inVT = inValue.SimpleType;
		if ((type.Count < inVT.Count) && SDPattern.IsNormalLoad(inValue.mNode) && inValue.HasOneUse)
		{
			let ln = (LoadSDNode)n[0].mNode;
			int numBits = inVT.ScalarBits * type.Count;
			let memVT = MVT.Integer(numBits);
			let loadVT = MVT.Vector(memVT, 128 / numBits);
			let vzLoad = NarrowLoadToVZLoad(ln, memVT, loadVT, dag);
			if (vzLoad.IsValid)
			{
				SDLoc loc = n;
				let convert = dag.GetNode(n.mOpcode, loc, type, dag.GetBitcast(inVT, vzLoad));
				dci.CombineTo(n, convert);
				dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), vzLoad.GetValue(1));
				dci.RecursivelyDeleteUnusedNodes(ln);
				return SDValue(n, 0);
			}
		}
		return default;
	}

	static SDValue CombineCVTP2ICVTTP2I(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		let tsi = dag.mTSI;
		let isStrict = tsi.IsTargetStrictFPOpcode(n.mOpcode);
		let type = n.GetType(0);
		// Convert a full vector load into vzload when not all bits are needed.
		var inValue = n[isStrict ? 1 : 0];
		let inVT = inValue.SimpleType;
		if ((type.Count < inVT.Count) && SDPattern.IsNormalLoad(inValue.mNode) && inValue.HasOneUse)
		{
			let ln = (LoadSDNode)inValue.mNode;
			int numBits = inVT.ScalarBits * type.Count;
			let memVT = MVT.FloatingPoint(numBits);
			let loadVT = MVT.Vector(memVT, 128 / numBits);
			let vzLoad = NarrowLoadToVZLoad(ln, memVT, loadVT, dag);
			if (vzLoad.IsValid)
			{
				SDLoc loc = n;
				if (isStrict)
				{
					let convert = dag.GetNode(n.mOpcode, loc, EVT[?](type, MVT.Other), SDValue[?](n[0], dag.GetBitcast(inVT, vzLoad)));
					dci.CombineTo(n, convert, convert.GetValue(1));
				}
				else
				{
					let convert = dag.GetNode(n.mOpcode, loc, type, dag.GetBitcast(inVT, vzLoad));
					dci.CombineTo(n, convert);
				}
				dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), vzLoad.GetValue(1));
				dci.RecursivelyDeleteUnusedNodes(ln);
				return SDValue(n, 0);
			}
		}
		return default;
	}

	/// Do target-specific dag combines on X86ISD::ANDNP nodes.
	static SDValue CombineAndnp(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetSimpleType(0);
		let numElts = type.Count;
		int eltSizeInBits = type.ScalarBits;
		let tli = dag.mTLI;
		SDLoc loc = n;
		// ANDNP(undef, x) -> 0
		// ANDNP(x, undef) -> 0
		if (n0.IsUndef || n1.IsUndef)
			return dag.GetConstant(0, loc, type);
		// ANDNP(0, x) -> x
		if (SDPattern.IsBuildVectorAllZeros(n0.mNode))
			return n1;
		// ANDNP(x, 0) -> 0
		if (SDPattern.IsBuildVectorAllZeros(n1.mNode))
			return dag.GetConstant(0, loc, type);
		// ANDNP(x, -1) -> NOT(x) -> XOR(x, -1)
		if (SDPattern.IsBuildVectorAllOnes(n1.mNode))
			return dag.GetNot(loc, n0, type);
		// Turn ANDNP back to AND if input is inverted.
		let not = IsNOT(n0, dag);
		if (not.IsValid)
			return dag.GetNode(ISD.AND, loc, type, dag.GetBitcast(type, not), n1);
		// On AVX512 targets, attempt to reverse foldVSelectToSignBitSplatMask.
		// to make use of predicated selects.
		// ANDN(SEXT(SETCC()),X) -> SELECT(NOT(SETCC()),X,0)
		if (dci.IsAfterLegalizeDAG && (n0.Opcode == ISD.SIGN_EXTEND))
		{
			let src = n0[0];
			let srcVT = src.Type;
			if ((src.Opcode == ISD.SETCC) && (srcVT.Scalar == MVT.i1) && (type.Is512BitVector || subtarget.HasVLX) &&
				((type.ScalarBits >= 32) || subtarget.HasBWI) && tli.IsTypeLegal(srcVT) && n0.HasOneUse && src.HasOneUse)
				return dag.GetSelect(loc, type, dag.GetNot(loc, src, srcVT), n1, GetZeroVector(type, subtarget, dag, loc));
		}
		// Constant Folding
		APInt undefs0 = default;
		APInt undefs1 = default;
		let eltBits0 = scope List<APInt>();
		let eltBits1 = scope List<APInt>();
		if (GetTargetConstantBitsFromNode(n0, eltSizeInBits, ref undefs0, eltBits0, true, true))
		{
			if (GetTargetConstantBitsFromNode(n1, eltSizeInBits, ref undefs1, eltBits1, true, true))
			{
				let resultBits = scope List<APInt>();
				for (int i = 0; i != numElts; ++i)
					resultBits.Add(~eltBits0[i] & eltBits1[i]);
				return GetConstVector(resultBits, type, dag, loc);
			}
			// Constant fold NOT(N0) to allow us to use AND.
			// Ensure this is only performed if we can confirm that the bitcasted source
			// has oneuse to prevent an infinite loop with canonicalizeBitSelect.
			if (n0.mNode.HasOneUse)
			{
				let bc0 = SDPattern.PeekThroughOneUseBitcasts(n0);
				if (bc0.Opcode != ISD.BITCAST)
				{
					for (var elt in ref eltBits0)
						elt = ~elt;
					let not = GetConstVector(eltBits0, type, dag, loc);
					return dag.GetNode(ISD.AND, loc, type, not, n1);
				}
			}
		}
		// Attempt to recursively combine a bitmask ANDNP with shuffles.
		if (type.IsVector && ((type.ScalarBits % 8) == 0))
		{
			let op = SDValue(n, 0);
			let res = CombineX86ShufflesRecursively(op, dag, subtarget);
			if (res.IsValid)
				return res;
			// If either operand is a constant mask, then only the elements that aren't
			// zero are actually demanded by the other operand.
			(APInt, APInt) GetDemandedMasks(SDValue op, bool invert = false)
			{
				APInt undefElts = default;
				let eltBits = scope List<APInt>();
				var demandedBits = APInt.AllOnes(eltSizeInBits);
				var demandedElts = APInt.AllOnes(numElts);
				if (GetTargetConstantBitsFromNode(op, eltSizeInBits, ref undefElts, eltBits))
				{
					demandedBits.ClearAllBits();
					demandedElts.ClearAllBits();
					for (int i = 0; i != numElts; ++i)
					{
						if (undefElts[i])
						{
							// We can't assume an undef src element gives an undef dst - the
							// other src might be zero.
							demandedBits.SetAllBits();
							demandedElts.SetBit(i);
						}
						else if ((invert && !(eltBits[i].IsAllOnes)) || (!invert && !(eltBits[i].IsZero)))
						{
							demandedBits |= (invert ? ~eltBits[i] : eltBits[i]);
							demandedElts.SetBit(i);
						}
					}
				}
				return (demandedBits, demandedElts);
			}
			APInt bits0 = default;
			APInt elts0 = default;
			APInt bits1 = default;
			APInt elts1 = default;
			(bits0, elts0) = GetDemandedMasks(n1);
			(bits1, elts1) = GetDemandedMasks(n0, true);
			if (tli.SimplifyDemandedVectorElts(n0, elts0, dci) || tli.SimplifyDemandedVectorElts(n1, elts1, dci) ||
				tli.SimplifyDemandedBits(n0, bits0, elts0, dci) || tli.SimplifyDemandedBits(n1, bits1, elts1, dci))
			{
				if (n.mOpcode != ISD.DELETED_NODE)
					dci.AddToWorklist(n);
				return SDValue(n, 0);
			}
		}
		// Folds for better commutativity:
		if (n1.mNode.HasOneUse)
		{
			// ANDNP(x,NOT(y)) -> AND(NOT(x),NOT(y)) -> NOT(OR(X,Y)).
			let not = IsNOT(n1, dag);
			if (not.IsValid)
				return dag.GetNot(loc, dag.GetNode(ISD.OR, loc, type, n0, dag.GetBitcast(type, not)), type);
			// ANDNP(x,PSHUFB(y,z)) -> PSHUFB(y,OR(z,x))
			// Zero out elements by setting the PSHUFB mask value to 0xFF.
			if (dag.ComputeNumSignBits(n0) == eltSizeInBits)
			{
				let bc1 = SDPattern.PeekThroughOneUseBitcasts(n1);
				if (bc1.Opcode == X86ISD.PSHUFB)
				{
					let shufVT = bc1.Type;
					let newMask = dag.GetNode(ISD.OR, loc, shufVT, bc1[1], dag.GetBitcast(shufVT, n0));
					let newShuf = dag.GetNode(X86ISD.PSHUFB, loc, shufVT, bc1[0], newMask);
					return dag.GetBitcast(type, newShuf);
				}
			}
		}
		return default;
	}

	static SDValue CombineBT(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		let n1 = n[1];
		// BT ignores high bits in the bit index operand.
		int bitWidth = n1.Bits;
		let demandedMask = APInt.LowBitsSet(bitWidth, MathExtras.Log2((uint32)bitWidth));
		if (dag.mTLI.SimplifyDemandedBits(n1, demandedMask, dci))
		{
			if (n.mOpcode != ISD.DELETED_NODE)
				dci.AddToWorklist(n);
			return SDValue(n, 0);
		}
		return default;
	}

	static SDValue CombineCVTPH2PS(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		let isStrict = n.mOpcode == X86ISD.STRICT_CVTPH2PS;
		let src = n[isStrict ? 1 : 0];
		if ((n.GetType(0) == MVT.v4f32) && (src.Type == MVT.v8i16))
		{
			let tli = dag.mTLI;
			let demandedElts = APInt.LowBitsSet(8, 4);
			if (tli.SimplifyDemandedVectorElts(src, demandedElts, dci))
			{
				if (n.mOpcode != ISD.DELETED_NODE)
					dci.AddToWorklist(n);
				return SDValue(n, 0);
			}
			// Convert a full vector load into vzload when not all bits are needed.
			if (SDPattern.IsNormalLoad(src.mNode) && src.HasOneUse)
			{
				let ln = (LoadSDNode)(n[isStrict ? 1 : 0]).mNode;
				let vzLoad = NarrowLoadToVZLoad(ln, MVT.i64, MVT.v2i64, dag);
				if (vzLoad.IsValid)
				{
					SDLoc loc = n;
					if (isStrict)
					{
						let convert = dag.GetNode(n.mOpcode, loc, EVT[?](MVT.v4f32, MVT.Other), SDValue[?](n[0], dag.GetBitcast(MVT.v8i16, vzLoad)));
						dci.CombineTo(n, convert, convert.GetValue(1));
					}
					else
					{
						let convert = dag.GetNode(n.mOpcode, loc, MVT.v4f32, dag.GetBitcast(MVT.v8i16, vzLoad));
						dci.CombineTo(n, convert);
					}
					dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), vzLoad.GetValue(1));
					dci.RecursivelyDeleteUnusedNodes(ln);
					return SDValue(n, 0);
				}
			}
		}
		return default;
	}

	/// Try to combine sext_in_reg of a cmov of constants by extending the constants.
	static SDValue CombineSextInRegCmov(SDNode n, SelectionDAG dag)
	{
		let dstVT = n.GetType(0);
		var n0 = n[0];
		var n1 = n[1];
		let extraVT = ((VTSDNode)n1.mNode).mVT;
		if ((extraVT != MVT.i8) && (extraVT != MVT.i16))
			return default;
		// Look through single use any_extends / truncs.
		SDValue intermediateBitwidthOp = default;
		if (((n0.Opcode == ISD.ANY_EXTEND) || (n0.Opcode == ISD.TRUNCATE)) && n0.HasOneUse)
		{
			intermediateBitwidthOp = n0;
			n0 = n0[0];
		}
		// See if we have a single use cmov.
		if ((n0.Opcode != X86ISD.CMOV) || !n0.HasOneUse)
			return default;
		var cMovOp0 = n0[0];
		var cMovOp1 = n0[1];
		// Make sure both operands are constants.
		if (!(cMovOp0.mNode is ConstantSDNode) || !(cMovOp1.mNode is ConstantSDNode))
			return default;
		SDLoc loc = n;
		// If we looked through an any_extend/trunc above, add one to the constants.
		if (intermediateBitwidthOp.IsValid)
		{
			int32 intermediateOpc = intermediateBitwidthOp.Opcode;
			cMovOp0 = dag.GetNode(intermediateOpc, loc, dstVT, cMovOp0);
			cMovOp1 = dag.GetNode(intermediateOpc, loc, dstVT, cMovOp1);
		}
		cMovOp0 = dag.GetNode(ISD.SIGN_EXTEND_INREG, loc, dstVT, cMovOp0, n1);
		cMovOp1 = dag.GetNode(ISD.SIGN_EXTEND_INREG, loc, dstVT, cMovOp1, n1);
		var cMovVT = dstVT;
		// We do not want i16 CMOV's. Promote to i32 and truncate afterwards.
		if (dstVT == MVT.i16)
		{
			cMovVT = MVT.i32;
			cMovOp0 = dag.GetNode(ISD.ZERO_EXTEND, loc, cMovVT, cMovOp0);
			cMovOp1 = dag.GetNode(ISD.ZERO_EXTEND, loc, cMovVT, cMovOp1);
		}
		var cMov = dag.GetNode(X86ISD.CMOV, loc, cMovVT, cMovOp0, cMovOp1, n0[2], n0[3]);
		if (cMovVT != dstVT)
			cMov = dag.GetNode(ISD.TRUNCATE, loc, dstVT, cMov);
		return cMov;
	}

	static SDValue CombineSignExtendInReg(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let v = CombineSextInRegCmov(n, dag);
		if (v.IsValid)
			return v;
		let type = n.GetType(0);
		let n0 = n[0];
		var n1 = n[1];
		let extraVT = ((VTSDNode)n1.mNode).mVT;
		SDLoc loc = n;
		// The SIGN_EXTEND_INREG to v4i64 is expensive operation on the
		// both SSE and AVX2 since there is no sign-extended shift right
		// operation on a vector with 64-bit elements.
		//(sext_in_reg (v4i64 anyext (v4i32 x )), ExtraVT) ->
		// (v4i64 sext (v4i32 sext_in_reg (v4i32 x , ExtraVT)))
		if ((type == MVT.v4i64) && ((n0.Opcode == ISD.ANY_EXTEND) || (n0.Opcode == ISD.SIGN_EXTEND)))
		{
			let n00 = n0[0];
			// EXTLOAD has a better solution on AVX2,
			// it may be replaced with X86ISD::VSEXT node.
			if ((n00.Opcode == ISD.LOAD) && subtarget.HasInt256)
			{
				if (!SDPattern.IsNormalLoad(n00.mNode))
					return default;
			}
			// Attempt to promote any comparison mask ops before moving the
			// SIGN_EXTEND_INREG in the way.
			let promote = PromoteMaskArithmetic(n0, loc, dag, subtarget);
			if (promote.IsValid)
				return dag.GetNode(ISD.SIGN_EXTEND_INREG, loc, type, promote, n1);
			if ((n00.Type == MVT.v4i32) && (extraVT.Bits < 128))
			{
				let tmp = dag.GetNode(ISD.SIGN_EXTEND_INREG, loc, MVT.v4i32, n00, n1);
				return dag.GetNode(ISD.SIGN_EXTEND, loc, MVT.v4i64, tmp);
			}
		}
		return default;
	}

	/// sext(add_nsw(x, C)) --> add(sext(x), C_sext)
	/// zext(add_nuw(x, C)) --> add(zext(x), C_zext)
	/// Promoting a sign/zero extension ahead of a no overflow 'add' exposes
	/// opportunities to combine math ops, use an LEA, or use a complex addressing
	/// mode. This can eliminate extend, add, and shift instructions.
	static SDValue PromoteExtBeforeAdd(SDNode ext, SelectionDAG dag, X86Subtarget subtarget)
	{
		if ((ext.mOpcode != ISD.SIGN_EXTEND) && (ext.mOpcode != ISD.ZERO_EXTEND))
			return default;
		// TODO: This should be valid for other integer types.
		let type = ext.GetType(0);
		if (type != MVT.i64)
			return default;
		let add = ext[0];
		if (add.Opcode != ISD.ADD)
			return default;
		let addOp0 = add[0];
		var addOp1 = add[1];
		let sext = ext.mOpcode == ISD.SIGN_EXTEND;
		var nsw = add.mNode.mFlags.Has(.NoSignedWrap);
		var nuw = add.mNode.mFlags.Has(.NoUnsignedWrap);
		nsw = nsw || (sext && dag.WillNotOverflowAdd(true, addOp0, addOp1));
		nuw = nuw || (!sext && dag.WillNotOverflowAdd(false, addOp0, addOp1));
		// We need an 'add nsw' feeding into the 'sext' or 'add nuw' feeding
		// into the 'zext'
		if ((sext && !nsw) || (!sext && !nuw))
			return default;
		// Having a constant operand to the 'add' ensures that we are not increasing
		// the instruction count because the constant is extended for free below.
		// A constant operand can also become the displacement field of an LEA.
		let addOp1C = addOp1.mNode as ConstantSDNode;
		if (addOp1C == null)
			return default;
		// Don't make the 'add' bigger if there's no hope of combining it with some
		// other 'add' or 'shl' instruction.
		// TODO: It may be profitable to generate simpler LEA instructions in place
		// of single 'add' instructions, but the cost model for selecting an LEA
		// currently has a high threshold.
		var hasLEAPotential = false;
		for (let user in ext.Users)
		{
			if ((user.mOpcode == ISD.ADD) || (user.mOpcode == ISD.SHL))
			{
				hasLEAPotential = true;
				break;
			}
		}
		if (!hasLEAPotential)
			return default;
		// Everything looks good, so pull the '{s|z}ext' ahead of the 'add'.
		int64 addC = sext ? addOp1C.SExtValue : (int64)addOp1C.ZExtValue;
		let newExt = dag.GetNode(ext.mOpcode, ext, type, addOp0);
		let newConstant = dag.GetConstant((uint64)addC, add, type);
		// The wider add is guaranteed to not wrap because both operands are
		// sign-extended.
		SDNodeFlags flags = default;
		flags = flags.With(.NoSignedWrap, nsw);
		flags = flags.With(.NoUnsignedWrap, nuw);
		return dag.GetNode(ISD.ADD, add, type, newExt, newConstant, flags);
	}

	/// If we face {ANY,SIGN,ZERO}_EXTEND that is applied to a CMOV with constant
	/// operands and the result of CMOV is not used anywhere else - promote CMOV
	/// itself instead of promoting its result. This could be beneficial, because:
	///     1) X86TargetLowering::EmitLoweredSelect later can do merging of two
	///        (or more) pseudo-CMOVs only when they go one-after-another and
	///        getting rid of result extension code after CMOV will help that.
	///     2) Promotion of constant CMOV arguments is free, hence the
	///        {ANY,SIGN,ZERO}_EXTEND will just be deleted.
	///     3) 16-bit CMOV encoding is 4 bytes, 32-bit CMOV is 3-byte, so this
	///        promotion is also good in terms of code-size.
	///        (64-bit CMOV is 4-bytes, that's why we don't do 32-bit => 64-bit
	///         promotion).
	static SDValue CombineToExtendCMOV(SDNode extend, SelectionDAG dag)
	{
		let cMovN = extend[0];
		if ((cMovN.Opcode != X86ISD.CMOV) || !cMovN.HasOneUse)
			return default;
		let targetVT = extend.GetType(0);
		int32 extendOpcode = extend.mOpcode;
		SDLoc loc = extend;
		let type = cMovN.Type;
		var cMovOp0 = cMovN[0];
		var cMovOp1 = cMovN[1];
		if (!(cMovOp0.mNode is ConstantSDNode) || !(cMovOp1.mNode is ConstantSDNode))
			return default;
		// Only extend to i32 or i64.
		if ((targetVT != MVT.i32) && (targetVT != MVT.i64))
			return default;
		// Only extend from i16 unless its a sign_extend from i32. Zext/aext from i32
		// are free.
		if ((type != MVT.i16) && !((extendOpcode == ISD.SIGN_EXTEND) && (type == MVT.i32)))
			return default;
		// If this a zero extend to i64, we should only extend to i32 and use a free
		// zero extend to finish.
		var extendVT = targetVT;
		if ((targetVT == MVT.i64) && (extendOpcode != ISD.SIGN_EXTEND))
			extendVT = MVT.i32;
		cMovOp0 = dag.GetNode(extendOpcode, loc, extendVT, cMovOp0);
		cMovOp1 = dag.GetNode(extendOpcode, loc, extendVT, cMovOp1);
		var res = dag.GetNode(X86ISD.CMOV, loc, extendVT, cMovOp0, cMovOp1, cMovN[2], cMovN[3]);
		// Finish extending if needed.
		if (extendVT != targetVT)
			res = dag.GetNode(extendOpcode, loc, targetVT, res);
		return res;
	}

	/// Attempt to combine a (sext/zext (setcc)) to a setcc with a xmm/ymm/zmm
	/// result type.
	static SDValue CombineExtSetcc(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		// Only do this combine with AVX512 for vector extends.
		if (!subtarget.HasAVX512 || !type.IsVector || (n0.Opcode != ISD.SETCC))
			return default;
		// Only combine legal element types.
		let svt = type.Scalar;
		if ((svt != MVT.i8) && (svt != MVT.i16) && (svt != MVT.i32) && (svt != MVT.i64) && (svt != MVT.f32) && (svt != MVT.f64))
			return default;
		// We don't have CMPP Instruction for vxf16
		if (n0[0].Type.Scalar == MVT.f16)
			return default;
		// We can only do this if the vector size in 256 bits or less.
		int size = type.Bits;
		if ((size > 256) && subtarget.UseAVX512Regs)
			return default;
		let n00vt = n0[0].Type;
		// Don't fold if the condition code can't be handled by PCMPEQ/PCMPGT since
		// that's the only integer compares with we have.
		let cc = ((CondCodeSDNode)n0[2].mNode).mCondition;
		if (n00vt.IsInteger && cc.IsUnsignedInt)
			return default;
		// Only do this combine if the extension will be fully consumed by the setcc.
		let matchingVecType = n00vt.ChangeVectorElementTypeToInteger();
		if (size != matchingVecType.Bits)
			return default;
		var res = dag.GetSetCC(loc, type, n0[0], n0[1], cc);
		if (n.mOpcode == ISD.ZERO_EXTEND)
			res = dag.GetZeroExtendInReg(res, loc, n0.Type);
		return res;
	}

	static SDValue CombineSext(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		// (i32 (sext (i8 (x86isd::setcc_carry)))) -> (i32 (x86isd::setcc_carry))
		if (!dci.IsBeforeLegalizeOps && (n0.Opcode == X86ISD.SETCC_CARRY))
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
		if (!dci.IsBeforeLegalizeOps)
			return default;
		let v = CombineExtSetcc(n, dag, subtarget);
		if (v.IsValid)
			return v;
		let v = CombineToExtendBoolVectorInReg(n.mOpcode, loc, type, n0, dag, dci, subtarget);
		if (v.IsValid)
			return v;
		if (type.IsVector)
		{
			let r = PromoteMaskArithmetic(SDValue(n, 0), loc, dag, subtarget);
			if (r.IsValid)
				return r;
			if (n0.Opcode == ISD.SIGN_EXTEND_VECTOR_INREG)
				return dag.GetNode(n0.Opcode, loc, type, n0[0]);
		}
		let newAdd = PromoteExtBeforeAdd(n, dag, subtarget);
		if (newAdd.IsValid)
			return newAdd;
		return default;
	}
}
