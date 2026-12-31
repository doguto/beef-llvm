// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/LegalizeVectorOps.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension SelectionDAG
{
	/// Legalizes operations on vectors, before the types that this may create are legalized. Returns whether anything changed.
	public bool LegalizeVectors() => scope VectorLegalizer(this).Run();
}

class VectorLegalizer
{
	SelectionDAG mDAG;
	TargetLowering mTLI;
	/// Whether anything changed.
	bool mChanged;
	/// For nodes that are of legal width, and that have more than one use, this
	/// map indicates what regularized operand to use.  This allows us to avoid
	/// legalizing the same thing more than once.
	Dictionary<SDValue, SDValue> mLegalizedNodes = new .() ~ delete _;

	public this(SelectionDAG dag)
	{
		mDAG = dag;
		mTLI = dag.mTLI;
	}

	/// Adds a node to the translation cache.
	void AddLegalizedOperand(SDValue from, SDValue to)
	{
		mLegalizedNodes.TryAdd(from, to);
		// If someone requests legalization of the new node, return itself.
		if (from != to)
			mLegalizedNodes.TryAdd(to, to);
	}

	static bool HasVectorValue(SDNode node)
	{
		for (int i < node.NumValues)
		{
			if (node.GetType(i).IsVector)
				return true;
		}
		return false;
	}

	public bool Run()
	{
		// Before we start legalizing vector nodes, check if there are any vectors. The operands need no check, as they are values as well.
		var hasVectors = false;
		for (var node = mDAG.FirstNode; (node != null) && !hasVectors; node = node.mNextNode)
			hasVectors = HasVectorValue(node);
		// If this basic block has no vectors then no need to legalize vectors.
		if (!hasVectors)
			return false;
		// The process is inherently a bottom-up recursive one (users legalize their uses before themselves). To not run out of stack space on
		// large basic blocks, go through the nodes in an order in which each comes after all of its operands.
		mDAG.AssignTopologicalOrder();
		let last = mDAG.LastNode;
		for (var node = mDAG.FirstNode; ; node = node.mNextNode)
		{
			LegalizeOp(SDValue(node, 0));
			if (node == last)
				break;
		}
		// Finally, it's possible the root changed.  Get the new root.
		let oldRoot = mDAG.Root;
		mDAG.SetRoot(mLegalizedNodes[oldRoot]);
		mLegalizedNodes.Clear();
		// Remove dead nodes now.
		mDAG.RemoveDeadNodes();
		return mChanged;
	}

	SDValue TranslateLegalizeResults(SDValue op, SDNode result)
	{
		// Generic legalization: just pass the operand through.
		let e = op.mNode.NumValues;
		for (int i = 0; i != e; i++)
			AddLegalizedOperand(op.GetValue(i), SDValue(result, i));
		return SDValue(result, op.mResNo);
	}

	SDValue RecursivelyLegalizeResults(SDValue op, Span<SDValue> results)
	{
		// Make sure that the generated code is itself legal.
		let e = results.Count;
		for (int i = 0; i != e; i++)
		{
			results[i] = LegalizeOp(results[i]);
			AddLegalizedOperand(op.GetValue(i), results[i]);
		}
		return results[op.mResNo];
	}

	/// Defers results that are not vectors to LegalizeDAG.
	LegalizeAction GetVectorPredicationAction(SDNode node, EVT type) =>
		(!node.GetType(0).IsVector && (node.GetType(0) != MVT.Other)) ? .Legal : mTLI.GetOperationAction(node.mOpcode, type);

	SDValue LegalizeOp(SDValue op)
	{
		// Note that LegalizeOp may be reentered even from single-use nodes, which
		// means that we always must cache transformed nodes.
		if (mLegalizedNodes.TryGetValue(op, let known))
			return known;
		// Legalize the operands
		let ops = scope List<SDValue>();
		for (let oper in op.mNode.Operands)
			ops.Add(LegalizeOp(oper));
		let node = mDAG.UpdateNodeOperands(op.mNode, ops);
		let hasVectorValueOrOp = HasVectorValue(node) || node.AnyOperand(scope (o) => o.Type.IsVector);
		if (!hasVectorValueOrOp)
			return TranslateLegalizeResults(op, node);
		LegalizeAction action = .Legal;
		EVT valVT = default;
		switch (op.Opcode)
		{
		case ISD.LOAD:
			let ld = (LoadSDNode)node;
			let extType = ld.ExtensionType;
			let loadedVT = ld.mMemoryVT;
			if (loadedVT.IsVector && (extType != LoadExtType.NonExtLoad))
				action = mTLI.GetLoadExtAction(extType, ld.GetType(0), loadedVT);
		case ISD.STORE:
			let st = (StoreSDNode)node;
			let stVT = st.mMemoryVT;
			let valVT = st.Val.SimpleType;
			if (stVT.IsVector && st.IsTruncatingStore)
				action = mTLI.GetTruncStoreAction(valVT, stVT);
		case ISD.MERGE_VALUES:
			action = mTLI.GetOperationAction(node.mOpcode, node.GetType(0));
			// This operation lies about being legal: when it claims to be legal,
			// it should actually be expanded.
			if (action == .Legal)
				action = .Expand;
		case ISD.STRICT_FADD, ISD.STRICT_FSUB, ISD.STRICT_FMUL, ISD.STRICT_FDIV, ISD.STRICT_FREM, ISD.STRICT_FP_EXTEND, ISD.STRICT_SINT_TO_FP,
			ISD.STRICT_UINT_TO_FP, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.STRICT_FP_ROUND, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS, ISD.STRICT_FACOS,
			ISD.STRICT_FASIN, ISD.STRICT_FATAN, ISD.STRICT_FATAN2, ISD.STRICT_FCEIL, ISD.STRICT_FCOS, ISD.STRICT_FCOSH, ISD.STRICT_FEXP, ISD.STRICT_FEXP2,
			ISD.STRICT_FFLOOR, ISD.STRICT_FMA, ISD.STRICT_FLOG, ISD.STRICT_FLOG10, ISD.STRICT_FLOG2, ISD.STRICT_LRINT, ISD.STRICT_LLRINT, ISD.STRICT_LROUND,
			ISD.STRICT_LLROUND, ISD.STRICT_FMAXNUM, ISD.STRICT_FMINNUM, ISD.STRICT_FMAXIMUM, ISD.STRICT_FMINIMUM, ISD.STRICT_FNEARBYINT, ISD.STRICT_FPOW,
			ISD.STRICT_FPOWI, ISD.STRICT_FLDEXP, ISD.STRICT_FRINT, ISD.STRICT_FROUND, ISD.STRICT_FROUNDEVEN, ISD.STRICT_FSIN, ISD.STRICT_FSINH, ISD.STRICT_FSQRT,
			ISD.STRICT_FTAN, ISD.STRICT_FTANH, ISD.STRICT_FTRUNC:
			valVT = node.GetType(0);
			if ((op.Opcode == ISD.STRICT_SINT_TO_FP) || (op.Opcode == ISD.STRICT_UINT_TO_FP))
				valVT = node[1].Type;
			if ((op.Opcode == ISD.STRICT_FSETCC) || (op.Opcode == ISD.STRICT_FSETCCS))
			{
				let opVT = node[1].SimpleType;
				let ccCode = ((CondCodeSDNode)node[3].mNode).mCondition;
				action = mTLI.GetCondCodeAction(ccCode, opVT);
				if (action == .Legal)
					action = mTLI.GetOperationAction(node.mOpcode, opVT);
			}
			else
				action = mTLI.GetOperationAction(node.mOpcode, valVT);
			// If we're asked to expand a strict vector floating-point operation,
			// by default we're going to simply unroll it.  That is usually the
			// best approach, except in the case where the resulting strict (scalar)
			// operations would themselves use the fallback mutation to non-strict.
			// In that specific case, just do the fallback on the vector op.
			if ((action == .Expand) && !mTLI.mIsStrictFPEnabled && (mTLI.GetStrictFPOperationAction(node.mOpcode, valVT) == .Legal))
			{
				let eltVT = valVT.Scalar;
				if ((mTLI.GetOperationAction(node.mOpcode, eltVT) == .Expand) &&
					(mTLI.GetStrictFPOperationAction(node.mOpcode, eltVT) == .Legal))
					action = .Legal;
			}
		case ISD.ADD, ISD.SUB, ISD.MUL, ISD.MULHS, ISD.MULHU, ISD.SDIV, ISD.UDIV, ISD.SREM, ISD.UREM, ISD.SDIVREM, ISD.UDIVREM, ISD.FADD, ISD.FSUB, ISD.FMUL,
			ISD.FDIV, ISD.FREM, ISD.AND, ISD.OR, ISD.XOR, ISD.SHL, ISD.SRA, ISD.SRL, ISD.FSHL, ISD.FSHR, ISD.ROTL, ISD.ROTR, ISD.ABS, ISD.ABDS, ISD.ABDU,
			ISD.AVGCEILS, ISD.AVGCEILU, ISD.AVGFLOORS, ISD.AVGFLOORU, ISD.BSWAP, ISD.BITREVERSE, ISD.CTLZ, ISD.CTTZ, ISD.CTLZ_ZERO_UNDEF, ISD.CTTZ_ZERO_UNDEF,
			ISD.CTPOP, ISD.SELECT, ISD.VSELECT, ISD.SELECT_CC, ISD.ZERO_EXTEND, ISD.ANY_EXTEND, ISD.TRUNCATE, ISD.SIGN_EXTEND, ISD.FP_TO_SINT, ISD.FP_TO_UINT,
			ISD.FNEG, ISD.FABS, ISD.FMINNUM, ISD.FMAXNUM, ISD.FMINNUM_IEEE, ISD.FMAXNUM_IEEE, ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM,
			ISD.FCOPYSIGN, ISD.FSQRT, ISD.FSIN, ISD.FCOS, ISD.FTAN, ISD.FASIN, ISD.FACOS, ISD.FATAN, ISD.FATAN2, ISD.FSINH, ISD.FCOSH, ISD.FTANH, ISD.FLDEXP,
			ISD.FPOWI, ISD.FPOW, ISD.FLOG, ISD.FLOG2, ISD.FLOG10, ISD.FEXP, ISD.FEXP2, ISD.FEXP10, ISD.FCEIL, ISD.FTRUNC, ISD.FRINT, ISD.FNEARBYINT, ISD.FROUND,
			ISD.FROUNDEVEN, ISD.FFLOOR, ISD.FP_ROUND, ISD.FP_EXTEND, ISD.FPTRUNC_ROUND, ISD.FMA, ISD.SIGN_EXTEND_INREG, ISD.ANY_EXTEND_VECTOR_INREG,
			ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG, ISD.SMIN, ISD.SMAX, ISD.UMIN, ISD.UMAX, ISD.SMUL_LOHI, ISD.UMUL_LOHI, ISD.SADDO,
			ISD.UADDO, ISD.SSUBO, ISD.USUBO, ISD.SMULO, ISD.UMULO, ISD.FCANONICALIZE, ISD.FFREXP, ISD.FMODF, ISD.FSINCOS, ISD.FSINCOSPI, ISD.SADDSAT, ISD.UADDSAT,
			ISD.SSUBSAT, ISD.USUBSAT, ISD.SSHLSAT, ISD.USHLSAT, ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT, ISD.MGATHER, ISD.VECTOR_COMPRESS, ISD.SCMP, ISD.UCMP,
			ISD.LOOP_DEPENDENCE_WAR_MASK, ISD.LOOP_DEPENDENCE_RAW_MASK:
			action = mTLI.GetOperationAction(node.mOpcode, node.GetType(0));
		case ISD.SMULFIX, ISD.SMULFIXSAT, ISD.UMULFIX, ISD.UMULFIXSAT, ISD.SDIVFIX, ISD.SDIVFIXSAT, ISD.UDIVFIX, ISD.UDIVFIXSAT:
			int scale = (int)node.GetConstantOperand(2);
			action = mTLI.GetFixedPointOperationAction(node.mOpcode, node.GetType(0), scale);
		case ISD.LROUND, ISD.LLROUND, ISD.LRINT, ISD.LLRINT, ISD.SINT_TO_FP, ISD.UINT_TO_FP, ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND,
			ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR, ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN, ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN, ISD.VECREDUCE_FADD,
			ISD.VECREDUCE_FMAX, ISD.VECREDUCE_FMAXIMUM, ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMINIMUM, ISD.VECREDUCE_FMUL, ISD.VECTOR_FIND_LAST_ACTIVE:
			action = mTLI.GetOperationAction(node.mOpcode, node[0].Type);
		case ISD.VECREDUCE_SEQ_FADD, ISD.VECREDUCE_SEQ_FMUL:
			action = mTLI.GetOperationAction(node.mOpcode, node[1].Type);
		case ISD.SETCC:
			let opVT = node[0].SimpleType;
			let ccCode = ((CondCodeSDNode)node[2].mNode).mCondition;
			action = mTLI.GetCondCodeAction(ccCode, opVT);
			if (action == .Legal)
				action = mTLI.GetOperationAction(node.mOpcode, opVT);
		case ISD.PARTIAL_REDUCE_UMLA, ISD.PARTIAL_REDUCE_SMLA, ISD.PARTIAL_REDUCE_SUMLA, ISD.PARTIAL_REDUCE_FMLA:
			action = mTLI.GetPartialReduceMLAAction(op.Opcode, node.GetType(0), node[1].Type);
		case ISD.VP_ADD, ISD.VP_AND, ISD.VP_SRA, ISD.VP_SRL, ISD.VP_MUL, ISD.VP_OR, ISD.VP_SDIV, ISD.VP_SHL, ISD.VP_SREM, ISD.VP_SUB, ISD.VP_UDIV,
			ISD.VP_UREM, ISD.VP_XOR, ISD.VP_SMIN, ISD.VP_SMAX, ISD.VP_UMIN, ISD.VP_UMAX, ISD.VP_ABS, ISD.VP_BSWAP, ISD.VP_BITREVERSE, ISD.VP_CTPOP,
			ISD.VP_CTLZ, ISD.VP_CTLZ_ZERO_UNDEF, ISD.VP_CTTZ, ISD.VP_CTTZ_ZERO_UNDEF, ISD.VP_FSHL, ISD.VP_FSHR, ISD.VP_SADDSAT, ISD.VP_UADDSAT,
			ISD.VP_SSUBSAT, ISD.VP_USUBSAT, ISD.VP_FADD, ISD.VP_FSUB, ISD.VP_FMUL, ISD.VP_FDIV, ISD.VP_FREM, ISD.VP_FNEG, ISD.VP_FABS, ISD.VP_SQRT,
			ISD.VP_FMA, ISD.VP_FMULADD, ISD.VP_FCOPYSIGN, ISD.VP_FMINNUM, ISD.VP_FMAXNUM, ISD.VP_FMINIMUM, ISD.VP_FMAXIMUM, ISD.VP_FCEIL, ISD.VP_FFLOOR,
			ISD.VP_FROUND, ISD.VP_FROUNDEVEN, ISD.VP_FROUNDTOZERO, ISD.VP_FRINT, ISD.VP_FNEARBYINT, ISD.VP_FP_TO_UINT, ISD.VP_FP_TO_SINT,
			ISD.VP_UINT_TO_FP, ISD.VP_SINT_TO_FP, ISD.VP_FP_ROUND, ISD.VP_FP_EXTEND, ISD.VP_TRUNCATE, ISD.VP_ZERO_EXTEND, ISD.VP_SIGN_EXTEND,
			ISD.VP_PTRTOINT, ISD.VP_INTTOPTR, ISD.VP_LOAD, ISD.VP_LOAD_FF, ISD.EXPERIMENTAL_VP_STRIDED_LOAD, ISD.VP_GATHER, ISD.VP_SELECT, ISD.VP_MERGE,
			ISD.EXPERIMENTAL_VP_SPLICE, ISD.EXPERIMENTAL_VP_REVERSE:
			action = GetVectorPredicationAction(node, node.GetType(0));
		case ISD.VP_CTTZ_ELTS, ISD.VP_CTTZ_ELTS_ZERO_UNDEF, ISD.VP_LRINT, ISD.VP_LLRINT, ISD.VP_SETCC, ISD.VP_IS_FPCLASS:
			let legalizeVT = node[0].Type;
			if (op.Opcode == ISD.VP_SETCC)
			{
				action = mTLI.GetCondCodeAction(((CondCodeSDNode)node[2].mNode).mCondition, legalizeVT.Simple);
				if (action != .Legal)
					break;
			}
			action = GetVectorPredicationAction(node, legalizeVT);
		case ISD.VP_STORE, ISD.EXPERIMENTAL_VP_STRIDED_STORE, ISD.VP_SCATTER, ISD.VP_REDUCE_ADD, ISD.VP_REDUCE_MUL, ISD.VP_REDUCE_AND, ISD.VP_REDUCE_OR,
			ISD.VP_REDUCE_XOR, ISD.VP_REDUCE_SMAX, ISD.VP_REDUCE_SMIN, ISD.VP_REDUCE_UMAX, ISD.VP_REDUCE_UMIN, ISD.VP_REDUCE_FMAX, ISD.VP_REDUCE_FMIN,
			ISD.VP_REDUCE_FMAXIMUM, ISD.VP_REDUCE_FMINIMUM, ISD.VP_REDUCE_FADD, ISD.VP_REDUCE_SEQ_FADD, ISD.VP_REDUCE_FMUL, ISD.VP_REDUCE_SEQ_FMUL:
			action = GetVectorPredicationAction(node, node[1].Type);
		default:
			return TranslateLegalizeResults(op, node);
		}
		let resultVals = scope List<SDValue>();
		switch (action)
		{
		case .Promote:
			Promote(node, resultVals);
		case .Legal:
			break;
		case .Custom:
			if (LowerOperationWrapper(node, resultVals))
				break;
			fallthrough;
		case .Expand:
			Expand(node, resultVals);
		default:
			CodeGenError.Fatal("This action is not supported yet!");
		}
		if (resultVals.IsEmpty)
			return TranslateLegalizeResults(op, node);
		mChanged = true;
		return RecursivelyLegalizeResults(op, resultVals);
	}

	/// FIXME: This is very similar to TargetLowering::LowerOperationWrapper. Can we
	bool LowerOperationWrapper(SDNode node, List<SDValue> results)
	{
		let res = mTLI.LowerOperation(SDValue(node, 0), mDAG);
		if (res.mNode == null)
			return false;
		if (res == SDValue(node, 0))
			return true;
		if (node.NumValues == 1)
		{
			results.Add(res);
			return true;
		}
		// If the original node has multiple results, then the return node should
		// have the same number of results.
		let e = node.NumValues;
		for (int i = 0; i != e; i++)
			results.Add(res.GetValue(i));
		return true;
	}

	void PromoteSETCC(SDNode node, List<SDValue> results)
	{
		let vecVT = node[0].SimpleType;
		let newVecVT = mTLI.GetTypeToPromoteTo(node.mOpcode, vecVT);
		int32 extOp = vecVT.IsFloatingPoint ? ISD.FP_EXTEND : ISD.ANY_EXTEND;
		SDLoc loc = node;
		let operands = scope List<SDValue>()..Resize(node.NumOperands);
		operands[0] = mDAG.GetNode(extOp, loc, newVecVT, node[0]);
		operands[1] = mDAG.GetNode(extOp, loc, newVecVT, node[1]);
		operands[2] = node[2];
		if (node.mOpcode == ISD.VP_SETCC)
		{
			operands[3] = node[3];
			operands[4] = node[4];
		}
		let res = mDAG.GetNode(node.mOpcode, loc, node.GetSimpleType(0), operands, node.mFlags);
		results.Add(res);
	}

	void PromoteSTRICT(SDNode node, List<SDValue> results)
	{
		let vecVT = node[1].SimpleType;
		let newVecVT = mTLI.GetTypeToPromoteTo(node.mOpcode, vecVT);
		SDLoc loc = node;
		let operands = scope List<SDValue>()..Resize(node.NumOperands);
		let chains = scope List<SDValue>();
		for (int j = 1; j != node.NumOperands; j++)
		{
			if (node[j].Type.IsVector && !(ISD.IsVPOpcode(node.mOpcode) && ((ISD.GetVPMaskIndex(node.mOpcode) ?? -1) == j)))
			{
				// promote the vector operand.
				let ext = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, mDAG.GetVTList(newVecVT, MVT.Other), SDValue[?](node[0], node[j]));
				operands[j] = ext.GetValue(0);
				chains.Add(ext.GetValue(1));
			}
			else
				operands[j] = node[j];
		}
		// Skip no vector operand.
		let vts = mDAG.GetVTList(newVecVT, node.GetType(1));
		operands[0] = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, chains);
		let res = mDAG.GetNode(node.mOpcode, loc, vts, operands, node.mFlags);
		let round = mDAG.GetNode(ISD.STRICT_FP_ROUND, loc, mDAG.GetVTList(vecVT, MVT.Other), SDValue[?](res.GetValue(1), res.GetValue(0), mDAG.GetIntPtrConstant(0,
			loc, true)));
		results.Add(round.GetValue(0));
		results.Add(round.GetValue(1));
	}

	void PromoteFloatVECREDUCE(SDNode node, List<SDValue> results, bool nonArithmetic)
	{
		let opVT = node[0].SimpleType;
		let newOpVT = mTLI.GetTypeToPromoteTo(node.mOpcode, opVT);
		SDLoc loc = node;
		let newOp = mDAG.GetNode(ISD.FP_EXTEND, loc, newOpVT, node[0]);
		let rdx = mDAG.GetNode(node.mOpcode, loc, newOpVT.Scalar, newOp, node.mFlags);
		let res = mDAG.GetNode(ISD.FP_ROUND, loc, node.GetType(0), rdx, mDAG.GetIntPtrConstant(nonArithmetic ? 1 : 0, loc, true));
		results.Add(res);
	}

	void PromoteVECTORCOMPRESS(SDNode node, List<SDValue> results)
	{
		SDLoc loc = node;
		let type = node.GetType(0);
		let promotedVT = mTLI.GetTypeToPromoteTo(node.mOpcode, type.Simple);
		var vec = node[0];
		var mask = node[1];
		var passthru = node[2];
		if (type.IsInteger)
		{
			vec = mDAG.GetNode(ISD.ANY_EXTEND, loc, promotedVT, vec);
			mask = mTLI.PromoteTargetBoolean(mDAG, mask, promotedVT);
			passthru = mDAG.GetNode(ISD.ANY_EXTEND, loc, promotedVT, passthru);
		}
		else
		{
			vec = mDAG.GetBitcast(promotedVT, vec);
			passthru = mDAG.GetBitcast(promotedVT, passthru);
		}
		var result = mDAG.GetNode(ISD.VECTOR_COMPRESS, loc, promotedVT, vec, mask, passthru);
		result = type.IsInteger ? mDAG.GetNode(ISD.TRUNCATE, loc, type, result) : mDAG.GetBitcast(type, result);
		results.Add(result);
	}

	void Promote(SDNode node, List<SDValue> results)
	{
		switch (node.mOpcode)
		{
		case ISD.SINT_TO_FP, ISD.UINT_TO_FP, ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP:
			PromoteINTTOFP(node, results);
			return;
		case ISD.FP_TO_UINT, ISD.FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.STRICT_FP_TO_SINT:
			PromoteFPTOINT(node, results);
			return;
		case ISD.VP_SETCC, ISD.SETCC:
			PromoteSETCC(node, results);
			return;
		case ISD.STRICT_FADD, ISD.STRICT_FSUB, ISD.STRICT_FMUL, ISD.STRICT_FDIV, ISD.STRICT_FSQRT, ISD.STRICT_FMA:
			PromoteSTRICT(node, results);
			return;
		case ISD.VECREDUCE_FADD:
			PromoteFloatVECREDUCE(node, results, false);
			return;
		case ISD.VECREDUCE_FMAX, ISD.VECREDUCE_FMAXIMUM, ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMINIMUM:
			PromoteFloatVECREDUCE(node, results, true);
			return;
		case ISD.VECTOR_COMPRESS:
			PromoteVECTORCOMPRESS(node, results);
			return;
		case ISD.FP_ROUND, ISD.FP_EXTEND:
			Runtime.FatalError("Don't know how to promote this operation!");
		case ISD.VP_FABS, ISD.VP_FCOPYSIGN, ISD.VP_FNEG:
			Runtime.FatalError("These operations should not be promoted");
		}
		// There are currently two cases of vector promotion:
		// 1) Bitcasting a vector of integers to a different type to a vector of the
		//    same overall length. For example, x86 promotes ISD::AND v2i32 to v1i64.
		// 2) Extending a vector of floats to a vector of the same number of larger
		//    floats. For example, AArch64 promotes ISD::FADD on v4f16 to v4f32.
		let type = node.GetSimpleType(0);
		let nvt = mTLI.GetTypeToPromoteTo(node.mOpcode, type);
		SDLoc loc = node;
		let operands = scope List<SDValue>()..Resize(node.NumOperands);
		for (int j = 0; j != node.NumOperands; j++)
		{
			// Do not promote the mask operand of a VP OP.
			let skipPromote = ISD.IsVPOpcode(node.mOpcode) && ((ISD.GetVPMaskIndex(node.mOpcode) ?? -1) == j);
			if (node[j].Type.IsVector && !skipPromote)
			{
				if (node[j].Type.Scalar.IsFloatingPoint && nvt.IsVector && nvt.Scalar.IsFloatingPoint)
				{
					if (ISD.IsVPOpcode(node.mOpcode))
					{
						let evlIdx = ISD.GetVPExplicitVectorLengthIndex(node.mOpcode).Value;
						let maskIdx = ISD.GetVPMaskIndex(node.mOpcode).Value;
						operands[j] = mDAG.GetNode(ISD.VP_FP_EXTEND, loc, nvt, node[j], node[maskIdx], node[evlIdx]);
					}
					else
						operands[j] = mDAG.GetNode(ISD.FP_EXTEND, loc, nvt, node[j]);
				}
				else
					operands[j] = mDAG.GetNode(ISD.BITCAST, loc, nvt, node[j]);
			}
			else
				operands[j] = node[j];
		}
		var res = mDAG.GetNode(node.mOpcode, loc, nvt, operands, node.mFlags);
		if ((type.IsFloatingPoint && nvt.IsFloatingPoint) || (type.IsVector && type.Scalar.IsFloatingPoint && nvt.IsVector && nvt.Scalar.IsFloatingPoint))
		{
			if (ISD.IsVPOpcode(node.mOpcode))
			{
				let evlIdx = ISD.GetVPExplicitVectorLengthIndex(node.mOpcode).Value;
				let maskIdx = ISD.GetVPMaskIndex(node.mOpcode).Value;
				res = mDAG.GetNode(ISD.VP_FP_ROUND, loc, type, res, node[maskIdx], node[evlIdx]);
			}
			else
				res = mDAG.GetNode(ISD.FP_ROUND, loc, type, res, mDAG.GetIntPtrConstant(0, loc, true));
		}
		else
			res = mDAG.GetNode(ISD.BITCAST, loc, type, res);
		results.Add(res);
	}

	void PromoteINTTOFP(SDNode node, List<SDValue> results)
	{
		// INT_TO_FP operations may require the input operand be promoted even
		// when the type is otherwise legal.
		let isStrict = node.IsStrictFPOpcode;
		let type = (node[isStrict ? 1 : 0]).SimpleType;
		let nvt = mTLI.GetTypeToPromoteTo(node.mOpcode, type);
		SDLoc loc = node;
		let operands = scope List<SDValue>()..Resize(node.NumOperands);
		int32 opc = ((node.mOpcode == ISD.UINT_TO_FP) || (node.mOpcode == ISD.STRICT_UINT_TO_FP)) ? ISD.ZERO_EXTEND : ISD.SIGN_EXTEND;
		for (int j = 0; j != node.NumOperands; j++)
		{
			if (node[j].Type.IsVector)
				operands[j] = mDAG.GetNode(opc, loc, nvt, node[j]);
			else
				operands[j] = node[j];
		}
		if (isStrict)
		{
			let res = mDAG.GetNode(node.mOpcode, loc, mDAG.GetVTList(node.GetType(0), MVT.Other), operands);
			results.Add(res);
			results.Add(res.GetValue(1));
			return;
		}
		let res = mDAG.GetNode(node.mOpcode, loc, node.GetType(0), operands);
		results.Add(res);
	}

	/// For FP_TO_INT we promote the result type to a vector type with wider
	/// elements and then truncate the result.  This is different from the default
	/// PromoteVector which uses bitcast to promote thus assumning that the
	/// promoted vector type has the same overall size.
	void PromoteFPTOINT(SDNode node, List<SDValue> results)
	{
		let type = node.GetSimpleType(0);
		let nvt = mTLI.GetTypeToPromoteTo(node.mOpcode, type);
		let isStrict = node.IsStrictFPOpcode;
		int32 newOpc = node.mOpcode;
		// Change FP_TO_UINT to FP_TO_SINT if possible.
		// TODO: Should we only do this if FP_TO_UINT itself isn't legal?
		if ((newOpc == ISD.FP_TO_UINT) && mTLI.IsOperationLegalOrCustom(ISD.FP_TO_SINT, nvt))
			newOpc = ISD.FP_TO_SINT;
		if ((newOpc == ISD.STRICT_FP_TO_UINT) && mTLI.IsOperationLegalOrCustom(ISD.STRICT_FP_TO_SINT, nvt))
			newOpc = ISD.STRICT_FP_TO_SINT;
		SDLoc loc = node;
		SDValue promoted = default;
		SDValue chain = default;
		if (isStrict)
		{
			promoted = mDAG.GetNode(newOpc, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](node[0], node[1]));
			chain = promoted.GetValue(1);
		}
		else
			promoted = mDAG.GetNode(newOpc, loc, nvt, node[0]);
		// Assert that the converted value fits in the original type.  If it doesn't
		// (eg: because the value being converted is too big), then the result of the
		// original operation was undefined anyway, so the assert is still correct.
		if ((node.mOpcode == ISD.FP_TO_UINT) || (node.mOpcode == ISD.STRICT_FP_TO_UINT))
			newOpc = ISD.AssertZext;
		else
			newOpc = ISD.AssertSext;
		promoted = mDAG.GetNode(newOpc, loc, nvt, promoted, mDAG.GetValueType(type.Scalar));
		promoted = mDAG.GetNode(ISD.TRUNCATE, loc, type, promoted);
		results.Add(promoted);
		if (isStrict)
			results.Add(chain);
	}

	(SDValue, SDValue) ExpandLoad(SDNode n)
	{
		let ld = (LoadSDNode)n;
		return mTLI.ScalarizeVectorLoad(ld, mDAG);
	}

	SDValue ExpandStore(SDNode n)
	{
		let st = (StoreSDNode)n;
		let tf = mTLI.ScalarizeVectorStore(st, mDAG);
		return tf;
	}

	void Expand(SDNode node, List<SDValue> results)
	{
		switch (node.mOpcode)
		{
		case ISD.LOAD:
			let tmp = ExpandLoad(node);
			results.Add(tmp.0);
			results.Add(tmp.1);
			return;
		case ISD.STORE:
			results.Add(ExpandStore(node));
			return;
		case ISD.MERGE_VALUES:
			let e = node.NumValues;
			for (int i = 0; i != e; i++)
				results.Add(node[i]);
			return;
		case ISD.SIGN_EXTEND_INREG:
			let expanded = ExpandSEXTINREG(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.ANY_EXTEND_VECTOR_INREG:
			results.Add(ExpandANYEXTENDVECTORINREG(node));
			return;
		case ISD.SIGN_EXTEND_VECTOR_INREG:
			results.Add(ExpandSIGNEXTENDVECTORINREG(node));
			return;
		case ISD.ZERO_EXTEND_VECTOR_INREG:
			results.Add(ExpandZEROEXTENDVECTORINREG(node));
			return;
		case ISD.BSWAP:
			let expanded = ExpandBSWAP(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.VP_BSWAP:
			results.Add(mTLI.ExpandVPBSWAP(node, mDAG));
			return;
		case ISD.VSELECT:
			let expanded = ExpandVSELECT(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.VP_SELECT:
			let expanded = ExpandVPSELECT(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.VP_SREM, ISD.VP_UREM:
			let expanded = ExpandVPREM(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.VP_FNEG:
			let expanded = ExpandVPFNEG(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.VP_FABS:
			let expanded = ExpandVPFABS(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.VP_FCOPYSIGN:
			let expanded = ExpandVPFCOPYSIGN(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.SELECT:
			let expanded = ExpandSELECT(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.SELECT_CC:
			if (node.GetType(0).IsScalableVector)
			{
				let condVT = mTLI.GetSetCCResultType(mDAG.mDataLayout, node.GetType(0));
				let setCC = mDAG.GetNode(ISD.SETCC, node, condVT, node[0], node[1], node[4]);
				results.Add(mDAG.GetSelect(node, node.GetType(0), setCC, node[2], node[3]));
				return;
			}
		case ISD.FP_TO_UINT:
			ExpandFPTOUINT(node, results);
			return;
		case ISD.UINT_TO_FP:
			ExpandUINTTOFLOAT(node, results);
			return;
		case ISD.FNEG:
			let expanded = ExpandFNEG(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.FABS:
			let expanded = ExpandFABS(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.FCOPYSIGN:
			let expanded = ExpandFCOPYSIGN(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.FSUB:
			ExpandFSUB(node, results);
			return;
		case ISD.SETCC, ISD.VP_SETCC:
			ExpandSETCC(node, results);
			return;
		case ISD.ABS:
			let expanded = mTLI.ExpandABS(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.ABDS, ISD.ABDU:
			let expanded = mTLI.ExpandABD(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.AVGCEILS, ISD.AVGCEILU, ISD.AVGFLOORS, ISD.AVGFLOORU:
			let expanded = mTLI.ExpandAVG(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.BITREVERSE:
			let expanded = ExpandBITREVERSE(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.VP_BITREVERSE:
			let expanded = mTLI.ExpandVPBITREVERSE(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.CTPOP:
			let expanded = mTLI.ExpandCTPOP(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.VP_CTPOP:
			let expanded = mTLI.ExpandVPCTPOP(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.CTLZ, ISD.CTLZ_ZERO_UNDEF:
			let expanded = mTLI.ExpandCTLZ(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.VP_CTLZ, ISD.VP_CTLZ_ZERO_UNDEF:
			let expanded = mTLI.ExpandVPCTLZ(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.CTTZ, ISD.CTTZ_ZERO_UNDEF:
			let expanded = mTLI.ExpandCTTZ(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.VP_CTTZ, ISD.VP_CTTZ_ZERO_UNDEF:
			let expanded = mTLI.ExpandVPCTTZ(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.FSHL, ISD.VP_FSHL, ISD.FSHR, ISD.VP_FSHR:
			let expanded = mTLI.ExpandFunnelShift(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.CLMUL, ISD.CLMULR, ISD.CLMULH:
			let expanded = mTLI.ExpandCLMUL(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.ROTL, ISD.ROTR:
			let expanded = mTLI.ExpandROT(node, false, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.FMINNUM, ISD.FMAXNUM:
			let expanded = mTLI.ExpandFMINNUMFMAXNUM(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.FMINIMUM, ISD.FMAXIMUM:
			results.Add(mTLI.ExpandFMINIMUMFMAXIMUM(node, mDAG));
			return;
		case ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM:
			results.Add(mTLI.ExpandFMINIMUMNUMFMAXIMUMNUM(node, mDAG));
			return;
		case ISD.SMIN, ISD.SMAX, ISD.UMIN, ISD.UMAX:
			let expanded = mTLI.ExpandIntMINMAX(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.UADDO, ISD.USUBO:
			ExpandUADDSUBO(node, results);
			return;
		case ISD.SADDO, ISD.SSUBO:
			ExpandSADDSUBO(node, results);
			return;
		case ISD.UMULO, ISD.SMULO:
			ExpandMULO(node, results);
			return;
		case ISD.USUBSAT, ISD.SSUBSAT, ISD.UADDSAT, ISD.SADDSAT:
			let expanded = mTLI.ExpandAddSubSat(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.USHLSAT, ISD.SSHLSAT:
			let expanded = mTLI.ExpandShlSat(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			if (node.GetType(0).IsScalableVector)
			{
				let expanded = mTLI.ExpandFPTOINTSAT(node, mDAG);
				if (expanded.IsValid)
				{
					results.Add(expanded);
					return;
				}
			}
		case ISD.SMULFIX, ISD.UMULFIX:
			let expanded = mTLI.ExpandFixedPointMul(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.SMULFIXSAT, ISD.UMULFIXSAT:
			break;
		case ISD.SDIVFIX, ISD.UDIVFIX:
			ExpandFixedPointDiv(node, results);
			return;
		case ISD.SDIVFIXSAT, ISD.UDIVFIXSAT:
			break;
		case ISD.STRICT_FADD, ISD.STRICT_FSUB, ISD.STRICT_FMUL, ISD.STRICT_FDIV, ISD.STRICT_FREM, ISD.STRICT_FP_EXTEND, ISD.STRICT_SINT_TO_FP,
			ISD.STRICT_UINT_TO_FP, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.STRICT_FP_ROUND, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS, ISD.STRICT_FACOS,
			ISD.STRICT_FASIN, ISD.STRICT_FATAN, ISD.STRICT_FATAN2, ISD.STRICT_FCEIL, ISD.STRICT_FCOS, ISD.STRICT_FCOSH, ISD.STRICT_FEXP, ISD.STRICT_FEXP2,
			ISD.STRICT_FFLOOR, ISD.STRICT_FMA, ISD.STRICT_FLOG, ISD.STRICT_FLOG10, ISD.STRICT_FLOG2, ISD.STRICT_LRINT, ISD.STRICT_LLRINT, ISD.STRICT_LROUND,
			ISD.STRICT_LLROUND, ISD.STRICT_FMAXNUM, ISD.STRICT_FMINNUM, ISD.STRICT_FMAXIMUM, ISD.STRICT_FMINIMUM, ISD.STRICT_FNEARBYINT, ISD.STRICT_FPOW,
			ISD.STRICT_FPOWI, ISD.STRICT_FLDEXP, ISD.STRICT_FRINT, ISD.STRICT_FROUND, ISD.STRICT_FROUNDEVEN, ISD.STRICT_FSIN, ISD.STRICT_FSINH, ISD.STRICT_FSQRT,
			ISD.STRICT_FTAN, ISD.STRICT_FTANH, ISD.STRICT_FTRUNC:
			ExpandStrictFPOp(node, results);
			return;
		case ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND, ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR, ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN,
			ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN, ISD.VECREDUCE_FADD, ISD.VECREDUCE_FMUL, ISD.VECREDUCE_FMAX, ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMAXIMUM,
			ISD.VECREDUCE_FMINIMUM:
			results.Add(mTLI.ExpandVecReduce(node, mDAG));
			return;
		case ISD.PARTIAL_REDUCE_UMLA, ISD.PARTIAL_REDUCE_SMLA, ISD.PARTIAL_REDUCE_SUMLA, ISD.PARTIAL_REDUCE_FMLA:
			results.Add(mTLI.ExpandPartialReduceMLA(node, mDAG));
			return;
		case ISD.VECREDUCE_SEQ_FADD, ISD.VECREDUCE_SEQ_FMUL:
			results.Add(mTLI.ExpandVecReduceSeq(node, mDAG));
			return;
		case ISD.SREM, ISD.UREM:
			ExpandREM(node, results);
			return;
		case ISD.VP_MERGE:
			let expanded = ExpandVPMERGE(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		case ISD.FREM:
			let lc = RTLIB.GetFP("REM", node.GetType(0));
			if (TryExpandVecMathCall(node, lc, results))
				return;
		case ISD.FSINCOS, ISD.FSINCOSPI:
			let type = node.GetType(0);
			let lc = (node.mOpcode == ISD.FSINCOS) ? RTLIB.GetFP("SINCOS", type) : RTLIB.GetFP("SINCOSPI", type);
			if ((lc != RTLIB.UNKNOWN_LIBCALL) && mTLI.ExpandMultipleResultFPLibCall(mDAG, lc, node, results))
				return;
			// TODO: Try to see if there's a narrower call available to use before
			// scalarizing.
		case ISD.FMODF:
			let type = node.GetType(0);
			let lc = RTLIB.GetFP("MODF", type);
			if ((lc != RTLIB.UNKNOWN_LIBCALL) && mTLI.ExpandMultipleResultFPLibCall(mDAG, lc, node, results, 0))
				return;
		case ISD.VECTOR_COMPRESS:
			results.Add(mTLI.ExpandVECTORCOMPRESS(node, mDAG));
			return;
		case ISD.VECTOR_FIND_LAST_ACTIVE:
			results.Add(mTLI.ExpandVectorFindLastActive(node, mDAG));
			return;
		case ISD.SCMP, ISD.UCMP:
			results.Add(mTLI.ExpandCMP(node, mDAG));
			return;
		case ISD.LOOP_DEPENDENCE_WAR_MASK, ISD.LOOP_DEPENDENCE_RAW_MASK:
			results.Add(ExpandLOOPDEPENDENCEMASK(node));
			return;
		case ISD.FADD, ISD.FMUL, ISD.FMA, ISD.FDIV, ISD.FCEIL, ISD.FFLOOR, ISD.FNEARBYINT, ISD.FRINT, ISD.FROUND, ISD.FROUNDEVEN, ISD.FTRUNC, ISD.FSQRT:
			let expanded = mTLI.ExpandVectorNaryOpBySplitting(node, mDAG);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				return;
			}
		}
		let unrolled = mDAG.UnrollVectorOp(node);
		if (node.NumValues == 1)
			results.Add(unrolled);
		else
		{
			let e = unrolled.mNode.NumValues;
			for (int i = 0; i != e; i++)
				results.Add(unrolled.GetValue(i));
		}
	}

	SDValue ExpandSELECT(SDNode node)
	{
		// Lower a select instruction where the condition is a scalar and the
		// operands are vectors. Lower this select to VSELECT and implement it
		// using XOR AND OR. The selector bit is broadcasted.
		let type = node.GetType(0);
		SDLoc loc = node;
		var mask = node[0];
		var op1 = node[1];
		var op2 = node[2];
		// If we can't even use the basic vector operations of
		// AND,OR,XOR, we will have to scalarize the op.
		// Notice that the operation may be 'promoted' which means that it is
		// 'bitcasted' to another type which is handled.
		// Also, we need to be able to construct a splat vector using either
		// BUILD_VECTOR or SPLAT_VECTOR.
		// FIXME: Should we also permit fixed-length SPLAT_VECTOR as a fallback to
		// BUILD_VECTOR?
		if ((mTLI.GetOperationAction(ISD.AND, type) == .Expand) || (mTLI.GetOperationAction(ISD.XOR, type) == .Expand) ||
			(mTLI.GetOperationAction(ISD.OR, type) == .Expand) ||
			(mTLI.GetOperationAction(type.IsFixedLengthVector ? ISD.BUILD_VECTOR : ISD.SPLAT_VECTOR, type) == .Expand))
			return default;
		// Generate a mask operand.
		let maskTy = type.ChangeVectorElementTypeToInteger();
		// What is the size of each element in the vector mask.
		let bitTy = maskTy.Scalar;
		mask = mDAG.GetSelect(loc, bitTy, mask, mDAG.GetAllOnesConstant(loc, bitTy), mDAG.GetConstant(0, loc, bitTy));
		// Broadcast the mask so that the entire vector is all one or all zero.
		mask = mDAG.GetSplat(maskTy, loc, mask);
		// Bitcast the operands to be the same type as the mask.
		// This is needed when we select between FP types because
		// the mask is a vector of integers.
		op1 = mDAG.GetNode(ISD.BITCAST, loc, maskTy, op1);
		op2 = mDAG.GetNode(ISD.BITCAST, loc, maskTy, op2);
		let notMask = mDAG.GetNot(loc, mask, maskTy);
		op1 = mDAG.GetNode(ISD.AND, loc, maskTy, op1, mask);
		op2 = mDAG.GetNode(ISD.AND, loc, maskTy, op2, notMask);
		let val = mDAG.GetNode(ISD.OR, loc, maskTy, op1, op2);
		return mDAG.GetNode(ISD.BITCAST, loc, node.GetType(0), val);
	}

	SDValue ExpandSEXTINREG(SDNode node)
	{
		let type = node.GetType(0);
		// Make sure that the SRA and SHL instructions are available.
		if ((mTLI.GetOperationAction(ISD.SRA, type) == .Expand) || (mTLI.GetOperationAction(ISD.SHL, type) == .Expand))
			return default;
		SDLoc loc = node;
		let origTy = ((VTSDNode)node[1].mNode).mVT;
		int bw = type.ScalarBits;
		int origBW = origTy.ScalarBits;
		let shiftSz = mDAG.GetConstant((uint64)(bw - origBW), loc, type);
		let op = mDAG.GetNode(ISD.SHL, loc, type, node[0], shiftSz);
		return mDAG.GetNode(ISD.SRA, loc, type, op, shiftSz);
	}

	/// Generically expand a vector anyext in register to a shuffle of the relevant
	/// lanes into the appropriate locations, with other lanes left undef.
	SDValue ExpandANYEXTENDVECTORINREG(SDNode node)
	{
		SDLoc loc = node;
		let type = node.GetType(0);
		let numElements = type.Count;
		var src = node[0];
		var srcVT = src.Type;
		var numSrcElements = srcVT.Count;
		// *_EXTEND_VECTOR_INREG SrcVT can be smaller than VT - so insert the vector
		// into a larger vector type.
		if (srcVT.BitsLE(type))
		{
			numSrcElements = type.Bits / srcVT.ScalarBits;
			srcVT = EVT.Vector(srcVT.Scalar, numSrcElements, srcVT.IsScalableVector);
			src = mDAG.GetInsertSubvector(loc, mDAG.GetUndef(srcVT), src, 0);
		}
		// Build a base mask of undef shuffles.
		let shuffleMask = scope List<int32>();
		shuffleMask.Resize(numSrcElements, -1);
		// Place the extended lanes into the correct locations.
		int extLaneScale = numSrcElements / numElements;
		int endianOffset = mDAG.mDataLayout.mBigEndian ? (extLaneScale - 1) : 0;
		for (int i = 0; i < numElements; i++)
			shuffleMask[(i * extLaneScale) + endianOffset] = (int32)i;
		return mDAG.GetNode(ISD.BITCAST, loc, type, mDAG.GetVectorShuffle(srcVT, loc, src, mDAG.GetUndef(srcVT), shuffleMask));
	}

	SDValue ExpandSIGNEXTENDVECTORINREG(SDNode node)
	{
		SDLoc loc = node;
		let type = node.GetType(0);
		let src = node[0];
		let srcVT = src.Type;
		// First build an any-extend node which can be legalized above when we
		// recurse through it.
		let op = mDAG.GetNode(ISD.ANY_EXTEND_VECTOR_INREG, loc, type, src);
		// Now we need sign extend. Do this by shifting the elements. Even if these
		// aren't legal operations, they have a better chance of being legalized
		// without full scalarization than the sign extension does.
		int eltWidth = type.ScalarBits;
		int srcEltWidth = srcVT.ScalarBits;
		let shiftAmount = mDAG.GetConstant((uint64)(eltWidth - srcEltWidth), loc, type);
		return mDAG.GetNode(ISD.SRA, loc, type, mDAG.GetNode(ISD.SHL, loc, type, op, shiftAmount), shiftAmount);
	}

	/// Generically expand a vector zext in register to a shuffle of the relevant
	/// lanes into the appropriate locations, a blend of zero into the high bits,
	/// and a bitcast to the wider element type.
	SDValue ExpandZEROEXTENDVECTORINREG(SDNode node)
	{
		SDLoc loc = node;
		let type = node.GetType(0);
		let numElements = type.Count;
		var src = node[0];
		var srcVT = src.Type;
		var numSrcElements = srcVT.Count;
		// *_EXTEND_VECTOR_INREG SrcVT can be smaller than VT - so insert the vector
		// into a larger vector type.
		if (srcVT.BitsLE(type))
		{
			numSrcElements = type.Bits / srcVT.ScalarBits;
			srcVT = EVT.Vector(srcVT.Scalar, numSrcElements, srcVT.IsScalableVector);
			src = mDAG.GetInsertSubvector(loc, mDAG.GetUndef(srcVT), src, 0);
		}
		// Build up a zero vector to blend into this one.
		let zero = mDAG.GetConstant(0, loc, srcVT);
		// Shuffle the incoming lanes into the correct position, and pull all other
		// lanes from the zero vector.
		let shuffleMask = scope List<int32>();
		for (int i < numSrcElements)
			shuffleMask.Add((int32)i);
		int extLaneScale = numSrcElements / numElements;
		int endianOffset = mDAG.mDataLayout.mBigEndian ? (extLaneScale - 1) : 0;
		for (int i = 0; i < numElements; i++)
			shuffleMask[(i * extLaneScale) + endianOffset] = (int32)(numSrcElements + i);
		return mDAG.GetNode(ISD.BITCAST, loc, type, mDAG.GetVectorShuffle(srcVT, loc, zero, src, shuffleMask));
	}

	static void CreateBSWAPShuffleMask(EVT type, List<int32> shuffleMask)
	{
		int scalarSizeInBytes = type.ScalarBits / 8;
		let e = type.Count;
		for (int i = 0; i != e; i++)
		{
			for (int j = scalarSizeInBytes - 1; j >= 0; j--)
				shuffleMask.Add((int32)((i * scalarSizeInBytes) + j));
		}
	}

	SDValue ExpandBSWAP(SDNode node)
	{
		let type = node.GetType(0);
		// Scalable vectors can't use shuffle expansion.
		if (type.IsScalableVector)
			return mTLI.ExpandBSWAP(node, mDAG);
		// Generate a byte wise shuffle mask for the BSWAP.
		let shuffleMask = scope List<int32>();
		CreateBSWAPShuffleMask(type, shuffleMask);
		let byteVT = EVT.Vector(MVT.i8, shuffleMask.Count);
		// Only emit a shuffle if the mask is legal.
		if (mTLI.IsShuffleMaskLegal(shuffleMask, byteVT))
		{
			SDLoc loc = node;
			var op = mDAG.GetNode(ISD.BITCAST, loc, byteVT, node[0]);
			op = mDAG.GetVectorShuffle(byteVT, loc, op, mDAG.GetUndef(byteVT), shuffleMask);
			return mDAG.GetNode(ISD.BITCAST, loc, type, op);
		}
		// If we have the appropriate vector bit operations, it is better to use them
		// than unrolling and expanding each component.
		if (mTLI.IsOperationLegalOrCustom(ISD.SHL, type) && mTLI.IsOperationLegalOrCustom(ISD.SRL, type) &&
			mTLI.IsOperationLegalOrCustomOrPromote(ISD.AND, type) && mTLI.IsOperationLegalOrCustomOrPromote(ISD.OR, type))
			return mTLI.ExpandBSWAP(node, mDAG);
		// Otherwise let the caller unroll.
		return default;
	}

	SDValue ExpandBITREVERSE(SDNode node)
	{
		let type = node.GetType(0);
		// We can't unroll or use shuffles for scalable vectors.
		if (type.IsScalableVector)
			return mTLI.ExpandBITREVERSE(node, mDAG);
		// If we have the scalar operation, it's probably cheaper to unroll it.
		if (mTLI.IsOperationLegalOrCustom(ISD.BITREVERSE, type.Scalar))
			return default;
		// If the vector element width is a whole number of bytes, test if its legal
		// to BSWAP shuffle the bytes and then perform the BITREVERSE on the byte
		// vector. This greatly reduces the number of bit shifts necessary.
		int scalarSizeInBits = type.ScalarBits;
		if ((scalarSizeInBits > 8) && ((scalarSizeInBits % 8) == 0))
		{
			let bswapMask = scope List<int32>();
			CreateBSWAPShuffleMask(type, bswapMask);
			let byteVT = EVT.Vector(MVT.i8, bswapMask.Count);
			if (mTLI.IsShuffleMaskLegal(bswapMask, byteVT) && (mTLI.IsOperationLegalOrCustom(ISD.BITREVERSE, byteVT) ||
				(mTLI.IsOperationLegalOrCustom(ISD.SHL, byteVT) && mTLI.IsOperationLegalOrCustom(ISD.SRL, byteVT) &&
				mTLI.IsOperationLegalOrCustomOrPromote(ISD.AND, byteVT) && mTLI.IsOperationLegalOrCustomOrPromote(ISD.OR, byteVT))))
			{
				SDLoc loc = node;
				var op = mDAG.GetNode(ISD.BITCAST, loc, byteVT, node[0]);
				op = mDAG.GetVectorShuffle(byteVT, loc, op, mDAG.GetUndef(byteVT), bswapMask);
				op = mDAG.GetNode(ISD.BITREVERSE, loc, byteVT, op);
				op = mDAG.GetNode(ISD.BITCAST, loc, type, op);
				return op;
			}
		}
		// If we have the appropriate vector bit operations, it is better to use them
		// than unrolling and expanding each component.
		if (mTLI.IsOperationLegalOrCustom(ISD.SHL, type) && mTLI.IsOperationLegalOrCustom(ISD.SRL, type) &&
			mTLI.IsOperationLegalOrCustomOrPromote(ISD.AND, type) && mTLI.IsOperationLegalOrCustomOrPromote(ISD.OR, type))
			return mTLI.ExpandBITREVERSE(node, mDAG);
		// Otherwise unroll.
		return default;
	}

	SDValue ExpandVSELECT(SDNode node)
	{
		// Implement VSELECT in terms of XOR, AND, OR
		// on platforms which do not support blend natively.
		SDLoc loc = node;
		let mask = node[0];
		var op1 = node[1];
		var op2 = node[2];
		let type = mask.Type;
		// If we can't even use the basic vector operations of
		// AND,OR,XOR, we will have to scalarize the op.
		// Notice that the operation may be 'promoted' which means that it is
		// 'bitcasted' to another type which is handled.
		if ((mTLI.GetOperationAction(ISD.AND, type) == .Expand) || (mTLI.GetOperationAction(ISD.XOR, type) == .Expand) ||
			(mTLI.GetOperationAction(ISD.OR, type) == .Expand))
			return default;
		// This operation also isn't safe with AND, OR, XOR when the boolean type is
		// 0/1 and the select operands aren't also booleans, as we need an all-ones
		// vector constant to mask with.
		// FIXME: Sign extend 1 to all ones if that's legal on the target.
		let boolContents = mTLI.GetBooleanContents(op1.Type);
		if ((boolContents != BooleanContent.ZeroOrNegativeOne) && !((boolContents == BooleanContent.ZeroOrOne) && (op1.Type.Scalar == MVT.i1)))
			return default;
		// If the mask and the type are different sizes, unroll the vector op. This
		// can occur when getSetCCResultType returns something that is different in
		// size from the operand types. For example, v4i8 = select v4i32, v4i8, v4i8.
		if (type.Bits != op1.Bits)
			return default;
		// Bitcast the operands to be the same type as the mask.
		// This is needed when we select between FP types because
		// the mask is a vector of integers.
		op1 = mDAG.GetNode(ISD.BITCAST, loc, type, op1);
		op2 = mDAG.GetNode(ISD.BITCAST, loc, type, op2);
		let notMask = mDAG.GetNot(loc, mask, type);
		op1 = mDAG.GetNode(ISD.AND, loc, type, op1, mask);
		op2 = mDAG.GetNode(ISD.AND, loc, type, op2, notMask);
		let val = mDAG.GetNode(ISD.OR, loc, type, op1, op2);
		return mDAG.GetNode(ISD.BITCAST, loc, node.GetType(0), val);
	}

	SDValue ExpandVPSELECT(SDNode node)
	{
		// Implement VP_SELECT in terms of VP_XOR, VP_AND and VP_OR on platforms which
		// do not support it natively.
		SDLoc loc = node;
		let mask = node[0];
		var op1 = node[1];
		var op2 = node[2];
		let evl = node[3];
		let type = mask.Type;
		// If we can't even use the basic vector operations of
		// VP_AND,VP_OR,VP_XOR, we will have to scalarize the op.
		if ((mTLI.GetOperationAction(ISD.VP_AND, type) == .Expand) || (mTLI.GetOperationAction(ISD.VP_XOR, type) == .Expand) ||
			(mTLI.GetOperationAction(ISD.VP_OR, type) == .Expand))
			return default;
		// This operation also isn't safe when the operands aren't also booleans.
		if (op1.Type.Scalar != MVT.i1)
			return default;
		let ones = mDAG.GetAllOnesConstant(loc, type);
		let notMask = mDAG.GetNode(ISD.VP_XOR, loc, type, mask, ones, ones, evl);
		op1 = mDAG.GetNode(ISD.VP_AND, loc, type, op1, mask, ones, evl);
		op2 = mDAG.GetNode(ISD.VP_AND, loc, type, op2, notMask, ones, evl);
		return mDAG.GetNode(ISD.VP_OR, loc, type, op1, op2, ones, evl);
	}

	SDValue ExpandVPMERGE(SDNode node)
	{
		// Implement VP_MERGE in terms of VSELECT. Construct a mask where vector
		// indices less than the EVL/pivot are true. Combine that with the original
		// mask for a full-length mask. Use a full-length VSELECT to select between
		// the true and false values.
		SDLoc loc = node;
		let mask = node[0];
		let op1 = node[1];
		let op2 = node[2];
		let evl = node[3];
		let maskVT = mask.Type;
		let isFixedLen = maskVT.IsFixedLengthVector;
		let evlVecVT = EVT.Vector(evl.Type, maskVT.Count, maskVT.IsScalableVector);
		// If we can't construct the EVL mask efficiently, it's better to unroll.
		if ((isFixedLen && !mTLI.IsOperationLegalOrCustom(ISD.BUILD_VECTOR, evlVecVT)) || (!isFixedLen &&
			(!mTLI.IsOperationLegalOrCustom(ISD.STEP_VECTOR, evlVecVT) || !mTLI.IsOperationLegalOrCustom(ISD.SPLAT_VECTOR, evlVecVT))))
			return default;
		// If using a SETCC would result in a different type than the mask type,
		// unroll.
		if (mTLI.GetSetCCResultType(mDAG.mDataLayout, evlVecVT) != maskVT)
			return default;
		let stepVec = mDAG.GetStepVector(loc, evlVecVT);
		let splatEVL = mDAG.GetSplat(evlVecVT, loc, evl);
		let evlMask = mDAG.GetSetCC(loc, maskVT, stepVec, splatEVL, CondCode.SETULT);
		let fullMask = mDAG.GetNode(ISD.AND, loc, maskVT, mask, evlMask);
		return mDAG.GetSelect(loc, node.GetType(0), fullMask, op1, op2);
	}

	SDValue ExpandVPREM(SDNode node)
	{
		// Implement VP_SREM/UREM in terms of VP_SDIV/VP_UDIV, VP_MUL, VP_SUB.
		let type = node.GetType(0);
		int32 divOpc = (node.mOpcode == ISD.VP_SREM) ? ISD.VP_SDIV : ISD.VP_UDIV;
		if (!mTLI.IsOperationLegalOrCustom(divOpc, type) || !mTLI.IsOperationLegalOrCustom(ISD.VP_MUL, type) ||
			!mTLI.IsOperationLegalOrCustom(ISD.VP_SUB, type))
			return default;
		SDLoc loc = node;
		let dividend = node[0];
		let divisor = node[1];
		let mask = node[2];
		let evl = node[3];
		// X % Y -> X-X/Y*Y
		let div = mDAG.GetNode(divOpc, loc, type, dividend, divisor, mask, evl);
		let mul = mDAG.GetNode(ISD.VP_MUL, loc, type, divisor, div, mask, evl);
		return mDAG.GetNode(ISD.VP_SUB, loc, type, dividend, mul, mask, evl);
	}

	SDValue ExpandVPFNEG(SDNode node)
	{
		let type = node.GetType(0);
		let intVT = type.ChangeVectorElementTypeToInteger();
		if (!mTLI.IsOperationLegalOrCustom(ISD.VP_XOR, intVT))
			return default;
		let mask = node[1];
		let evl = node[2];
		SDLoc loc = node;
		let cast = mDAG.GetNode(ISD.BITCAST, loc, intVT, node[0]);
		let signMask = mDAG.GetConstant(APInt.SignedMin(intVT.ScalarBits), loc, intVT);
		let xor = mDAG.GetNode(ISD.VP_XOR, loc, intVT, cast, signMask, mask, evl);
		return mDAG.GetNode(ISD.BITCAST, loc, type, xor);
	}

	SDValue ExpandVPFABS(SDNode node)
	{
		let type = node.GetType(0);
		let intVT = type.ChangeVectorElementTypeToInteger();
		if (!mTLI.IsOperationLegalOrCustom(ISD.VP_AND, intVT))
			return default;
		let mask = node[1];
		let evl = node[2];
		SDLoc loc = node;
		let cast = mDAG.GetNode(ISD.BITCAST, loc, intVT, node[0]);
		let clearSignMask = mDAG.GetConstant(APInt.SignedMax(intVT.ScalarBits), loc, intVT);
		let clearSign = mDAG.GetNode(ISD.VP_AND, loc, intVT, cast, clearSignMask, mask, evl);
		return mDAG.GetNode(ISD.BITCAST, loc, type, clearSign);
	}

	SDValue ExpandVPFCOPYSIGN(SDNode node)
	{
		let type = node.GetType(0);
		if (type != node[1].Type)
			return default;
		let intVT = type.ChangeVectorElementTypeToInteger();
		if (!mTLI.IsOperationLegalOrCustom(ISD.VP_AND, intVT) || !mTLI.IsOperationLegalOrCustom(ISD.VP_XOR, intVT))
			return default;
		let mask = node[2];
		let evl = node[3];
		SDLoc loc = node;
		let mag = mDAG.GetNode(ISD.BITCAST, loc, intVT, node[0]);
		let sign = mDAG.GetNode(ISD.BITCAST, loc, intVT, node[1]);
		let signMask = mDAG.GetConstant(APInt.SignedMin(intVT.ScalarBits), loc, intVT);
		let signBit = mDAG.GetNode(ISD.VP_AND, loc, intVT, sign, signMask, mask, evl);
		let clearSignMask = mDAG.GetConstant(APInt.SignedMax(intVT.ScalarBits), loc, intVT);
		let clearedSign = mDAG.GetNode(ISD.VP_AND, loc, intVT, mag, clearSignMask, mask, evl);
		let copiedSign = mDAG.GetNode(ISD.VP_OR, loc, intVT, clearedSign, signBit, mask, evl, SDNodeFlags.Disjoint);
		return mDAG.GetNode(ISD.BITCAST, loc, type, copiedSign);
	}

	SDValue ExpandLOOPDEPENDENCEMASK(SDNode n)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		let sourceValue = n[0];
		let sinkValue = n[1];
		let eltSizeInBytes = n[2];
		// Note: The lane offset is scalable if the mask is scalable.
		let laneOffsetEC = (int)n.GetConstantOperand(3);
		let ptrVT = sourceValue.mNode.GetType(0);
		let isReadAfterWrite = n.mOpcode == ISD.LOOP_DEPENDENCE_RAW_MASK;
		// Take the difference between the pointers and divided by the element size,
		// to see how many lanes separate them.
		var diff = mDAG.GetNode(ISD.SUB, loc, ptrVT, sinkValue, sourceValue);
		if (isReadAfterWrite)
			diff = mDAG.GetNode(ISD.ABS, loc, ptrVT, diff);
		diff = mDAG.GetNode(ISD.SDIV, loc, ptrVT, diff, eltSizeInBytes);
		// The pointers do not alias if:
		//  * Diff <= 0 (WAR_MASK)
		//  * Diff == 0 (RAW_MASK)
		let cmpVT = mTLI.GetSetCCResultType(mDAG.mDataLayout, ptrVT);
		let zero = mDAG.GetConstant(0, loc, ptrVT);
		let cmp = mDAG.GetSetCC(loc, cmpVT, diff, zero, isReadAfterWrite ? CondCode.SETEQ : CondCode.SETLE);
		// The pointers do not alias if:
		// Lane + LaneOffset < Diff (WAR/RAW_MASK)
		let laneOffset = mDAG.GetElementCount(loc, ptrVT, laneOffsetEC, type.IsScalableVector);
		let maskN = mDAG.GetSelect(loc, ptrVT, cmp, mDAG.GetConstant((uint64)-1, loc, ptrVT), diff);
		return mDAG.GetNode(ISD.GET_ACTIVE_LANE_MASK, loc, type, laneOffset, maskN);
	}

	void ExpandFPTOUINT(SDNode node, List<SDValue> results)
	{
		// Attempt to expand using TargetLowering.
		SDValue result = default;
		SDValue chain = default;
		if (mTLI.ExpandFPTOUINT(node, ref result, ref chain, mDAG))
		{
			results.Add(result);
			if (node.IsStrictFPOpcode)
				results.Add(chain);
			return;
		}
		// Otherwise go ahead and unroll.
		if (node.IsStrictFPOpcode)
		{
			UnrollStrictFPOp(node, results);
			return;
		}
		results.Add(mDAG.UnrollVectorOp(node));
	}

	void ExpandUINTTOFLOAT(SDNode node, List<SDValue> results)
	{
		let isStrict = node.IsStrictFPOpcode;
		int opNo = isStrict ? 1 : 0;
		let src = node[opNo];
		let srcVT = src.Type;
		let dstVT = node.GetType(0);
		SDLoc loc = node;
		// Attempt to expand using TargetLowering.
		SDValue result = default;
		SDValue chain = default;
		if (mTLI.ExpandUINTTOFP(node, ref result, ref chain, mDAG))
		{
			results.Add(result);
			if (isStrict)
				results.Add(chain);
			return;
		}
		// Make sure that the SINT_TO_FP and SRL instructions are available.
		if ((!isStrict && (mTLI.GetOperationAction(ISD.SINT_TO_FP, srcVT) == .Expand)) || (isStrict &&
			(mTLI.GetOperationAction(ISD.STRICT_SINT_TO_FP, srcVT) == .Expand)) || (mTLI.GetOperationAction(ISD.SRL, srcVT) == .Expand))
		{
			if (isStrict)
			{
				UnrollStrictFPOp(node, results);
				return;
			}
			results.Add(mDAG.UnrollVectorOp(node));
			return;
		}
		int bw = srcVT.ScalarBits;
		// If STRICT_/FMUL is not supported by the target (in case of f16) replace the
		// UINT_TO_FP with a larger float and round to the smaller type
		if ((!isStrict && !mTLI.IsOperationLegalOrCustom(ISD.FMUL, dstVT)) || (isStrict && !mTLI.IsOperationLegalOrCustom(ISD.STRICT_FMUL, dstVT)))
		{
			let fpvt = (bw == 32) ? MVT.f32 : MVT.f64;
			SDValue uiToFP = default;
			SDValue result = default;
			let targetZero = mDAG.GetIntPtrConstant(0, loc, true);
			let floatVecVT = srcVT.ChangeVectorElementType(fpvt);
			if (isStrict)
			{
				uiToFP = mDAG.GetNode(ISD.STRICT_UINT_TO_FP, loc, mDAG.GetVTList(floatVecVT, MVT.Other), SDValue[?](node[0], src));
				result = mDAG.GetNode(ISD.STRICT_FP_ROUND, loc, mDAG.GetVTList(dstVT, MVT.Other), SDValue[?](node[0], uiToFP, targetZero));
				results.Add(result);
				results.Add(result.GetValue(1));
			}
			else
			{
				uiToFP = mDAG.GetNode(ISD.UINT_TO_FP, loc, floatVecVT, src);
				result = mDAG.GetNode(ISD.FP_ROUND, loc, dstVT, uiToFP, targetZero);
				results.Add(result);
			}
			return;
		}
		let halfWord = mDAG.GetConstant((uint64)(bw / 2), loc, srcVT);
		// Constants to clear the upper part of the word.
		// Notice that we can also use SHL+SHR, but using a constant is slightly
		// faster on x86.
		uint64 hwMask = (bw == 64) ? 0x00000000FFFFFFFF : 0x0000FFFF;
		let halfWordMask = mDAG.GetConstant(hwMask, loc, srcVT);
		// Two to the power of half-word-size.
		let twohw = mDAG.GetConstantFP(((uint64)1) << (bw / 2), loc, dstVT);
		// Clear upper part of LO, lower HI
		let hi = mDAG.GetNode(ISD.SRL, loc, srcVT, src, halfWord);
		let lo = mDAG.GetNode(ISD.AND, loc, srcVT, src, halfWordMask);
		if (isStrict)
		{
			// Convert hi and lo to floats
			// Convert the hi part back to the upper values
			// TODO: Can any fast-math-flags be set on these nodes?
			var fHI = mDAG.GetNode(ISD.STRICT_SINT_TO_FP, loc, mDAG.GetVTList(dstVT, MVT.Other), SDValue[?](node[0], hi));
			fHI = mDAG.GetNode(ISD.STRICT_FMUL, loc, mDAG.GetVTList(dstVT, MVT.Other), SDValue[?](fHI.GetValue(1), fHI, twohw));
			let fLO = mDAG.GetNode(ISD.STRICT_SINT_TO_FP, loc, mDAG.GetVTList(dstVT, MVT.Other), SDValue[?](node[0], lo));
			let tf = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, fHI.GetValue(1), fLO.GetValue(1));
			// Add the two halves
			let result = mDAG.GetNode(ISD.STRICT_FADD, loc, mDAG.GetVTList(dstVT, MVT.Other), SDValue[?](tf, fHI, fLO));
			results.Add(result);
			results.Add(result.GetValue(1));
			return;
		}
		// Convert hi and lo to floats
		// Convert the hi part back to the upper values
		// TODO: Can any fast-math-flags be set on these nodes?
		var fHI = mDAG.GetNode(ISD.SINT_TO_FP, loc, dstVT, hi);
		fHI = mDAG.GetNode(ISD.FMUL, loc, dstVT, fHI, twohw);
		let fLO = mDAG.GetNode(ISD.SINT_TO_FP, loc, dstVT, lo);
		// Add the two halves
		results.Add(mDAG.GetNode(ISD.FADD, loc, dstVT, fHI, fLO));
	}

	SDValue ExpandFNEG(SDNode node)
	{
		let type = node.GetType(0);
		let intVT = type.ChangeVectorElementTypeToInteger();
		if (!mTLI.IsOperationLegalOrCustom(ISD.XOR, intVT))
			return default;
		// FIXME: The FSUB check is here to force unrolling v1f64 vectors on AArch64.
		if (!mTLI.IsOperationLegalOrCustomOrPromote(ISD.FSUB, type) && !type.IsScalableVector)
			return default;
		SDLoc loc = node;
		let cast = mDAG.GetNode(ISD.BITCAST, loc, intVT, node[0]);
		let signMask = mDAG.GetConstant(APInt.SignedMin(intVT.ScalarBits), loc, intVT);
		let xor = mDAG.GetNode(ISD.XOR, loc, intVT, cast, signMask);
		return mDAG.GetNode(ISD.BITCAST, loc, type, xor);
	}

	SDValue ExpandFABS(SDNode node)
	{
		let type = node.GetType(0);
		let intVT = type.ChangeVectorElementTypeToInteger();
		if (!mTLI.IsOperationLegalOrCustom(ISD.AND, intVT))
			return default;
		// FIXME: The FSUB check is here to force unrolling v1f64 vectors on AArch64.
		if (!mTLI.IsOperationLegalOrCustomOrPromote(ISD.FSUB, type) && !type.IsScalableVector)
			return default;
		SDLoc loc = node;
		let cast = mDAG.GetNode(ISD.BITCAST, loc, intVT, node[0]);
		let clearSignMask = mDAG.GetConstant(APInt.SignedMax(intVT.ScalarBits), loc, intVT);
		let clearedSign = mDAG.GetNode(ISD.AND, loc, intVT, cast, clearSignMask);
		return mDAG.GetNode(ISD.BITCAST, loc, type, clearedSign);
	}

	SDValue ExpandFCOPYSIGN(SDNode node)
	{
		let type = node.GetType(0);
		let intVT = type.ChangeVectorElementTypeToInteger();
		if ((type != node[1].Type) || !mTLI.IsOperationLegalOrCustom(ISD.AND, intVT) || !mTLI.IsOperationLegalOrCustom(ISD.OR, intVT))
			return default;
		// FIXME: The FSUB check is here to force unrolling v1f64 vectors on AArch64.
		if (!mTLI.IsOperationLegalOrCustomOrPromote(ISD.FSUB, type) && !type.IsScalableVector)
			return default;
		SDLoc loc = node;
		let mag = mDAG.GetNode(ISD.BITCAST, loc, intVT, node[0]);
		let sign = mDAG.GetNode(ISD.BITCAST, loc, intVT, node[1]);
		let signMask = mDAG.GetConstant(APInt.SignedMin(intVT.ScalarBits), loc, intVT);
		let signBit = mDAG.GetNode(ISD.AND, loc, intVT, sign, signMask);
		let clearSignMask = mDAG.GetConstant(APInt.SignedMax(intVT.ScalarBits), loc, intVT);
		let clearedSign = mDAG.GetNode(ISD.AND, loc, intVT, mag, clearSignMask);
		let copiedSign = mDAG.GetNode(ISD.OR, loc, intVT, clearedSign, signBit, SDNodeFlags.Disjoint);
		return mDAG.GetNode(ISD.BITCAST, loc, type, copiedSign);
	}

	void ExpandFSUB(SDNode node, List<SDValue> results)
	{
		// For floating-point values, (a-b) is the same as a+(-b). If FNEG is legal,
		// we can defer this to operation legalization where it will be lowered as
		// a+(-b).
		let type = node.GetType(0);
		if (mTLI.IsOperationLegalOrCustom(ISD.FNEG, type) && mTLI.IsOperationLegalOrCustom(ISD.FADD, type))
			return;
		// Defer to LegalizeDAG
		let expanded = mTLI.ExpandVectorNaryOpBySplitting(node, mDAG);
		if (expanded.IsValid)
		{
			results.Add(expanded);
			return;
		}
		let tmp = mDAG.UnrollVectorOp(node);
		results.Add(tmp);
	}

	void ExpandSETCC(SDNode node, List<SDValue> results)
	{
		var needInvert = false;
		let isVP = node.mOpcode == ISD.VP_SETCC;
		let isStrict = (node.mOpcode == ISD.STRICT_FSETCC) || (node.mOpcode == ISD.STRICT_FSETCCS);
		let isSignaling = node.mOpcode == ISD.STRICT_FSETCCS;
		int offset = isStrict ? 1 : 0;
		var chain = isStrict ? node[0] : SDValue();
		var lhs = node[0 + offset];
		var rhs = node[1 + offset];
		var cc = node[2 + offset];
		let opVT = lhs.SimpleType;
		let ccCode = ((CondCodeSDNode)cc.mNode).mCondition;
		if (mTLI.GetCondCodeAction(ccCode, opVT) != .Expand)
		{
			if (isStrict)
			{
				UnrollStrictFPOp(node, results);
				return;
			}
			results.Add(UnrollVSETCC(node));
			return;
		}
		SDValue mask = default;
		SDValue evl = default;
		if (isVP)
		{
			mask = node[3 + offset];
			evl = node[4 + offset];
		}
		SDLoc loc = node;
		let legalized = mTLI.LegalizeSetCCCondCode(mDAG, node.GetType(0), ref lhs, ref rhs, ref cc, mask, evl, ref needInvert, loc, ref chain, isSignaling);
		if (legalized)
		{
			// If we expanded the SETCC by swapping LHS and RHS, or by inverting the
			// condition code, create a new SETCC node.
			if (cc.mNode != null)
			{
				if (isStrict)
				{
					lhs = mDAG.GetNode(node.mOpcode, loc, node.mTypes, SDValue[?](chain, lhs, rhs, cc), node.mFlags);
					chain = lhs.GetValue(1);
				}
				else if (isVP)
					lhs = mDAG.GetNode(ISD.VP_SETCC, loc, node.GetType(0), SDValue[?](lhs, rhs, cc, mask, evl), node.mFlags);
				else
					lhs = mDAG.GetNode(ISD.SETCC, loc, node.GetType(0), lhs, rhs, cc, node.mFlags);
			}
			// If we expanded the SETCC by inverting the condition code, then wrap
			// the existing SETCC in a NOT to restore the intended condition.
			if (needInvert)
			{
				if (!isVP)
					lhs = mDAG.GetLogicalNot(loc, lhs, lhs.mNode.GetType(0));
				else
					lhs = mDAG.GetVPLogicalNot(loc, lhs, mask, evl, lhs.mNode.GetType(0));
			}
		}
		else
		{
			// Otherwise, SETCC for the given comparison type must be completely
			// illegal; expand it into a SELECT_CC.
			let type = node.GetType(0);
			lhs = mDAG.GetNode(ISD.SELECT_CC, loc, type, lhs, rhs, mDAG.GetBoolConstant(true, loc, type, lhs.Type), mDAG.GetBoolConstant(false, loc, type,
				lhs.Type), cc, node.mFlags);
		}
		results.Add(lhs);
		if (isStrict)
			results.Add(chain);
	}

	void ExpandUADDSUBO(SDNode node, List<SDValue> results)
	{
		SDValue result = default;
		SDValue overflow = default;
		mTLI.ExpandUADDSUBO(node, ref result, ref overflow, mDAG);
		results.Add(result);
		results.Add(overflow);
	}

	void ExpandSADDSUBO(SDNode node, List<SDValue> results)
	{
		SDValue result = default;
		SDValue overflow = default;
		mTLI.ExpandSADDSUBO(node, ref result, ref overflow, mDAG);
		results.Add(result);
		results.Add(overflow);
	}

	void ExpandMULO(SDNode node, List<SDValue> results)
	{
		SDValue result = default;
		SDValue overflow = default;
		if (!mTLI.ExpandMULO(node, ref result, ref overflow, mDAG))
			(result, overflow) = mDAG.UnrollVectorOverflowOp(node);
		results.Add(result);
		results.Add(overflow);
	}

	void ExpandFixedPointDiv(SDNode node, List<SDValue> results)
	{
		let n = node;
		let expanded = mTLI.ExpandFixedPointDiv(n.mOpcode, n, n[0], n[1], (int)n.GetConstantOperand(2), mDAG);
		if (expanded.IsValid)
			results.Add(expanded);
	}

	void ExpandStrictFPOp(SDNode node, List<SDValue> results)
	{
		if (node.mOpcode == ISD.STRICT_UINT_TO_FP)
		{
			ExpandUINTTOFLOAT(node, results);
			return;
		}
		if (node.mOpcode == ISD.STRICT_FP_TO_UINT)
		{
			ExpandFPTOUINT(node, results);
			return;
		}
		if ((node.mOpcode == ISD.STRICT_FSETCC) || (node.mOpcode == ISD.STRICT_FSETCCS))
		{
			ExpandSETCC(node, results);
			return;
		}
		UnrollStrictFPOp(node, results);
	}

	void ExpandREM(SDNode node, List<SDValue> results)
	{
		SDValue result = default;
		if (!mTLI.ExpandREM(node, ref result, mDAG))
			result = mDAG.UnrollVectorOp(node);
		results.Add(result);
	}

	/// Try to expand libm nodes into vector math routine calls. Callers provide the
	/// LibFunc equivalent of the passed in Node, which is used to lookup mappings
	/// within TargetLibraryInfo. The only mappings considered are those where the
	/// result and all operands are the same vector type. While predicated nodes are
	/// not supported, we will emit calls to masked routines by passing in an all
	/// true mask.
	bool TryExpandVecMathCall(SDNode node, RTLIB lc, List<SDValue> results)
	{
		if (!mTLI.HasLibcall(lc))
			return false;
		CodeGenError.Fatal("calls of libraries with vector math functions are not supported yet");
	}

	void UnrollStrictFPOp(SDNode node, List<SDValue> results)
	{
		let type = node.GetType(0);
		let eltVT = type.Scalar;
		let numElems = type.Count;
		let numOpers = node.NumOperands;
		let tli = mDAG.mTLI;
		var tmpEltVT = eltVT;
		if ((node.mOpcode == ISD.STRICT_FSETCC) || (node.mOpcode == ISD.STRICT_FSETCCS))
			tmpEltVT = tli.GetSetCCResultType(mDAG.mDataLayout, tmpEltVT);
		EVT[?] valueVTs = .(tmpEltVT, MVT.Other);
		let chain = node[0];
		SDLoc loc = node;
		let opValues = scope List<SDValue>();
		let opChains = scope List<SDValue>();
		for (int i = 0; i < numElems; i++)
		{
			let opers = scope List<SDValue>();
			let idx = mDAG.GetVectorIdxConstant((uint64)i, loc);
			// The Chain is the first operand.
			opers.Add(chain);
			// Now process the remaining operands.
			for (int j = 1; j < numOpers; j++)
			{
				var oper = node[j];
				let operVT = oper.Type;
				if (operVT.IsVector)
					oper = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, operVT.Scalar, oper, idx);
				opers.Add(oper);
			}
			let scalarOp = mDAG.GetNode(node.mOpcode, loc, valueVTs, opers);
			var scalarResult = scalarOp.GetValue(0);
			let scalarChain = scalarOp.GetValue(1);
			if ((node.mOpcode == ISD.STRICT_FSETCC) || (node.mOpcode == ISD.STRICT_FSETCCS))
				scalarResult = mDAG.GetSelect(loc, eltVT, scalarResult, mDAG.GetAllOnesConstant(loc, eltVT), mDAG.GetConstant(0, loc, eltVT));
			opValues.Add(scalarResult);
			opChains.Add(scalarChain);
		}
		let result = mDAG.GetBuildVector(type, loc, opValues);
		let newChain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, opChains);
		results.Add(result);
		results.Add(newChain);
	}

	SDValue UnrollVSETCC(SDNode node)
	{
		let type = node.GetType(0);
		let numElems = type.Count;
		let eltVT = type.Scalar;
		let lhs = node[0];
		let rhs = node[1];
		let cc = node[2];
		let tmpEltVT = lhs.Type.Scalar;
		SDLoc loc = node;
		let ops = scope List<SDValue>()..Resize(numElems);
		for (int i = 0; i < numElems; i++)
		{
			let lhsElem = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, tmpEltVT, lhs, mDAG.GetVectorIdxConstant((uint64)i, loc));
			let rhsElem = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, tmpEltVT, rhs, mDAG.GetVectorIdxConstant((uint64)i, loc));
			// FIXME: We should use i1 setcc + boolext here, but it causes regressions.
			ops[i] = mDAG.GetNode(ISD.SETCC, loc, mTLI.GetSetCCResultType(mDAG.mDataLayout, tmpEltVT), lhsElem, rhsElem, cc);
			ops[i] = mDAG.GetSelect(loc, eltVT, ops[i], mDAG.GetBoolConstant(true, loc, eltVT, type), mDAG.GetConstant(0, loc, eltVT));
		}
		return mDAG.GetBuildVector(type, loc, ops);
	}
}
