// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/LegalizeTypesGeneric.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension DAGTypeLegalizer
{
	/// Generic Result Expansion.
	/// These routines assume that the Lo/Hi part is stored first in memory on
	/// little/big-endian machines, followed by the Hi/Lo part.  This means that
	/// they cannot be used as is on vectors, for which Lo is always stored first.
	void ExpandResMERGEVALUES(SDNode n, int resNo, ref SDValue lo, ref SDValue hi)
	{
		let op = DisintegrateMERGEVALUES(n, resNo);
		GetExpandedOp(op, ref lo, ref hi);
	}

	void ExpandResBITCAST(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let outVT = n.GetType(0);
		let nOutVT = mTLI.GetTypeToTransformTo(outVT);
		var inOp = n[0];
		let inVT = inOp.Type;
		SDLoc loc = n;
		// Handle some special cases efficiently.
		switch (GetTypeAction(inVT))
		{
		case .Legal, .PromoteInteger:
			break;
		case .PromoteFloat, .SoftPromoteHalf:
			Runtime.FatalError("Bitcast of a promotion-needing float should never needexpansion");
		case .SoftenFloat:
			SplitInteger(GetSoftenedFloat(inOp), ref lo, ref hi);
			lo = mDAG.GetNode(ISD.BITCAST, loc, nOutVT, lo);
			hi = mDAG.GetNode(ISD.BITCAST, loc, nOutVT, hi);
			return;
		case .ExpandInteger, .ExpandFloat:
			// Convert the expanded pieces of the input.
			GetExpandedOp(inOp, ref lo, ref hi);
			if (mTLI.HasBigEndianPartOrdering(inVT, mDAG.mDataLayout) != mTLI.HasBigEndianPartOrdering(outVT, mDAG.mDataLayout))
				Swap!(lo, hi);
			lo = mDAG.GetNode(ISD.BITCAST, loc, nOutVT, lo);
			hi = mDAG.GetNode(ISD.BITCAST, loc, nOutVT, hi);
			return;
		case .SplitVector:
			GetSplitVector(inOp, ref lo, ref hi);
			if (mTLI.HasBigEndianPartOrdering(outVT, mDAG.mDataLayout))
				Swap!(lo, hi);
			lo = mDAG.GetNode(ISD.BITCAST, loc, nOutVT, lo);
			hi = mDAG.GetNode(ISD.BITCAST, loc, nOutVT, hi);
			return;
		case .ScalarizeVector:
			SplitInteger(BitConvertToInteger(GetScalarizedVector(inOp)), ref lo, ref hi);
			lo = mDAG.GetNode(ISD.BITCAST, loc, nOutVT, lo);
			hi = mDAG.GetNode(ISD.BITCAST, loc, nOutVT, hi);
			return;
		case .ScalarizeScalableVector:
			Runtime.FatalError("Scalarization of scalable vectors is not supported.");
		case .WidenVector:
			inOp = GetWidenedVector(inOp);
			EVT loVT = default;
			EVT hiVT = default;
			(loVT, hiVT) = mDAG.GetSplitDestVTs(inVT);
			(lo, hi) = mDAG.SplitVector(inOp, loc, loVT, hiVT);
			if (mTLI.HasBigEndianPartOrdering(outVT, mDAG.mDataLayout))
				Swap!(lo, hi);
			lo = mDAG.GetNode(ISD.BITCAST, loc, nOutVT, lo);
			hi = mDAG.GetNode(ISD.BITCAST, loc, nOutVT, hi);
			return;
		}
		if (inVT.IsVector && outVT.IsInteger)
		{
			// Handle cases like i64 = BITCAST v1i64 on x86, where the operand
			// is legal but the result is not.
			int numElems = 2;
			var elemVT = nOutVT;
			var nvt = EVT.Vector(elemVT, numElems);
			// If <ElemVT * N> is not a legal type, try <ElemVT/2 * (N*2)>.
			while (!IsTypeLegal(nvt))
			{
				int newSizeInBits = elemVT.Bits / 2;
				// If the element size is smaller than byte, bail.
				if (newSizeInBits < 8)
					break;
				numElems *= 2;
				elemVT = EVT.Integer(newSizeInBits);
				nvt = EVT.Vector(elemVT, numElems);
			}
			if (IsTypeLegal(nvt))
			{
				let castInOp = mDAG.GetNode(ISD.BITCAST, loc, nvt, inOp);
				let vals = scope List<SDValue>();
				for (int i = 0; i < numElems; i++)
					vals.Add(mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, elemVT, castInOp, mDAG.GetVectorIdxConstant((uint64)i, loc)));
				// Build Lo, Hi pair by pairing extracted elements if needed.
				int slot = 0;
				for (var e = vals.Count; (e - slot) > 2; slot += 2, e += 1)
				{
					// Each iteration will BUILD_PAIR two nodes and append the result until
					// there are only two nodes left, i.e. Lo and Hi.
					var lhs = vals[slot];
					var rhs = vals[slot + 1];
					if (mDAG.mDataLayout.mBigEndian)
						Swap!(lhs, rhs);
					vals.Add(mDAG.GetNode(ISD.BUILD_PAIR, loc, EVT.Integer(lhs.Bits << 1), lhs, rhs));
				}
				lo = vals[slot++];
				hi = vals[slot++];
				if (mDAG.mDataLayout.mBigEndian)
					Swap!(lo, hi);
				return;
			}
		}
		// Lower the bit-convert to a store/load from the stack.
		// Create the stack frame object.  Make sure it is aligned for both
		// the source and expanded destination types.
		// In cases where the vector is illegal it will be broken down into parts
		// and stored in parts - we should use the alignment for the smallest part.
		let inAlign = mDAG.GetReducedAlign(inVT, false);
		let nOutAlign = mDAG.GetReducedAlign(nOutVT, false);
		let align = Math.Max(inAlign, nOutAlign);
		var stackPtr = mDAG.CreateStackTemporary(inVT.StoreSize, align);
		let spfi = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(mDAG.mMF, spfi);
		// Emit a store to the stack slot.
		let store = mDAG.GetStore(mDAG.EntryNode, loc, inOp, stackPtr, ptrInfo);
		// Load the first half from the stack slot.
		lo = mDAG.GetLoad(nOutVT, loc, store, stackPtr, ptrInfo, nOutAlign);
		// Increment the pointer to the other half.
		int incrementSize = nOutVT.Bits / 8;
		stackPtr = mDAG.GetMemBasePlusOffset(stackPtr, (uint64)incrementSize, loc);
		// Load the second half from the stack slot.
		hi = mDAG.GetLoad(nOutVT, loc, store, stackPtr, ptrInfo.WithOffset(incrementSize), nOutAlign);
		// Handle endianness of the load.
		if (mTLI.HasBigEndianPartOrdering(outVT, mDAG.mDataLayout))
			Swap!(lo, hi);
	}

	void ExpandResBUILDPAIR(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		// Return the operands.
		lo = n[0];
		hi = n[1];
	}

	void ExpandResEXTRACTELEMENT(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		GetExpandedOp(n[0], ref lo, ref hi);
		let part = (n.GetConstantOperand(1) != 0) ? hi : lo;
		GetPairElements(part, ref lo, ref hi);
	}

	void ExpandResEXTRACTVECTORELT(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		var oldVec = n[0];
		let oldEltCount = oldVec.Type.Count;
		let oldEltVT = oldVec.Type.Scalar;
		SDLoc loc = n;
		// Convert to a vector of the expanded element type, for example
		// <3 x i64> -> <6 x i32>.
		let oldVT = n.GetType(0);
		let newVT = mTLI.GetTypeToTransformTo(oldVT);
		if (oldVT != oldEltVT)
		{
			// The result of EXTRACT_VECTOR_ELT may be larger than the element type of
			// the input vector.  If so, extend the elements of the input vector to the
			// same bitwidth as the result before expanding.
			let nVecVT = EVT.Vector(oldVT, oldEltCount, oldVec.Type.IsScalableVector);
			oldVec = mDAG.GetNode(ISD.ANY_EXTEND, loc, nVecVT, n[0]);
		}
		let newVec = mDAG.GetNode(ISD.BITCAST, loc, EVT.Vector(newVT, oldEltCount * 2, oldVec.Type.IsScalableVector), oldVec);
		// Extract the elements at 2 * Idx and 2 * Idx + 1 from the new vector.
		var idx = n[1];
		idx = mDAG.GetNode(ISD.ADD, loc, idx.Type, idx, idx);
		lo = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, newVT, newVec, idx);
		idx = mDAG.GetNode(ISD.ADD, loc, idx.Type, idx, mDAG.GetConstant(1, loc, idx.Type));
		hi = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, newVT, newVec, idx);
		if (mDAG.mDataLayout.mBigEndian)
			Swap!(lo, hi);
	}

	void ExpandResNormalLoad(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		let ld = (LoadSDNode)n;
		let valueVT = ld.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(valueVT);
		var chain = ld.Chain;
		var ptr = ld.BasePtr;
		let aaInfo = ld.AAInfo;
		lo = mDAG.GetLoad(nvt, loc, chain, ptr, ld.PointerInfo, ld.BaseAlign, ld.mMMO.mFlags, aaInfo);
		// Increment the pointer to the other half.
		int incrementSize = nvt.Bits / 8;
		ptr = mDAG.GetObjectPtrOffset(loc, ptr, (uint64)incrementSize);
		hi = mDAG.GetLoad(nvt, loc, chain, ptr, ld.PointerInfo.WithOffset(incrementSize), ld.BaseAlign, ld.mMMO.mFlags, aaInfo);
		// Build a factor node to remember that this load is independent of the
		// other one.
		chain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
		// Handle endianness of the load.
		if (mTLI.HasBigEndianPartOrdering(valueVT, mDAG.mDataLayout))
			Swap!(lo, hi);
		// Modified the chain - switch anything that used the old chain to use
		// the new one.
		ReplaceValueWith(SDValue(n, 1), chain);
	}

	void ExpandResVAARG(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let ovt = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(ovt);
		var chain = n[0];
		let ptr = n[1];
		SDLoc loc = n;
		int align = (int)n.GetConstantOperand(3);
		lo = mDAG.GetVAArg(nvt, loc, chain, ptr, n[2], align);
		hi = mDAG.GetVAArg(nvt, loc, lo.GetValue(1), ptr, n[2], 0);
		chain = hi.GetValue(1);
		// Handle endianness of the load.
		if (mTLI.HasBigEndianPartOrdering(ovt, mDAG.mDataLayout))
			Swap!(lo, hi);
		// Modified the chain - switch anything that used the old chain to use
		// the new one.
		ReplaceValueWith(SDValue(n, 1), chain);
	}

	/// Generic Operand Expansion.
	void IntegerToVector(SDValue op, int numElements, List<SDValue> ops, EVT eltVT)
	{
		var numElements;
		SDLoc loc = op;
		SDValue[2] parts = ?;
		if (numElements > 1)
		{
			numElements >>= 1;
			SplitInteger(op, ref parts[0], ref parts[1]);
			if (mDAG.mDataLayout.mBigEndian)
				Swap!(ref parts[0], ref parts[1]);
			IntegerToVector(parts[0], numElements, ops, eltVT);
			IntegerToVector(parts[1], numElements, ops, eltVT);
		}
		else
			ops.Add(mDAG.GetNode(ISD.BITCAST, loc, eltVT, op));
	}

	SDValue ExpandOpBITCAST(SDNode n)
	{
		SDLoc loc = n;
		if (n.GetType(0).IsVector && n[0].Type.IsInteger)
		{
			// An illegal expanding type is being converted to a legal vector type.
			// Make a two element vector out of the expanded parts and convert that
			// instead, but only if the new vector type is legal (otherwise there
			// is no point, and it might create expansion loops).  For example, on
			// x86 this turns v1i64 = BITCAST i64 into v1i64 = BITCAST v2i32.
			// FIXME: I'm not sure why we are first trying to split the input into
			// a 2 element vector, so I'm leaving it here to maintain the current
			// behavior.
			int numElts = 2;
			let ovt = n[0].Type;
			var nvt = EVT.Vector(mTLI.GetTypeToTransformTo(ovt), numElts);
			if (!IsTypeLegal(nvt))
			{
				// If we can't find a legal type by splitting the integer in half,
				// then we can use the node's value type.
				numElts = n.GetType(0).Count;
				nvt = n.GetType(0);
			}
			let ops = scope List<SDValue>();
			IntegerToVector(n[0], numElts, ops, nvt.Scalar);
			let vec = mDAG.GetBuildVector(nvt, loc, Span<SDValue>(ops.Ptr, numElts));
			return mDAG.GetNode(ISD.BITCAST, loc, n.GetType(0), vec);
		}
		// Otherwise, store to a temporary and load out again as the new type.
		return CreateStackStoreLoad(n[0], n.GetType(0));
	}

	SDValue ExpandOpBUILDVECTOR(SDNode n)
	{
		// The vector type is legal but the element type needs expansion.
		let vecVT = n.GetType(0);
		let numElts = vecVT.Count;
		let oldVT = n[0].Type;
		let newVT = mTLI.GetTypeToTransformTo(oldVT);
		SDLoc loc = n;
		if (vecVT.IsInteger && mTLI.IsOperationLegal(ISD.SPLAT_VECTOR, vecVT) && mTLI.IsOperationLegalOrCustom(ISD.SPLAT_VECTOR_PARTS, vecVT))
		{
			let v = ((BuildVectorSDNode)n).GetSplatValue();
			if (v.IsValid)
			{
				SDValue lo = default;
				SDValue hi = default;
				GetExpandedOp(v, ref lo, ref hi);
				return mDAG.GetNode(ISD.SPLAT_VECTOR_PARTS, loc, vecVT, lo, hi);
			}
		}
		// Build a vector of twice the length out of the expanded elements.
		// For example <3 x i64> -> <6 x i32>.
		let newElts = scope List<SDValue>();
		newElts.Reserve((numElts * 2));
		for (int i = 0; i < numElts; i++)
		{
			SDValue lo = default;
			SDValue hi = default;
			GetExpandedOp(n[i], ref lo, ref hi);
			if (mDAG.mDataLayout.mBigEndian)
				Swap!(lo, hi);
			newElts.Add(lo);
			newElts.Add(hi);
		}
		let newVecVT = EVT.Vector(newVT, newElts.Count);
		let newVec = mDAG.GetBuildVector(newVecVT, loc, newElts);
		// Convert the new vector to the old vector type.
		return mDAG.GetNode(ISD.BITCAST, loc, vecVT, newVec);
	}

	SDValue ExpandOpEXTRACTELEMENT(SDNode n)
	{
		SDValue lo = default;
		SDValue hi = default;
		GetExpandedOp(n[0], ref lo, ref hi);
		return (n.GetConstantOperand(1) != 0) ? hi : lo;
	}

	/// Split the integer operand in two and create a second FAKE_USE node for
	/// the other half. The original SDNode is updated in place.
	SDValue ExpandOpFAKEUSE(SDNode n)
	{
		SDValue lo = default;
		SDValue hi = default;
		let chain = n[0];
		GetExpandedOp(n[1], ref lo, ref hi);
		let loUse = mDAG.GetNode(ISD.FAKE_USE, SDLoc(), MVT.Other, chain, lo);
		mDAG.UpdateNodeOperands(n, loUse, hi);
		return SDValue(n, 0);
	}

	SDValue ExpandOpINSERTVECTORELT(SDNode n)
	{
		// The vector type is legal but the element type needs expansion.
		let vecVT = n.GetType(0);
		let numElts = vecVT.Count;
		SDLoc loc = n;
		let val = n[1];
		let oldEVT = val.Type;
		let newEVT = mTLI.GetTypeToTransformTo(oldEVT);
		// Bitconvert to a vector of twice the length with elements of the expanded
		// type, insert the expanded vector elements, and then convert back.
		let newVecVT = EVT.Vector(newEVT, numElts * 2, vecVT.IsScalableVector);
		var newVec = mDAG.GetNode(ISD.BITCAST, loc, newVecVT, n[0]);
		SDValue lo = default;
		SDValue hi = default;
		GetExpandedOp(val, ref lo, ref hi);
		if (mDAG.mDataLayout.mBigEndian)
			Swap!(lo, hi);
		var idx = n[2];
		idx = mDAG.GetNode(ISD.ADD, loc, idx.Type, idx, idx);
		newVec = mDAG.GetNode(ISD.INSERT_VECTOR_ELT, loc, newVecVT, newVec, lo, idx);
		idx = mDAG.GetNode(ISD.ADD, loc, idx.Type, idx, mDAG.GetConstant(1, loc, idx.Type));
		newVec = mDAG.GetNode(ISD.INSERT_VECTOR_ELT, loc, newVecVT, newVec, hi, idx);
		// Convert the new vector to the old vector type.
		return mDAG.GetNode(ISD.BITCAST, loc, vecVT, newVec);
	}

	SDValue ExpandOpSCALARTOVECTOR(SDNode n)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		let numElts = type.Count;
		let ops = scope List<SDValue>()..Resize(numElts);
		ops[0] = n[0];
		let undefVal = mDAG.GetUndef(ops[0].Type);
		for (int i = 1; i < numElts; i++)
			ops[i] = undefVal;
		return mDAG.GetBuildVector(type, loc, ops);
	}

	SDValue ExpandOpNormalStore(SDNode n, int opNo)
	{
		SDLoc loc = n;
		let st = (StoreSDNode)n;
		let valueVT = st.Val.Type;
		let nvt = mTLI.GetTypeToTransformTo(valueVT);
		let chain = st.Chain;
		var ptr = st.BasePtr;
		let aaInfo = st.AAInfo;
		int incrementSize = nvt.Bits / 8;
		SDValue lo = default;
		SDValue hi = default;
		GetExpandedOp(st.Val, ref lo, ref hi);
		if (mTLI.HasBigEndianPartOrdering(valueVT, mDAG.mDataLayout))
			Swap!(lo, hi);
		lo = mDAG.GetStore(chain, loc, lo, ptr, st.PointerInfo, st.BaseAlign, st.mMMO.mFlags, aaInfo);
		ptr = mDAG.GetObjectPtrOffset(loc, ptr, (uint64)incrementSize);
		hi = mDAG.GetStore(chain, loc, hi, ptr, st.PointerInfo.WithOffset(incrementSize), st.BaseAlign, st.mMMO.mFlags, aaInfo);
		return mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo, hi);
	}

	/// Generic Result Splitting.
	/// Be careful to make no assumptions about which of Lo/Hi is stored first in
	/// memory (for vectors it is always Lo first followed by Hi in the following
	/// bytes; for integers and floats it is Lo first if and only if the machine is
	/// little-endian).
	void SplitResMERGEVALUES(SDNode n, int resNo, ref SDValue lo, ref SDValue hi)
	{
		let op = DisintegrateMERGEVALUES(n, resNo);
		GetSplitOp(op, ref lo, ref hi);
	}

	void SplitResSelect(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDValue ll = default;
		SDValue lh = default;
		SDValue rl = default;
		SDValue rh = default;
		SDValue cl = default;
		SDValue ch = default;
		SDLoc loc = n;
		int32 opcode = n.mOpcode;
		GetSplitOp(n[1], ref ll, ref lh);
		GetSplitOp(n[2], ref rl, ref rh);
		let cond = n[0];
		cl = ch = cond;
		if (cond.Type.IsVector)
		{
			let res = WidenVSELECTMask(n);
			if (res.IsValid)
				(cl, ch) = mDAG.SplitVector(res, loc);
			else if (GetTypeAction(cond.Type) == .SplitVector)
				GetSplitVector(cond, ref cl, ref ch);
			else if (cond.Opcode == ISD.SETCC)
			{
				// If the condition is a vXi1 vector, and the LHS of the setcc is a legal
				// type and the setcc result type is the same vXi1, then leave the setcc
				// alone.
				let condLHSVT = cond[0].Type;
				if ((cond.Type.Scalar == MVT.i1) && IsTypeLegal(condLHSVT) && (GetSetCCResultType(condLHSVT) == cond.Type))
					(cl, ch) = mDAG.SplitVector(cond, loc);
				else
					SplitVecResSETCC(cond.mNode, ref cl, ref ch);
			}
			else
				(cl, ch) = mDAG.SplitVector(cond, loc);
		}
		if ((opcode != ISD.VP_SELECT) && (opcode != ISD.VP_MERGE))
		{
			lo = mDAG.GetNode(opcode, loc, ll.Type, cl, ll, rl);
			hi = mDAG.GetNode(opcode, loc, lh.Type, ch, lh, rh);
			return;
		}
		SDValue evlLo = default;
		SDValue evlHi = default;
		(evlLo, evlHi) = mDAG.SplitEVL(n[3], n.GetType(0), loc);
		lo = mDAG.GetNode(opcode, loc, ll.Type, cl, ll, rl, evlLo);
		hi = mDAG.GetNode(opcode, loc, lh.Type, ch, lh, rh, evlHi);
	}

	void SplitResSELECTCC(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDValue ll = default;
		SDValue lh = default;
		SDValue rl = default;
		SDValue rh = default;
		SDLoc loc = n;
		GetSplitOp(n[2], ref ll, ref lh);
		GetSplitOp(n[3], ref rl, ref rh);
		lo = mDAG.GetNode(ISD.SELECT_CC, loc, ll.Type, n[0], n[1], ll, rl, n[4]);
		hi = mDAG.GetNode(ISD.SELECT_CC, loc, lh.Type, n[0], n[1], lh, rh, n[4]);
	}

	void SplitResUNDEF(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		EVT loVT = default;
		EVT hiVT = default;
		(loVT, hiVT) = mDAG.GetSplitDestVTs(n.GetType(0));
		lo = mDAG.GetUndef(loVT);
		hi = mDAG.GetUndef(hiVT);
	}

	void SplitVecResAssertZext(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDValue l = default;
		SDValue h = default;
		SDLoc loc = n;
		GetSplitOp(n[0], ref l, ref h);
		lo = mDAG.GetNode(ISD.AssertZext, loc, l.Type, l, n[1]);
		hi = mDAG.GetNode(ISD.AssertZext, loc, h.Type, h, n[1]);
	}

	void SplitResFREEZE(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDValue l = default;
		SDValue h = default;
		SDLoc loc = n;
		GetSplitOp(n[0], ref l, ref h);
		lo = mDAG.GetNode(ISD.FREEZE, loc, l.Type, l);
		hi = mDAG.GetNode(ISD.FREEZE, loc, h.Type, h);
	}

	void SplitResARITHFENCE(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDValue l = default;
		SDValue h = default;
		SDLoc loc = n;
		GetSplitOp(n[0], ref l, ref h);
		lo = mDAG.GetNode(ISD.ARITH_FENCE, loc, l.Type, l);
		hi = mDAG.GetNode(ISD.ARITH_FENCE, loc, h.Type, h);
	}
}
