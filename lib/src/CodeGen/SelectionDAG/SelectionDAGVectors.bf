// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAG.cpp (parts of values, reductions, alignment of pointers, token factors)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension MachineFunction
{
	/// Whether the place of an object in the frame is given by the calling convention.
	public bool IsFixedObject(int frameIndex) => mFrameObjects[frameIndex].mIsFixed;
	public uint64 GetObjectAlign(int frameIndex) => mFrameObjects[frameIndex].mAlign;
	public void SetObjectAlign(int frameIndex, uint64 alignment) => mFrameObjects[frameIndex].mAlign = alignment;
}

extension SelectionDAG
{
	static bool IsNullConstant(SDValue value) => (value.mNode is ConstantSDNode) && ((ConstantSDNode)value.mNode).IsZero;

	// Token factors

	/// The chain joined with the loads of arguments from the stack, which a tail call must not overwrite too early.
	public SDValue GetStackArgumentTokenFactor(SDValue chain)
	{
		let chains = scope List<SDValue>();
		chains.Add(chain);
		for (let user in EntryNode.mNode.Users)
		{
			if (let load = user as LoadSDNode)
			{
				if (let frameIndex = load.BasePtr.mNode as FrameIndexSDNode)
				{
					if (mMF.IsFixedObject(frameIndex.mIndex))
						chains.Add(.(load, 1));
				}
			}
		}
		return GetNode(ISD.TokenFactor, chain, MVT.Other, (Span<SDValue>)chains);
	}

	/// Joins chains, with as many nodes as it takes. The list is changed.
	public SDValue GetTokenFactor(SDLoc loc, List<SDValue> values)
	{
		const int cLimit = uint16.MaxValue;
		while (values.Count > cLimit)
		{
			let start = values.Count - cLimit;
			let factor = GetNode(ISD.TokenFactor, loc, MVT.Other, Span<SDValue>(values.Ptr + start, cLimit));
			values.RemoveRange(start, cLimit);
			values.Add(factor);
		}
		return GetNode(ISD.TokenFactor, loc, MVT.Other, (Span<SDValue>)values);
	}

	// Addresses

	public SDValue GetMemBasePlusOffset(SDValue basePointer, uint64 offset, SDLoc loc, SDNodeFlags flags = .None) =>
		GetMemBasePlusOffset(basePointer, GetTypeSize(loc, basePointer.Type, (int)offset, false), loc, flags);

	public SDValue GetMemBasePlusOffset(SDValue basePointer, SDValue offset, SDLoc loc, SDNodeFlags flags = .None)
	{
		if (mTLI.ShouldPreservePtrArith(Source, basePointer.Type))
			return GetNode(ISD.PTRADD, loc, basePointer.Type, basePointer, offset, flags);
		return GetNode(ISD.ADD, loc, basePointer.Type, basePointer, offset, flags.With(.InBounds, false));
	}

	/// For an offset that stays in the object.
	public SDValue GetObjectPtrOffset(SDLoc loc, SDValue pointer, uint64 offset) => GetMemBasePlusOffset(pointer, offset, loc, .NoUnsignedWrap | .InBounds);
	public SDValue GetObjectPtrOffset(SDLoc loc, SDValue pointer, SDValue offset) => GetMemBasePlusOffset(pointer, offset, loc, .NoUnsignedWrap | .InBounds);

	static uint64 CommonAlign(uint64 alignment, uint64 offset) => MathExtras.CommonAlignment(alignment, offset);

	/// The alignment of what a pointer points to, or 0 if nothing is known.
	public uint64 InferPtrAlign(SDValue pointer)
	{
		if (mTLI.IsGAPlusOffset(pointer.mNode, let global, let globalOffset))
		{
			let zeros = ValueTracking.ComputeKnownBits(global, mDataLayout).CountMinTrailingZeros;
			if (zeros != 0)
				return CommonAlign(1UL << Math.Min(31, zeros), (uint64)globalOffset);
		}
		if (let frameIndex = pointer.mNode as FrameIndexSDNode)
			return mMF.GetObjectAlign(frameIndex.mIndex);
		if (IsBaseWithConstantOffset(pointer))
		{
			if (let frameIndex = pointer[0].mNode as FrameIndexSDNode)
				return CommonAlign(mMF.GetObjectAlign(frameIndex.mIndex), pointer.GetConstantOperand(1));
		}
		return 0;
	}

	/// Whether load reads the bytes that come distance times the size after those of first.
	public bool AreNonVolatileConsecutiveLoads(LoadSDNode load, LoadSDNode first, int bytes, int distance)
	{
		if (load.IsVolatile || first.IsVolatile || !load.IsSimple || load.IsIndexed || first.IsIndexed || (load.Chain != first.Chain) || (load.mMemoryVT.Bits / 8 != bytes))
			return false;
		let firstPlace = BaseIndexOffset.Match(first, this);
		let place = BaseIndexOffset.Match(load, this);
		return firstPlace.EqualBaseIndex(place, this, let offset) && (distance * bytes == offset);
	}

	// Parts of values

	public (SDValue low, SDValue high) SplitScalar(SDValue value, SDLoc loc, EVT low, EVT high)
	{
		let lowPart = GetNode(ISD.EXTRACT_ELEMENT, loc, low, value, GetIntPtrConstant(0, loc));
		let highPart = GetNode(ISD.EXTRACT_ELEMENT, loc, high, value, GetIntPtrConstant(1, loc));
		return (lowPart, highPart);
	}

	public (EVT low, EVT high) GetSplitDestVTs(EVT type)
	{
		let half = type.IsVector ? type.HalfCount : mTLI.GetTypeToTransformTo(type);
		return (half, half);
	}

	/// Splits a vector where another one of type envelope is split. highIsEmpty is set if nothing remains for the second part.
	public (EVT low, EVT high) GetDependentSplitDestVTs(EVT type, EVT envelope, out bool highIsEmpty)
	{
		highIsEmpty = type.Count <= envelope.Count;
		return highIsEmpty ? (type, type.ChangeCount(envelope.Count)) : (type.ChangeCount(envelope.Count), type.ChangeCount(type.Count - envelope.Count));
	}

	public (SDValue low, SDValue high) SplitVector(SDValue value, SDLoc loc, EVT low, EVT high)
	{
		let lowPart = GetExtractSubvector(loc, low, value, 0);
		let highPart = GetNode(ISD.EXTRACT_SUBVECTOR, loc, high, value, GetVectorIdxConstant((uint64)low.Count, loc));
		return (lowPart, highPart);
	}

	public (SDValue low, SDValue high) SplitVector(SDValue value, SDLoc loc)
	{
		let types = GetSplitDestVTs(value.Type);
		return SplitVector(value, loc, types.low, types.high);
	}

	public (SDValue low, SDValue high) SplitVectorOperand(SDNode node, int index) => SplitVector(node[index], node);

	/// Splits the length of an operation on a vector.
	public (SDValue low, SDValue high) SplitEVL(SDValue length, EVT vectorVT, SDLoc loc)
	{
		let type = length.Type;
		let half = GetElementCount(loc, type, vectorVT.Count / 2, vectorVT.IsScalableVector);
		let low = GetNode(ISD.UMIN, loc, type, length, half);
		let high = GetNode(ISD.USUBSAT, loc, type, length, half);
		return (low, high);
	}

	/// Fills up a vector to the next power of two of elements.
	public SDValue WidenVector(SDValue value, SDLoc loc)
	{
		let type = value.Type;
		let wide = type.ChangeCount(BitFloor(type.Count) * 2);
		return GetInsertSubvector(loc, GetUndef(wide), value, 0);
	}

	public void ExtractVectorElements(SDValue value, List<SDValue> elements, int start = 0, int count = 0, EVT elementType = default)
	{
		let type = elementType.IsValid ? elementType : value.Type.Scalar;
		for (int i < (count == 0) ? value.Type.Count : count)
			elements.Add(GetExtractVectorElt(value, type, value, start + i));
	}

	// Operations on vectors as scalar ones

	/// Does the operation of a node for each element. The result has resultCount elements, or as many as the node if that is 0.
	public SDValue UnrollVectorOp(SDNode node, int resultCount = 0)
	{
		let loc = SDLoc(node);
		let elementVT = node.GetType(0).Scalar;
		let total = (resultCount == 0) ? node.GetType(0).Count : resultCount;
		let count = Math.Min(node.GetType(0).Count, total);
		let operands = scope SDValue[node.NumOperands];
		let results = scope List<SDValue>();
		if (node.NumValues == 2)
		{
			let secondVT = node.GetType(1).Scalar;
			let secondResults = scope List<SDValue>();
			for (int i < count)
			{
				for (int j < operands.Count)
					operands[j] = GetExtractVectorElt(loc, node[j].Type.Scalar, node[j], i);
				let result = GetNode(node.mOpcode, loc, GetVTList(elementVT, secondVT), (Span<SDValue>)operands);
				results.Add(result);
				secondResults.Add(result.GetValue(1));
			}
			for (int i = count; i < total; i++)
			{
				results.Add(GetUndef(elementVT));
				secondResults.Add(GetUndef(secondVT));
			}
			let first = GetBuildVector(EVT.Vector(elementVT, total), loc, results);
			let second = GetBuildVector(EVT.Vector(secondVT, total), loc, secondResults);
			return GetMergeValues(.(scope SDValue[](first, second)), loc);
		}

		for (int i < count)
		{
			for (int j < operands.Count)
				operands[j] = node[j].Type.IsVector ? GetExtractVectorElt(loc, node[j].Type.Scalar, node[j], i) : node[j];
			switch (node.mOpcode)
			{
			case ISD.VSELECT:
				results.Add(GetNode(ISD.SELECT, loc, elementVT, (Span<SDValue>)operands));
			case ISD.SHL, ISD.SRA, ISD.SRL, ISD.ROTL, ISD.ROTR:
				results.Add(GetNode(node.mOpcode, loc, elementVT, operands[0], GetShiftAmountOperand(operands[0].Type, operands[1])));
			case ISD.SIGN_EXTEND_INREG:
				results.Add(GetNode(node.mOpcode, loc, elementVT, operands[0], GetValueType(((VTSDNode)operands[1].mNode).mVT.Scalar)));
			case ISD.ADDRSPACECAST:
				let spaces = (AddrSpaceCastSDNode)node;
				results.Add(GetAddrSpaceCast(loc, elementVT, operands[0], spaces.mSrcAddressSpace, spaces.mDestAddressSpace));
			default:
				results.Add(GetNode(node.mOpcode, loc, elementVT, (Span<SDValue>)operands, node.mFlags));
			}
		}
		for (int i = count; i < total; i++)
			results.Add(GetUndef(elementVT));
		return GetBuildVector(EVT.Vector(elementVT, total), loc, results);
	}

	public (SDValue result, SDValue overflow) UnrollVectorOverflowOp(SDNode node, int resultCount = 0)
	{
		let loc = SDLoc(node);
		let resultVT = node.GetType(0);
		let elementVT = resultVT.Scalar, overflowVT = node.GetType(1).Scalar;
		let total = (resultCount == 0) ? resultVT.Count : resultCount;
		let count = Math.Min(resultVT.Count, total);
		let left = scope List<SDValue>(), right = scope List<SDValue>();
		ExtractVectorElements(node[0], left, 0, count);
		ExtractVectorElements(node[1], right, 0, count);
		let types = GetVTList(elementVT, mTLI.GetSetCCResultType(mDataLayout, elementVT));
		let results = scope List<SDValue>(), overflows = scope List<SDValue>();
		for (int i < count)
		{
			let result = GetNode(node.mOpcode, loc, types, .(scope SDValue[](left[i], right[i])));
			let isTrue = GetBoolConstant(true, loc, overflowVT, resultVT);
			let isFalse = GetConstant(0, loc, overflowVT);
			results.Add(result);
			overflows.Add(GetSelect(loc, overflowVT, result.GetValue(1), isTrue, isFalse));
		}
		for (int i = count; i < total; i++)
		{
			results.Add(GetUndef(elementVT));
			overflows.Add(GetUndef(overflowVT));
		}
		let first = GetBuildVector(EVT.Vector(elementVT, total), loc, results);
		return (first, GetBuildVector(EVT.Vector(overflowVT, total), loc, overflows));
	}

	/// Finds the vector of which extract takes the reduction, made of shuffles that halve it. opcode gets the operation, one of the candidates.
	public SDValue MatchBinOpReduction(SDNode extract, out int32 opcode, Span<int32> candidates, bool allowPartials = false)
	{
		opcode = 0;
		if ((extract.mOpcode != ISD.EXTRACT_VECTOR_ELT) || !IsNullConstant(extract[1]))
			return default;
		var op = extract[0];
		let candidate = op.Opcode;
		bool isCandidate = false;
		for (let one in candidates)
			isCandidate |= one == candidate;
		if (!isCandidate)
			return default;
		// The order of the operands changes, which matters for floating-point numbers.
		if (op.Type.IsFloatingPoint)
		{
			Runtime.Assert(candidate == ISD.FADD, "no reduction of floating-point numbers for this operation");
			if (!op.Flags.Has(.NoSignedZeros) || !op.Flags.Has(.AllowReassociation))
				return default;
		}

		let stages = MathExtras.Log2((uint64)op.Type.Count);
		SDValue previous = default;
		for (int i < stages)
		{
			let end = 1 << i;
			ShuffleVectorSDNode shuffle = null;
			if (op.Opcode == candidate)
			{
				let left = op[0], right = op[1];
				shuffle = left.mNode as ShuffleVectorSDNode;
				if (shuffle != null)
					op = right;
				else
				{
					shuffle = right.mNode as ShuffleVectorSDNode;
					op = left;
				}
				if ((shuffle != null) && (shuffle[0] != op))
					shuffle = null;
				for (int index = 0; (shuffle != null) && (index < end); index++)
				{
					if (shuffle.GetMaskElt(index) != end + index)
						shuffle = null;
				}
			}
			if (shuffle == null)
			{
				// The first stages may still be a reduction of a part of the vector.
				if (!allowPartials || previous.IsNull)
					return default;
				let part = EVT.Vector(previous.Type.Scalar, end);
				if (!mTLI.IsExtractSubvectorCheap(part, previous.Type, 0))
					return default;
				opcode = candidate;
				return GetExtractSubvector(previous, part, previous, 0);
			}
			previous = op;
		}

		// The first stage may have split the vector.
		while (op.Opcode == candidate)
		{
			let count = (uint64)op.Type.Count;
			let left = op[0], right = op[1];
			if ((left.Opcode != ISD.EXTRACT_SUBVECTOR) || (right.Opcode != ISD.EXTRACT_SUBVECTOR) || (left[0] != right[0]))
				break;
			let source = left[0];
			if ((uint64)source.Type.Count != 2 * count)
				break;
			let leftIndex = left.GetConstantOperand(1), rightIndex = right.GetConstantOperand(1);
			if (!((leftIndex == 0) && (rightIndex == count)) && !((rightIndex == 0) && (leftIndex == count)))
				break;
			op = source;
		}
		opcode = candidate;
		return op;
	}

	/// The operand with which an operation gives the other one, or nothing if there is none.
	public SDValue GetNeutralElement(int32 opcode, SDLoc loc, EVT type, SDNodeFlags flags)
	{
		switch (opcode)
		{
		case ISD.ADD, ISD.OR, ISD.XOR, ISD.UMAX:
			return GetConstant(0, loc, type);
		case ISD.MUL:
			return GetConstant(1, loc, type);
		case ISD.AND, ISD.UMIN:
			return GetAllOnesConstant(loc, type);
		case ISD.SMAX:
			return GetConstant(APInt.SignedMin(type.Bits), loc, type);
		case ISD.SMIN:
			return GetConstant(APInt.SignedMax(type.Bits), loc, type);
		case ISD.FADD:
			return GetConstantFP(flags.Has(.NoSignedZeros) ? 0.0 : -0.0, loc, type);
		case ISD.FMUL:
			return GetConstantFP(1.0, loc, type);
		case ISD.FMINNUM, ISD.FMAXNUM, ISD.FMINIMUM, ISD.FMAXIMUM:
			let kind = type.FloatKind;
			let isNum = (opcode == ISD.FMINNUM) || (opcode == ISD.FMAXNUM);
			let isMax = (opcode == ISD.FMAXNUM) || (opcode == ISD.FMAXIMUM);
			APFloat neutral;
			if (isNum && !flags.Has(.NoNaNs))
			{
				neutral = .QuietNaN(kind);
				if (isMax)
					neutral = -neutral;
			}
			else
				neutral = !flags.Has(.NoInfs) ? .Infinity(kind, isMax) : .Largest(kind, isMax);
			return GetConstantFP(neutral, loc, type);
		default:
			return default;
		}
	}

	/// Calls a library function that reads or writes the floating-point state at pointer and returns the chain.
	public SDValue MakeStateFunctionCall(RTLIB libcall, SDValue pointer, SDValue chain, SDLoc loc)
	{
		let call = scope CallLoweringInfo(this);
		call.mLoc = loc;
		call.mChain = chain;
		call.mArgs.Add(.(pointer, pointer.Type.GetType(mContext)));
		call.SetLibCallee(libcall, mContext.VoidType);
		return mTLI.LowerCallTo(call).chain;
	}
}
