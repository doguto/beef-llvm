// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86TargetTransformInfo.cpp (parts of vectors)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86TTIImpl
{
	public override InstructionCost GetVectorInstrCost(Opcode opcode, IRType vectorType, TargetCostKind kind, int? position, Value operand0 = null, Value operand1 = null)
	{
		let type = TypeOf(vectorType);
		if (type == .Other)
			return Unsupported(scope $"'{opcode.Name}' on {vectorType}");
		if (vectorType.IsScalableVector)
			return .Invalid;
		let element = vectorType.ElementType;
		let isInsertion = opcode == .InsertElement;
		if (position == null)
		{
			// By way of the stack.
			let vectorAlign = mLayout.PreferredAlign(vectorType), scalarAlign = mLayout.PreferredAlign(element);
			let store = GetMemoryOpCost(.Store, vectorType, vectorAlign, 0, kind);
			if (!isInsertion)
				return store + GetMemoryOpCost(.Load, element, scalarAlign, 0, kind);
			return store + GetMemoryOpCost(.Store, element, scalarAlign, 0, kind) + GetMemoryOpCost(.Load, vectorType, vectorAlign, 0, kind);
		}
		// MOVMSK gets all of the bits at once.
		if (!isInsertion && (type.ScalarBits == 1) && (type.Count > 1))
			return 1;
		let legal = mSubtarget.GetLegalizationCost(type).type;
		if (!legal.IsVector)
			return cFree;
		// The part of a register that has the element, and its position there.
		int index = position.Value % legal.Count;
		int partCount = legal.Count;
		int moves = 0;
		if (legal.Bits > 128)
		{
			partCount = legal.Count / (legal.Bits / 128);
			if (index >= partCount)
			{
				moves = isInsertion ? 2 : 1;
				index %= partCount;
			}
		}
		let scalar = legal.Scalar;
		let isCheap = ((scalar == .i16) && Has(.SSE2)) || (scalar.IsInteger && Has(.SSE41)) ||
			((scalar == .f32) && isInsertion && ((Has(.SSE1) && (index == 0)) || Has(.SSE41)));
		if (index == 0)
		{
			// Scalars are in the lowest element already.
			if (element.IsFloatingPoint && (!isInsertion || (operand0 == null) || (operand0 is UndefValue)))
				return moves;
			if (isInsertion && (operand0 is UndefValue))
			{
				if ((operand1 as Instruction)?.mOpcode == .Load)
					return moves;
				if (!isCheap)
					return (((operand1 is Constant) && operand1.mType.IsInteger) ? 2 : 1) + moves;
			}
			if (element.IsInteger && !isInsertion)
				return 1 + moves;
		}
		if (Has(.UseSLMArithCosts) && !isInsertion)
		{
			switch (scalar)
			{
			case .i8, .i16, .i32: return 4 + moves;
			case .i64: return 7 + moves;
			default:
			}
		}
		if (isCheap)
			return 1 + moves;
		InstructionCost shuffle = 1;
		if (isInsertion)
		{
			var part = vectorType;
			if ((type.Scalar != scalar) || (type.Bits >= 128))
				part = vectorType.mContext.GetVector(element, (uint64)partCount, false);
			shuffle = GetShuffleCost(.PermuteTwoSrc, part, part, default, kind, 0, part);
		}
		return shuffle + (element.IsFloatingPoint ? 0 : 1) + moves;
	}

	static X86CostOp OpOf(ShuffleKind kind)
	{
		switch (kind)
		{
		case .Broadcast: return .Broadcast;
		case .Reverse: return .Reverse;
		case .Select: return .Select;
		case .PermuteSingleSrc, .ExtractSubvector: return .PermuteSingleSrc;
		case .PermuteTwoSrc, .Transpose, .InsertSubvector: return .PermuteTwoSrc;
		case .Splice: return .Splice;
		}
	}

	public override bool HasVectorRegisters => mSubtarget.HasSSE1;

	public override int VectorRegisterBitWidth
	{
		get
		{
			let preferred = mSubtarget.PreferVectorWidth;
			return (Has(.AVX512) && (preferred >= 512)) ? 512 : (mSubtarget.HasAVX && (preferred >= 256)) ? 256 :
				(mSubtarget.HasSSE1 && (preferred >= 128)) ? 128 : 0;
		}
	}

	/// Upstream looks at the evolution of the address only for vectors of addresses.
	public override InstructionCost GetAddressComputationCost(IRType pointerType, TargetCostKind kind) => 0;

	public override InstructionCost GetShuffleCost(ShuffleKind shuffleKind, IRType to, IRType from, Span<int32> mask, TargetCostKind kind, int position,
		IRType part, Span<Value> operands = default, Instruction context = null)
	{
		var index = position;
		var part;
		let type = TypeOf(from);
		if ((type == .Other) || (TypeOf(to) == .Other))
			return Unsupported(scope $"shuffles of {from}");
		if (from.IsScalableVector || to.IsScalableVector)
			return .Invalid;
		var (count, legal) = mSubtarget.GetLegalizationCost(type);
		var shuffle = ImproveKind(shuffleKind, mask, from, ref index, ref part);

		if (!operands.IsEmpty)
		{
			bool isConstant = true;
			for (let operand in operands)
				isConstant &= operand is Constant;
			if (isConstant)
				return cFree;
		}
		if ((shuffle == .PermuteTwoSrc) && (mask.Length == 2 * type.Count) && ShuffleVectorInst.IsIdentityMask(mask, mask.Length))
		{
			// Puts one behind the other.
			let whole = from.mContext.GetVector(from.ElementType, (uint64)mask.Length, false);
			return GetShuffleCost(.InsertSubvector, whole, whole, mask, kind, type.Count, from);
		}
		if (shuffle == .Transpose)
			shuffle = .PermuteTwoSrc;
		if (shuffle == .Broadcast)
		{
			// All registers of the result are the same.
			count = 1;
			if (!operands.IsEmpty && ((operands[0] as Instruction)?.mOpcode == .Load) && operands[0].HasOneUse &&
				(Has(.AVX2) || (Has(.AVX) && (legal.ScalarBits >= 32))))
				return cFree;
		}

		bool staysInLane = false;
		bool isSingleElement = false;
		if ((type.Bits % 128 == 0) && (type.ScalarBits == legal.ScalarBits) && (mask.Length == type.Count))
		{
			let perLane = mask.Length / (type.Bits / 128);
			staysInLane = true;
			int used = 0;
			for (let element in mask)
			{
				if (element < 0)
					continue;
				used++;
				staysInLane &= (element % mask.Length) / perLane == @element.Index / perLane;
			}
			isSingleElement = used == 1;
		}
		if (legal.IsVector && (legal.Scalar == .bf16))
			legal = .Vector(.f16, legal.Count);

		if ((shuffle == .ExtractSubvector) && legal.IsVector)
		{
			if (index % legal.Count == 0)
				return cFree;
			let partType = TypeOf(part);
			let (partCost, legalPart) = mSubtarget.GetLegalizationCost(partType);
			if (legalPart.IsVector)
			{
				if ((index % legalPart.Count == 0) && (legal.Count % legalPart.Count == 0))
					return partCost;
				if ((legalPart.Count > partType.Count) && (index % partType.Count == 0) && (legalPart.Count % partType.Count == 0) &&
					(legal.Scalar == legalPart.Scalar) && (legal.ScalarBits == from.ElementType.PrimitiveSizeInBits))
				{
					let whole = from.mContext.GetVector(from.ElementType, (uint64)legal.Count, false);
					let wider = from.mContext.GetVector(from.ElementType, (uint64)legalPart.Count, false);
					let start = (index % legal.Count) / legalPart.Count * legalPart.Count;
					// PSHUFD or PSHUFB move the part to the front; without them it takes two instructions.
					return GetShuffleCost(.ExtractSubvector, whole, whole, default, kind, start, wider) + (((partType.Bits >= 32) || Has(.SSSE3)) ? 1 : 2);
				}
			}
			shuffle = .PermuteSingleSrc;
		}

		if ((shuffle == .InsertSubvector) && legal.IsVector)
		{
			let legalTo = mSubtarget.GetLegalizationCost(TypeOf(to)).type;
			let partType = TypeOf(part);
			let (partCost, legalPart) = mSubtarget.GetLegalizationCost(partType);
			if (legalPart.IsVector)
			{
				let isWhole = (legalTo.Count == legalPart.Count) && (partType.Count % legalPart.Count == 0);
				if ((index % legalPart.Count == 0) && (legalTo.Count % legalPart.Count == 0))
					return isWhole ? cFree : partCost;
			}
			// MOVSS or INSERTPS.
			if ((count == 1) && (legal == .v4f32) && (partCost == 1) && (legalPart == .f32) && ((index == 0) || Has(.SSE41)))
				return 1;
			shuffle = ((index == 0) && (count == 1)) ? .Select : .PermuteTwoSrc;
		}

		int? found = null;
		Lookup!(found, (type.Bits < 128) && !Has(.SSSE3) && Has(.SSE2), X86CostTables.cShuffleSSE2SubVector, OpOf(shuffle), type, kind);
		if (found != null)
			return count * found.Value;
		if (count != 1)
			return SplitShuffleCost(shuffle, to, from, mask, kind, index, part, count, legal);
		if (staysInLane && isSingleElement)
			return cBasic;

		let op = OpOf(shuffle);
		Lookup!(found, Has(.VBMI), X86CostTables.cShuffleAVX512VBMI, op, legal, kind);
		Lookup!(found, Has(.BWI), X86CostTables.cShuffleAVX512BW, op, legal, kind);
		Lookup!(found, Has(.AVX512), X86CostTables.cShuffleAVX512, op, legal, kind);
		Lookup!(found, staysInLane && Has(.AVX2), X86CostTables.cShuffleAVX2InLane, op, legal, kind);
		Lookup!(found, Has(.AVX2), X86CostTables.cShuffleAVX2, op, legal, kind);
		Lookup!(found, Has(.XOP), X86CostTables.cShuffleXOP, op, legal, kind);
		Lookup!(found, staysInLane && Has(.AVX), X86CostTables.cShuffleAVX1InLane, op, legal, kind);
		Lookup!(found, Has(.AVX), X86CostTables.cShuffleAVX1, op, legal, kind);
		Lookup!(found, Has(.SSE41), X86CostTables.cShuffleSSE41, op, legal, kind);
		Lookup!(found, Has(.SSSE3), X86CostTables.cShuffleSSSE3, op, legal, kind);
		if ((found == null) && Has(.SSE3) && (op == .Broadcast) && (legal == .v2f64))
		{
			// MOVDDUP takes it from memory.
			for (let operand in operands)
			{
				if ((operand as Instruction)?.mOpcode == .Load)
					return 0;
			}
		}
		Lookup!(found, Has(.SSE2), X86CostTables.cShuffleSSE2, op, legal, kind);
		if ((found == null) && Has(.SSE1) && (legal == .v4f32) && (mask.Length == 4))
		{
			// SHUFPS takes two elements of each source.
			bool IsPair(int32 a, int32 b) => (a < 0) || (b < 0) || ((a & 4) == (b & 4));
			if (IsPair(mask[0], mask[1]) && IsPair(mask[2], mask[3]))
				return 1;
		}
		Lookup!(found, Has(.SSE1), X86CostTables.cShuffleSSE1, op, legal, kind);
		return (found != null) ? found.Value : base.GetShuffleCost(shuffle, to, from, mask, kind, index, part);
	}

	/// Of sources that need several registers, each of which has some of the elements.
	InstructionCost SplitShuffleCost(ShuffleKind shuffle, IRType to, IRType from, Span<int32> mask, TargetCostKind kind, int index, IRType part, int count,
		EVT legal)
	{
		if (!legal.IsVector || (legal.ScalarBits != from.ElementType.PrimitiveSizeInBits) || (legal.Count >= CountOf(from)))
			return base.GetShuffleCost(shuffle, to, from, mask, kind, index, part);
		let sourceCount = ((int)mLayout.StoreSize(from) + legal.Bits / 8 - 1) / (legal.Bits / 8);
		let single = FixedVector(from.ElementType, legal.Count);
		if (mask.IsEmpty)
			return (sourceCount - 1) * count * GetShuffleCost(.PermuteTwoSrc, single, single, default, kind, 0, null);
		let destCount = GetLegalizationCost(FixedVector(from.ElementType, mask.Length)).cost;
		let registers = Math.Max(sourceCount, destCount);
		let wholeMask = scope List<int32>(mask);
		while (wholeMask.Count < registers * legal.Count)
			wholeMask.Add(-1);
		InstructionCost cost = 0;
		int previousSource = 0;
		let previousMask = scope List<int32>();
		VectorUtils.ProcessShuffleMasks(wholeMask, registers, registers, registers, scope () => {},
			scope [&] (registerMask, source, dest) =>
			{
				if (!ShuffleVectorInst.IsIdentityMask(registerMask, registerMask.Length))
				{
					bool isSame = !previousMask.IsEmpty && (previousSource == source) && (previousMask.Count == registerMask.Length);
					for (int i = 0; isSame && (i < registerMask.Length); i++)
						isSame = previousMask[i] == registerMask[i];
					// The same as before only takes a copy.
					cost += isSame ? cBasic : GetShuffleCost(.PermuteSingleSrc, single, single, registerMask, kind, 0, null);
					return;
				}
				previousSource = source;
				previousMask.Clear();
				previousMask.AddRange(registerMask);
			},
			scope [&] (registerMask, first, second, isNewRegister) =>
			{
				cost += GetShuffleCost(.PermuteTwoSrc, single, single, registerMask, kind, 0, null);
			});
		return cost;
	}
}
