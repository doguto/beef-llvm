// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BoUpSLP::getEntryCost, getGEPCosts
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.Transforms.Vectorize.SLPUtils;

namespace BeefLLVM.Transforms.Vectorize;

extension SLPBase
{
	static bool HasOnlyConstantIndices(GetElementPtrInst gep)
	{
		for (int i = 1; i < gep.NumOperands; i++)
		{
			if (!(gep.GetOperand(i) is ConstantInt))
				return false;
		}
		return true;
	}

	static bool IsGEPOperator(Value value) => (value is GetElementPtrInst) || ((value is ConstantExpr) && (((ConstantExpr)value).mOpcode == .GetElementPtr));

	/// Calculate the scalar and the vector costs from vectorizing set of GEPs.
	protected (InstructionCost scalar, InstructionCost vector) GetGEPCosts(Span<Value> pointers, Value basePointer, Opcode opcode, TargetCostKind kind,
		IRType scalarType, IRType vectorType)
	{
		// Here we differentiate two cases: (1) when Ptrs represent a regular vectorization tree node (as they are pointer arguments of scattered
		// loads) or (2) when Ptrs are the arguments of loads or stores being vectorized as plane wide unit-stride load/store since all the
		// loads/stores are known to be from/to adjacent locations.
		if ((opcode == .Load) || (opcode == .Store))
		{
			// Case 2: estimate costs for pointer related costs when vectorizing to a wide load/store. Scalar cost is estimated as a set of pointers
			// with known relationship between them. For vector code we will use BasePtr as argument for the wide load/store but we also need to account
			// all the instructions which are going to stay in vectorized code due to uses outside of these scalar loads/stores.
			let scalarCost = mTarget.GetPointersChainCost(pointers, basePointer, .KnownStride, scalarType, kind);
			let retained = scope List<Value>();
			for (let pointer in pointers)
			{
				// For simplicity assume Ptr to stay in vectorized code if it's not a GEP instruction. We don't care since it's cost considered free.
				// TODO: We should check for any uses outside of vectorizable tree rather than just single use.
				if ((pointer == basePointer) || !(pointer is GetElementPtrInst) || !pointer.HasOneUse)
					retained.Add(pointer);
			}
			// If all pointers stay in vectorized code then we don't have any savings on that.
			if (retained.Count == pointers.Length)
				return (0, 0);
			return (scalarCost, mTarget.GetPointersChainCost(retained, basePointer, .KnownStride, vectorType, kind));
		}
		// Case 1: Ptrs are the arguments of loads that we are going to transform into masked gather load intrinsic. All the scalar GEPs will be
		// removed as a result of vectorization. For any external uses of some lanes extract element instructions will be generated (which cost is
		// estimated separately).
		bool isUnknownStride = true;
		for (let pointer in pointers)
			isUnknownStride &= (pointer is GetElementPtrInst) && !HasOnlyConstantIndices((GetElementPtrInst)pointer);
		let scalarCost = mTarget.GetPointersChainCost(pointers, basePointer, isUnknownStride ? .UnknownStride : .KnownStride, scalarType, kind);
		var gep = basePointer;
		if (!IsGEPOperator(gep))
		{
			gep = null;
			for (let pointer in pointers)
			{
				if (IsGEPOperator(pointer))
				{
					gep = pointer;
					break;
				}
			}
		}
		if (gep == null)
			return (scalarCost, 0);
		let operands = scope List<Value>();
		for (let operand in ((User)gep).Operands)
			operands.Add(operand);
		return (scalarCost, mTarget.GetGEPCost((User)gep, operands, vectorType, kind));
	}

	/// What is known about all of the operands.
	protected static OperandValueInfo GetOperandsInfo(List<Value> operands)
	{
		// TODO: We should allow undef elements here
		bool isConstant = true, isUniform = true, isPowerOf2 = true, isNegatedPowerOf2 = true;
		for (let value in operands)
		{
			isConstant &= IsConstant(value) && !(value is UndefValue);
			isUniform &= value == operands[0];
			let number = value as ConstantInt;
			isPowerOf2 &= (number != null) && number.mValue.IsPowerOf2;
			isNegatedPowerOf2 &= (number != null) && (-number.mValue).IsPowerOf2;
		}
		return .(isConstant ? (isUniform ? .UniformConstant : .NonUniformConstant) : (isUniform ? .UniformValue : .AnyValue),
			isNegatedPowerOf2 ? .NegatedPowerOf2 : isPowerOf2 ? .PowerOf2 : .None);
	}
}

extension BoUpSLP
{
	CastContextHint GetCastContextHint(TreeEntry entry)
	{
		if (entry.mState == .ScatterVectorize)
			return .GatherScatter;
		if (entry.mState == .CompressVectorize)
			return .Masked;
		// Upstream tells reversed loads from others here, which no target of this port does.
		return ((entry.mState == .Vectorize) && (entry.Opcode == .Load) && !entry.IsAltShuffle && entry.mReorderIndices.IsEmpty) ? .Normal : .None;
	}

	/// Calculates the cost of the node: the difference between the vector and the scalar code.
	class EntryCost
	{
		const TargetCostKind cKind = .RecipThroughput;

		BoUpSLP mR;
		TreeEntry mE;
		TargetTransformInfo mTarget;
		List<Value> mScalars;
		IRType mScalarType, mOrigScalarType, mVectorType, mFinalVectorType;
		(int bits, bool isSigned)? mMinBW;
		InstructionCost mCommonCost = 0;
		SetVector<Value> mUniqueValues = new .() ~ delete _;
		List<int> mUniqueIndexes = new .() ~ delete _;
		BitVector mUsedScalars = new .() ~ delete _;
		Instruction mMain;

		public this(BoUpSLP r, TreeEntry entry)
		{
			mR = r;
			mE = entry;
			mTarget = r.mTarget;
			mScalars = entry.mScalars;
		}

		(int bits, bool isSigned)? MinBWOf(TreeEntry entry)
		{
			if (mR.mMinBWs.TryGetValue(entry, let width))
				return width;
			return null;
		}

		IRType WithBits(IRType type, int bits) => type.mContext.GetInt(bits);
		IRType BoolType => mMain.Context.GetInt(1);
		int BitsOf(IRType type) => (.)mR.mLayout.SizeInBits(type);

		public InstructionCost Get(Span<Value> vectorizedVals, HashSet<Value> checkedExtracts)
		{
			mScalarType = GetValueType(mScalars[0]);
			if (!mR.IsValidElementType(mScalarType))
				return .Invalid;
			// If we have computed a smaller type for the expression, update the vector type so that the costs will be accurate.
			mMinBW = MinBWOf(mE);
			mOrigScalarType = mScalarType;
			if (mMinBW.HasValue)
			{
				let narrow = WithBits(mScalarType, mMinBW.Value.bits);
				mScalarType = mScalarType.IsFixedVector ? GetWidenedType(narrow, (.)mScalarType.NumElements) : narrow;
			}
			mVectorType = GetWidenedType(mScalarType, mScalars.Count);
			mFinalVectorType = GetWidenedType(mScalarType, mE.VectorFactor);
			if (mE.IsGather || mR.mTransformedToGatherNodes.ContainsKey(mE))
			{
				if (AllConstant(mScalars))
					return 0;
				if (IsOpcode(mScalars[0], .InsertElement))
					return .Invalid;
				if (mScalars[0] is CmpInst)
					mScalarType = mScalars[0].mType;
				let estimator = scope ShuffleCostEstimator(mR, mScalarType, vectorizedVals, checkedExtracts);
				return mR.ProcessBuildVector<InstructionCost>(mE, mScalarType, estimator);
			}
			if (mE.mState == .SplitVectorize)
			{
				let first = mE.mCombinedEntriesWithIndices[0], second = mE.mCombinedEntriesWithIndices.Back;
				let secondVF = mR.mTree[second.entry].VectorFactor;
				if (mE.mReorderIndices.IsEmpty)
					return mR.ShuffleCost(.InsertSubvector, mFinalVectorType, default, cKind, second.lane, GetWidenedType(mScalarType, secondVF));
				let mask = scope List<int32>();
				mE.GetSplitMask(mask);
				return mR.ShuffleCost(.PermuteTwoSrc, GetWidenedType(mScalarType, Math.Max(mR.mTree[first.entry].VectorFactor, secondVF)), mask, cKind);
			}
			let mask = scope List<int32>();
			if (!mE.mReorderIndices.IsEmpty && (mE.mState != .CompressVectorize))
			{
				// For stores the order is actually a mask.
				if (mE.Opcode == .Store)
					Assign(mask, mE.mReorderIndices);
				else
					InversePermutation(mE.mReorderIndices, mask);
			}
			if (!mE.mReuseShuffleIndices.IsEmpty)
				AddMask(mask, mE.mReuseShuffleIndices);
			if (!mask.IsEmpty && !ShuffleVectorInst.IsIdentityMask(mask, mask.Count))
				mCommonCost = mR.ShuffleCost(.PermuteSingleSrc, mFinalVectorType, mask);
			mMain = mE.MainOp;
			for (let value in mScalars)
			{
				if (mUniqueValues.Add(value))
					mUniqueIndexes.Add(@value.Index);
			}
			mUsedScalars.Resize(mUniqueValues.Count);
			for (int i < mUniqueValues.Count)
			{
				let value = mUniqueValues[i];
				if (!(value is Instruction) || mE.IsCopyableElement(value) || (mR.GetTreeEntries(value)[0] != mE))
					mUsedScalars.Add(i);
			}
			if (mE.mCombinedOp == .MinMax)
				return GetCostDiff(scope (i) => GetMinMaxCost(mOrigScalarType), scope (common) => GetMinMaxCost(mVectorType) + common);
			if (mE.mCombinedOp == .FMulAdd)
				return GetCostDiff(scope (i) => (mUniqueValues[i] is PoisonValue) ? 0 : mR.CanConvertToFMA(scope Value[](mUniqueValues[i]), mE.mS),
					scope => GetFMulAddVectorCost);
			if (mE.IsAltShuffle)
				return GetCostDiff(scope => GetPlainScalarCost, scope => GetAlternateVectorCost);
			return GetOperationCost();
		}

		InstructionCost GetPlainScalarCost(int i) => (mUniqueValues[i] is PoisonValue) ? 0 : mR.InstructionCostOf((Instruction)mUniqueValues[i], cKind);

		CastContextHint CastContextHintOf(Value value)
		{
			let entries = mR.GetTreeEntries(value);
			if (entries.Length == 1)
				return mR.GetCastContextHint(entries[0]);
			let source = mR.GetSameOpcode(mE.GetOperand(0));
			return (source.IsValid && (source.Opcode == .Load) && !source.IsAltShuffle) ? .GatherScatter : .None;
		}

		InstructionCost GetCostDiff(delegate InstructionCost(int) scalarCostOf, delegate InstructionCost(InstructionCost) vectorCostOf)
		{
			// Calculate the cost of this instruction.
			InstructionCost scalarCost = 0;
			let count = mUniqueValues.Count;
			if (mMain.IsCast || (mMain.mOpcode == .Call))
				// For some of the instructions no need to calculate cost for each particular instruction, we can use the cost of the single instruction x
				// total number of scalar instructions.
				scalarCost = (count - mUsedScalars.SetCount) * scalarCostOf(0);
			else
			{
				for (int i < count)
				{
					if (!mUsedScalars[i])
						scalarCost += scalarCostOf(i);
				}
			}
			return vectorCostOf(mCommonCost) + GetUserResizeCost() - scalarCost;
		}

		/// Check if the current node must be resized, if the parent node is not resized.
		InstructionCost GetUserResizeCost()
		{
			if (!mMinBW.HasValue || mMain.IsCast || (mE.mIdx == 0) || ((mE.Opcode == .Load) && !mE.mUserTreeIndex.IsValid))
				return 0;
			let user = mE.mUserTreeIndex.mUserTE;
			let edge = mE.mUserTreeIndex.mEdgeIdx;
			if (user.HasOpcode(.Select) && (edge == 0))
				return 0;
			let userMinBW = MinBWOf(user);
			let userType = userMinBW.HasValue ? WithBits(mScalarType, userMinBW.Value.bits) :
				(user.IsGather || (user.mState == .SplitVectorize)) ? user.mScalars[0].mType : user.GetOperand(edge)[0].mType;
			if (mScalarType == userType)
				return 0;
			let opcode = (BitsOf(mScalarType) > BitsOf(userType)) ? Opcode.Trunc : mMinBW.Value.isSigned ? Opcode.SExt : Opcode.ZExt;
			return mTarget.GetCastInstrCost(opcode, GetWidenedType(userType, mE.mScalars.Count), mVectorType, CastContextHintOf(mMain), cKind);
		}

		/// Calculate cost difference from vectorizing set of GEPs. Negative value means vectorizing is profitable.
		InstructionCost GetGEPCostDiff(List<Value> pointers, Value basePointer)
		{
			let (scalarCost, vectorCost) = mR.GetGEPCosts(pointers, basePointer, mE.Opcode, cKind, mOrigScalarType, mVectorType);
			return vectorCost - scalarCost;
		}

		InstructionCost GetMinMaxCost(IRType type, Instruction inst = null)
		{
			let values = scope List<Value>();
			if (inst != null)
				values.Add(inst);
			let (id, selectOnly) = ValueTracking.CanConvertToMinOrMaxIntrinsic((inst != null) ? values : mScalars);
			if (id == .None)
				return .Invalid;
			var canonical = type;
			if (type.ScalarType.IsPointer)
			{
				canonical = WithBits(type, BitsOf(type.ScalarType));
				if (type.IsVector)
					canonical = type.mContext.GetVector(canonical, (.)type.NumElements);
			}
			var cost = mTarget.GetIntrinsicTypeCost(id, canonical, scope IRType[](canonical, canonical), cKind);
			// If the selects are the only uses of the compares, they will be dead and we can adjust the cost by removing their cost.
			if ((inst != null) && selectOnly)
			{
				let compare = (CmpInst)inst.GetOperand(0);
				cost -= mTarget.GetCmpSelInstrCost(compare.mOpcode, type, BoolType, compare.mPredicate, cKind, default, default, compare);
			}
			return cost;
		}

		InstructionCost GetFMulAddVectorCost(InstructionCost common)
		{
			InstFlags flags = .FastMath;
			for (let value in mScalars)
			{
				let inst = value as Instruction;
				if ((inst == null) || !IsFPMathOperator(inst))
					continue;
				IntersectFastMath(ref flags, inst);
				IntersectFastMath(ref flags, inst.GetOperand(0));
			}
			return mR.GetFMulAddCost(mVectorType, flags) + common;
		}

		InstructionCost GetOperationCost()
		{
			switch (mE.Opcode)
			{
			case .PHI:
				return GetPHICost();
			case .ExtractValue, .ExtractElement:
				return GetExtractsCost();
			case .InsertElement:
				return GetInsertsCost();
			case .ZExt, .SExt, .FPToUI, .FPToSI, .FPExt, .PtrToInt, .IntToPtr, .SIToFP, .UIToFP, .Trunc, .FPTrunc, .BitCast:
				return GetCastCost();
			case .FCmp, .ICmp, .Select:
				return GetCmpSelCost();
			case .FNeg, .Add, .FAdd, .Sub, .FSub, .Mul, .FMul, .UDiv, .SDiv, .FDiv, .URem, .SRem, .FRem, .Shl, .LShr, .AShr, .And, .Or, .Xor:
				return GetCostDiff(scope => GetArithmeticScalarCost, scope => GetArithmeticVectorCost);
			case .GetElementPtr:
				return mCommonCost + GetGEPCostDiff(mScalars, mMain);
			case .Load:
				let load = (MemoryInst)mMain;
				let cost = GetCostDiff(scope (i) =>
					{
						let inst = (MemoryInst)mUniqueValues[i];
						return mTarget.GetMemoryOpCost(.Load, mOrigScalarType, inst.mAlign, inst.Pointer.mType.AddressSpace, cKind, default, inst);
					}, scope => GetLoadVectorCost);
				// If this node generates masked gather load then it is not a terminal node. Hence address operand cost is estimated separately.
				if (mE.mState == .ScatterVectorize)
					return cost;
				// Estimate cost of GEPs since this tree node is a terminator.
				let pointers = scope List<Value>();
				for (let value in mScalars)
					pointers.Add(((MemoryInst)value).Pointer);
				return cost + GetGEPCostDiff(pointers, load.Pointer);
			case .Store:
				return GetStoreCost();
			case .Call:
				return GetCostDiff(scope => GetCallScalarCost, scope (common) =>
					{
						let call = (CallBase)mMain;
						let types = scope List<IRType>();
						mR.BuildIntrinsicArgTypes(call, VectorUtils.GetVectorIntrinsicIDForCall(call, mR.mLibrary), (.)mVectorType.NumElements,
							mMinBW.HasValue ? mMinBW.Value.bits : 0, types);
						let costs = mR.GetVectorCallCosts(call, mVectorType, types);
						return ((costs.library < costs.intrinsic) ? costs.library : costs.intrinsic) + common;
					});
			case .ShuffleVector:
				return GetCostDiff(scope => GetPlainScalarCost, scope => GetGroupedShufflesCost);
			case .Freeze:
				return mCommonCost;
			default:
				Runtime.FatalError("slp-vectorizer: no cost for an instruction");
			}
		}

		InstructionCost GetPHICost()
		{
			// Count reused scalars.
			InstructionCost scalarCost = 0;
			let counted = scope HashSet<TreeEntry>();
			for (let value in mUniqueValues)
			{
				let phi = value as PHINode;
				if (phi == null)
					continue;
				let operands = scope List<Value>();
				for (int i < phi.NumIncoming)
					operands.Add(phi.GetIncomingValue(i));
				let entry = mR.GetSameValuesTreeEntry(operands[0], operands);
				if ((entry != null) && counted.Add(entry) && !entry.mReuseShuffleIndices.IsEmpty)
					scalarCost += TargetTransformInfo.cBasic * (entry.mReuseShuffleIndices.Count - entry.mScalars.Count);
			}
			return mCommonCost - scalarCost;
		}

		InstructionCost GetExtractsCost()
		{
			IRType sourceType = null;
			let demanded = scope BitVector();
			InstructionCost scalarCost = 0;
			let count = mUniqueValues.Count;
			for (int i < count)
			{
				if (mUsedScalars[i] || (mUniqueValues[i] is PoisonValue))
					continue;
				let inst = (Instruction)mUniqueValues[i];
				let aggregate = inst.GetOperand(0).mType;
				if (sourceType == null)
				{
					sourceType = (mE.Opcode == .ExtractElement) ? aggregate :
						GetWidenedType(mOrigScalarType, (aggregate.mKind == .Array) ? (.)aggregate.NumElements : aggregate.mContained.Count);
					demanded.Resize(GetNumElements(sourceType));
				}
				let index = GetExtractIndex(inst).Value;
				if (inst.HasOneUse)
				{
					// The function subtracts.
					InstructionCost negated = 0;
					if (mR.SubtractExtendedExtract(inst, sourceType, index, ref negated))
					{
						scalarCost -= negated;
						continue;
					}
				}
				demanded.Add(index);
			}
			var vectorCost = mCommonCost;
			if (!demanded.IsEmpty)
				vectorCost -= mTarget.GetScalarizationOverhead(sourceType, ToAPInt(demanded), false, true, cKind);
			return vectorCost + GetUserResizeCost() - scalarCost;
		}

		InstructionCost GetInsertsCost()
		{
			let sourceType = mMain.mType;
			let numElements = (int)sourceType.NumElements;
			let numScalars = mScalars.Count;
			let numParts = mR.GetNumberOfParts(sourceType);
			let insertMask = scope List<int32>();
			FillMask(insertMask, numElements);
			int begin = GetElementIndex(mScalars[0]).Value;
			int end = begin;
			insertMask[begin] = 0;
			for (int i = 1; i < numScalars; i++)
			{
				let index = GetElementIndex(mScalars[i]).Value;
				if (begin > index)
					begin = index;
				else if (end < index)
					end = index;
				insertMask[index] = (.)i;
			}
			int scalarsSize = BitCeil(numElements);
			if ((numParts > 0) && (numParts < numElements))
				scalarsSize = BitCeil(DivideCeil(numElements, numParts));
			let vectorSize = (1 + end / scalarsSize - begin / scalarsSize) * scalarsSize;
			let offset = scalarsSize * (begin / scalarsSize);
			var insertSize = Math.Min(BitCeil(end - begin + 1), ((end - begin + scalarsSize) / scalarsSize) * scalarsSize);
			let isWholeSubvector = (begin == offset) && ((end + 1) % scalarsSize == 0);
			// Check if we can safely insert a subvector. If it is not possible, just generate a whole-sized vector and shuffle the source vector and
			// the new subvector.
			if (begin + insertSize > vectorSize)
			{
				// Align the begin to generate correct mask.
				let skew = offset % vectorSize;
				begin = (begin - skew) / vectorSize * vectorSize + skew;
				insertSize = vectorSize;
			}
			APInt demanded = .((.)numElements, 0);
			// TODO: Add support for Instruction::InsertValue.
			let previousMask = scope List<int32>();
			if (!mE.mReorderIndices.IsEmpty)
			{
				InversePermutation(mE.mReorderIndices, previousMask);
				while (previousMask.Count < insertSize)
					previousMask.Add(cPoison);
			}
			else
			{
				FillMask(previousMask, vectorSize);
				for (int i < insertSize)
					previousMask[i] = (.)i;
			}
			bool isIdentity = true;
			let mask = scope List<int32>();
			FillMask(mask, insertSize);
			for (int i < numScalars)
			{
				let index = GetElementIndex(mScalars[previousMask[i]]).Value;
				demanded.SetBit((.)index);
				isIdentity &= index - begin == i;
				mask[index - begin] = (.)i;
			}
			InstructionCost cost = 0;
			cost -= mR.ScalarizationOverhead(mScalarType, sourceType, demanded, true, false, cKind);
			// First cost - resize to actual vector size if not identity shuffle or need to shift the vector. Do not calculate the cost if the actual
			// size is the register size and we can merge this shuffle with the following select.
			let insertType = GetWidenedType(mScalarType, insertSize);
			if (!isIdentity)
				cost += mR.ShuffleCost(.PermuteSingleSrc, insertType, mask);
			Instruction firstInsert = null;
			for (let value in mScalars)
			{
				if (!mScalars.Contains(((Instruction)value).GetOperand(0)))
				{
					firstInsert = (Instruction)value;
					break;
				}
			}
			// Second cost - permutation with subvector, if some elements are from the initial vector or inserting a subvector.
			// TODO: Implement the analysis of the FirstInsert->getOperand(0) subvector of ActualVecTy.
			let useMask = scope BitVector(), inMask = scope BitVector();
			BuildUseMask(numElements, insertMask, .UndefsAsMask, useMask);
			GetUndefVector(firstInsert.GetOperand(0), inMask, useMask);
			if (inMask.IsFull || (numScalars == numElements) || isWholeSubvector)
				return cost;
			if (insertSize != vectorSize)
				return cost + mR.ShuffleCost(.InsertSubvector, GetWidenedType(mScalarType, vectorSize), default, cKind, begin - offset, insertType);
			for (int i < begin - offset)
				mask[i] = inMask[i] ? cPoison : (.)i;
			for (int i = begin - offset; i <= end - offset; i++)
			{
				if (mask[i] != cPoison)
					mask[i] = (.)(i + vectorSize);
			}
			for (int i = end + 1 - offset; i < vectorSize; i++)
				mask[i] = ((i >= inMask.Count) || inMask[i]) ? cPoison : (.)i;
			return cost + mR.ShuffleCost(.PermuteTwoSrc, insertType, mask);
		}

		/// The vectorized values are reduced by arithmetic that can extend them itself.
		bool IsArithmeticExtendedReduction()
		{
			if ((mE.mIdx != 0) || (mR.mUserIgnoreList == null))
				return false;
			for (let value in mR.mUserIgnoreList)
			{
				switch (OpcodeOf(value))
				{
				case .Add, .FAdd, .Mul, .FMul, .And, .Or, .Xor:
				default: return false;
				}
			}
			return true;
		}

		InstructionCost GetCastCost()
		{
			let sourceMinBW = MinBWOf(mR.GetOperandEntry(mE, 0));
			var sourceType = mMain.GetOperand(0).mType;
			var sourceVectorType = GetWidenedType(sourceType, mScalars.Count);
			let opcode = mE.Opcode;
			var vectorOpcode = opcode;
			if (!mScalarType.IsFPOrFPVector && !sourceType.IsFPOrFPVector && (sourceMinBW.HasValue || mMinBW.HasValue))
			{
				// Check if the values are candidates to demote.
				var sourceSize = BitsOf(sourceType.ScalarType);
				if (sourceMinBW.HasValue)
				{
					sourceSize = sourceMinBW.Value.bits;
					let numElements = GetNumElements(sourceType);
					sourceType = WithBits(sourceType, sourceSize);
					sourceVectorType = GetWidenedType(sourceType, mScalars.Count * numElements);
				}
				let size = BitsOf(mScalarType.ScalarType);
				if (size == sourceSize)
					vectorOpcode = .BitCast;
				else if (size < sourceSize)
					vectorOpcode = .Trunc;
				else
					vectorOpcode = (mMinBW ?? sourceMinBW.Value).isSigned ? .SExt : .ZExt;
			}
			else if ((opcode == .SIToFP) && sourceMinBW.HasValue && !sourceMinBW.Value.isSigned)
				vectorOpcode = .UIToFP;
			return GetCostDiff(scope (i) => mTarget.GetCastInstrCost(opcode, mMain.mType, mMain.GetOperand(0).mType,
				TargetTransformInfo.GetCastContextHint(mMain), cKind, mMain), scope (common) =>
				{
					// Do not count cost here if minimum bitwidth is in effect and it is just a bitcast (here it is just a noop).
					if ((vectorOpcode != opcode) && (vectorOpcode == .BitCast))
						return common;
					let hint = CastContextHintOf(mMain.GetOperand(0));
					if (((vectorOpcode == .ZExt) || (vectorOpcode == .SExt)) && IsArithmeticExtendedReduction())
						return common;
					return common + mTarget.GetCastInstrCost(vectorOpcode, mVectorType, sourceVectorType, hint, cKind, (vectorOpcode == opcode) ? mMain : null);
				});
		}

		/// The predicate of a compare, or of that of a select.
		static CmpPredicate? PredicateOf(Instruction inst)
		{
			let compare = (inst as CmpInst) ?? ((inst.mOpcode == .Select) ? inst.GetOperand(0) as CmpInst : null);
			return (compare == null) ? null : compare.mPredicate;
		}

		InstructionCost GetCmpSelCost()
		{
			var vectorPredicate = PredicateOf(mMain);
			var swappedPredicate = vectorPredicate.HasValue ? vectorPredicate.Value.Swapped : vectorPredicate;
			InstructionCost scalarCost = 0;
			for (int i < mUniqueValues.Count)
			{
				if (mUsedScalars[i] || (mUniqueValues[i] is PoisonValue))
					continue;
				let inst = (Instruction)mUniqueValues[i];
				let current = PredicateOf(inst);
				if (!current.HasValue || ((current != vectorPredicate) && (current != swappedPredicate)))
					vectorPredicate = swappedPredicate = null;
				let plainCost = mTarget.GetCmpSelInstrCost(mE.Opcode, mOrigScalarType, BoolType, current, cKind,
					TargetTransformInfo.GetOperandInfo(inst.GetOperand(0)), TargetTransformInfo.GetOperandInfo(inst.GetOperand(1)), inst);
				let intrinsicCost = GetMinMaxCost(mOrigScalarType, inst);
				scalarCost += intrinsicCost.IsValid ? intrinsicCost : plainCost;
			}
			InstructionCost vectorCost = mTarget.GetCmpSelInstrCost(mE.Opcode, mVectorType, GetWidenedType(BoolType, mScalars.Count), vectorPredicate, cKind,
				GetOperandsInfo(mE.GetOperand(0)), GetOperandsInfo(mE.GetOperand(1)), mMain);
			if (mMain.mOpcode == .Select)
			{
				let conditionType = GetWidenedType(mMain.GetOperand(0).mType, mScalars.Count);
				let numConditions = (int)conditionType.NumElements, numElements = GetNumElements(mVectorType);
				if (numConditions != numElements)
				{
					// When the return type is i1 but the source is fixed vector type, we need to duplicate the condition value.
					let mask = scope List<int32>();
					for (int i < numElements)
						mask.Add((.)(i / (numElements / numConditions)));
					vectorCost += mR.ShuffleCost(.PermuteSingleSrc, conditionType, mask);
				}
			}
			return vectorCost + mCommonCost + GetUserResizeCost() - scalarCost;
		}

		InstructionCost GetArithmeticScalarCost(int i)
		{
			let value = mUniqueValues[i];
			if (value is PoisonValue)
				return 0;
			// We cannot retrieve the operand from the value because an interchangeable instruction may be used. The order and the actual operand might
			// differ from what is retrieved from it.
			let lane = mUniqueIndexes[i];
			let op1 = mE.GetOperand(0)[lane];
			let isUnary = (value as Instruction)?.IsUnaryOp ?? false;
			let op2 = isUnary ? op1 : mE.GetOperand(1)[lane];
			let operands = scope List<Value>();
			operands.Add(op1);
			if (!isUnary)
				operands.Add(op2);
			let opcode = mE.Opcode;
			let cost = mTarget.GetArithmeticInstrCost(opcode, mOrigScalarType, cKind, TargetTransformInfo.GetOperandInfo(op1),
				TargetTransformInfo.GetOperandInfo(op2), operands);
			if ((value is Instruction) && ((opcode == .FAdd) || (opcode == .FSub)))
			{
				let fusedCost = mR.CanConvertToFMA(scope Value[](value), mE.mS);
				if (fusedCost.IsValid)
					return fusedCost;
			}
			return cost;
		}

		InstructionCost GetArithmeticVectorCost(InstructionCost common)
		{
			if ((mE.Opcode == .And) && mMinBW.HasValue)
			{
				for (let operand in mE.mOperands)
				{
					bool isNoop = true;
					for (let value in operand)
						isNoop &= (value is ConstantInt) && ((int)((ConstantInt)value).mValue.CountTrailingOnes() >= mMinBW.Value.bits);
					if (isNoop)
						return common;
				}
			}
			return mTarget.GetArithmeticInstrCost(mE.Opcode, mVectorType, cKind, GetOperandsInfo(mE.GetOperand(0)),
				GetOperandsInfo(mE.GetOperand(mMain.IsUnaryOp ? 0 : 1))) + common;
		}

		InstructionCost GetLoadVectorCost(InstructionCost common)
		{
			let load = (MemoryInst)mMain;
			let addressSpace = load.Pointer.mType.AddressSpace;
			switch (mE.mState)
			{
			case .Vectorize:
				return mTarget.GetMemoryOpCost(.Load, mVectorType, load.mAlign, addressSpace, cKind) + common;
			case .CompressVectorize:
				let scalars = scope List<Value>();
				Assign(scalars, mScalars);
				if (!mE.mReorderIndices.IsEmpty)
				{
					let mask = scope List<int32>();
					Assign(mask, mE.mReorderIndices);
					ReorderScalars(scalars, mask);
				}
				let pointers = scope List<Value>();
				for (let value in scalars)
					pointers.Add(((MemoryInst)value).Pointer);
				let data = new CompressData();
				mR.IsMaskedLoadCompress(scalars, pointers, mE.mReorderIndices, scope (value) => true, data);
				// Upstream keeps the first result, but estimates the cost of this one.
				let isKnown = !mR.mCompressEntryToData.TryAdd(mE, data);
				defer
				{
					if (isKnown)
						delete data;
				}
				let cost = data.mIsMasked ? mTarget.GetMemIntrinsicInstrCost(.MaskedLoad, data.mLoadType, null, false, load.mAlign, addressSpace, cKind) :
					mTarget.GetMemoryOpCost(.Load, data.mLoadType, load.mAlign, addressSpace, cKind);
				// TODO: include this cost into CommonCost.
				return cost + mR.ShuffleCost(.PermuteSingleSrc, data.mLoadType, data.mMask, cKind) + common;
			case .ScatterVectorize:
				return mTarget.GetMemIntrinsicInstrCost(.MaskedGather, mVectorType, load.Pointer, false, ComputeCommonAlignment(mUniqueValues.mItems), 0,
					cKind) + common;
			default:
				Runtime.FatalError("slp-vectorizer: unexpected vectorization state");
			}
		}

		InstructionCost GetStoreCost()
		{
			let isReordered = !mE.mReorderIndices.IsEmpty;
			let baseStore = (MemoryInst)(isReordered ? mScalars[mE.mReorderIndices[0]] : mMain);
			let pointers = scope List<Value>();
			for (int i < mScalars.Count)
				pointers.Add(null);
			for (int i < mScalars.Count)
				pointers[isReordered ? mE.mReorderIndices[i] : i] = ((MemoryInst)mScalars[i]).Pointer;
			return GetCostDiff(scope (i) =>
				{
					let store = (MemoryInst)mScalars[i];
					return mTarget.GetMemoryOpCost(.Store, mOrigScalarType, store.mAlign, store.Pointer.mType.AddressSpace, cKind,
						TargetTransformInfo.GetOperandInfo(store.GetOperand(0)), store);
				}, scope (common) => mTarget.GetMemoryOpCost(.Store, mVectorType, baseStore.mAlign, baseStore.Pointer.mType.AddressSpace, cKind,
					GetOperandsInfo(mE.GetOperand(0))) + common) + GetGEPCostDiff(pointers, baseStore.Pointer);
		}

		InstructionCost GetCallScalarCost(int i)
		{
			let call = (CallBase)mUniqueValues[i];
			let id = VectorUtils.GetVectorIntrinsicIDForCall(call, mR.mLibrary);
			let types = scope List<IRType>();
			if (id != .None)
			{
				for (int j < call.mNumArgs)
					types.Add(call.GetOperand(j).mType);
				// Upstream says here that scalarization costs 1.
				return mTarget.GetIntrinsicCostWithLimit(id, call.mType, types, call.mFlags, 1, cKind, call);
			}
			// The first one is the result.
			for (int i < call.mFunctionType.NumParams)
				types.Add(call.mFunctionType.mContained[i + 1]);
			return mTarget.GetCallInstrCost(call.CalledFunction, call.mType, types, cKind);
		}

		/// Try to find the previous shuffle node with the same operands and same main/alternate ops.
		bool HasNodeWithEqualOperands()
		{
			for (let entry in mR.mTree)
			{
				if (entry == mE)
					break;
				if (entry.HasState && entry.IsAltShuffle && (((entry.Opcode == mE.Opcode) && (entry.AltOpcode == mE.AltOpcode)) ||
					((entry.Opcode == mE.AltOpcode) && (entry.AltOpcode == mE.Opcode))) && entry.HasEqualOperands(mE))
					return true;
			}
			return false;
		}

		/// Equal to sum of the cost of creating 2 vectors and the cost of creating shuffle. Does not include the common cost since that of the final
		/// shuffle is included.
		InstructionCost GetAlternateVectorCost(InstructionCost common)
		{
			InstructionCost cost = 0;
			if (HasNodeWithEqualOperands())
			{
				// No need to add new vector costs here since we're going to reuse same main/alternate vector ops, just do different shuffling.
			}
			else if (mMain.IsBinaryOp)
				cost = mTarget.GetArithmeticInstrCost(mE.Opcode, mVectorType, cKind) + mTarget.GetArithmeticInstrCost(mE.AltOpcode, mVectorType, cKind);
			else if (let compare = mMain as CmpInst)
			{
				let maskType = GetWidenedType(BoolType, mScalars.Count);
				cost = mTarget.GetCmpSelInstrCost(mE.Opcode, mVectorType, maskType, compare.mPredicate, cKind, default, default, compare);
				cost += mTarget.GetCmpSelInstrCost(mE.Opcode, mVectorType, maskType, ((CmpInst)mE.AltOp).mPredicate, cKind, default, default, mE.AltOp);
			}
			else
			{
				var sourceType = mMain.GetOperand(0).mType;
				if (sourceType.IsInteger && mScalarType.IsInteger)
				{
					let sourceMinBW = MinBWOf(mR.GetOperandEntry(mE, 0));
					if (sourceMinBW.HasValue)
						sourceType = WithBits(sourceType, sourceMinBW.Value.bits);
					let size = BitsOf(mScalarType), sourceSize = BitsOf(sourceType);
					if (size <= sourceSize)
						return (size < sourceSize) ? mTarget.GetCastInstrCost(.Trunc, mVectorType, GetWidenedType(sourceType, mScalars.Count), .None, cKind) : 0;
				}
				let sourceVectorType = GetWidenedType(sourceType, mScalars.Count);
				cost = mTarget.GetCastInstrCost(mE.Opcode, mVectorType, sourceVectorType, .None, cKind) +
					mTarget.GetCastInstrCost(mE.AltOpcode, mVectorType, sourceVectorType, .None, cKind);
			}
			let mask = scope List<int32>();
			mE.BuildAltOpShuffleMask(scope (inst) => mR.IsAlternateInstruction(inst, mE.MainOp, mE.AltOp), mask);
			cost += mR.ShuffleCost(.PermuteTwoSrc, mFinalVectorType, mask, cKind);
			// Patterns like [fadd,fsub] can be combined into a single instruction in x86. Reordering them into [fsub,fadd] blocks this pattern. So we
			// need to take into account their order when looking for the most used order.
			let opcodeMask = scope BitVector();
			GetAltInstrMask(mScalars, mScalarType, mE.AltOpcode, opcodeMask);
			// If this pattern is supported by the target then we consider the order.
			if (mTarget.IsLegalAltInstr(mVectorType, mE.Opcode, mE.AltOpcode, opcodeMask))
			{
				let altCost = mTarget.GetAltInstrCost(mVectorType, mE.Opcode, mE.AltOpcode, opcodeMask, cKind);
				return (altCost < cost) ? altCost : cost;
			}
			// TODO: Check the reverse order too.
			return cost;
		}

		InstructionCost GetGroupedShufflesCost(InstructionCost common)
		{
			// If a group uses mask in order, the shufflevector can be eliminated by instcombine. Then the cost is 0.
			let first = (ShuffleVectorInst)mScalars[0];
			let groupSize = (int)first.GetOperand(0).mType.NumElements / first.mMask.Count;
			for (int i < mScalars.Count)
			{
				let shuffle = (ShuffleVectorInst)mScalars[i];
				int index = 0;
				ShuffleVectorInst.IsExtractSubvectorMask(shuffle.mMask, (.)shuffle.GetOperand(0).mType.NumElements, ref index);
				if (index != (i % groupSize) * shuffle.mMask.Count)
				{
					let mask = scope List<int32>();
					CalculateShufflevectorMask(mScalars, mask);
					return mR.ShuffleCost(.PermuteSingleSrc, mVectorType, mask);
				}
			}
			return 0;
		}
	}

	InstructionCost GetEntryCost(TreeEntry entry, Span<Value> vectorizedVals, HashSet<Value> checkedExtracts) =>
		scope EntryCost(this, entry).Get(vectorizedVals, checkedExtracts);
}
