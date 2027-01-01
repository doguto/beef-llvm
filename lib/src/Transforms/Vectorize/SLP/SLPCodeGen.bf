// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BoUpSLP::vectorizeTree of an entry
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

extension BoUpSLP
{
	/// Get the intersection of the IR flags of the values, or of those with the opcode of the given one, which goes first.
	public static void PropagateIRFlags(Value vector, Span<Value> values, Value opValue = null, bool includeWrapFlags = true)
	{
		let inst = vector as Instruction;
		let first = (opValue ?? values[0]) as Instruction;
		if ((inst == null) || (first == null))
			return;
		inst.CopyIRFlags(first, includeWrapFlags);
		for (let value in values)
		{
			let other = value as Instruction;
			if ((other != null) && ((opValue == null) || (other.mOpcode == first.mOpcode)))
				inst.AndIRFlags(other);
		}
	}

	/// Returns the instruction after propagating metadata from the instructions of the list.
	static Instruction PropagateMetadata(Instruction inst, Span<Value> values)
	{
		let insts = scope List<Value>();
		for (let value in values)
		{
			if (value is Instruction)
				insts.Add(value);
		}
		return VectorUtils.PropagateMetadata(inst, insts);
	}

	static Value WithMetadata(Value value, Span<Value> values) => (value is Instruction) ? PropagateMetadata((Instruction)value, values) : value;

	static IRType ElementTypeOf(Value vector) => vector.mType.ElementType;

	/// Repeats each element.
	static void GetReplicatedMask(int factor, int count, List<int32> mask)
	{
		for (int i < count)
		{
			for (int j < factor)
				mask.Add((.)i);
		}
	}

	/// Vectorizes an entry and what it uses.
	Value VectorizeTree(TreeEntry entry)
	{
		if (entry.VectorizedValue != null)
			return entry.VectorizedValue;
		let point = SavedPoint(mBuilder);
		let result = scope EntryEmitter(this, entry).Emit();
		entry.VectorizedValue = result;
		point.Restore();
		return result;
	}

	class EntryEmitter
	{
		BoUpSLP mR;
		TreeEntry mE;
		TargetBuilder mBuilder;
		IRType mScalarType, mVectorType;
		(int bits, bool isSigned)? mWidth;
		Instruction mMain;

		public this(BoUpSLP r, TreeEntry entry)
		{
			mR = r;
			mE = entry;
			mBuilder = r.mBuilder;
			let front = entry.mScalars[0];
			mScalarType = (front is CmpInst) ? front.mType : GetValueType(front);
			if (r.mMinBWs.TryGetValue(entry, let width))
			{
				mWidth = width;
				let lanes = mScalarType.IsFixedVector ? (int)mScalarType.NumElements : 0;
				mScalarType = r.mFunc.Context.GetInt(width.bits);
				if (lanes != 0)
					mScalarType = GetWidenedType(mScalarType, lanes);
			}
			mVectorType = GetWidenedType(mScalarType, entry.mScalars.Count);
			mMain = entry.HasState ? entry.MainOp : null;
		}

		Value Operand(int index) => mR.VectorizeTree(mR.GetOperandEntry(mE, index));

		bool IsSigned(TreeEntry operand)
		{
			if (mR.mMinBWs.TryGetValue(operand, let width))
				return width.isSigned;
			// The check for poison is that of upstream, which looks at the first scalar of this entry.
			if (mE.mScalars[0] is PoisonValue)
				return false;
			for (let value in operand.mScalars)
			{
				if (!ValueTracking.IsKnownNonNegative(value, .(mR.mLayout)))
					return true;
			}
			return false;
		}

		bool IsSigned(int operand) => IsSigned(mR.GetOperandEntry(mE, operand));

		Value CastOperand(Value value, IRType type, int operand) =>
			(value.mType == type) ? value : mBuilder.CreateIntCast(value, type, IsSigned(operand));

		/// Casts the operand with the smaller elements to the type of the other one.
		void UnifyOperands(ref Value left, ref Value right)
		{
			if (left.mType == right.mType)
				return;
			if (ElementTypeOf(left).BitWidth < ElementTypeOf(right).BitWidth)
				left = CastOperand(left, right.mType, 0);
			else
				right = CastOperand(right, left.mType, 1);
		}

		Value FinalShuffle(Value vector)
		{
			let builder = scope ShuffleInstructionBuilder(mR, mScalarType);
			if ((mE.Opcode == .Store) && (mE.mState == .Vectorize))
				builder.Add(vector, mE.mReorderIndices);
			else if (mE.mState == .CompressVectorize)
				builder.AddOrdered(vector, default);
			else
				builder.AddOrdered(vector, mE.mReorderIndices);
			let subVectors = scope List<(TreeEntry entry, int index)>();
			for (let (index, lane) in mE.mCombinedEntriesWithIndices)
				subVectors.Add((mR.mTree[index], lane));
			return builder.Finalize(mE.mReuseShuffleIndices, subVectors, default);
		}

		public Value Emit()
		{
			if (mE.IsGather || mR.mTransformedToGatherNodes.ContainsKey(mE))
			{
				// Set insert point for non-reduction initial nodes.
				if (mE.HasState && (mE.mIdx == 0) && (mR.mUserIgnoreList == null))
					mR.SetInsertPointAfterBundle(mE);
				return mR.CreateBuildVector(mE, mScalarType);
			}
			if (mE.mState == .SplitVectorize)
				return EmitSplitNode();
			if (mE.IsAltShuffle)
				return EmitAlternate();
			switch (mE.Opcode)
			{
			case .PHI:
				return EmitPHI();
			case .ExtractElement:
				mR.SetInsertPointAfterBundle(mE);
				return FinalShuffle(mE.GetOperand(0)[0]);
			case .ExtractValue:
				let load = (MemoryInst)mE.GetOperand(0)[0];
				mBuilder.SetInsertPoint(load);
				return FinalShuffle(PropagateMetadata(mBuilder.CreateAlignedLoad(mVectorType, load.Pointer, load.mAlign), mE.mScalars));
			case .InsertElement:
				return EmitInserts();
			case .ZExt, .SExt, .FPToUI, .FPToSI, .FPExt, .PtrToInt, .IntToPtr, .SIToFP, .UIToFP, .Trunc, .FPTrunc, .BitCast:
				return EmitCast();
			case .FCmp, .ICmp:
				return EmitCompare();
			case .Select:
				return EmitSelect();
			case .FNeg:
				mR.SetInsertPointAfterBundle(mE);
				let negated = mBuilder.CreateUnOp(.FNeg, Operand(0));
				PropagateIRFlags(negated, mE.mScalars, mMain);
				return FinalShuffle(WithMetadata(negated, mE.mScalars));
			case .Freeze:
				mR.SetInsertPointAfterBundle(mE);
				let operand = Operand(0);
				return FinalShuffle(mBuilder.CreateFreeze(CastOperand(operand, mVectorType, 0)));
			case .Add, .FAdd, .Sub, .FSub, .Mul, .FMul, .UDiv, .SDiv, .FDiv, .URem, .SRem, .FRem, .Shl, .LShr, .AShr, .And, .Or, .Xor:
				return EmitBinary();
			case .Load:
				return EmitLoad();
			case .Store:
				return EmitStore();
			case .GetElementPtr:
				return EmitGEP();
			case .Call:
				return EmitCall();
			case .ShuffleVector:
				return EmitGroupedShuffle();
			default:
				Runtime.FatalError("slp-vectorizer: cannot emit an instruction");
			}
		}

		Value Resized(Value vector, int lanes, int vf)
		{
			if (GetNumElements(vector.mType) == vf)
				return vector;
			let mask = scope List<int32>();
			FillMask(mask, vf);
			for (int i < lanes)
				mask[i] = (.)i;
			return mBuilder.CreateShuffleVector(vector, mask);
		}

		Value EmitSplitNode()
		{
			mR.SetInsertPointAfterBundle(mE);
			let (first, firstLane) = mE.mCombinedEntriesWithIndices[0];
			let (second, secondLane) = mE.mCombinedEntriesWithIndices.Back;
			let entry1 = mR.mTree[first], entry2 = mR.mTree[second];
			var op1 = mR.VectorizeTree(entry1);
			var op2 = mR.VectorizeTree(entry2);
			let element = mScalarType.ScalarType;
			if (ElementTypeOf(op1) != element)
				op1 = mBuilder.CreateIntCast(op1, GetWidenedType(mScalarType, (.)op1.mType.NumElements), IsSigned(entry1));
			if (ElementTypeOf(op2) != element)
				op2 = mBuilder.CreateIntCast(op2, GetWidenedType(mScalarType, (.)op2.mType.NumElements), IsSigned(entry2));
			let mask = scope List<int32>();
			if (mE.mReorderIndices.IsEmpty)
			{
				FillMask(mask, mE.VectorFactor);
				for (int i < secondLane)
					mask[i] = (.)i;
				let lanes = GetNumElements(mScalarType);
				if (lanes != 1)
					TransformScalarShuffleIndicesToVector(lanes, mask);
				let vector = mBuilder.CreateShuffleVector(op1, mask);
				return CreateInsertVector(mBuilder, vector, op2, secondLane * lanes);
			}
			let vf = Math.Max(entry1.VectorFactor, entry2.VectorFactor);
			op1 = Resized(op1, entry1.VectorFactor, vf);
			op2 = Resized(op2, entry2.VectorFactor, vf);
			mE.GetSplitMask(mask);
			return mBuilder.CreateShuffleVector(op1, op2, mask);
		}

		Value EmitPHI()
		{
			let phi = (PHINode)mMain;
			let block = phi.mParent;
			mBuilder.SetInsertPoint(block, block.FirstNonPHI, true);
			mBuilder.mLocation = phi.DebugLoc;
			let created = mBuilder.CreatePHI(mVectorType, phi.NumIncoming);
			// Adjust insertion point once all PHI's have been generated.
			let point = block.FirstInsertionPt;
			mBuilder.SetInsertPoint(block, point.mInst, true);
			mBuilder.mLocation = phi.DebugLoc;
			let vector = FinalShuffle(created);
			mE.VectorizedValue = vector;
			// If phi node is fully emitted - exit.
			if (created.NumIncoming != 0)
				return created;
			// PHINodes may have multiple entries from the same block. We want to visit every block once.
			let visited = scope HashSet<BasicBlock>();
			for (int i < phi.NumIncoming)
			{
				// Stop emission if all incoming values are generated.
				if (created.NumIncoming == phi.NumIncoming)
					return created;
				let incoming = phi.GetIncomingBlock(i);
				if (!visited.Add(incoming))
				{
					for (int j < created.NumIncoming)
					{
						if (created.GetIncomingBlock(j) != incoming)
							continue;
						let known = created.GetIncomingValue(j);
						created.AddIncoming(known, incoming);
						mR.GetOperandEntry(mE, i).VectorizedValue = known;
						break;
					}
					continue;
				}
				mBuilder.SetInsertPoint(incoming.Terminator);
				mBuilder.mLocation = phi.DebugLoc;
				let operand = Operand(i);
				created.AddIncoming(CastOperand(operand, mVectorType, i), incoming);
			}
			return mE.VectorizedValue;
		}

		bool IsNotPoison(Value value) => ValueTracking.IsGuaranteedNotToBePoison(value, mR.mAssumptions);

		static Instruction UniqueUndroppableUser(Value value)
		{
			Instruction result = null;
			for (let use in value.Uses)
			{
				let user = (Instruction)use.mUser;
				if (let call = user as CallBase)
				{
					if (call.IsDroppable)
						continue;
				}
				if ((result != null) && (result != user))
					return null;
				result = user;
			}
			return result;
		}

		/// Fills the mask for elements that are undef, but not poison, in the original vector.
		Value GetUndefFillMask(Value vector, Instruction firstInsert, Span<int32> mask, List<int32> insertMask, int numScalars)
		{
			let count = mask.Length;
			let isNonPoisonous = !IsConstant(vector) && IsNotPoison(vector);
			// Follow all insert element instructions from the current buildvector sequence.
			var insert = mMain;
			while (insert != null)
			{
				let index = GetElementIndex(insert);
				if (!index.HasValue)
					break;
				if (insertMask[index.Value] == cPoison)
					insertMask[index.Value] = (.)index.Value;
				if (!insert.HasOneUse)
					break;
				insert = InsertOf(UniqueUndroppableUser(insert));
			}
			let useMask = scope BitVector(), isPoison = scope BitVector(), isUndef = scope BitVector();
			BuildUseMask(count, insertMask, .UndefsAsMask, useMask);
			GetUndefVector(firstInsert.GetOperand(0), isPoison, useMask, true);
			GetUndefVector(firstInsert.GetOperand(0), isUndef, useMask);
			if (isPoison.IsFull)
			{
				Assign(insertMask, mask);
				return null;
			}
			Value second = null;
			int next = 0;
			for (int i < count)
			{
				if ((insertMask[i] == cPoison) && !isPoison[i] && isUndef[i])
				{
					if (isNonPoisonous)
					{
						insertMask[i] = (i < numScalars) ? (.)i : 0;
						continue;
					}
					if (second == null)
						second = UndefValue.Get(vector.mType);
					if (next >= numScalars)
						next = numScalars - 1;
					insertMask[i] = (.)(numScalars + next);
					next++;
				}
				else if ((insertMask[i] != cPoison) && (mask[i] == cPoison))
					insertMask[i] = cPoison;
			}
			return second;
		}

		Value EmitInserts()
		{
			let operandEntry = mR.GetOperandEntry(mE, 1);
			if ((operandEntry != null) && !operandEntry.IsGather && operandEntry.HasState && !operandEntry.HasCopyableElements)
				mBuilder.SetInsertPoint((Instruction)mE.mScalars.Back);
			else
				mR.SetInsertPointAfterBundle(mE);
			var vector = Operand(1);
			let scalarType = mE.GetOperand(1)[0].mType;
			if (ElementTypeOf(vector) != scalarType)
			{
				let isSigned = mR.mMinBWs.TryGetValue(operandEntry, let width) && width.isSigned;
				vector = mBuilder.CreateIntCast(vector, GetWidenedType(scalarType, (.)vector.mType.NumElements), isSigned);
			}
			// Create InsertVector shuffle if necessary.
			Instruction firstInsert = null;
			for (let value in mE.mScalars)
			{
				if (!mE.mScalars.Contains(((Instruction)value).GetOperand(0)))
				{
					firstInsert = (Instruction)value;
					break;
				}
			}
			let original = firstInsert.GetOperand(0);
			let count = (int)firstInsert.mType.NumElements, numScalars = mE.mScalars.Count;
			let offset = GetElementIndex(mMain).Value;
			// Create shuffle to resize vector.
			let previous = scope List<int32>();
			if (!mE.mReorderIndices.IsEmpty)
				InversePermutation(mE.mReorderIndices, previous);
			else
				Iota(previous, numScalars);
			bool isIdentity = true;
			let mask = scope List<int32>();
			FillMask(mask, count);
			for (int i < numScalars)
			{
				let index = GetElementIndex(mE.mScalars[previous[i]]).Value;
				isIdentity &= index - offset == i;
				mask[index - offset] = (.)i;
			}
			let insertMask = scope List<int32>();
			if (!isIdentity || (count != numScalars))
			{
				Assign(insertMask, mask);
				Value second = null;
				if ((count != numScalars) && (offset == 0))
					second = GetUndefFillMask(vector, firstInsert, mask, insertMask, numScalars);
				vector = mBuilder.CreateShuffleVector(vector, second ?? PoisonValue.Get(vector.mType), insertMask);
				mR.AddGatherInstruction(vector);
			}
			FillMask(insertMask, count);
			for (int i < count)
			{
				if (mask[i] != cPoison)
					insertMask[offset + i] = (.)i;
			}
			let useMask = scope BitVector(), isUndef = scope BitVector(), isPoison = scope BitVector();
			BuildUseMask(count, insertMask, .UndefsAsMask, useMask);
			GetUndefVector(original, isUndef, useMask);
			if ((count == numScalars) || (isIdentity && (offset == 0) && isUndef.IsFull))
				return vector;
			let name = ((Instruction)mE.mScalars.Back).Name;
			if (isUndef.IsFull)
			{
				if (ShuffleVectorInst.IsIdentityMask(insertMask, count))
					return vector;
				GetUndefVector(original, isPoison, useMask, true);
				for (int i < isPoison.IsFull ? 0 : count)
				{
					if ((insertMask[i] == cPoison) && !isPoison[i])
						insertMask[i] = (.)(i + count);
				}
				vector = mBuilder.CreateShuffleVector(vector, isPoison.IsFull ? PoisonValue.Get(vector.mType) : original, insertMask, name);
			}
			else
			{
				GetUndefVector(original, isPoison, useMask, true);
				for (int i < count)
				{
					if (insertMask[i] != cPoison)
						insertMask[i] += (.)count;
					else if (!isPoison[i])
						insertMask[i] = (.)i;
				}
				vector = mBuilder.CreateShuffleVector(original, vector, insertMask, name);
			}
			mR.AddGatherInstruction(vector);
			return vector;
		}

		Value EmitCast()
		{
			mR.SetInsertPointAfterBundle(mE);
			let input = Operand(0);
			var opcode = mMain.mOpcode;
			let sourceType = ElementTypeOf(input);
			let isNarrowSource = mR.mMinBWs.TryGetValue(mR.GetOperandEntry(mE, 0), let source);
			if (!mScalarType.IsFPOrFPVector && !sourceType.IsFPOrFPVector &&
				(isNarrowSource || mWidth.HasValue || (sourceType != mMain.GetOperand(0).mType.ScalarType)))
			{
				// Check if the values are candidates to demote.
				let sourceBits = isNarrowSource ? source.bits : (int)mR.mLayout.SizeInBits(sourceType);
				let bits = (int)mR.mLayout.SizeInBits(mScalarType.ScalarType);
				if (bits == sourceBits)
					opcode = .BitCast;
				else if (bits < sourceBits)
					opcode = .Trunc;
				else if (mWidth.HasValue)
					opcode = mWidth.Value.isSigned ? .SExt : .ZExt;
				else if (isNarrowSource)
					opcode = source.isSigned ? .SExt : .ZExt;
			}
			else if ((opcode == .SIToFP) && isNarrowSource && !source.isSigned)
				opcode = .UIToFP;
			return FinalShuffle(((opcode != mMain.mOpcode) && (opcode == .BitCast)) ? input : mBuilder.CreateCast(opcode, input, mVectorType));
		}

		Value EmitCompare()
		{
			mR.SetInsertPointAfterBundle(mE);
			var left = Operand(0);
			var right = Operand(1);
			UnifyOperands(ref left, ref right);
			let vector = mBuilder.CreateCmp(((CmpInst)mMain).mPredicate, left, right);
			PropagateIRFlags(vector, mE.mScalars, mMain);
			if (let compare = vector as CmpInst)
			{
				if ((compare.mOpcode == .ICmp) && !mWidth.HasValue)
					compare.mFlags &= ~.SameSign;
			}
			return FinalShuffle(vector);
		}

		Value EmitSelect()
		{
			mR.SetInsertPointAfterBundle(mE);
			var condition = Operand(0);
			var ifTrue = Operand(1);
			var ifFalse = Operand(2);
			ifTrue = CastOperand(ifTrue, mVectorType, 1);
			ifFalse = CastOperand(ifFalse, mVectorType, 2);
			let conditionCount = GetNumElements(condition.mType), count = GetNumElements(ifTrue.mType);
			if (conditionCount != count)
			{
				// When the return type is i1 but the source is fixed vector type, we need to duplicate the condition value.
				let mask = scope List<int32>();
				GetReplicatedMask(count / conditionCount, conditionCount, mask);
				condition = mBuilder.CreateShuffleVector(condition, mask);
			}
			return FinalShuffle(mBuilder.CreateSelectWithUnknownProfile(condition, ifTrue, ifFalse, "SLP"));
		}

		/// Whether the nuw flag would be wrong because of abs(sub(commutative), true).
		bool HasCommutativeSub(bool isAlternate)
		{
			for (let value in mE.mScalars)
			{
				if ((value is PoisonValue) || mE.IsCopyableElement(value))
				{
					if (!isAlternate)
						return true;
					continue;
				}
				let inst = (Instruction)value;
				if ((!isAlternate || (inst.mOpcode == .Sub)) && IsCommutative(inst))
					return true;
			}
			return false;
		}

		Value EmitBinary()
		{
			mR.SetInsertPointAfterBundle(mE);
			var left = Operand(0);
			var right = Operand(1);
			if ((mE.Opcode == .And) && mWidth.HasValue)
			{
				for (int i < mE.NumOperands)
				{
					bool isFullMask = true;
					for (let value in mE.GetOperand(i))
					{
						let constant = value as ConstantInt;
						isFullMask &= (constant != null) && (constant.mValue.CountTrailingOnes() >= mWidth.Value.bits);
					}
					if (isFullMask)
						return FinalShuffle((i == 0) ? right : left);
				}
			}
			left = CastOperand(left, mVectorType, 0);
			right = CastOperand(right, mVectorType, 1);
			let vector = mBuilder.CreateBinOp(mE.Opcode, left, right);
			PropagateIRFlags(vector, mE.mScalars, null, !mWidth.HasValue);
			if (let inst = vector as Instruction)
			{
				PropagateMetadata(inst, mE.mScalars);
				if (!mWidth.HasValue && (mE.Opcode == .Sub) && HasCommutativeSub(false))
					inst.mFlags &= ~.NUW;
			}
			return FinalShuffle(vector);
		}

		Value EmitMaskedOrPlainLoad(MemoryInst load)
		{
			let data = mR.mCompressEntryToData[mE];
			Instruction vector;
			if (data.mIsMasked)
			{
				let context = mR.mFunc.Context;
				let lanes = GetNumElements(load.mType);
				let isLoaded = scope bool[GetNumElements(data.mLoadType) / lanes];
				for (let index in data.mMask)
					isLoaded[index] = true;
				let elements = scope List<Constant>();
				for (let isSet in isLoaded)
				{
					for (int j < lanes)
						elements.Add(context.GetBool(isSet));
				}
				vector = mBuilder.CreateMaskedLoad(data.mLoadType, load.Pointer, load.mAlign, GetConstantVector(elements));
			}
			else
				vector = mBuilder.CreateAlignedLoad(data.mLoadType, load.Pointer, load.mAlign);
			vector = PropagateMetadata(vector, mE.mScalars);
			let mask = scope List<int32>();
			Assign(mask, data.mMask);
			if (load.mType.IsFixedVector)
				TransformScalarShuffleIndicesToVector((.)load.mType.NumElements, mask);
			return mBuilder.CreateShuffleVector(vector, mask);
		}

		Value EmitGather()
		{
			let context = mR.mFunc.Context;
			var pointers = Operand(0);
			if (mScalarType.IsFixedVector)
			{
				// The intrinsic expects vectors of the same size. We need to expand the pointers if the scalar type is a vector type.
				let lanes = (int)mScalarType.NumElements, count = (int)mVectorType.NumElements;
				let indices = scope List<Constant>();
				for (int i < count)
					indices.Add(mBuilder.GetInt64(i % lanes));
				let mask = scope List<int32>();
				GetReplicatedMask(lanes, count / lanes, mask);
				let expanded = mBuilder.CreateShuffleVector(pointers, mask);
				pointers = mBuilder.CreateGEP(mVectorType.ElementType, expanded, scope Value[](GetConstantVector(indices)));
			}
			// Use the minimum alignment of the gathered loads.
			let gather = mBuilder.CreateIntrinsic(.MaskedGather, scope IRType[](mVectorType, pointers.mType),
				scope Value[](pointers, Constant.AllOnesValue(context.GetVector(context.GetInt(1), mVectorType.NumElements)), PoisonValue.Get(mVectorType)));
			gather.AddParamAttr(0, .Alignment, ComputeCommonAlignment(mE.mScalars));
			return gather;
		}

		Value EmitLoad()
		{
			// Loads are inserted at the head of the tree because we don't want to sink them all the way down past store instructions.
			mR.SetInsertPointAfterBundle(mE);
			let load = (MemoryInst)mMain;
			switch (mE.mState)
			{
			case .Vectorize:
				return FinalShuffle(PropagateMetadata(mBuilder.CreateAlignedLoad(mVectorType, load.Pointer, load.mAlign), mE.mScalars));
			case .CompressVectorize:
				return FinalShuffle(EmitMaskedOrPlainLoad(load));
			case .ScatterVectorize:
				return FinalShuffle(WithMetadata(EmitGather(), mE.mScalars));
			default:
				Runtime.FatalError("slp-vectorizer: strided loads are not supported");
			}
		}

		Value EmitStore()
		{
			let store = (MemoryInst)mMain;
			mR.SetInsertPointAfterBundle(mE);
			let operand = Operand(0);
			let value = FinalShuffle(CastOperand(operand, mVectorType, 0));
			if (mE.mState != .Vectorize)
				Runtime.FatalError("slp-vectorizer: strided stores are not supported");
			return PropagateMetadata(mBuilder.CreateAlignedStore(value, store.Pointer, store.mAlign), mE.mScalars);
		}

		Value EmitGEP()
		{
			let gep = (GetElementPtrInst)mMain;
			mR.SetInsertPointAfterBundle(mE);
			let pointers = Operand(0);
			let indices = scope List<Value>();
			for (int i = 1; i < gep.NumOperands; i++)
				indices.Add(Operand(i));
			let vector = mBuilder.CreateGEP(gep.mSourceType, pointers, indices);
			if (vector is GetElementPtrInst)
			{
				let geps = scope List<Value>();
				for (let value in mE.mScalars)
				{
					if (value is GetElementPtrInst)
						geps.Add(value);
				}
				PropagateMetadata((Instruction)vector, geps);
			}
			return FinalShuffle(vector);
		}

		Value EmitCall()
		{
			let call = (CallBase)mMain;
			mR.SetInsertPointAfterBundle(mE);
			let id = VectorUtils.GetVectorIntrinsicIDForCall(call, mR.mLibrary);
			let count = (int)mVectorType.NumElements;
			let argTypes = scope List<IRType>();
			mR.BuildIntrinsicArgTypes(call, id, count, mWidth.HasValue ? mWidth.Value.bits : 0, argTypes);
			let costs = mR.GetVectorCallCosts(call, mVectorType, argTypes);
			let useIntrinsic = (id != .None) && (costs.intrinsic <= costs.library);
			let operands = scope List<Value>();
			let overloads = scope List<IRType>();
			// Add return type if intrinsic is overloaded on it.
			if (useIntrinsic && VectorUtils.IsVectorIntrinsicWithOverloadTypeAtArg(id, -1))
				overloads.Add(mVectorType);
			for (int i < call.mNumArgs)
			{
				let scalar = call.GetOperand(i);
				Value operand;
				// Some intrinsics have scalar arguments. This argument should not be vectorized.
				if (useIntrinsic && VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i))
				{
					// If decided to reduce bitwidth of abs intrinsic, its second argument must be set false (do not return poison, if value is signed
					// min).
					operand = ((id == .Abs) && mWidth.HasValue && (mWidth.Value.bits < (.)mR.mLayout.SizeInBits(call.mType))) ?
						mR.mFunc.Context.GetBool(false) : scalar;
				}
				else
				{
					operand = Operand(i);
					if (mWidth.HasValue)
						operand = CastOperand(operand, mVectorType, i);
					else if (ElementTypeOf(operand) != scalar.mType.ScalarType)
						operand = CastOperand(operand, GetWidenedType(scalar.mType, count), i);
				}
				operands.Add(operand);
				if (useIntrinsic && VectorUtils.IsVectorIntrinsicWithOverloadTypeAtArg(id, i))
					overloads.Add(operand.mType);
			}
			let func = useIntrinsic ? Intrinsic.Get(id).Declare(mR.mFunc.mModule, params (Span<IRType>)overloads) :
				SLPVectorVariants.GetVectorizedFunction(call, count);
			let vector = mBuilder.CreateCall(func, operands);
			if (call.mBundles != null)
			for (let bundle in call.mBundles)
			{
				let inputs = scope List<Value>();
				for (int i < bundle.mCount)
					inputs.Add(call.GetOperand(bundle.mBegin + i));
				vector.AddBundle(bundle.mTag, inputs);
			}
			PropagateIRFlags(vector, mE.mScalars, mMain);
			return FinalShuffle(vector);
		}

		/// Shufflevector instructions of a tree that works on vectors.
		Value EmitGroupedShuffle()
		{
			mR.SetInsertPointAfterBundle(mE);
			let source = Operand(0);
			let mask = scope List<int32>();
			CalculateShufflevectorMask(mE.mScalars, mask);
			Value vector;
			if (let shuffle = source as ShuffleVectorInst)
			{
				for (var element in ref mask)
					element = shuffle.mMask[element];
				vector = mBuilder.CreateShuffleVector(shuffle.GetOperand(0), shuffle.GetOperand(1), mask);
			}
			else
				vector = mBuilder.CreateShuffleVector(source, mask);
			PropagateIRFlags(vector, mE.mScalars, mMain);
			return FinalShuffle(WithMetadata(vector, mE.mScalars));
		}

		void DropNUW(Value vector, Opcode opcode)
		{
			if ((vector is Instruction) && (opcode == .Sub) && !mWidth.HasValue && HasCommutativeSub(true))
				((Instruction)vector).mFlags &= ~.NUW;
		}

		Value EmitAlternate()
		{
			let isBinary = mE.Opcode.IsBinaryOp, isCompare = mMain is CmpInst;
			mR.SetInsertPointAfterBundle(mE);
			var left = Operand(0);
			Value right = null;
			if (isBinary || isCompare)
				right = Operand(1);
			if (isBinary)
			{
				left = CastOperand(left, mVectorType, 0);
				right = CastOperand(right, mVectorType, 1);
			}
			else if (isCompare)
				UnifyOperands(ref left, ref right);
			Value v0, v1;
			if (isBinary)
			{
				v0 = mBuilder.CreateBinOp(mE.Opcode, left, right);
				v1 = mBuilder.CreateBinOp(mE.AltOpcode, left, right);
			}
			else if (isCompare)
			{
				v0 = mBuilder.CreateCmp(((CmpInst)mMain).mPredicate, left, right);
				v1 = mBuilder.CreateCmp(((CmpInst)mE.AltOp).mPredicate, left, right);
			}
			else
			{
				if (left.mType.IsIntOrIntVector && mScalarType.IsInteger)
				{
					let sourceBits = ElementTypeOf(left).BitWidth, bits = mScalarType.BitWidth;
					if (bits <= sourceBits)
					{
						// Only the truncation matters here, so the sign does not.
						if (bits < sourceBits)
							left = mBuilder.CreateIntCast(left, mVectorType, true);
						return FinalShuffle(WithMetadata(left, mE.mScalars));
					}
				}
				v0 = mBuilder.CreateCast(mE.Opcode, left, mVectorType);
				v1 = mBuilder.CreateCast(mE.AltOpcode, left, mVectorType);
			}
			// Add both to later analysis to try to find and remove matching instruction, if any.
			mR.AddGatherInstruction(v0);
			mR.AddGatherInstruction(v1);
			// Create shuffle to take alternate operations from the vector. Also, gather up main and alt scalar ops to propagate IR flags to each vector
			// operation.
			let opScalars = scope List<Value>(), altScalars = scope List<Value>();
			let mask = scope List<int32>();
			mE.BuildAltOpShuffleMask(scope (inst) => mR.IsAlternateInstruction(inst, mE.MainOp, mE.AltOp), mask, opScalars, altScalars);
			PropagateIRFlags(v0, opScalars, mE.MainOp, !mWidth.HasValue);
			PropagateIRFlags(v1, altScalars, mE.AltOp, !mWidth.HasValue);
			DropNUW(v0, mE.Opcode);
			DropNUW(v1, mE.AltOpcode);
			if (mScalarType.IsFixedVector)
				TransformScalarShuffleIndicesToVector((.)mScalarType.NumElements, mask);
			let vector = WithMetadata(mBuilder.CreateShuffleVector(v0, v1, mask), mE.mScalars);
			mR.AddGatherInstruction(vector);
			return vector;
		}
	}
}
