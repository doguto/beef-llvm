// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VectorCombine.cpp: replacing vector operations by scalar ones, and folds of their mixtures
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Vectorize;

extension VectorCombine
{
	/// VP Intrinsics whose vector operands are both splat values may be simplified into the scalar version of the operation and the
	/// result splatted. This can lead to scalarization down the line.
	bool ScalarizeVPIntrinsic(Instruction inst)
	{
		let call = inst as CallBase;
		if (call == null)
			return false;
		// The scalar version is an instruction for all with two operands, and there is one for no other.
		let info = VPIntrinsicInfo.Get(call.IntrinsicID);
		if (!info.HasValue || !info.Value.mOpcode.HasValue || !info.Value.mOpcode.Value.IsBinaryOp)
			return false;
		let opcode = info.Value.mOpcode.Value;
		let op0 = call.GetOperand(0), op1 = call.GetOperand(1);
		if (!VectorUtils.IsSplatValue(op0) || !VectorUtils.IsSplatValue(op1))
			return false;
		// Check getSplatValue early in this function, to avoid doing unnecessary work.
		let scalar0 = VectorUtils.GetSplatValue(op0), scalar1 = VectorUtils.GetSplatValue(op1);
		if ((scalar0 == null) || (scalar1 == null))
			return false;
		// For the binary VP intrinsics supported here, the result on disabled lanes is a poison value. For now, only do this
		// simplification if all lanes are enabled.
		// TODO: Relax the condition that all lanes are enabled by using insertelement on inactive lanes with poison.
		let mask = VectorUtils.GetSplatValue(call.GetOperand(2)) as Constant;
		if ((mask == null) || !mask.IsAllOnesValue)
			return false;

		// Calculate cost of splatting both operands into vectors and the vector intrinsic
		let type = call.mType;
		let zeros = scope List<int32>();
		if (!type.IsScalableVector)
			Fill(zeros, Count(type), 0);
		let splatCost = mTarget.GetVectorInstrCost(.InsertElement, type, cKind, 0) + ShuffleCost(.Broadcast, type, type, zeros);
		// Calculate the cost of the VP Intrinsic
		let types = scope List<IRType>();
		for (int i < call.mNumArgs)
			types.Add(call.GetOperand(i).mType);
		let oldCost = splatCost * 2 + mTarget.GetIntrinsicTypeCost(call.IntrinsicID, type, types, cKind);
		// Calculate cost of scalarizing
		// The existing splats may be kept around if other instructions use them.
		let kept = splatCost * (op0.HasOneUse ? 0 : 1) + splatCost * (op1.HasOneUse ? 0 : 1);
		let newCost = ArithmeticCost(opcode, type.ScalarType) + splatCost + kept;
		// We want to scalarize unless the vector variant actually has lower cost.
		if ((oldCost < newCost) || !newCost.IsValid)
			return false;
		// Scalarize the intrinsic
		// This is a special case for things like udiv, where the length must not be zero.
		if (!ValueTracking.IsSafeToSpeculativelyExecuteWithOpcode(opcode, call, null, mAssumptions, mTree) &&
			!ValueTracking.IsKnownNonZero(call.GetOperand(3), .(mLayout, mTree, mAssumptions, call)))
			return false;
		let scalar = mBuilder.CreateBinOp(opcode, scalar0, scalar1);
		Replace(call, mBuilder.CreateVectorSplat(op0.mType.ElementCount, scalar));
		return true;
	}

	/// Match a vector op/compare/intrinsic with at least one inserted scalar operand and convert to scalar op/cmp/intrinsic followed
	/// by insertelement.
	bool ScalarizeOpOrCmp(Instruction inst)
	{
		let isUnary = inst.mOpcode == .FNeg, isBinary = inst.mOpcode.IsBinaryOp;
		let compare = inst as CmpInst;
		var call = inst as CallBase;
		if ((call != null) && (call.IntrinsicID == .None))
			call = null;
		if (!isUnary && !isBinary && (compare == null) && (call == null))
			return false;
		let id = (call != null) ? call.IntrinsicID : IntrinsicID.None;
		if (call != null)
		{
			// TODO: Allow intrinsics with different argument types
			if (!VectorUtils.IsTriviallyVectorizable(id))
				return false;
			for (int i < call.mNumArgs)
			{
				if ((call.GetOperand(i).mType != call.mType) && !VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i))
					return false;
			}
		}
		// Do not convert the vector condition of a vector select into a scalar condition. That may cause problems for codegen because
		// of differences in boolean formats and register-file transfers.
		// TODO: Can we account for that in the cost model?
		if (compare != null)
		{
			for (let user in inst.Users)
			{
				if (Match(user, m_Select(m_Specific(inst), m_Value(), m_Value())))
					return false;
			}
		}

		// Match constant vectors or scalars inserted into constant vectors:
		// vec_op (inselt VecC0, V0, Index), (inselt VecC1, V1, Index) -> inselt VecC, (scalar op V0, V1), Index
		let count = (call != null) ? call.mNumArgs : inst.NumOperands;
		let vectors = scope List<Value>(), scalars = scope List<Value>();
		int index = -1;
		for (int i < count)
		{
			let operand = inst.GetOperand(i);
			Constant constant = null;
			Value value = null;
			uint64 insertIndex = 0;
			if (Match(operand, m_InsertElt(m_Constant(ref constant), m_Value(ref value), m_ConstantInt(ref insertIndex))))
			{
				// Bail if any inserts are out of bounds.
				if (operand.mType.NumElements <= insertIndex)
					return false;
				// All inserts must have the same index.
				// TODO: Deal with mismatched index constants and variable indexes?
				if (index < 0)
					index = (.)insertIndex;
				else if (index != (.)insertIndex)
					return false;
				vectors.Add(constant);
				scalars.Add(value);
			}
			else if ((call != null) && VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i))
			{
				vectors.Add(operand);
				scalars.Add(operand);
			}
			else if (let plain = operand as Constant)
			{
				vectors.Add(plain);
				scalars.Add(null);
			}
			else
				return false;
		}
		// Bail if all operands are constant.
		if (index < 0)
			return false;

		let type = inst.mType, scalarType = type.ScalarType;
		// Get cost estimate for the insert element. This cost will factor into both sequences.
		InstructionCost scalarCost, vectorCost;
		if (compare != null)
		{
			// As upstream, the costs are for comparisons of the result's type.
			scalarCost = CompareCost(compare, scalarType);
			vectorCost = CompareCost(compare, type);
		}
		else if (call == null)
		{
			scalarCost = ArithmeticCost(inst.mOpcode, scalarType);
			vectorCost = ArithmeticCost(inst.mOpcode, type);
		}
		else
		{
			let scalarTypes = scope List<IRType>(), vectorTypes = scope List<IRType>();
			for (int i < count)
			{
				scalarTypes.Add(scalarType);
				vectorTypes.Add(type);
			}
			scalarCost = mTarget.GetIntrinsicTypeCost(id, scalarType, scalarTypes, cKind);
			vectorCost = mTarget.GetIntrinsicTypeCost(id, type, vectorTypes, cKind);
		}

		// Fold the vector constants in the original vectors into a new base vector to get more accurate cost modelling.
		Value newConstant;
		if (compare != null)
			newConstant = InstructionSimplify.SimplifyCmpInst(.(compare.mPredicate), vectors[0], vectors[1], Query);
		else if (isUnary)
			newConstant = InstructionSimplify.SimplifyUnOp(inst.mOpcode, vectors[0], .(inst.mFlags), Query);
		else if (isBinary)
			newConstant = InstructionSimplify.SimplifyBinOp(inst.mOpcode, vectors[0], vectors[1], Query);
		else
			newConstant = InstructionSimplify.SimplifyCall(call, call.Callee, vectors, Query);
		if (newConstant == null)
			return false;

		// Get cost estimate for the insert element. This cost will factor into both sequences.
		var oldCost = vectorCost;
		var newCost = scalarCost + mTarget.GetVectorInstrCost(.InsertElement, type, cKind, index, newConstant);
		for (int i < count)
		{
			if ((scalars[i] == null) || ((call != null) && VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i)))
				continue;
			let insertCost = mTarget.GetVectorInstrCost(.InsertElement, type, cKind, index, vectors[i], scalars[i]);
			oldCost += insertCost;
			newCost += insertCost * (inst.GetOperand(i).HasOneUse ? 0 : 1);
		}
		// We want to scalarize unless the vector variant actually has lower cost.
		if ((oldCost < newCost) || !newCost.IsValid)
			return false;

		// Create new vector operands of the scalar op. If a scalar was not inserted, extract the element of the constant.
		for (int i < count)
		{
			if (scalars[i] == null)
				scalars[i] = ConstantExpr.ExtractElement((Constant)vectors[i], (Constant)mBuilder.GetInt64((.)index));
		}
		Value scalar;
		if (compare != null)
			scalar = mBuilder.CreateCmp(compare.mPredicate, scalars[0], scalars[1]);
		else if (call == null)
			scalar = mBuilder.CreateNAryOp(inst.mOpcode, scalars);
		else
			scalar = mBuilder.CreateIntrinsic(scalarType, id, scalars);
		if (let scalarInst = scalar as Instruction)
		{
			mFunc.mSymbols.SetName(scalarInst, scope $"{inst.Name}.scalar");
			// All IR flags are safe to back-propagate. There is no potential for extra poison to be created by the scalar instruction.
			scalarInst.CopyIRFlags(inst);
		}
		else if (!(scalar is Constant))
			// Upstream renames what the operation was simplified to.
			mFunc.mSymbols.SetName(scalar, scope $"{inst.Name}.scalar");
		Replace(inst, mBuilder.CreateInsertElement(newConstant, scalar, (uint64)index));
		return true;
	}

	/// Try to combine a scalar binop + 2 scalar compares of extracted elements of a vector into vector operations followed by extract.
	/// Note: The SLP pass may miss this pattern because of implementation problems.
	bool FoldExtractedCmps(Instruction inst)
	{
		// We are looking for a scalar binop of booleans.
		// binop i1 (cmp Pred I0, C0), (cmp Pred I1, C1)
		if (!inst.mOpcode.IsBinaryOp || !inst.mType.IsIntegerOf(1))
			return false;
		// The compare predicates should match, and each compare should have a constant operand.
		// TODO: Relax the one-use constraints.
		Instruction i0 = null, i1 = null;
		Constant c0 = null, c1 = null;
		SameSignPredicate p0 = .(), p1 = .();
		if (!Match(inst.GetOperand(0), m_Cmp(ref p0, m_Instruction(ref i0), m_Constant(ref c0))) ||
			!Match(inst.GetOperand(1), m_Cmp(ref p1, m_Instruction(ref i1), m_Constant(ref c1))))
			return false;
		let matching = SameSignPredicate.Matching(p0, p1);
		if (!matching.HasValue)
			return false;
		// The compare operands must be extracts of the same vector with constant extract indexes.
		Value x = null;
		uint64 index0 = 0, index1 = 0;
		if (!Match(i0, m_ExtractElt(m_Value(ref x), m_ConstantInt(ref index0))) || !Match(i1, m_ExtractElt(m_Specific(x), m_ConstantInt(ref index1))))
			return false;
		let toShuffle = GetShuffleExtract(i0, i1);
		if (toShuffle == null)
			return false;
		// The original scalar pattern is:
		// binop i1 (cmp Pred (ext X, Index0), C0), (cmp Pred (ext X, Index1), C1)
		let predicate = matching.Value.mPredicate;
		let opcode = predicate.IsInt ? Opcode.ICmp : Opcode.FCmp;
		let type = x.mType;
		if (type.IsScalableVector)
			return false;
		let cost0 = ElementCost(i0, type, (.)index0), cost1 = ElementCost(i1, type, (.)index1);
		let compareCost = CompareCost(opcode, i0.mType, CompareType(i0.mType), predicate);
		let oldCost = cost0 + cost1 + compareCost * 2 + ArithmeticCost(inst.mOpcode, inst.mType);
		// The proposed vector pattern is:
		// vcmp = cmp Pred X, VecC
		// ext (binop vNi1 vcmp, (shuffle vcmp, Index1)), Index0
		let cheap = (int)((toShuffle == i0) ? index1 : index0), expensive = (int)((toShuffle == i0) ? index0 : index1);
		let compareType = CompareType(type);
		var newCost = CompareCost(opcode, type, compareType, predicate);
		let mask = scope List<int32>();
		Fill(mask, Count(type));
		mask[cheap] = (.)expensive;
		newCost += ShuffleCost(.PermuteSingleSrc, compareType, compareType, mask);
		newCost += ArithmeticCost(inst.mOpcode, compareType);
		newCost += ElementCost(i0, compareType, cheap);
		newCost += i0.HasOneUse ? 0 : cost0;
		newCost += i1.HasOneUse ? 0 : cost1;
		// Aggressively form vector ops if the cost is equal because the transform may enable further optimization. Codegen can reverse
		// this transform (scalarize) if it was not profitable.
		if ((oldCost < newCost) || !newCost.IsValid)
			return false;

		// Create a vector constant from the 2 scalar constants.
		let constants = scope List<Constant>();
		for (int i < Count(type))
			constants.Add(Context.GetPoison(type.ElementType));
		constants[(int)index0] = c0;
		constants[(int)index1] = c1;
		let vectorCompare = mBuilder.CreateCmp(predicate, x, Context.GetAggregate(type, constants));
		let shuffle = CreateShiftShuffle(vectorCompare, expensive, cheap);
		let logic = mBuilder.CreateBinOp(inst.mOpcode, (toShuffle == i0) ? shuffle : vectorCompare, (toShuffle == i0) ? vectorCompare : shuffle);
		Replace(inst, mBuilder.CreateExtractElement(logic, (uint64)cheap));
		return true;
	}

	/// Check if memory loc modified between two instrs in the same BB
	bool IsMemModifiedBetween(Instruction begin, Instruction end, MemoryLocation location)
	{
		int scanned = 0;
		for (var inst = begin; inst != end; inst = inst.mNext)
		{
			if (mAA.GetModRefInfo(inst, location).IsMod || (++scanned > mMaxInstrsToScan))
				return true;
		}
		return false;
	}

	enum Scalarization
	{
		case Unsafe;
		case Safe;
		/// Safe after the value is frozen.
		case SafeWithFreeze(Value value);
	}

	/// Check if it is legal to scalarize a memory access to the vector type at index. If it may be poison, it needs a freeze.
	Scalarization CanScalarizeAccess(IRType type, Value index, Instruction context)
	{
		// We do checks for both fixed vector types and scalable vector types. This is the number of elements of fixed vector types, or
		// the minimum number of elements of scalable vector types.
		let count = type.NumElements;
		let width = index.mType.ScalarSizeInBits;
		if (let constant = index as ConstantInt)
			return ((constant.mValue.ActiveBits <= 64) && (constant.ZExtValue < count)) ? .Safe : .Unsafe;
		// Always unsafe if the index type can't handle all inbound values.
		if (!FitsIn(count, width))
			return .Unsafe;
		let valid = ConstantRange(APInt(width, 0), APInt(width, count));
		var range = ConstantRange(width, true);
		if (ValueTracking.IsGuaranteedNotToBePoison(index, mAssumptions))
			return valid.Contains(ValueTracking.ComputeConstantRange(index, false, true, mAssumptions, context, mTree)) ? .Safe : .Unsafe;
		// If the index may be poison, check if we can insert a freeze before the range of the index is restricted.
		Value source = null;
		ConstantInt limit = null;
		if (Match(index, m_And(m_Value(ref source), m_ConstantInt(ref limit))))
			range = range.BinaryAnd(ConstantRange(limit.mValue));
		else if (Match(index, m_URem(m_Value(ref source), m_ConstantInt(ref limit))))
			range = range.URem(ConstantRange(limit.mValue));
		return valid.Contains(range) ? .SafeWithFreeze(source) : .Unsafe;
	}

	static bool FitsIn(uint64 value, int width) => (width >= 64) || (value < ((uint64)1 << width));

	/// Freeze the value and update its use in the user.
	void Freeze(Value value, Instruction user)
	{
		let before = mBuilder.mBefore, block = mBuilder.mBlock, location = mBuilder.mLocation;
		let atHead = mBuilder.mAtHead;
		mBuilder.SetInsertPoint(user);
		let frozen = mBuilder.CreateFreeze(value, scope $"{value.Name}.frozen");
		for (int i < user.NumOperands)
		{
			if (user.GetOperand(i) == value)
				user.SetOperand(i, frozen);
		}
		mBuilder.mBefore = before;
		mBuilder.mBlock = block;
		mBuilder.mLocation = location;
		mBuilder.mAtHead = atHead;
	}

	/// The memory operation on a vector has a given alignment: the alignment for the scalar at the index.
	uint64 AlignmentAfterScalarization(uint64 alignment, IRType scalar, Value index)
	{
		let size = mLayout.StoreSize(scalar);
		if (let constant = index as ConstantInt)
			return MathExtras.CommonAlignment(alignment, constant.ZExtValue * (.)size);
		return MathExtras.CommonAlignment(alignment, (.)size);
	}

	/// Combine patterns like:
	///   %0 = load <4 x i32>, <4 x i32>* %a
	///   %1 = insertelement <4 x i32> %0, i32 %b, i32 1
	///   store <4 x i32> %1, <4 x i32>* %a
	/// to:
	///   %0 = bitcast <4 x i32>* %a to i32*
	///   %1 = getelementptr inbounds i32, i32* %0, i64 0, i64 1
	///   store i32 %b, i32* %1
	bool FoldSingleElementStore(Instruction inst)
	{
		let store = (MemoryInst)inst;
		if (!store.IsSimple || !store.AccessType.IsVector)
			return false;
		// TODO: Combine more complicated patterns (multiple insert) by referencing TargetTransformInfo.
		Instruction source = null;
		Value element = null, index = null;
		let stored = store.GetOperand(0);
		if (!Match(stored, m_InsertElt(m_Instruction(ref source), m_Value(ref element), m_Value(ref index))) || (source.mOpcode != .Load))
			return false;
		let load = (MemoryInst)source;
		let address = load.Pointer.StripPointerCasts();
		// Don't optimize for atomic/volatile load or store. Ensure memory is not modified between, vector type matches store size,
		// and index is inbounds.
		if (!load.IsSimple || (load.mParent != store.mParent) || !mLayout.TypeSizeEqualsStoreSize(load.mType.ScalarType) ||
			(address != store.Pointer.StripPointerCasts()))
			return false;
		let safety = CanScalarizeAccess(stored.mType, index, load);
		if ((safety case .Unsafe) || IsMemModifiedBetween(load, store, MemoryLocation.Get(store)))
			return false;
		// Ensure we add the load back to the worklist BEFORE its users so they can erased in the correct order.
		mWorklist.Push(load);
		if (safety case .SafeWithFreeze(let value))
			Freeze(value, (Instruction)index);
		let pointer = mBuilder.CreateInBoundsGEP(stored.mType, store.Pointer, scope Value[](Context.GetInt(index.mType, 0), index));
		let made = mBuilder.CreateStore(element, pointer);
		made.CopyMetadata(store);
		made.mAlign = AlignmentAfterScalarization(Math.Max(store.mAlign, load.mAlign), element.mType, index);
		Replace(store, made);
		Erase(store);
		return true;
	}

	/// Try to scalarize vector loads feeding extractelement or bitcast instructions.
	bool ScalarizeLoad(Instruction inst)
	{
		if (inst.mOpcode != .Load)
			return false;
		let load = (MemoryInst)inst;
		if (load.IsVolatile || !mLayout.TypeSizeEqualsStoreSize(load.mType.ScalarType))
			return false;
		bool allExtracts = true, allBitcasts = true;
		Instruction last = load;
		int checkedCount = 0;
		// Check what type of users we have (must either all be extracts or bitcasts) and ensure no memory modifications between the
		// load and its users.
		for (let value in load.Users)
		{
			let user = value as Instruction;
			if ((user == null) || (user.mParent != load.mParent))
				return false;
			// If any user is waiting to be erased, then bail out as this will distort the cost calculation and possibly lead to
			// infinite loops.
			if (!user.HasUses)
				return false;
			if (user.mOpcode != .ExtractElement)
				allExtracts = false;
			if (user.mOpcode != .BitCast)
				allBitcasts = false;
			// Check if any instruction between the load and the user may modify memory.
			if (last.ComesBefore(user))
			{
				for (var other = load.mNext; other != user; other = other.mNext)
				{
					// Bail out if we reached the check limit or the instruction may write to memory.
					if ((checkedCount == mMaxInstrsToScan) || other.MayWriteMemory)
						return false;
					checkedCount++;
				}
				last = user;
			}
		}
		if (allExtracts)
			return ScalarizeLoadExtract(load);
		return allBitcasts && ScalarizeLoadBitcast(load);
	}

	/// Try to scalarize vector loads feeding extractelement instructions.
	bool ScalarizeLoadExtract(MemoryInst load)
	{
		let type = load.mType, element = type.ElementType;
		let space = load.Pointer.mType.AddressSpace;
		let toFreeze = scope Dictionary<Instruction, Value>();
		var originalCost = mTarget.GetMemoryOpCost(.Load, type, load.mAlign, space, cKind);
		InstructionCost scalarizedCost = 0;
		for (let value in load.Users)
		{
			let extract = (Instruction)value;
			let index = extract.GetOperand(1);
			switch (CanScalarizeAccess(type, index, load))
			{
			case .Unsafe: return false;
			case .SafeWithFreeze(let source): toFreeze[extract] = source;
			case .Safe:
			}
			let constant = index as ConstantInt;
			originalCost += mTarget.GetVectorInstrCost(.ExtractElement, type, cKind, (constant != null) ? (int?)constant.ZExtValue : (int?)null);
			scalarizedCost += mTarget.GetMemoryOpCost(.Load, element, 1, space, cKind);
			scalarizedCost += mTarget.GetAddressComputationCost(load.Pointer.mType, cKind);
		}
		if (scalarizedCost >= originalCost)
			return false;
		// Ensure we add the load back to the worklist BEFORE its users so they can erased in the correct order.
		mWorklist.Push(load);
		// Replace extracts with narrow scalar loads.
		for (let value in load.Users)
		{
			let extract = (Instruction)value;
			let index = extract.GetOperand(1);
			// Insert 'freeze' for poison indexes.
			if (toFreeze.TryGetValue(extract, let source))
				Freeze(source, (Instruction)index);
			mBuilder.SetInsertPoint(extract);
			let pointer = mBuilder.CreateInBoundsGEP(type, load.Pointer, scope Value[](mBuilder.GetInt32(0), index));
			let made = mBuilder.CreateLoad(element, pointer, scope $"{extract.Name}.scalar");
			made.mAlign = AlignmentAfterScalarization(load.mAlign, element, index);
			if (let constant = index as ConstantInt)
				AAMDNodes(load).AdjustForAccess(constant.ZExtValue * (.)mLayout.StoreSize(element), element, mLayout).ApplyTo(made);
			Replace(extract, made, false);
		}
		return true;
	}

	/// Try to scalarize vector loads feeding bitcast instructions.
	bool ScalarizeLoadBitcast(MemoryInst load)
	{
		let type = load.mType;
		let space = load.Pointer.mType.AddressSpace;
		var originalCost = mTarget.GetMemoryOpCost(.Load, type, load.mAlign, space, cKind);
		IRType target = null;
		let width = mLayout.SizeInBits(type);
		for (let value in load.Users)
		{
			let cast = (Instruction)value;
			// Bitcast must be to a scalar type, and of the same size.
			if ((!cast.mType.IsInteger && !cast.mType.IsFloatingPoint) || (mLayout.SizeInBits(cast.mType) != width))
				return false;
			// All bitcasts should target the same scalar type.
			if (target == null)
				target = cast.mType;
			else if (target != cast.mType)
				return false;
			originalCost += mTarget.GetCastInstrCost(.BitCast, target, type, TargetTransformInfo.GetCastContextHint(cast), cKind, cast);
		}
		if (target == null)
			return false;
		let scalarizedCost = mTarget.GetMemoryOpCost(.Load, target, load.mAlign, space, cKind);
		if (scalarizedCost >= originalCost)
			return false;
		// Ensure we add the load back to the worklist BEFORE its users so they can erased in the correct order.
		mWorklist.Push(load);
		mBuilder.SetInsertPoint(load);
		let scalar = mBuilder.CreateLoad(target, load.Pointer, scope $"{load.Name}.scalar");
		scalar.mAlign = load.mAlign;
		scalar.CopyMetadata(load);
		// Replace all bitcast users with the scalar load.
		for (let value in load.Users)
			Replace((Instruction)value, scalar, false);
		return true;
	}

	/// Try to scalarize a zext whose elements are only extracted: shift and mask an integer instead.
	bool ScalarizeExtExtract(Instruction inst)
	{
		if (inst.mOpcode != .ZExt)
			return false;
		// Try to convert a vector zext feeding only extracts to a set of scalar
		//   (Src << ExtIdx *Size) & (Size -1)
		// if profitable   .
		let sourceType = inst.GetOperand(0).mType, type = inst.mType;
		if (!IsFixed(sourceType))
			return false;
		let scalar = type.ElementType;
		let total = (int)mLayout.SizeInBits(sourceType);
		if (total != (.)mLayout.SizeInBits(scalar))
			return false;
		var vectorCost = CastCost(.ZExt, type, sourceType, inst);
		int extracts = 0;
		bool hasLane0 = false;
		for (let user in inst.Users)
		{
			uint64 index = 0;
			if (!Match(user, m_ExtractElt(m_Value(), m_ConstantInt(ref index))))
				return false;
			if (!user.HasUses)
				continue;
			extracts++;
			hasLane0 |= index == 0;
			vectorCost += mTarget.GetVectorInstrCost(.ExtractElement, type, cKind, (.)index, (Value)user);
		}
		let constant = OperandValueInfo(.NonUniformConstant, .None);
		let scalarCost = mTarget.GetArithmeticInstrCost(.And, scalar, cKind, default, constant) * extracts +
			mTarget.GetArithmeticInstrCost(.LShr, scalar, cKind, default, constant) * (extracts - (hasLane0 ? 1 : 0));
		if (scalarCost > vectorCost)
			return false;

		var source = inst.GetOperand(0);
		if (!ValueTracking.IsGuaranteedNotToBePoison(source, mAssumptions, source as Instruction, mTree))
		{
			// Check wether all lanes are extracted, all extracts trigger UB on poison, and the last extract (and hence all previous ones)
			// are guaranteed to execute if Ext executes. If so, we do not need to insert a freeze.
			let lanes = scope HashSet<uint64>();
			bool allTriggerUB = true;
			Instruction last = null;
			for (let user in inst.Users)
			{
				let extract = (Instruction)user;
				if ((extract.mParent != inst.mParent) || !ValueTracking.ProgramUndefinedIfPoison(extract))
				{
					allTriggerUB = false;
					break;
				}
				lanes.Add(((ConstantInt)extract.GetOperand(1)).ZExtValue);
				if ((last == null) || last.ComesBefore(extract))
					last = extract;
			}
			if ((lanes.Count != Count(type)) || !allTriggerUB || !ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(InstRange(inst, last)))
				source = mBuilder.CreateFreeze(source);
		}
		let packed = Context.GetInt(total);
		source = mBuilder.CreateBitCast(source, packed);
		let size = (int)mLayout.SizeInBits(sourceType.ElementType);
		let mask = ConstantInt.Get(packed, APInt.LowBitsSet(total, size));
		for (let user in inst.Users)
		{
			let extract = (Instruction)user;
			let index = ConstantIndex(extract);
			let amount = mLayout.mBigEndian ? (total - size - index * size) : (index * size);
			let shifted = mBuilder.CreateLShr(source, (uint64)amount);
			extract.ReplaceAllUsesWith(mBuilder.CreateAnd(shifted, mask));
		}
		return true;
	}

	/// Try to fold "(or (zext (bitcast X)), (shl (zext (bitcast Y)), C))" to "(bitcast (concat X, Y))" where X/Y are bitcasted from i1
	/// mask vectors.
	bool FoldConcatOfBoolMasks(Instruction inst)
	{
		let type = inst.mType;
		// TODO: Add big endian test coverage
		if (!type.IsInteger || mLayout.mBigEndian)
			return false;
		// Restrict to disjoint cases so the mask vectors aren't overlapping.
		Instruction x = null, y = null;
		if (!Match(inst, m_DisjointOr(m_Instruction(ref x), m_Instruction(ref y))))
			return false;
		// Allow both sources to contain shl, to handle more generic pattern:
		// "(or (shl (zext (bitcast X)), C1), (shl (zext (bitcast Y)), C2))"
		Value sourceX = null, sourceY = null;
		uint64 amountX = 0, amountY = 0;
		if (!MatchMask(x, ref sourceX, ref amountX) || !MatchMask(y, ref sourceY, ref amountY))
			return false;
		// Canonicalize larger shift to the RHS.
		if (amountX > amountY)
		{
			Swap!(sourceX, sourceY);
			Swap!(amountX, amountY);
		}
		// Ensure both sources are matching vXi1 bool mask types, and that the shift difference is the mask width so they can be easily
		// concatenated together.
		let difference = amountY - amountX;
		let shifts = ((amountX > 0) ? 1 : 0) + ((amountY > 0) ? 1 : 0);
		let maskType = sourceX.mType;
		if (!IsFixed(maskType) || (maskType != sourceY.mType) || !maskType.ElementType.IsIntegerOf(1) || (maskType.NumElements != difference) ||
			(Count(maskType) > type.PrimitiveSizeInBits / 2))
			return false;
		let concatType = Vector(maskType.ElementType, Count(maskType) * 2);
		let concatInt = Context.GetInt(Count(concatType)), maskInt = Context.GetInt((int)difference);
		let mask = scope List<int32>();
		Identity(mask, Count(concatType));

		// TODO: Is it worth supporting multi use cases?
		var oldCost = ArithmeticCost(.Or, type);
		oldCost += ArithmeticCost(.Shl, type) * shifts;
		oldCost += CastCost(.ZExt, type, maskInt) * 2;
		oldCost += CastCost(.BitCast, maskInt, maskType) * 2;
		var newCost = ShuffleCost(.PermuteTwoSrc, concatType, maskType, mask);
		newCost += CastCost(.BitCast, concatInt, concatType);
		if (type != concatInt)
			newCost += CastCost(.ZExt, type, concatInt);
		if (amountX > 0)
			newCost += ArithmeticCost(.Shl, type);
		if (newCost > oldCost)
			return false;

		// Build bool mask concatenation, bitcast back to scalar integer, and perform any residual zero-extension or shifting.
		let concat = mBuilder.CreateShuffleVector(sourceX, sourceY, mask);
		mWorklist.PushValue(concat);
		var result = mBuilder.CreateBitCast(concat, concatInt);
		if (type != concatInt)
		{
			mWorklist.PushValue(result);
			result = mBuilder.CreateZExt(result, type);
		}
		if (amountX > 0)
		{
			mWorklist.PushValue(result);
			result = mBuilder.CreateShl(result, amountX);
		}
		Replace(inst, result);
		return true;
	}

	static bool MatchMask(Instruction inst, ref Value source, ref uint64 amount) =>
		Match(inst, m_OneUse(m_ZExt(m_OneUse(m_BitCast(m_Value(ref source)))))) ||
		Match(inst, m_OneUse(m_Shl(m_OneUse(m_ZExt(m_OneUse(m_BitCast(m_Value(ref source))))), m_ConstantInt(ref amount))));

	/// interleave2(splat(C0), splat(C1)) --> bitcast(splat(C0 | C1 << width))
	bool FoldInterleaveIntrinsics(Instruction inst)
	{
		let call = inst as CallBase;
		if ((call == null) || (call.IntrinsicID != .VectorInterleave2))
			return false;
		APInt value0 = default, value1 = default;
		if (!Match(call.GetOperand(0), m_APInt(ref value0)) || !Match(call.GetOperand(1), m_APInt(ref value1)))
			return false;
		let type = call.GetOperand(0).mType;
		let width = type.ElementType.PrimitiveSizeInBits;
		// Just in case the cost of interleave2 intrinsic is lower than the bitcast, bail out.
		let wide = type.WithScalarType(Context.GetInt(width * 2));
		if (InstCost(inst) <= CastCost(.BitCast, inst.mType, wide))
			return false;
		let combined = value1.ZExt(width * 2).Shl(width) | value0.ZExt(width * 2);
		let builder = scope FoldingBuilder(inst);
		Replace(inst, builder.CreateBitCast(ConstantInt.Get(wide, combined), inst.mType));
		return true;
	}
}
