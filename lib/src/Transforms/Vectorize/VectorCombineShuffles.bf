// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/VectorCombine.cpp: folds of shuffles with their operands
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
	static bool IsIntDivRem(Opcode opcode) => (opcode == .UDiv) || (opcode == .SDiv) || (opcode == .URem) || (opcode == .SRem);

	static bool HasPoison(Span<int32> mask)
	{
		for (let element in mask)
		{
			if (element == -1)
				return true;
		}
		return false;
	}

	static bool AllBelow(Span<int32> mask, int count)
	{
		for (let element in mask)
		{
			if (element >= count)
				return false;
		}
		return true;
	}

	static bool AreEqual(Span<int32> a, Span<int32> b)
	{
		if (a.Length != b.Length)
			return false;
		for (int i < a.Length)
		{
			if (a[i] != b[i])
				return false;
		}
		return true;
	}

	static bool IsLogic(Opcode opcode) => (opcode == .And) || (opcode == .Or) || (opcode == .Xor);
	static bool IsLogicCast(Opcode opcode) => (opcode == .BitCast) || (opcode == .Trunc) || (opcode == .SExt) || (opcode == .ZExt);

	/// Match: bitop(castop(x), castop(y)) -> castop(bitop(x, y))
	/// Supports: bitcast, trunc, sext, zext
	bool FoldBitOpOfCastops(Instruction inst)
	{
		// Get the cast instructions
		let left = inst.GetOperand(0) as Instruction, right = inst.GetOperand(1) as Instruction;
		// Both casts must have the same opcode
		if ((left == null) || (right == null) || !IsLogicCast(left.mOpcode) || (left.mOpcode != right.mOpcode))
			return false;
		// Check source types match
		let leftSource = left.GetOperand(0), rightSource = right.GetOperand(0);
		if (leftSource.mType != rightSource.mType)
			return false;
		let opcode = left.mOpcode;
		let from = leftSource.mType, to = inst.mType;
		// Only integer vector types; bitcasts can also be to and from scalars.
		if ((opcode != .BitCast) && (!IsFixed(from) || !IsFixed(to)))
			return false;
		if (!from.ScalarType.IsInteger || !to.ScalarType.IsInteger)
			return false;
		// Cost Check :
		// OldCost = bitlogic + 2*casts
		// NewCost = bitlogic + cast
		// Calculate specific costs for each cast with instruction context
		let leftCost = CastCost(opcode, to, from, left), rightCost = CastCost(opcode, to, from, right);
		let oldCost = ArithmeticCost(inst.mOpcode, to) + leftCost + rightCost;
		// For new cost, we can't provide an instruction (it doesn't exist yet)
		var newCost = ArithmeticCost(inst.mOpcode, from) + CastCost(opcode, to, from);
		// Account for multi-use casts using specific costs
		if (!left.HasOneUse)
			newCost += leftCost;
		if (!right.HasOneUse)
			newCost += rightCost;
		if (newCost > oldCost)
			return false;
		// Create the operation on the source type
		let operation = mBuilder.CreateBinOp(inst.mOpcode, leftSource, rightSource, scope $"{inst.Name}.inner");
		if (IsBinaryOperator(operation))
			((Instruction)operation).CopyIRFlags(inst);
		mWorklist.PushValue(operation);
		// Create the cast operation directly to ensure we get a new instruction
		let cast = new Instruction(opcode, to, operation);
		// Preserve cast instruction flags
		cast.CopyIRFlags(left);
		cast.AndIRFlags(right);
		Replace(inst, mBuilder.Insert(cast));
		return true;
	}

	static bool IsBinaryOperator(Value value) => ((value as Instruction)?.mOpcode.IsBinaryOp).GetValueOrDefault();

	/// Match: bitop(castop(x), C) -> castop(bitop(x, InvC)), where InvC = invcast(C) without losing anything
	bool FoldBitOpOfCastConstant(Instruction inst)
	{
		Instruction left = null;
		Constant constant = null;
		// Check if this is a bitwise logic operation of a cast and a constant
		if (!Match(inst, m_c_BitwiseLogic(m_Instruction(ref left), m_Constant(ref constant))) || !IsLogicCast(left.mOpcode))
			return false;
		let opcode = left.mOpcode;
		let source = left.GetOperand(0);
		let from = source.mType, to = inst.mType;
		// Only handle vector types with integer elements
		if ((opcode != .BitCast) && (!IsFixed(from) || !IsFixed(to)))
			return false;
		if (!from.ScalarType.IsInteger || !to.ScalarType.IsInteger)
			return false;
		// Find the constant InvC, such that castop(InvC) equals to C.
		PreservedCastFlags flags = default;
		let inverse = ConstantFolding.GetLosslessInvCast(constant, from, opcode, mLayout, &flags);
		if (inverse == null)
			return false;
		// Cost Check :
		// OldCost = bitlogic + cast
		// NewCost = bitlogic + cast
		let castCost = CastCost(opcode, to, from, left);
		let oldCost = ArithmeticCost(inst.mOpcode, to) + castCost;
		// For new cost, we can't provide an instruction (it doesn't exist yet)
		var newCost = ArithmeticCost(inst.mOpcode, from) + CastCost(opcode, to, from);
		// Account for multi-use casts
		if (!left.HasOneUse)
			newCost += castCost;
		if (newCost > oldCost)
			return false;
		// Create the operation on the source type
		let operation = mBuilder.CreateBinOp(inst.mOpcode, source, inverse, scope $"{inst.Name}.inner");
		if (IsBinaryOperator(operation))
			((Instruction)operation).CopyIRFlags(inst);
		mWorklist.PushValue(operation);
		// Create the cast operation directly to ensure we get a new instruction
		let cast = new Instruction(opcode, to, operation);
		// Preserve cast instruction flags
		if (flags.mNNeg)
			cast.mFlags |= .NonNeg;
		if (flags.mNUW)
			cast.mFlags |= .NUW;
		if (flags.mNSW)
			cast.mFlags |= .NSW;
		cast.AndIRFlags(left);
		Replace(inst, mBuilder.Insert(cast));
		return true;
	}

	/// The mask for elements of another size, or false if that would split elements in different ways.
	static bool RescaleMask(Span<int32> mask, int fromCount, int toCount, List<int32> result)
	{
		if (toCount >= fromCount)
		{
			// The bitcast is from wide to narrow/equal elements. The shuffle mask can always be expanded to index narrower elements.
			VectorUtils.NarrowShuffleMaskElts(toCount / fromCount, mask, result);
			return true;
		}
		// The bitcast is from narrow elements to wide elements. The shuffle mask must choose consecutive elements to allow casting first.
		return VectorUtils.WidenShuffleMaskElts(fromCount / toCount, mask, result);
	}

	/// If this is a bitcast of a shuffle, try to bitcast the source vector to the destination type followed by shuffle. This can
	/// enable further transforms by moving bitcasts or shuffles together.
	bool FoldBitcastShuffle(Instruction inst)
	{
		Value v0 = null, v1 = null;
		Span<int32> mask = default;
		if (!Match(inst, m_BitCast(m_OneUse(m_Shuffle(m_Value(ref v0), m_Value(ref v1), m_Mask(ref mask))))))
			return false;
		// 1) Do not fold bitcast shuffle for scalable type. First, shuffle cost for scalable type is unknown; Second, we cannot reason
		//    if the narrowed shuffle mask for scalable type is a splat or not.
		// 2) Disallow non-vector casts.
		// TODO: We could allow any shuffle.
		let to = inst.mType, from = v0.mType;
		if (!IsFixed(to) || !IsFixed(from))
			return false;
		let toSize = to.ScalarSizeInBits, fromSize = from.ScalarSizeInBits;
		let total = Count(from) * fromSize;
		if (total % toSize != 0)
			return false;
		let isUnary = v1 is UndefValue;
		// For binary shuffles, only fold bitcast(shuffle(X,Y)) if the bitcasts will fold or are already bitcast from the destination
		// element type.
		if (!isUnary)
		{
			let type0 = PeekThroughBitcasts(v0).mType, type1 = PeekThroughBitcasts(v1).mType;
			if (!(IsFixed(type0) && (type0.ElementType == to.ElementType)) && !(IsFixed(type1) && (type1.ElementType == to.ElementType)))
				return false;
		}
		let newMask = scope List<int32>();
		if (!RescaleMask(mask, toSize, fromSize, newMask))
			return false;
		// Bitcast the shuffle src - keep its original width but using the destination scalar type.
		let newType = Vector(to.ScalarType, total / toSize), oldType = Vector(from.ScalarType, mask.Length);
		let kind = isUnary ? ShuffleKind.PermuteSingleSrc : ShuffleKind.PermuteTwoSrc;
		// The new shuffle must not cost more than the old shuffle. The bitcast is moved ahead of the shuffle, so assume that it has the
		// same cost as before.
		let newCost = ShuffleCost(kind, to, newType, newMask) + CastCost(.BitCast, newType, from) * (isUnary ? 1 : 2);
		let oldCost = ShuffleCost(kind, oldType, from, mask) + CastCost(.BitCast, to, oldType);
		if ((newCost > oldCost) || !newCost.IsValid)
			return false;
		// bitcast (shuf V0, V1, MaskC) --> shuf (bitcast V0), (bitcast V1), MaskC'
		let cast0 = mBuilder.CreateBitCast(PeekThroughBitcasts(v0), newType);
		let cast1 = mBuilder.CreateBitCast(PeekThroughBitcasts(v1), newType);
		Replace(inst, mBuilder.CreateShuffleVector(cast0, cast1, newMask));
		return true;
	}

	/// Try to convert "shuffle (binop (shuffle, shuffle)), undef" --> "binop (shuffle), (shuffle)".
	bool FoldPermuteOfBinops(Instruction inst)
	{
		Instruction operation = null;
		Span<int32> outerMask = default;
		if (!Match(inst, m_Shuffle(m_BinOp(ref operation), m_Undef(), m_Mask(ref outerMask))))
			return false;
		// Don't introduce poison into div/rem.
		if (IsIntDivRem(operation.mOpcode) && HasPoison(outerMask))
			return false;
		let left = operation.GetOperand(0), right = operation.GetOperand(1);
		Value op00 = null, op01 = null, op10 = null, op11 = null;
		Span<int32> mask0 = default, mask1 = default;
		let match0 = Match(left, m_Shuffle(m_Value(ref op00), m_Value(ref op01), m_Mask(ref mask0)));
		let match1 = Match(right, m_Shuffle(m_Value(ref op10), m_Value(ref op11), m_Mask(ref mask1)));
		if (!match0 && !match1)
			return false;
		if (!match0)
		{
			op00 = left;
			op01 = left;
		}
		if (!match1)
		{
			op10 = right;
			op11 = right;
		}
		let opcode = operation.mOpcode;
		let to = inst.mType, type = operation.mType, type0 = op00.mType, type1 = op10.mType;
		if (!IsFixed(type) || !IsFixed(type0) || !IsFixed(type1))
			return false;
		let count = Count(type);
		// Don't accept shuffles that reference the second operand in div/rem or if its an undef arg.
		if ((IsIntDivRem(opcode) || !(inst.GetOperand(1) is PoisonValue)) && !AllBelow(outerMask, count))
			return false;
		// Merge outer / inner (or identity if no match) shuffles.
		let new0 = scope List<int32>(), new1 = scope List<int32>();
		for (let element in outerMask)
		{
			let isPoison = (element < 0) || (element >= count);
			new0.Add(isPoison ? -1 : match0 ? mask0[element] : element);
			new1.Add(isPoison ? -1 : match1 ? mask1[element] : element);
		}
		let operandCount = Count(type0);
		let isIdentity0 = (to == type0) && AllBelow(new0, operandCount) && ShuffleVectorInst.IsIdentityMask(new0, operandCount);
		let isIdentity1 = (to == type1) && AllBelow(new1, operandCount) && ShuffleVectorInst.IsIdentityMask(new1, operandCount);

		// Try to merge shuffles across the binop if the new shuffles are not costly.
		InstructionCost newCost = 0;
		let operationCost = ArithmeticCost(opcode, type);
		var oldCost = operationCost + ShuffleCost(.PermuteSingleSrc, to, type, outerMask, scope Value[](operation), inst);
		if (!operation.HasOneUse)
			newCost += operationCost;
		if (match0)
		{
			let cost = ShuffleCost(.PermuteTwoSrc, type, type0, mask0, scope Value[](op00, op01), (Instruction)left);
			oldCost += cost;
			if (!operation.HasOneUse || !left.HasOneUse)
				newCost += cost;
		}
		if (match1)
		{
			// As upstream, this is about the mask of the first operand.
			let cost = ShuffleCost(.PermuteTwoSrc, type, type0, mask0, scope Value[](op10, op11), (Instruction)right);
			oldCost += cost;
			if (!operation.HasOneUse || !right.HasOneUse)
				newCost += cost;
		}
		newCost += ArithmeticCost(opcode, to);
		if (!isIdentity0)
			newCost += ShuffleCost(.PermuteTwoSrc, to, type0, new0, scope Value[](op00, op01));
		if (!isIdentity1)
			newCost += ShuffleCost(.PermuteTwoSrc, to, type1, new1, scope Value[](op10, op11));
		// If costs are equal, still fold as we reduce instruction count.
		if (newCost > oldCost)
			return false;
		let a = isIdentity0 ? op00 : mBuilder.CreateShuffleVector(op00, op01, new0);
		let b = isIdentity1 ? op10 : mBuilder.CreateShuffleVector(op10, op11, new1);
		let result = mBuilder.CreateBinOp(opcode, a, b);
		// Intersect flags from the old binops.
		(result as Instruction)?.CopyIRFlags(operation);
		mWorklist.PushValue(a);
		mWorklist.PushValue(b);
		Replace(inst, result);
		return true;
	}

	/// Merges a shuffle of one source into the mask of the operation that uses its result.
	bool MergeInner(ref Value operand, int offset, List<int32> mask, int count, ref InstructionCost oldCost)
	{
		Value inner = null;
		Span<int32> innerMask = default;
		if (!Match(operand, m_OneUse(m_Shuffle(m_Value(ref inner), m_Undef(), m_Mask(ref innerMask)))) || (inner.mType != operand.mType) ||
			!AllBelow(innerMask, count))
			return false;
		for (var element in ref mask)
		{
			if ((offset <= element) && (element < offset + count))
			{
				element = innerMask[element - offset];
				if (element >= 0)
					element += (.)offset;
			}
		}
		oldCost += InstCost(operand);
		operand = inner;
		return true;
	}

	/// Try to convert "shuffle (binop), (binop)" into "binop (shuffle), (shuffle)". Try to convert "shuffle (cmpop), (cmpop)" into
	/// "cmpop (shuffle), (shuffle)".
	bool FoldShuffleOfBinops(Instruction inst)
	{
		Span<int32> oldMask = default;
		Instruction left = null, right = null;
		if (!Match(inst, m_Shuffle(m_OneUse(m_Instruction(ref left)), m_OneUse(m_Instruction(ref right)), m_Mask(ref oldMask))))
			return false;
		// TODO: Add support for addlike etc.
		if (left.mOpcode != right.mOpcode)
			return false;
		bool isCommutative = false;
		let isCompare = left is CmpInst;
		if (left.mOpcode.IsBinaryOp)
		{
			// Don't introduce poison into div/rem.
			if (HasPoison(oldMask) && IsIntDivRem(left.mOpcode))
				return false;
			isCommutative = left.mOpcode.IsCommutative;
		}
		else if (isCompare && (((CmpInst)left).mPredicate == ((CmpInst)right).mPredicate))
			isCommutative = ((CmpInst)left).IsCommutative;
		else
			return false;
		var x = left.GetOperand(0), y = left.GetOperand(1), z = right.GetOperand(0), w = right.GetOperand(1);
		let to = inst.mType, resultType = left.mType, type = x.mType;
		if (!IsFixed(resultType) || !IsFixed(type) || (type != z.mType))
			return false;
		let count = Count(type);
		// If we have something like "add X, Y" and "add Z, X", swap ops to match.
		if (isCommutative && (x != z) && (y != w) && ((x == w) || (y == z)))
			Swap!(x, y);

		let new0 = scope List<int32>(), new1 = scope List<int32>();
		new0.AddRange(oldMask);
		new1.AddRange(oldMask);
		var kind0 = ShuffleKind.PermuteTwoSrc, kind1 = ShuffleKind.PermuteTwoSrc;
		if (x == z)
		{
			ConvertToUnary(new0, count);
			kind0 = .PermuteSingleSrc;
			z = Context.GetPoison(type);
		}
		if (y == w)
		{
			ConvertToUnary(new1, count);
			kind1 = .PermuteSingleSrc;
			w = Context.GetPoison(type);
		}
		// Try to replace a binop with a shuffle if the shuffle is not costly.
		var oldCost = InstCost(left) + InstCost(right) + ShuffleCost(.PermuteTwoSrc, to, resultType, oldMask, scope Value[](left, right), inst);
		// Handle shuffle(binop(shuffle(x),y),binop(z,shuffle(w))) style patterns where one use shuffles have gotten split across the
		// binop/cmp. These often allow a major reduction in total cost that wouldn't happen as individual folds.
		bool reduced = false;
		reduced |= MergeInner(ref x, 0, new0, count, ref oldCost);
		reduced |= MergeInner(ref y, 0, new1, count, ref oldCost);
		reduced |= MergeInner(ref z, count, new0, count, ref oldCost);
		reduced |= MergeInner(ref w, count, new1, count, ref oldCost);
		let isSingleSource = (x == y) && (z == w) && AreEqual(new0, new1);
		// SingleSrcBinOp only reduces instruction count if we also eliminate the original binop(s). If binops have multiple uses, they
		// won't be eliminated.
		reduced |= isSingleSource;
		let compareType = to.WithScalarType(type.ElementType);
		var newCost = ShuffleCost(kind0, compareType, type, new0, scope Value[](x, z));
		if (!isSingleSource)
			newCost += ShuffleCost(kind1, compareType, type, new1, scope Value[](y, w));
		if (isCompare)
			newCost += CompareCost(left.mOpcode, compareType, to, ((CmpInst)left).mPredicate);
		else
			newCost += ArithmeticCost(left.mOpcode, to);
		// If LHS/RHS have other uses, we need to account for the cost of keeping the original instructions. When SameBinOp, only add the
		// cost once.
		reduced |= ((x is Constant) && (z is Constant)) || ((y is Constant) && (w is Constant));
		if (reduced ? (newCost > oldCost) : (newCost >= oldCost))
			return false;
		let shuffle0 = mBuilder.CreateShuffleVector(x, z, new0);
		let shuffle1 = isSingleSource ? shuffle0 : mBuilder.CreateShuffleVector(y, w, new1);
		let result = isCompare ? mBuilder.CreateCmp(((CmpInst)left).mPredicate, shuffle0, shuffle1) : mBuilder.CreateBinOp(left.mOpcode, shuffle0, shuffle1);
		// Intersect flags from the old binops.
		if (let made = result as Instruction)
		{
			made.CopyIRFlags(left);
			made.AndIRFlags(right);
		}
		mWorklist.PushValue(shuffle0);
		mWorklist.PushValue(shuffle1);
		Replace(inst, result);
		return true;
	}

	static void ConvertToUnary(List<int32> mask, int count)
	{
		for (var element in ref mask)
		{
			if (element >= count)
				element -= (.)count;
		}
	}

	/// Try to convert, shuffle (select C1, T1, F1), (select C2, T2, F2) into select (shuffle C1, C2), (shuffle T1, T2), (shuffle F1, F2)
	bool FoldShuffleOfSelects(Instruction inst)
	{
		let mask = ((ShuffleVectorInst)inst).mMask;
		let select1 = inst.GetOperand(0) as Instruction, select2 = inst.GetOperand(1) as Instruction;
		if ((select1?.mOpcode != .Select) || (select2?.mOpcode != .Select))
			return false;
		let c1 = select1.GetOperand(0), t1 = select1.GetOperand(1), f1 = select1.GetOperand(2);
		let c2 = select2.GetOperand(0), t2 = select2.GetOperand(1), f2 = select2.GetOperand(2);
		let conditionType = c1.mType;
		if (!IsFixed(conditionType) || (conditionType != c2.mType))
			return false;
		// SelectInsts must have the same FMF.
		let isFP = t1.mType.IsFPOrFPVector;
		if (isFP && ((select1.mFlags & .FastMath) != (select2.mFlags & .FastMath)))
			return false;
		let type = t1.mType, to = inst.mType;
		let cost1 = CompareCost(.Select, type, conditionType, null), cost2 = CompareCost(.Select, type, conditionType, null);
		let oldCost = cost1 + cost2 + ShuffleCost(.PermuteTwoSrc, to, type, mask, scope Value[](select1, select2), inst);
		var newCost = ShuffleCost(.PermuteTwoSrc, Vector(conditionType.ScalarType, mask.Count), conditionType, mask, scope Value[](c1, c2));
		newCost += ShuffleCost(.PermuteTwoSrc, to, type, mask, scope Value[](t1, t2));
		newCost += ShuffleCost(.PermuteTwoSrc, to, type, mask, scope Value[](f1, f2));
		newCost += CompareCost(.Select, to, CompareType(to), null);
		if (!select1.HasOneUse)
			newCost += cost1;
		if (!select2.HasOneUse)
			newCost += cost2;
		if (newCost > oldCost)
			return false;
		let condition = mBuilder.CreateShuffleVector(c1, c2, mask);
		let ifTrue = mBuilder.CreateShuffleVector(t1, t2, mask);
		let ifFalse = mBuilder.CreateShuffleVector(f1, f2, mask);
		// We presuppose that the SelectInsts have the same FMF.
		let result = isFP ? mBuilder.CreateSelectFMF(condition, ifTrue, ifFalse, select1) : mBuilder.CreateSelect(condition, ifTrue, ifFalse);
		mWorklist.PushValue(condition);
		mWorklist.PushValue(ifTrue);
		mWorklist.PushValue(ifFalse);
		Replace(inst, result);
		return true;
	}

	static bool IsSExtLike(Instruction inst) => (inst.mOpcode == .SExt) || ((inst.mOpcode == .ZExt) && inst.mFlags.HasFlag(.NonNeg));

	/// Try to convert "shuffle (castop), (castop)" with a shared castop operand into "castop (shuffle)".
	bool FoldShuffleOfCastops(Instruction inst)
	{
		let oldMask = ((ShuffleVectorInst)inst).mMask;
		// Check whether this is a binary shuffle.
		let isBinary = !(inst.GetOperand(1) is UndefValue);
		let cast0 = inst.GetOperand(0) as Instruction, cast1 = inst.GetOperand(1) as Instruction;
		if ((cast0 == null) || !cast0.mOpcode.IsCast || (isBinary && ((cast1 == null) || !cast1.mOpcode.IsCast)))
			return false;
		var opcode = cast0.mOpcode;
		// If this is allowed, foldShuffleOfCastops can get stuck in a loop with foldBitcastOfShuffle. Reject in favor of
		// foldBitcastOfShuffle.
		if (!isBinary && (opcode == .BitCast))
			return false;
		let from = cast0.GetOperand(0).mType, middle = cast0.mType, to = inst.mType;
		if (isBinary)
		{
			if (from != cast1.GetOperand(0).mType)
				return false;
			// Handle shuffle(zext_nneg(x), sext(y)) -> sext(shuffle(x,y)) folds.
			if (opcode != cast1.mOpcode)
			{
				if (!IsSExtLike(cast0) || !IsSExtLike(cast1))
					return false;
				opcode = .SExt;
			}
		}
		if (!IsFixed(middle) || !IsFixed(from))
			return false;
		let fromCount = Count(from), middleCount = Count(middle);
		// Check for bitcasts bailouts:
		if ((middleCount != fromCount) && (fromCount % middleCount != 0) && (middleCount % fromCount != 0))
			return false;
		let newMask = scope List<int32>();
		if (!RescaleMask(oldMask, middleCount, fromCount, newMask))
			return false;
		let newType = Vector(from.ScalarType, newMask.Count);

		// Try to replace a castop with a shuffle if the shuffle is not costly.
		let kind = isBinary ? ShuffleKind.PermuteTwoSrc : ShuffleKind.PermuteSingleSrc;
		let castCost0 = CastCost(cast0.mOpcode, middle, from);
		var oldCost = castCost0 + ShuffleCost(kind, to, middle, oldMask, default, inst);
		var newCost = ShuffleCost(kind, newType, from, newMask) + CastCost(opcode, to, newType);
		if (!cast0.HasOneUse)
			newCost += castCost0;
		if (isBinary)
		{
			let castCost1 = CastCost(cast1.mOpcode, middle, from);
			oldCost += castCost1;
			if (!cast1.HasOneUse)
				newCost += castCost1;
		}
		if (newCost > oldCost)
			return false;
		let shuffle = isBinary ? mBuilder.CreateShuffleVector(cast0.GetOperand(0), cast1.GetOperand(0), newMask) :
			mBuilder.CreateShuffleVector(cast0.GetOperand(0), newMask);
		let result = mBuilder.CreateCast(opcode, shuffle, to);
		// Intersect flags from the old casts.
		if (let made = result as Instruction)
		{
			made.CopyIRFlags(cast0);
			if (isBinary)
				made.AndIRFlags(cast1);
		}
		mWorklist.PushValue(shuffle);
		Replace(inst, result);
		return true;
	}

	/// Try to convert any of:
	/// "shuffle (shuffle x, y), (shuffle y, x)"
	/// "shuffle (shuffle x, undef), (shuffle y, undef)"
	/// "shuffle (shuffle x, undef), y"
	/// "shuffle x, (shuffle y, undef)"
	/// into "shuffle x, y".
	bool FoldShuffleOfShuffles(Instruction inst)
	{
		let outerMask = ((ShuffleVectorInst)inst).mMask;
		let outer0 = inst.GetOperand(0), outer1 = inst.GetOperand(1);
		Span<int32> inner0 = default, inner1 = default;
		Value x0 = null, x1 = null, y0 = null, y1 = null;
		let match0 = Match(outer0, m_Shuffle(m_Value(ref x0), m_Value(ref y0), m_Mask(ref inner0)));
		var match1 = Match(outer1, m_Shuffle(m_Value(ref x1), m_Value(ref y1), m_Mask(ref inner1)));
		if (!match0 && !match1)
			return false;
		// If the outer shuffle is a permute, then create a fake inner all-poison shuffle. This is easier than accounting for
		// length-changing shuffles below.
		let poisonMask = scope List<int32>();
		let isFake = !match1 && (outer1 is PoisonValue);
		if (isFake)
		{
			x1 = x0;
			y1 = y0;
			Fill(poisonMask, inner0.Length);
			inner1 = poisonMask;
			match1 = true;
		}
		if (!match0)
		{
			x0 = outer0;
			y0 = outer0;
		}
		if (!match1)
		{
			x1 = outer1;
			y1 = outer1;
		}
		let to = inst.mType, from = x0.mType, middle = outer0.mType;
		if (!IsFixed(from) || !IsFixed(middle) || (from != x1.mType))
			return false;
		let count = Count(from), middleCount = Count(middle);
		// Attempt to merge shuffles, matching upto 2 source operands. Replace index to a poison arg with PoisonMaskElem. Bail if either
		// inner masks reference an undef arg.
		let newMask = scope List<int32>()..AddRange(outerMask);
		Value newX = null, newY = null;
		for (var element in ref newMask)
		{
			Value source = null;
			if ((element >= 0) && (element < middleCount))
			{
				source = outer0;
				if (match0)
				{
					element = inner0[element];
					source = (element >= count) ? y0 : x0;
					if (element >= count)
						element -= (.)count;
				}
			}
			else if (element >= middleCount)
			{
				source = outer1;
				element -= (.)middleCount;
				if (match1)
				{
					element = inner1[element];
					source = (element >= count) ? y1 : x1;
					if (element >= count)
						element -= (.)count;
				}
			}
			if ((source == null) || (element == -1))
				continue;
			if (source is UndefValue)
			{
				// We've referenced an undef element - if its poison, update the shuffle mask, else bail.
				if (!(source is PoisonValue))
					return false;
				element = -1;
			}
			else if ((newX == null) || (newX == source))
				newX = source;
			else if ((newY == null) || (newY == source))
			{
				element += (.)count;
				newY = source;
			}
			else
				return false;
		}
		// Upstream only claims a change when nothing is used.
		if (newX == null)
			return true;
		if (newY == null)
			newY = Context.GetPoison(from);
		// Have we folded to an Identity shuffle?
		if (ShuffleVectorInst.IsIdentityMask(newMask, count))
		{
			Replace(inst, newX);
			return true;
		}
		// Try to merge the shuffles if the new shuffle is not costly.
		let innerCost0 = match0 ? InstCost(outer0) : 0;
		// The fake shuffle is a constant, which upstream asks for as well.
		let innerCost1 = isFake ? TargetTransformInfo.cBasic : match1 ? InstCost(outer1) : 0;
		let oldCost = innerCost0 + innerCost1 + InstCost(inst);
		let kind = AllBelow(newMask, count) ? ShuffleKind.PermuteSingleSrc : ShuffleKind.PermuteTwoSrc;
		var newCost = ShuffleCost(kind, to, from, newMask, scope Value[](newX, newY));
		if (!outer0.HasOneUse)
			newCost += innerCost0;
		if (!outer1.HasOneUse)
			newCost += innerCost1;
		if (newCost > oldCost)
			return false;
		Replace(inst, mBuilder.CreateShuffleVector(newX, newY, newMask));
		return true;
	}

	/// Try to convert a chain of length-preserving shuffles that are fed by length-changing shuffles from the same source, e.g. a chain
	/// of length 3:
	///
	///   "shuffle (shuffle (shuffle x, (shuffle y, undef)), (shuffle y, undef)), (shuffle y, undef)"
	///
	/// into a single shuffle fed by a length-changing shuffle:
	///
	///   "shuffle x, (shuffle y, undef)"
	///
	/// Such chains arise e.g. from folding extract/insert sequences.
	bool FoldShufflesOfLengthChangingShuffles(Instruction inst)
	{
		let type = inst.mType;
		int length = 0;
		let mask = scope List<int32>(), leafMask = scope List<int32>();
		InstructionCost oldCost = 0, newCost = 0;
		Value trunk = inst, y = null;
		let count = Count(type);
		while (true)
		{
			// Match the current trunk against (commutations of) the pattern "shuffle trunk', (shuffle y, undef)"
			if ((length != 0) && !trunk.HasOneUse)
				break;
			let shuffle = trunk as ShuffleVectorInst;
			if (shuffle == null)
				break;
			var outer0 = shuffle.GetOperand(0), outer1 = shuffle.GetOperand(1);
			// Not the last link of the chain.
			if (outer0.mType != type)
				break;
			var leaf = outer1 as ShuffleVectorInst;
			let other = outer0 as ShuffleVectorInst;
			let isLeaf0 = (other != null) && (other.GetOperand(0).mType != type), isLeaf1 = (leaf != null) && (leaf.GetOperand(0).mType != type);
			if (isLeaf0 == isLeaf1)
				break;
			let outerMask = scope List<int32>()..AddRange(shuffle.mMask);
			if (isLeaf0)
			{
				Swap!(outer0, outer1);
				leaf = other;
				for (var element in ref outerMask)
				{
					if (element != -1)
						element += (.)((element < count) ? count : -count);
				}
			}
			if (!outer1.HasOneUse)
				break;
			let a = leaf.GetOperand(0), b = leaf.GetOperand(1);
			if (!(a is UndefValue))
			{
				if (y == null)
					y = a;
				else if (y != a)
					break;
			}
			if (!(b is UndefValue))
			{
				if (y == null)
					y = b;
				else if (y != b)
					break;
			}
			let leafType = a.mType;
			let localMask = scope List<int32>()..AddRange(leaf.mMask);
			ConvertToUnary(localMask, Count(leafType));
			let localOldCost = InstCost(trunk) + InstCost(outer1);

			// Handle the initial (start of chain) case.
			if (length == 0)
			{
				mask.AddRange(outerMask);
				leafMask.AddRange(localMask);
				oldCost = localOldCost;
				newCost = localOldCost;
				trunk = outer0;
				length++;
				continue;
			}
			// For the non-root case, first attempt to combine masks.
			let newLeafMask = scope List<int32>()..AddRange(leafMask);
			bool isValid = true;
			for (int i < Math.Min(newLeafMask.Count, localMask.Count))
			{
				if ((localMask[i] == -1) || (newLeafMask[i] == localMask[i]))
					continue;
				if (newLeafMask[i] != -1)
				{
					isValid = false;
					break;
				}
				newLeafMask[i] = localMask[i];
			}
			if (!isValid)
				break;
			let newMask = scope List<int32>();
			for (let element in mask)
				newMask.Add(((element < 0) || (element >= count)) ? element : outerMask[element]);
			// Break the chain if adding this new step complicates the shuffles such that it would increase the new cost by more than the
			// old cost of this step.
			let localNewCost = ShuffleCost(.PermuteSingleSrc, type, leafType, newLeafMask) + ShuffleCost(.PermuteTwoSrc, type, type, newMask);
			if ((localNewCost >= newCost) && (localOldCost < localNewCost - newCost))
				break;
			mask.Clear();
			mask.AddRange(newMask);
			leafMask.Clear();
			leafMask.AddRange(newLeafMask);
			oldCost += localOldCost;
			newCost = localNewCost;
			trunk = outer0;
			length++;
		}
		if (length <= 1)
			return false;
		bool usesTrunk = false;
		for (let element in mask)
			usesTrunk |= (element >= 0) && (element < count);
		if (!usesTrunk)
		{
			for (var element in ref mask)
			{
				if (element >= count)
					element = leafMask[element - count];
			}
			Replace(inst, mBuilder.CreateShuffleVector(y, Context.GetPoison(y.mType), mask));
			return true;
		}
		let leaf = mBuilder.CreateShuffleVector(y, Context.GetPoison(y.mType), leafMask);
		Replace(inst, mBuilder.CreateShuffleVector(trunk, leaf, mask));
		return true;
	}

	/// The cost of an intrinsic with the operands of the call but of another type.
	InstructionCost IntrinsicCost(CallBase call, IRType type)
	{
		let types = scope List<IRType>();
		for (int i < call.mNumArgs)
		{
			let argument = call.GetOperand(i).mType;
			types.Add(VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(call.IntrinsicID, i) ? argument : Vector(argument.ElementType, Count(type)));
		}
		return mTarget.GetIntrinsicTypeCost(call.IntrinsicID, type, types, cKind);
	}

	/// Try to convert "shuffle (intrinsic), (intrinsic)" into "intrinsic (shuffle), (shuffle)".
	bool FoldShuffleOfIntrinsics(Instruction inst)
	{
		let oldMask = ((ShuffleVectorInst)inst).mMask;
		let call0 = inst.GetOperand(0) as CallBase, call1 = inst.GetOperand(1) as CallBase;
		if ((call0 == null) || (call1 == null))
			return false;
		let id = call0.IntrinsicID;
		if ((id == .None) || (id != call1.IntrinsicID))
			return false;
		let to = inst.mType, type = call0.mType;
		// This fold only makes sense for intrinsics that work on each element.
		if (!IsFixed(type) || !VectorUtils.IsTriviallyVectorizable(id))
			return false;
		for (int i < call0.mNumArgs)
		{
			if (VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i) && (call0.GetOperand(i) != call1.GetOperand(i)))
				return false;
		}
		let cost0 = InstCost(call0), cost1 = InstCost(call1);
		let oldCost = cost0 + cost1 + ShuffleCost(.PermuteTwoSrc, to, type, oldMask, scope Value[](call0, call1), inst);
		InstructionCost newCost = 0;
		let seen = scope HashSet<int>();
		for (int i < call0.mNumArgs)
		{
			if (VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i))
				continue;
			let a = call0.GetOperand(i), b = call1.GetOperand(i);
			// The number of the first argument pair that is the same
			if (!seen.Add(FirstSamePair(call0, call1, i)))
				continue;
			newCost += ShuffleCost(.PermuteTwoSrc, Vector(a.mType.ElementType, Count(to)), a.mType, oldMask, scope Value[](a, b));
		}
		newCost += IntrinsicCost(call0, to);
		if (!call0.HasOneUse)
			newCost += cost0;
		if ((call1 != call0) && !call1.HasOneUse)
			newCost += cost1;
		if (newCost > oldCost)
			return false;
		let arguments = scope List<Value>();
		for (int i < call0.mNumArgs)
		{
			let a = call0.GetOperand(i);
			if (VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i))
			{
				arguments.Add(a);
				continue;
			}
			let same = FirstSamePair(call0, call1, i);
			if (same != i)
			{
				arguments.Add(arguments[same]);
				continue;
			}
			let shuffle = mBuilder.CreateShuffleVector(a, call1.GetOperand(i), oldMask);
			arguments.Add(shuffle);
			mWorklist.PushValue(shuffle);
		}
		let result = mBuilder.CreateIntrinsic(to, id, arguments);
		// Intersect flags from the old intrinsics.
		result.CopyIRFlags(call0);
		result.AndIRFlags(call1);
		Replace(inst, result);
		return true;
	}

	/// The first argument for which both calls have the same values as for this one.
	static int FirstSamePair(CallBase a, CallBase b, int index)
	{
		for (int i < index)
		{
			if ((a.GetOperand(i) == a.GetOperand(index)) && (b.GetOperand(i) == b.GetOperand(index)) &&
				!VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(a.IntrinsicID, i))
				return i;
		}
		return index;
	}

	/// Try to convert "shuffle (intrinsic), (poison/undef)" into "intrinsic (shuffle)".
	bool FoldPermuteOfIntrinsic(Instruction inst)
	{
		Value source = null;
		Span<int32> mask = default;
		if (!Match(inst, m_Shuffle(m_Value(ref source), m_Undef(), m_Mask(ref mask))))
			return false;
		let call = source as CallBase;
		if ((call == null) || (call.IntrinsicID == .None))
			return false;
		let to = inst.mType, type = call.mType;
		// Validate it's a pure permute, mask should only reference the first vector
		if (!IsFixed(type) || !AllBelow(mask, Count(type)))
			return false;
		let id = call.IntrinsicID;
		if (!VectorUtils.IsTriviallyVectorizable(id))
			return false;
		// Cost analysis
		let callCost = InstCost(call);
		let oldCost = callCost + ShuffleCost(.PermuteSingleSrc, to, type, mask, scope Value[](source), inst);
		InstructionCost newCost = 0;
		for (int i < call.mNumArgs)
		{
			if (VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i))
				continue;
			let argument = call.GetOperand(i);
			newCost += ShuffleCost(.PermuteSingleSrc, Vector(argument.mType.ElementType, Count(to)), argument.mType, mask, scope Value[](argument));
		}
		newCost += IntrinsicCost(call, to);
		// If the intrinsic has multiple uses, we need to account for the cost of keeping the original intrinsic around.
		if (!call.HasOneUse)
			newCost += callCost;
		if (newCost > oldCost)
			return false;
		// Transform
		let arguments = scope List<Value>();
		for (int i < call.mNumArgs)
		{
			let argument = call.GetOperand(i);
			if (VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i))
			{
				arguments.Add(argument);
				continue;
			}
			let shuffle = mBuilder.CreateShuffleVector(argument, mask);
			arguments.Add(shuffle);
			mWorklist.PushValue(shuffle);
		}
		let result = mBuilder.CreateIntrinsic(to, id, arguments);
		result.CopyIRFlags(call);
		Replace(inst, result);
		return true;
	}

	/// If every user of a load is a shuffle that only uses the low elements, load fewer.
	bool ShrinkLoadForShuffles(Instruction inst)
	{
		let load = (MemoryInst)inst;
		if (!load.IsSimple)
			return false;
		let type = load.mType;
		let count = Count(type);
		// Search all uses of `I`. If all uses are shufflevector instructions, and the second operand of the shufflevector instruction is
		// poison or undef, find the maximum index of the vector elements referenced by all shuffles.
		int highest = -1;
		for (let use in inst.Uses)
		{
			Span<int32> mask = default;
			// All uses must be ShuffleVector instructions.
			if (!Match(use.mUser, m_Shuffle(m_Specific(load), m_Undef(), m_Mask(ref mask))))
				return false;
			// Ignore shufflevector instructions that have no uses.
			if (!use.mUser.HasUses)
				continue;
			// Find the min and max indices used by the shufflevector instruction.
			for (let element in mask)
			{
				if (element < count)
					highest = Math.Max(highest, element);
			}
		}
		if (highest < 0)
			return false;
		let newCount = highest + 1;
		// If the range of vector elements is smaller than the full load, attempt to create a smaller load.
		if (newCount >= count)
			return false;
		let builder = scope FoldingBuilder(inst);
		// Calculate costs of old and new ops.
		let newType = Vector(type.ElementType, newCount);
		let space = load.Pointer.mType.AddressSpace;
		var oldCost = mTarget.GetMemoryOpCost(.Load, type, load.mAlign, space, cKind);
		var newCost = mTarget.GetMemoryOpCost(.Load, newType, load.mAlign, space, cKind);
		let users = scope List<ShuffleVectorInst>();
		for (let use in inst.Uses)
		{
			let shuffle = (ShuffleVectorInst)use.mUser;
			users.Add(shuffle);
			// Create entry for new use. If a mask index points past the elements of both, the shuffle cannot be changed.
			if (!AllBelow(shuffle.mMask, newCount * 2))
				return false;
			// Update costs.
			oldCost += ShuffleCost(.PermuteSingleSrc, shuffle.mType, type, shuffle.mMask);
			newCost += ShuffleCost(.PermuteSingleSrc, shuffle.mType, newType, shuffle.mMask);
		}
		if ((oldCost < newCost) || !newCost.IsValid)
			return false;
		// Create new load of smaller vector.
		let made = builder.CreateAlignedLoad(newType, load.Pointer, load.mAlign);
		made.CopyMetadata(inst);
		// Replace all uses.
		for (let shuffle in users)
		{
			builder.SetInsertPoint(shuffle);
			builder.mLocation = shuffle.DebugLoc;
			Replace(shuffle, builder.CreateShuffleVector(made, Context.GetPoison(newType), shuffle.mMask), false);
		}
		return true;
	}

	/// Attempt to narrow a phi of shufflevector instructions where the two incoming values have the same operands but different masks. If
	/// the two shuffle masks are offsets of one another we can use one branch to rotate the incoming vector and perform one larger
	/// shuffle after the phi.
	bool ShrinkPhiOfShuffles(Instruction inst)
	{
		let phi = (PHINode)inst;
		if (phi.NumIncoming != 2)
			return false;
		Value source = null;
		Span<int32> mask0 = default, mask1 = default;
		if (!Match(phi.GetIncomingValue(0), m_OneUse(m_Shuffle(m_Value(ref source), m_Poison(), m_Mask(ref mask0)))) ||
			!Match(phi.GetIncomingValue(1), m_OneUse(m_Shuffle(m_Specific(source), m_Poison(), m_Mask(ref mask1)))))
			return false;
		let shuffle = (ShuffleVectorInst)phi.GetIncomingValue(0);
		// Ensure result vectors are wider than the argument vector.
		let from = source.mType, to = shuffle.mType;
		let count = Count(from);
		if (count >= Count(to))
			return false;
		// Take the difference of the two shuffle masks at each index. Ignore poison values at the same index in both masks.
		int? offset = null;
		for (int i < mask0.Length)
		{
			if ((mask0[i] == -1) && (mask1[i] == -1))
				continue;
			if ((mask0[i] < 0) || (mask1[i] < 0))
				return false;
			// Ensure all elements of the new mask are equal. If the difference between the incoming mask elements is the same, the two
			// must be constant offsets of one another.
			let difference = mask0[i] - mask1[i];
			if (offset.HasValue && (offset.Value != difference))
				return false;
			offset = difference;
		}
		if (!offset.HasValue)
			return false;
		// Create new mask using difference of the two incoming masks.
		// The number of elements is unsigned upstream, and the sum wraps.
		var index = (int)((uint32)(int32)(count + offset.Value) % (uint32)count);
		let newMask = scope List<int32>();
		for (int i < count)
		{
			newMask.Add((.)index);
			index = (index + 1) % count;
		}
		// Calculate costs for worst cases and compare.
		let cost0 = ShuffleCost(.PermuteSingleSrc, to, from, mask0), cost1 = ShuffleCost(.PermuteSingleSrc, to, from, mask1);
		let oldCost = (cost0 < cost1) ? cost1 : cost0;
		let newCost = ShuffleCost(.PermuteSingleSrc, from, from, newMask) + cost1;
		if (newCost > oldCost)
			return false;
		// Create new shuffles and narrowed phi.
		let builder = scope FoldingBuilder(shuffle);
		let rotated = builder.CreateShuffleVector(source, Context.GetPoison(from), newMask);
		mWorklist.Push((Instruction)rotated);
		builder.SetInsertPoint(phi);
		builder.mLocation = phi.DebugLoc;
		let newPhi = builder.CreatePHI(from, 2);
		newPhi.AddIncoming(rotated, phi.GetIncomingBlock(0));
		newPhi.AddIncoming(source, phi.GetIncomingBlock(1));
		builder.SetInsertPoint(newPhi.InsertionPointAfterDef);
		Replace(phi, builder.CreateShuffleVector(newPhi, Context.GetPoison(from), mask1));
		return true;
	}
}
