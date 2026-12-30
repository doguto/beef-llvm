// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombineCasts.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.Analysis.ValueTracking;
using static BeefLLVM.Analysis.VectorUtils;
using static BeefLLVM.IR.Algorithms;
using static BeefLLVM.IR.GepTypes;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.InstCombine;

extension InstCombiner
{
	static Value EvaluateInDifferentTypeImpl(Value v, IRType ty, bool isSigned, InstCombiner ic, Dictionary<Value, Value> processed)
	{
		// Since we cover transformation of instructions with multiple users, we might
		// come to the same node via multiple paths. We should not create a
		// replacement for every single one of them though.
		if (processed.TryGetValue(v, let known))
			return known;

		if (let c = v as Constant)
			return ConstantFolding.ConstantFoldIntegerCast(c, ty, isSigned, ic.DataLayout);

		// Otherwise, it must be an instruction.
		let inst = (Instruction)v;
		Instruction res = null;
		Opcode opc = inst.mOpcode;
		switch (opc)
		{
		case .Add, .Sub, .Mul, .And, .Or, .Xor, .AShr, .LShr, .Shl, .UDiv, .URem:
			let lhs = EvaluateInDifferentTypeImpl(inst.GetOperand(0), ty, isSigned, ic, processed);
			let rhs = EvaluateInDifferentTypeImpl(inst.GetOperand(1), ty, isSigned, ic, processed);
			res = Instruction.CreateBinary((Opcode)opc, lhs, rhs);
			if ((opc == .LShr) || (opc == .AShr))
				res.SetIsExact(inst.IsExact);
		case .Trunc, .ZExt, .SExt:
			// If the source type of the cast is the type we're trying for then we can
			// just return the source.  There's no need to insert it because it is not
			// new.
			if (inst.GetOperand(0).mType == ty)
				return inst.GetOperand(0);

			// Otherwise, must be the same type of cast, so just reinsert a new one.
			// This also handles the case of zext(trunc(x)) -> zext(x).
			res = Instruction.CreateIntegerCast(inst.GetOperand(0), ty, opc == .SExt);
		case .Select:
			let true_ = EvaluateInDifferentTypeImpl(inst.GetOperand(1), ty, isSigned, ic, processed);
			let false_ = EvaluateInDifferentTypeImpl(inst.GetOperand(2), ty, isSigned, ic, processed);
			res = Instruction.CreateSelect(inst.GetOperand(0), true_, false_);
		case .PHI:
			let opn = (PHINode)inst;
			let npn = PHINode.Create(ty);
			for (int i = 0, int e = opn.NumIncoming; i != e; i++)
			{
				let v = EvaluateInDifferentTypeImpl(opn.GetIncomingValue(i), ty, isSigned, ic, processed);
				npn.AddIncoming(v, opn.GetIncomingBlock(i));
			}
			res = npn;
		case .FPToUI, .FPToSI:
			res = Instruction.CreateCast((Opcode)opc, inst.GetOperand(0), ty);
		case .Call:
			if (let ii = AsIntrinsicInst(inst))
			{
				switch (ii.IntrinsicID)
				{
				case .Vscale:
					let fn = Intrinsic.Get(IntrinsicID.Vscale).Declare(inst.Module, params scope IRType[](ty));
					res = CallBase.Create(fn, scope Value[0]);
				default:
					Runtime.FatalError("Unsupported call!");
				}
			}
		case .ShuffleVector:
			let scalarTy = ty.ElementType;
			let vTy = inst.GetOperand(0).mType;
			let fixedTy = IRType.Vector(scalarTy, vTy.ElementCount);
			let op0 = EvaluateInDifferentTypeImpl(inst.GetOperand(0), fixedTy, isSigned, ic, processed);
			let op1 = EvaluateInDifferentTypeImpl(inst.GetOperand(1), fixedTy, isSigned, ic, processed);
			res = ShuffleVectorInst.Create(op0, op1, ((ShuffleVectorInst)inst).mMask);
		default:
			// TODO: Can handle more cases here.
			Runtime.FatalError("Unreachable!");
		}

		res.TakeName(inst);
		let result = ic.InsertNewInstWith(res, inst);
		// There is no need in keeping track of the old value/new value relationship
		// when we have only one user, we came have here from that user and no-one
		// else cares.
		if (!v.HasOneUse)
			processed[v] = result;

		return result;
	}

	/// Helper class for evaluating whether a value can be computed in a different
	/// type without changing its value. Used by cast simplification transforms.
	class TypeEvaluationHelper
	{
		/// Check if we traversed all the users of the multi-use values we've seen.
		public bool AllPendingVisited()
		{
			return AllOf(mPending, scope (v) => mVisited.ContainsKey(v));
		}

		/// A generic wrapper for canEvaluate* recursions to inject visitation
		/// tracking and enforce correct multi-use value evaluations.
		public bool CanEvaluate(Value v, IRType ty, delegate bool(Value a0, IRType a1) pred)
		{
			if (TypeEvaluationHelper.CanAlwaysEvaluateInType(v, ty))
				return true;

			let inst = v as Instruction;

			if (inst == null)
				return false;

			// We insert false by default to return false when we encounter user loops.
			let inserted = mVisited.TryAdd(v, ?, let known);

			// There are three possible cases for us having information on this value
			// in the Visited map:
			//   1. We properly checked it and concluded that we can evaluate it (true)
			//   2. We properly checked it and concluded that we can't (false)
			//   3. We started to check it, but during the recursive traversal we came
			//      back to it.
			//
			// For cases 1 and 2, we can safely return the stored result. For case 3, we
			// can potentially have a situation where we can evaluate recursive user
			// chains, but that can be quite tricky to do properly and isntead, we
			// return false.
			//
			// In any case, we should return whatever was there in the map to begin
			// with.
			if (!inserted)
				return *known;
			*known = false;

			// We can easily make a decision about single-user values whether they can
			// be evaluated in a different type or not, we came from that user. This is
			// not as simple for multi-user values.
			//
			// In general, we have the following case (inverted control-flow, users are
			// at the top):
			//
			// Cast %A
			//  ____|
			// /
			// %A = Use %B, %C
			//  ________|   |
			// /            |
			// %B = Use %D  |
			//  ________|   |
			// /            |
			// %D = Use %C  |
			//  ________|___|
			// /
			// %C = ...
			//
			// In this case, when we check %A, %B and %D, we are confident that we can
			// make the decision here and now, since we came from their only users.
			//
			// For %C, it is harder. We come there twice, and when we come the first
			// time, it's hard to tell if we will visit the second user (technically
			// it's not hard, but we might need a lot of repetitive checks with non-zero
			// cost).
			//
			// In the case above, we are allowed to evaluate %C in different type
			// because all of it users were part of the traversal.
			//
			// In the following case, however, we can't make this conclusion:
			//
			// Cast %A
			//  ____|
			// /
			// %A = Use %B, %C
			//  ________|   |
			// /            |
			// %B = Use %D  |
			//  ________|   |
			// /            |
			// %D = Use %C  |
			//          |   |
			// foo(%C)  |   |    <- never traversing foo(%C)
			//  ________|___|
			// /
			// %C = ...
			//
			// In this case, we still can evaluate %C in a different type, but we'd need
			// to create a copy of the original %C to be used in foo(%C). Such
			// duplication might be not profitable.
			//
			// For this reason, we collect all users of the mult-user values and mark
			// them as "pending" and defer this decision to the very end. When we are
			// done and and ready to have a positive verdict, we should double-check all
			// of the pending users and ensure that we visited them. allPendingVisited
			// predicate checks exactly that.
			if (!inst.HasOneUse)
			{
				for (let user in inst.Users)
					mPending.Add(user);
			}

			bool result = pred(v, ty);
			// We have to set result this way and not via It because Pred is recursive
			// and it is very likely that we grew Visited and invalidated It.
			mVisited[v] = result;
			return result;
		}
		/// A bookkeeping map to memorize an already made decision for a traversed
		/// value.
		Dictionary<Value, bool> mVisited = new .() ~ delete _;
		/// A list of pending values to check in the end.
		List<Value> mPending = new .() ~ delete _;

		// anonymous namespace
		/// Constants and extensions/truncates from the destination type are always
		/// free to be evaluated in that type. This is a helper for canEvaluate*.
		public static bool CanAlwaysEvaluateInType(Value v, IRType ty)
		{
			if (v is Constant)
				return Match(v, m_ImmConstant());

			Value x = null;
			if ((Match(v, m_ZExtOrSExt(m_Value(ref x))) || Match(v, m_Trunc(m_Value(ref x)))) && (x.mType == ty))
				return true;

			return false;
		}

		/// Filter out values that we can not evaluate in the destination type for free.
		/// This is a helper for canEvaluate*.
		public bool CanNotEvaluateInType(Value v, IRType ty)
		{
			if (!(v is Instruction))
				return true;
			// We don't extend or shrink something that has multiple uses --  doing so
			// would require duplicating the instruction which isn't profitable.
			if (!v.HasOneUse)
				return true;

			return false;
		}

		/// Return true if we can evaluate the specified expression tree as type Ty
		/// instead of its larger type, and arrive with the same value.
		/// This is used by code that tries to eliminate truncates.
		///
		/// Ty will always be a type smaller than V.  We should return true if trunc(V)
		/// can be computed by computing V in the smaller type.  If V is an instruction,
		/// then trunc(inst(x,y)) can be computed as inst(trunc(x),trunc(y)), which only
		/// makes sense if x and y can be efficiently truncated.
		///
		/// This function works on both vectors and scalars.
		///
		public static bool CanEvaluateTruncated(Value v, IRType ty, InstCombiner ic, Instruction cxtI)
		{
			let tyh = scope TypeEvaluationHelper();
			return tyh.CanEvaluateTruncatedImpl(v, ty, ic, cxtI) && tyh.AllPendingVisited();
			// We need to check whether we visited all users of multi-user values,
			// and we have to do it at the very end, outside of the recursion.
		}

		public bool CanEvaluateTruncatedImpl(Value v, IRType ty, InstCombiner ic, Instruction cxtI)
		{
			return CanEvaluate(v, ty, scope (v, ty) => CanEvaluateTruncatedPred(v, ty, ic, cxtI));
		}

		public bool CanEvaluateTruncatedPred(Value v, IRType ty, InstCombiner ic, Instruction cxtI)
		{
			let inst = (Instruction)v;
			let origTy = v.mType;
			switch (inst.mOpcode)
			{
			case .Add, .Sub, .Mul, .And, .Or, .Xor:
				// These operators can all arbitrarily be extended or truncated.
				return CanEvaluateTruncatedImpl(inst.GetOperand(0), ty, ic, cxtI) && CanEvaluateTruncatedImpl(inst.GetOperand(1), ty, ic, cxtI);
			case .UDiv, .URem:
				// UDiv and URem can be truncated if all the truncated bits are zero.
				int origBitWidth = origTy.ScalarSizeInBits;
				int bitWidth = ty.ScalarSizeInBits;
				let mask = APInt.BitsSet(origBitWidth, bitWidth, origBitWidth);
				// Do not preserve the original context instruction. Simplifying div/rem
				// based on later context may introduce a trap.
				if (ic.MaskedValueIsZero(inst.GetOperand(0), mask, inst) && ic.MaskedValueIsZero(inst.GetOperand(1), mask, inst))
					return CanEvaluateTruncatedImpl(inst.GetOperand(0), ty, ic, cxtI) && CanEvaluateTruncatedImpl(inst.GetOperand(1), ty, ic, cxtI);
			case .Shl:
				// If we are truncating the result of this SHL, and if it's a shift of an
				// inrange amount, we can always perform a SHL in a smaller type.
				int bitWidth = ty.ScalarSizeInBits;
				let amtKnownBits = ValueTracking.ComputeKnownBits(inst.GetOperand(1), ic.DataLayout);
				if (amtKnownBits.MaxValue.ULt((uint64)bitWidth))
					return CanEvaluateTruncatedImpl(inst.GetOperand(0), ty, ic, cxtI) && CanEvaluateTruncatedImpl(inst.GetOperand(1), ty, ic, cxtI);
			case .LShr:
				// If this is a truncate of a logical shr, we can truncate it to a smaller
				// lshr iff we know that the bits we would otherwise be shifting in are
				// already zeros.
				// TODO: It is enough to check that the bits we would be shifting in are
				//       zero - use AmtKnownBits.getMaxValue().
				int origBitWidth = origTy.ScalarSizeInBits;
				int bitWidth = ty.ScalarSizeInBits;
				let amtKnownBits = ic.ComputeKnownBits(inst.GetOperand(1), cxtI);
				let maxShiftAmt = amtKnownBits.MaxValue;
				let shiftedBits = APInt.BitsSet(origBitWidth, bitWidth, origBitWidth);
				if (maxShiftAmt.ULt((uint64)bitWidth))
				{
					// If the only user is a trunc then we can narrow the shift if any new
					// MSBs are not going to be used.
					if (let trunc = AsTruncInst(v.UserBack))
					{
						int demandedBits = trunc.mType.ScalarSizeInBits;
						if ((maxShiftAmt + APInt(maxShiftAmt.Width, (uint64)demandedBits)).ULe((uint64)bitWidth))
							return CanEvaluateTruncatedImpl(inst.GetOperand(0), ty, ic, cxtI) &&
								CanEvaluateTruncatedImpl(inst.GetOperand(1), ty, ic, cxtI);
					}
					if (ic.MaskedValueIsZero(inst.GetOperand(0), shiftedBits, cxtI))
						return CanEvaluateTruncatedImpl(inst.GetOperand(0), ty, ic, cxtI) && CanEvaluateTruncatedImpl(inst.GetOperand(1), ty, ic, cxtI);
				}
			case .AShr:
				// If this is a truncate of an arithmetic shr, we can truncate it to a
				// smaller ashr iff we know that all the bits from the sign bit of the
				// original type and the sign bit of the truncate type are similar.
				// TODO: It is enough to check that the bits we would be shifting in are
				//       similar to sign bit of the truncate type.
				int origBitWidth = origTy.ScalarSizeInBits;
				int bitWidth = ty.ScalarSizeInBits;
				let amtKnownBits = ValueTracking.ComputeKnownBits(inst.GetOperand(1), ic.DataLayout);
				int shiftedBits = origBitWidth - bitWidth;
				if (amtKnownBits.MaxValue.ULt((uint64)bitWidth) && (shiftedBits < ic.ComputeNumSignBits(inst.GetOperand(0), cxtI)))
					return CanEvaluateTruncatedImpl(inst.GetOperand(0), ty, ic, cxtI) && CanEvaluateTruncatedImpl(inst.GetOperand(1), ty, ic, cxtI);
			case .Trunc:
				// trunc(trunc(x)) -> trunc(x)
				return true;
			case .ZExt, .SExt:
				// trunc(ext(x)) -> ext(x) if the source type is smaller than the new dest
				// trunc(ext(x)) -> trunc(x) if the source type is larger than the new dest
				return true;
			case .Select:
				let si = inst;
				return CanEvaluateTruncatedImpl(si.GetOperand(1), ty, ic, cxtI) && CanEvaluateTruncatedImpl(si.GetOperand(2), ty, ic, cxtI);
			case .PHI:
				// We can change a phi if we can change all operands.  Note that we never
				// get into trouble with cyclic PHIs here because canEvaluate handles use
				// chain loops.
				let pn = (PHINode)inst;
				return AllOf(pn.IncomingValues, scope (incValue) => CanEvaluateTruncatedImpl(incValue, ty, ic, cxtI));
			case .FPToUI, .FPToSI:
				// If the integer type can hold the max FP value, it is safe to cast
				// directly to that type. Otherwise, we may create poison via overflow
				// that did not exist in the original code.
				let inputTy = inst.GetOperand(0).mType.ScalarType;
				let semantics = inputTy.FloatKind;
				int minBitWidth = semantics.MaxExponent + ((inst.mOpcode == .FPToSI) ? 2 : 1);
				return ty.ScalarSizeInBits >= minBitWidth;
			case .ShuffleVector:
				return CanEvaluateTruncatedImpl(inst.GetOperand(0), ty, ic, cxtI) && CanEvaluateTruncatedImpl(inst.GetOperand(1), ty, ic, cxtI);
			default:
				break;
			// TODO: Can handle more cases here.
			}

			return false;
		}

		/// Determine if the specified value can be computed in the specified wider type
		/// and produce the same low bits. If not, return false.
		///
		/// If this function returns true, it can also return a non-zero number of bits
		/// (in BitsToClear) which indicates that the value it computes is correct for
		/// the zero extend, but that the additional BitsToClear bits need to be zero'd
		/// out.  For example, to promote something like:
		///
		///   %B = trunc i64 %A to i32
		///   %C = lshr i32 %B, 8
		///   %E = zext i32 %C to i64
		///
		/// CanEvaluateZExtd for the 'lshr' will return true, and BitsToClear will be
		/// set to 8 to indicate that the promoted value needs to have bits 24-31
		/// cleared in addition to bits 32-63.  Since an 'and' will be generated to
		/// clear the top bits anyway, doing this has no extra cost.
		///
		/// This function works on both vectors and scalars.
		public static bool CanEvaluateZExtd(Value v, IRType ty, ref int bitsToClear, InstCombiner ic, Instruction cxtI)
		{
			let tyh = scope TypeEvaluationHelper();
			return tyh.CanEvaluateZExtdImpl(v, ty, ref bitsToClear, ic, cxtI);
		}

		public bool CanEvaluateZExtdImpl(Value v, IRType ty, ref int bitsToClear, InstCombiner ic, Instruction cxtI)
		{
			bitsToClear = 0;
			if (TypeEvaluationHelper.CanAlwaysEvaluateInType(v, ty))
				return true;
			// We stick to the one-user limit for the ZExt transform due to the fact
			// that this predicate returns two values: predicate result and BitsToClear.
			if (CanNotEvaluateInType(v, ty))
				return false;

			let inst = (Instruction)v;
			int tmp = 0;
			switch (inst.mOpcode)
			{
			case .ZExt, .SExt, .Trunc:
				// zext(zext(x)) -> zext(x).
				// zext(sext(x)) -> sext(x).
				// zext(trunc(x)) -> trunc(x) or zext(x)
				return true;
			case .And, .Or, .Xor, .Add, .Sub, .Mul:
				if (!CanEvaluateZExtdImpl(inst.GetOperand(0), ty, ref bitsToClear, ic, cxtI) ||
					!CanEvaluateZExtdImpl(inst.GetOperand(1), ty, ref tmp, ic, cxtI))
					return false;
				// These can all be promoted if neither operand has 'bits to clear'.
				if ((bitsToClear == 0) && (tmp == 0))
					return true;

				// If the operation is an AND/OR/XOR and the bits to clear are zero in the
				// other side, BitsToClear is ok.
				if ((tmp == 0) && inst.IsBitwiseLogicOp)
				{
					// We use MaskedValueIsZero here for generality, but the case we care
					// about the most is constant RHS.
					int vSize = v.mType.ScalarSizeInBits;
					if (ic.MaskedValueIsZero(inst.GetOperand(1), APInt.HighBitsSet(vSize, bitsToClear), cxtI))
					{
						// If this is an And instruction and all of the BitsToClear are
						// known to be zero we can reset BitsToClear.
						if (inst.mOpcode == .And)
							bitsToClear = 0;
						return true;
					}
				}

				// Otherwise, we don't know how to analyze this BitsToClear case yet.
				return false;
			case .Shl:
				// We can promote shl(x, cst) if we can promote x.  Since shl overwrites the
				// upper bits we can reduce BitsToClear by the shift amount.
				uint64 shiftAmt = 0;
				if (Match(inst.GetOperand(1), m_ConstantInt(ref shiftAmt)))
				{
					if (!CanEvaluateZExtdImpl(inst.GetOperand(0), ty, ref bitsToClear, ic, cxtI))
						return false;
					bitsToClear = (int)((shiftAmt < ((uint64)bitsToClear)) ? ((uint64)bitsToClear) - shiftAmt : 0);
					return true;
				}
				return false;
			case .LShr:
				// We can promote lshr(x, cst) if we can promote x.  This requires the
				// ultimate 'and' to clear out the high zero bits we're clearing out though.
				uint64 shiftAmt = 0;
				if (Match(inst.GetOperand(1), m_ConstantInt(ref shiftAmt)))
				{
					if (!CanEvaluateZExtdImpl(inst.GetOperand(0), ty, ref bitsToClear, ic, cxtI))
						return false;
					bitsToClear += (int)shiftAmt;
					if (bitsToClear > v.mType.ScalarSizeInBits)
						bitsToClear = v.mType.ScalarSizeInBits;
					return true;
				}
				// Cannot promote variable LSHR.
				return false;
			case .Select:
				if (!CanEvaluateZExtdImpl(inst.GetOperand(1), ty, ref tmp, ic, cxtI) ||
					!CanEvaluateZExtdImpl(inst.GetOperand(2), ty, ref bitsToClear, ic, cxtI) || (tmp != bitsToClear))
				{
					// TODO: If important, we could handle the case when the BitsToClear are
					// known zero in the disagreeing side.
					return false;
				}
				return true;
			case .PHI:
				// We can change a phi if we can change all operands.  Note that we never
				// get into trouble with cyclic PHIs here because we only consider
				// instructions with a single use.
				let pn = (PHINode)inst;
				if (!CanEvaluateZExtdImpl(pn.GetIncomingValue(0), ty, ref bitsToClear, ic, cxtI))
					return false;
				for (int i = 1, int e = pn.NumIncoming; i != e; i++)
				{
					if (!CanEvaluateZExtdImpl(pn.GetIncomingValue(i), ty, ref tmp, ic, cxtI) || (tmp != bitsToClear))
					{
						// TODO: If important, we could handle the case when the BitsToClear
						// are known zero in the disagreeing input.
						return false;
					}
				}
				return true;
			case .Call:
				// llvm.vscale() can always be executed in larger type, because the
				// value is automatically zero-extended.
				if (let ii = AsIntrinsicInst(inst))
				{
					if (ii.IntrinsicID == .Vscale)
						return true;
				}
				return false;
			default:
				// TODO: Can handle more cases here.
				return false;
			}
		}

		/// Return true if we can take the specified value and return it as type Ty
		/// without inserting any new casts and without changing the value of the common
		/// low bits.  This is used by code that tries to promote integer operations to
		/// a wider types will allow us to eliminate the extension.
		///
		/// This function works on both vectors and scalars.
		///
		public static bool CanEvaluateSExtd(Value v, IRType ty)
		{
			let tyh = scope TypeEvaluationHelper();
			return tyh.CanEvaluateSExtdImpl(v, ty) && tyh.AllPendingVisited();
		}

		public bool CanEvaluateSExtdImpl(Value v, IRType ty)
		{
			return CanEvaluate(v, ty, scope (v, ty) => CanEvaluateSExtdPred(v, ty));
		}

		public bool CanEvaluateSExtdPred(Value v, IRType ty)
		{
			let inst = (Instruction)v;
			switch (inst.mOpcode)
			{
			case .SExt, .ZExt, .Trunc:
				// sext(sext(x)) -> sext(x)
				// sext(zext(x)) -> zext(x)
				// sext(trunc(x)) -> trunc(x) or sext(x)
				return true;
			case .And, .Or, .Xor, .Add, .Sub, .Mul:
				// These operators can all arbitrarily be extended if their inputs can.
				return CanEvaluateSExtdImpl(inst.GetOperand(0), ty) && CanEvaluateSExtdImpl(inst.GetOperand(1), ty);
			// case Instruction::Shl:   TODO
			// case Instruction::LShr:  TODO
			case .Select:
				return CanEvaluateSExtdImpl(inst.GetOperand(1), ty) && CanEvaluateSExtdImpl(inst.GetOperand(2), ty);
			case .PHI:
				// We can change a phi if we can change all operands.  Note that we never
				// get into trouble with cyclic PHIs here because canEvaluate handles use
				// chain loops.
				let pn = (PHINode)inst;
				for (let incValue in pn.IncomingValues)
				{
					if (!CanEvaluateSExtdImpl(incValue, ty))
						return false;
				}
				return true;
			default:
				break;
			// TODO: Can handle more cases here.
			}

			return false;
		}
	}

	/// Given a vector that is bitcast to an integer, optionally logically
	/// right-shifted, and truncated, convert it to an extractelement.
	/// Example (big endian):
	///   trunc (lshr (bitcast <4 x i32> %X to i128), 32) to i32
	///   --->
	///   extractelement <4 x i32> %X, 1
	static Instruction FoldVecTruncToExtElt(Instruction trunc, InstCombiner ic)
	{
		let truncOp = trunc.GetOperand(0);
		let destType = trunc.mType;
		if (!truncOp.HasOneUse || !destType.IsInteger)
			return null;

		Value vecInput = null;
		ConstantInt shiftVal = null;
		if ((!Match(truncOp, m_CombineOr(m_BitCast(m_Value(ref vecInput)),
			m_LShr(m_BitCast(m_Value(ref vecInput)), m_ConstantInt(ref shiftVal))))) || !vecInput.mType.IsVector)
			return null;

		var vecType = vecInput.mType;
		int vecWidth = (int)((uint64)vecType.PrimitiveSizeInBits);
		int destWidth = (int)((uint64)destType.PrimitiveSizeInBits);
		int shiftAmount = (int)((shiftVal != null) ? shiftVal.ZExtValue : 0);

		if (((vecWidth % destWidth) != 0) || ((shiftAmount % destWidth) != 0))
			return null;

		// If the element type of the vector doesn't match the result type,
		// bitcast it to a vector type that we can extract from.
		int numVecElts = vecWidth / destWidth;
		if (vecType.ElementType != destType)
		{
			vecType = destType.mContext.GetVector(destType, (uint64)(numVecElts));
			vecInput = ic.mBuilder.CreateBitCast(vecInput, vecType, "bc");
		}

		int elt = shiftAmount / destWidth;
		if (ic.DataLayout.mBigEndian)
			elt = (numVecElts - 1) - elt;

		return Instruction.CreateExtractElement(vecInput, ic.mBuilder.GetInt32((uint64)elt));
	}

	/// Whenever an element is extracted from a vector, optionally shifted down, and
	/// then truncated, canonicalize by converting it to a bitcast followed by an
	/// extractelement.
	///
	/// Examples (little endian):
	///   trunc (extractelement <4 x i64> %X, 0) to i32
	///   --->
	///   extractelement <8 x i32> (bitcast <4 x i64> %X to <8 x i32>), i32 0
	///
	///   trunc (lshr (extractelement <4 x i32> %X, 0), 8) to i8
	///   --->
	///   extractelement <16 x i8> (bitcast <4 x i32> %X to <16 x i8>), i32 1
	static Instruction FoldVecExtTruncToExtElt(Instruction trunc, InstCombiner ic)
	{
		let src = trunc.GetOperand(0);
		let srcType = src.mType;
		let dstType = trunc.mType;

		// Only attempt this if we have simple aliasing of the vector elements.
		// A badly fit destination size would result in an invalid cast.
		int srcBits = srcType.ScalarSizeInBits;
		int dstBits = dstType.ScalarSizeInBits;
		int truncRatio = srcBits / dstBits;
		if ((srcBits % dstBits) != 0)
			return null;

		Value vecOp = null;
		ConstantInt cst = null;
		APInt shiftAmount = default;
		if ((!Match(src, m_OneUse(m_ExtractElt(m_Value(ref vecOp), m_ConstantInt(ref cst))))) &&
			(!Match(src, m_OneUse(m_LShr(m_ExtractElt(m_Value(ref vecOp), m_ConstantInt(ref cst)), m_APInt(ref shiftAmount))))))
			return null;

		let vecOpTy = vecOp.mType;
		let vecElts = vecOpTy.ElementCount;

		uint64 bitCastNumElts = (uint64)(vecElts * truncRatio);
		uint64 vecOpIdx = cst.ZExtValue;
		uint64 newIdx = ic.DataLayout.mBigEndian ? ((vecOpIdx + 1) * ((uint64)truncRatio)) - 1 : vecOpIdx * ((uint64)truncRatio);

		// Adjust index by the whole number of truncated elements.
		if (!shiftAmount.IsNone)
		{
			// Check shift amount is in range and shifts a whole number of truncated
			// elements.
			if (shiftAmount.UGe((uint64)srcBits) || (shiftAmount.URem((uint64)dstBits) != 0))
				return null;

			uint64 idxOfs = shiftAmount.ZExtValue / (uint64)dstBits;
			newIdx = ic.DataLayout.mBigEndian ? newIdx - idxOfs : newIdx + idxOfs;
		}

		let bitCastTo = IRType.Vector(dstType, bitCastNumElts, vecElts.IsScalable);
		let bitCast = ic.mBuilder.CreateBitCast(vecOp, bitCastTo);
		return Instruction.CreateExtractElement(bitCast, ic.mBuilder.GetInt32(newIdx));
	}

	/// Try to narrow the width of a splat shuffle. This could be generalized to any
	/// shuffle with a constant operand, but we limit the transform to avoid
	/// creating a shuffle type that targets may not be able to lower effectively.
	static Instruction ShrinkSplatShuffle(Instruction trunc, FoldingBuilder builder)
	{
		let shuf = trunc.GetOperand(0) as ShuffleVectorInst;
		if ((shuf != null) && shuf.HasOneUse && Match(shuf.GetOperand(1), m_Undef()) && AllEqual(shuf.mMask) &&
			(shuf.mType.MinNumElements >= shuf.GetOperand(0).mType.MinNumElements))
		{
			// trunc (shuf X, Undef, SplatMask) --> shuf (trunc X), Poison, SplatMask
			// trunc (shuf X, Poison, SplatMask) --> shuf (trunc X), Poison, SplatMask
			let newTruncTy = shuf.GetOperand(0).mType.WithNewType(trunc.mType.ScalarType);
			let narrowOp = builder.CreateTrunc(shuf.GetOperand(0), newTruncTy);
			return ShuffleVectorInst.Create(narrowOp, shuf.mMask);
		}

		return null;
	}

	/// Try to narrow the width of an insert element. This could be generalized for
	/// any vector constant, but we limit the transform to insertion into undef to
	/// avoid potential backend problems from unsupported insertion widths. This
	/// could also be extended to handle the case of inserting a scalar constant
	/// into a vector variable.
	static Instruction ShrinkInsertElt(Instruction trunc, FoldingBuilder builder)
	{
		Opcode opcode = trunc.mOpcode;

		let insElt = AsInsertElementInst(trunc.GetOperand(0));
		if ((insElt == null) || !insElt.HasOneUse)
			return null;

		let destTy = trunc.mType;
		let destScalarTy = destTy.ScalarType;
		let vecOp = insElt.GetOperand(0);
		let scalarOp = insElt.GetOperand(1);
		let index = insElt.GetOperand(2);

		if (Match(vecOp, m_Undef()))
		{
			// trunc   (inselt undef, X, Index) --> inselt undef,   (trunc X), Index
			// fptrunc (inselt undef, X, Index) --> inselt undef, (fptrunc X), Index
			let narrowUndef = UndefValue.Get(destTy);
			let narrowOp = builder.CreateCast(opcode, scalarOp, destScalarTy);
			return Instruction.CreateInsertElement(narrowUndef, narrowOp, index);
		}

		return null;
	}

	/// Return a Constant* for the specified floating-point constant if it fits
	/// in the specified FP type without changing its value.
	static bool FitsInFPType(APFloat f, FloatKind sem)
	{
		// NaNs convert back changed when payload bits get lost.
		let back = f.Convert(sem).Convert(f.mKind);
		return back.mBits == (f.IsNaN ? f.Quieted() : f).mBits;
	}

	static IRType ShrinkFPConstant(Context ctx, APFloat f, bool preferBFloat)
	{
		// See if the value can be truncated to bfloat and then reextended.
		if (preferBFloat && FitsInFPType(f, .BFloat))
			return ctx.GetSimple(.BFloat);
		// See if the value can be truncated to half and then reextended.
		if (!preferBFloat && FitsInFPType(f, .Half))
			return ctx.GetSimple(.Half);
		// See if the value can be truncated to float and then reextended.
		if (FitsInFPType(f, .Single))
			return ctx.FloatType;
		if (f.mKind == .Double)
			return null;
		// Won't shrink.
		// See if the value can be truncated to double and then reextended.
		if (FitsInFPType(f, .Double))
			return ctx.DoubleType;
		// Don't try to shrink to various long double types.
		return null;
	}

	static IRType ShrinkFPConstant(ConstantFP cfp, bool preferBFloat)
	{
		let ty = cfp.mType;
		if ((ty.ScalarType.mKind == .PPCFP128))
			return null;

		// No constant folding of this.
		var shrinkTy = ShrinkFPConstant(cfp.Context, cfp.mValue, preferBFloat);
		if (shrinkTy != null)
		{
			if (let vecTy = ty.AsVector)
				shrinkTy = IRType.Vector(shrinkTy, vecTy);
		}

		return shrinkTy;
	}

	// Determine if this is a vector of ConstantFPs and if so, return the minimal
	// type we can safely truncate all elements to.
	static IRType ShrinkFPConstantVector(Value v, bool preferBFloat)
	{
		let cv = v as Constant;
		let cvvTy = v.mType.AsFixedVector;
		if ((cv == null) || (cvvTy == null))
			return null;

		IRType minType = null;

		int numElts = (int)cvvTy.NumElements;

		// For fixed-width vectors we find the minimal type by looking
		// through the constant values of the vector.
		for (int i = 0; i != numElts; i++)
		{
			if (cv.GetAggregateElement(i) is UndefValue)
				continue;

			let cfp = cv.GetAggregateElement(i) as ConstantFP;
			if (cfp == null)
				return null;

			let t = ShrinkFPConstant(cfp, preferBFloat);
			if (t == null)
				return null;

			// If we haven't found a type yet or this type has a larger mantissa than
			// our previous type, this is our new minimal type.
			if ((minType == null) || (t.FPMantissaWidth > minType.FPMantissaWidth))
				minType = t;
		}

		// Make a vector type from the minimal type.
		return (minType != null) ? minType.mContext.GetVector(minType, (uint64)(numElts)) : null;
	}

	/// Find the minimum FP type we can safely truncate to.
	static IRType GetMinimumFPType(Value v, bool preferBFloat)
	{
		if (let fpExt = AsFPExtInst(v))
			return fpExt.GetOperand(0).mType;

		// If this value is a constant, return the constant in the smallest FP type
		// that can accurately represent it.  This allows us to turn
		// (float)((double)X+2.0) into x+2.0f.
		if (let cfp = v as ConstantFP)
		{
			if (let t = ShrinkFPConstant(cfp, preferBFloat))
				return t;
		}

		// Try to shrink scalable and fixed splat vectors.
		if (let fpc = v as Constant)
		{
			if (let vTy = v.mType.AsVector)
			{
				if (let splat = fpc.GetSplatValue() as ConstantFP)
				{
					if (let t = ShrinkFPConstant(splat, preferBFloat))
						return IRType.Vector(t, vTy);
				}
			}
		}

		// Try to shrink a vector of FP constants. This returns nullptr on scalable
		// vectors
		if (let t = ShrinkFPConstantVector(v, preferBFloat))
			return t;

		return v.mType;
	}

	/// Return true if the cast from integer to FP can be proven to be exact for all
	/// possible inputs (the conversion does not lose any precision).
	static bool IsKnownExactCastIntToFP(Instruction inst, InstCombiner ic)
	{
		Opcode opcode = inst.mOpcode;
		let src = inst.GetOperand(0);
		let srcTy = src.mType;
		let fpTy = inst.mType;
		bool isSigned = opcode == .SIToFP;
		int srcSize = ((int)srcTy.ScalarSizeInBits) - (isSigned ? 1 : 0);

		// Easy case - if the source integer type has less bits than the FP mantissa,
		// then the cast must be exact.
		int destNumSigBits = fpTy.FPMantissaWidth;
		if (srcSize <= destNumSigBits)
			return true;

		// Cast from FP to integer and back to FP is independent of the intermediate
		// integer width because of poison on overflow.
		Value f = null;
		if (Match(src, m_FPToSI(m_Value(ref f))) || Match(src, m_FPToUI(m_Value(ref f))))
		{
			// If this is uitofp (fptosi F), the source needs an extra bit to avoid
			// potential rounding of negative FP input values.
			int srcNumSigBits = f.mType.FPMantissaWidth;
			if (!isSigned && Match(src, m_FPToSI(m_Value())))
				srcNumSigBits++;

			// [su]itofp (fpto[su]i F) --> exact if the source type has less or equal
			// significant bits than the destination (and make sure neither type is
			// weird -- ppc_fp128).
			if ((srcNumSigBits > 0) && (destNumSigBits > 0) && (srcNumSigBits <= destNumSigBits))
				return true;
		}

		// TODO:
		// Try harder to find if the source integer type has less significant bits.
		// For example, compute number of sign bits.
		let srcKnown = ic.ComputeKnownBits(src, inst);
		int sigBits = (((int)srcTy.ScalarSizeInBits) - srcKnown.CountMinLeadingZeros) - srcKnown.CountMinTrailingZeros;
		if (sigBits <= destNumSigBits)
			return true;

		return false;
	}

	static Instruction FoldFPtoI(Instruction fi, InstCombiner ic)
	{
		// fpto{u/s}i non-norm --> 0
		FPClassTest mask = (fi.mOpcode == .FPToUI) ? FPClassTest.PosNormal : FPClassTest.Normal;
		let fpClass = ValueTracking.ComputeKnownFPClass(fi.GetOperand(0), mask, ic.SimplifyQuery.GetWithInstruction(fi));
		if (fpClass.IsKnownNever(mask))
			return ic.ReplaceInstUsesWith(fi, Constant.NullValue(fi.mType));

		return null;
	}

	/// This input value (which is known to have vector type) is being zero extended
	/// or truncated to the specified vector type. Since the zext/trunc is done
	/// using an integer type, we have a (bitcast(cast(bitcast))) pattern,
	/// endianness will impact which end of the vector that is extended or
	/// truncated.
	///
	/// A vector is always stored with index 0 at the lowest address, which
	/// corresponds to the most significant bits for a big endian stored integer and
	/// the least significant bits for little endian. A trunc/zext of an integer
	/// impacts the big end of the integer. Thus, we need to add/remove elements at
	/// the front of the vector for big endian targets, and the back of the vector
	/// for little endian targets.
	///
	/// Try to replace it with a shuffle (and vector/vector bitcast) if possible.
	///
	/// The source and destination vector types may have different element types.
	static Instruction OptimizeVectorResizeWithIntegerBitCasts(Value inVal, IRType destTy, InstCombiner ic)
	{
		var inVal;
		// We can only do this optimization if the output is a multiple of the input
		// element size, or the input is a multiple of the output element size.
		// Convert the input type to have the same element type as the output.
		var srcTy = inVal.mType;

		if (srcTy.ElementType != destTy.ElementType)
		{
			// The input types don't need to be identical, but for now they must be the
			// same size.  There is no specific reason we couldn't handle things like
			// <4 x i16> -> <4 x i32> by bitcasting to <2 x i32> but haven't gotten
			// there yet.
			if (((uint64)srcTy.ElementType.PrimitiveSizeInBits) != ((uint64)destTy.ElementType.PrimitiveSizeInBits))
				return null;

			srcTy = destTy.ElementType.mContext.GetVector(destTy.ElementType, (uint64)((int)srcTy.NumElements));
			inVal = ic.mBuilder.CreateBitCast(inVal, srcTy);
		}

		bool isBigEndian = ic.DataLayout.mBigEndian;
		int srcElts = (int)srcTy.NumElements;
		int destElts = (int)destTy.NumElements;

		// Now that the element types match, get the shuffle mask and RHS of the
		// shuffle to use, which depends on whether we're increasing or decreasing the
		// size of the input.
		let shuffleMaskStorage = scope List<int32>();
		for (int i < srcElts)
			shuffleMaskStorage.Add((int32)i);
		Span<int32> shuffleMask = default;
		Value v2 = null;

		if (srcElts > destElts)
		{
			// If we're shrinking the number of elements (rewriting an integer
			// truncate), just shuffle in the elements corresponding to the least
			// significant bits from the input and use poison as the second shuffle
			// input.
			v2 = PoisonValue.Get(srcTy);
			// Make sure the shuffle mask selects the "least significant bits" by
			// keeping elements from back of the src vector for big endian, and from the
			// front for little endian.
			shuffleMask = shuffleMaskStorage;
			if (isBigEndian)
				shuffleMask = shuffleMask.Slice(srcElts - destElts);
			else
				shuffleMask = shuffleMask.Slice(0, destElts);
		}
		else
		{
			// If we're increasing the number of elements (rewriting an integer zext),
			// shuffle in all of the elements from InVal. Fill the rest of the result
			// elements with zeros from a constant zero.
			v2 = Constant.NullValue(srcTy);
			// Use first elt from V2 when indicating zero in the shuffle mask.
			int nullElt = srcElts;
			// Extend with null values in the "most significant bits" by adding elements
			// in front of the src vector for big endian, and at the back for little
			// endian.
			int deltaElts = destElts - srcElts;
			if (isBigEndian)
				{
				for (int i < deltaElts)
					shuffleMaskStorage.Insert(0, (int32)nullElt);
			}
			else
				shuffleMaskStorage.AddRepeated(deltaElts, (int32)nullElt);
			shuffleMask = shuffleMaskStorage;
		}

		return ShuffleVectorInst.Create(inVal, v2, shuffleMask);
	}

	static bool IsMultipleOfTypeSize(int value_, IRType ty)
	{
		return (value_ % ty.PrimitiveSizeInBits) == 0;
	}

	static int GetTypeSizeIndex(int value_, IRType ty)
	{
		return value_ / ty.PrimitiveSizeInBits;
	}

	/// V is a value which is inserted into a vector of VecEltTy.
	/// Look through the value to see if we can decompose it into
	/// insertions into the vector.  See the example in the comment for
	/// OptimizeIntegerToVectorInsertions for the pattern this handles.
	/// The type of V is always a non-zero multiple of VecEltTy's size.
	/// Shift is the number of bits between the lsb of V and the lsb of
	/// the vector.
	///
	/// This returns false if the pattern can't be matched or true if it can,
	/// filling in Elements with the elements found here.
	static bool CollectInsertionElements(Value v, int shift, List<Value> elements, IRType vecEltTy, bool isBigEndian)
	{
		var shift;

		// Undef values never contribute useful bits to the result.
		if (v is UndefValue)
			return true;

		// If we got down to a value of the right type, we win, try inserting into the
		// right element.
		if (v.mType == vecEltTy)
		{
			// Inserting null doesn't actually insert any elements.
			if (let c = v as Constant)
			{
				if (c.IsNullValue)
					return true;
			}

			int elementIndex = GetTypeSizeIndex(shift, vecEltTy);
			if (isBigEndian)
				elementIndex = (elements.Count - elementIndex) - 1;

			// Fail if multiple elements are inserted into this slot.
			if (elements[elementIndex] != null)
				return false;

			elements[elementIndex] = v;
			return true;
		}

		if (var c = v as Constant)
		{
			// Figure out the # elements this provides, and bitcast it or slice it up
			// as required.
			int numElts = GetTypeSizeIndex((int)((uint64)c.mType.PrimitiveSizeInBits), vecEltTy);
			// If the constant is the size of a vector element, we just need to bitcast
			// it to the right type so it gets properly inserted.
			if (numElts == 1)
				return CollectInsertionElements(ConstantExpr.BitCast(c, vecEltTy), shift, elements, vecEltTy, isBigEndian);

			// Okay, this is a constant that covers multiple elements.  Slice it up into
			// pieces and insert each element-sized piece into the vector.
			if (!c.mType.IsInteger)
				c = ConstantExpr.BitCast(c, v.Context.GetInt((int)((uint64)c.mType.PrimitiveSizeInBits)));
			int elementSize = (int)((uint64)vecEltTy.PrimitiveSizeInBits);
			let elementIntTy = c.Context.GetInt(elementSize);

			for (int i = 0; i != numElts; i++)
			{
				int shiftI = i * elementSize;
				var piece = ConstantFold.FoldBinary(.LShr, c, ConstantInt.Get(c.mType, (uint64)shiftI));
				if (piece == null)
					return false;

				piece = ConstantExpr.Trunc(piece, elementIntTy);
				if (!CollectInsertionElements(piece, shiftI + shift, elements, vecEltTy, isBigEndian))
					return false;
			}
			return true;
		}

		if (!v.HasOneUse)
			return false;

		let inst = v as Instruction;
		if (inst == null)
			return false;
		switch (inst.mOpcode)
		{
		// Unhandled case.
		case .BitCast:
			if (inst.GetOperand(0).mType.IsVector)
				return false;
			return CollectInsertionElements(inst.GetOperand(0), shift, elements, vecEltTy, isBigEndian);
		case .ZExt:
			if (!IsMultipleOfTypeSize((int)((uint64)inst.GetOperand(0).mType.PrimitiveSizeInBits), vecEltTy))
				return false;
			return CollectInsertionElements(inst.GetOperand(0), shift, elements, vecEltTy, isBigEndian);
		case .Or:
			return CollectInsertionElements(inst.GetOperand(0), shift, elements, vecEltTy, isBigEndian) &&
				CollectInsertionElements(inst.GetOperand(1), shift, elements, vecEltTy, isBigEndian);
		case .Shl:
			// Must be shifting by a constant that is a multiple of the element size.
			let ci = inst.GetOperand(1) as ConstantInt;
			if (ci == null)
				return false;
			shift += (int)ci.ZExtValue;
			if (!IsMultipleOfTypeSize(shift, vecEltTy))
				return false;
			return CollectInsertionElements(inst.GetOperand(0), shift, elements, vecEltTy, isBigEndian);
		default:
			return false;
		}
	}

	/// If the input is an 'or' instruction, we may be doing shifts and ors to
	/// assemble the elements of the vector manually.
	/// Try to rip the code out and replace it with insertelements.  This is to
	/// optimize code like this:
	///
	///    %tmp37 = bitcast float %inc to i32
	///    %tmp38 = zext i32 %tmp37 to i64
	///    %tmp31 = bitcast float %inc5 to i32
	///    %tmp32 = zext i32 %tmp31 to i64
	///    %tmp33 = shl i64 %tmp32, 32
	///    %ins35 = or i64 %tmp33, %tmp38
	///    %tmp43 = bitcast i64 %ins35 to <2 x float>
	///
	/// Into two insertelements that do "buildvector{%inc, %inc5}".
	static Value OptimizeIntegerToVectorInsertions(Instruction ci, InstCombiner ic)
	{
		let destVecTy = ci.mType;
		let intInput = ci.GetOperand(0);

		// if the int input is just an undef value do not try to optimize to vector
		// insertions as it will prevent undef propagation
		if (intInput is UndefValue)
			return null;

		let elements = scope List<Value>()..AddRepeated((int)destVecTy.NumElements, default);
		if (!CollectInsertionElements(intInput, 0, elements, destVecTy.ElementType, ic.DataLayout.mBigEndian))
			return null;

		// If we succeeded, we know that all of the element are specified by Elements
		// or are zero if Elements has a null entry.  Recast this as a set of
		// insertions.
		Value result = Constant.NullValue(ci.mType);
		for (int i = 0, int e = elements.Count; i != e; i++)
		{
			if (elements[i] == null)
				continue;

			// Unset element.
			result = ic.mBuilder.CreateInsertElement(result, elements[i], ic.mBuilder.GetInt32((uint64)i));
		}

		return result;
	}

	/// Canonicalize scalar bitcasts of extracted elements into a bitcast of the
	/// vector followed by extract element. The backend tends to handle bitcasts of
	/// vectors better than bitcasts of scalars because vector registers are
	/// usually not type-specific like scalar integer or scalar floating-point.
	static Instruction CanonicalizeBitCastExtElt(Instruction bitCast, InstCombiner ic)
	{
		Value vecOp = null;
		Value index = null;
		if (!Match(bitCast.GetOperand(0), m_OneUse(m_ExtractElt(m_Value(ref vecOp), m_Value(ref index)))))
			return null;

		// The bitcast must be to a vectorizable type, otherwise we can't make a new
		// type to extract from.
		let destType = bitCast.mType;
		let vecType = vecOp.mType;
		if (destType.IsValidVectorElement)
		{
			let newVecType = IRType.Vector(destType, vecType);
			let newBC = ic.mBuilder.CreateBitCast(vecOp, newVecType, "bc");
			return Instruction.CreateExtractElement(newBC, index);
		}

		// Only solve DestType is vector to avoid inverse transform in visitBitCast.
		// bitcast (extractelement <1 x elt>, dest) -> bitcast(<1 x elt>, dest)
		let fixedVType = vecType.AsFixedVector;
		if (destType.IsVector && (fixedVType != null) && (((int)fixedVType.NumElements) == 1))
			return Instruction.CreateCast(.BitCast, vecOp, destType);

		return null;
	}

	/// Change the type of a bitwise logic operation if we can eliminate a bitcast.
	static Instruction FoldBitCastBitwiseLogic(Instruction bitCast, FoldingBuilder builder)
	{
		let destTy = bitCast.mType;
		Instruction bo = null;

		if ((!Match(bitCast.GetOperand(0), m_OneUse(m_BinOp(ref bo)))) || !bo.IsBitwiseLogicOp)
			return null;

		// FIXME: This transform is restricted to vector types to avoid backend
		// problems caused by creating potentially illegal operations. If a fix-up is
		// added to handle that situation, we can remove this check.
		if (!destTy.IsVector || !bo.mType.IsVector)
			return null;

		if (destTy.IsFPOrFPVector)
		{
			Value x = null;
			Value y = null;
			// bitcast(logic(bitcast(X), bitcast(Y))) -> bitcast'(logic(bitcast'(X), Y))
			if (Match(bo.GetOperand(0), m_OneUse(m_BitCast(m_Value(ref x)))) && Match(bo.GetOperand(1), m_OneUse(m_BitCast(m_Value(ref y)))))
			{
				if (x.mType.IsFPOrFPVector && y.mType.IsIntOrIntVector)
				{
					let castedOp = builder.CreateBitCast(bo.GetOperand(0), y.mType);
					let newBO = builder.CreateBinOp(bo.mOpcode, castedOp, y);
					return Instruction.CreateBitOrPointerCast(newBO, destTy);
				}
				if (x.mType.IsIntOrIntVector && y.mType.IsFPOrFPVector)
				{
					let castedOp = builder.CreateBitCast(bo.GetOperand(1), x.mType);
					let newBO = builder.CreateBinOp(bo.mOpcode, castedOp, x);
					return Instruction.CreateBitOrPointerCast(newBO, destTy);
				}
			}
			return null;
		}

		if (!destTy.IsIntOrIntVector)
			return null;

		Value x = null;
		if (Match(bo.GetOperand(0), m_OneUse(m_BitCast(m_Value(ref x)))) && (x.mType == destTy) && (!(x is Constant)))
		{
			// bitcast(logic(bitcast(X), Y)) --> logic'(X, bitcast(Y))
			let castedOp1 = builder.CreateBitCast(bo.GetOperand(1), destTy);
			return Instruction.CreateBinary(bo.mOpcode, x, castedOp1);
		}

		if (Match(bo.GetOperand(1), m_OneUse(m_BitCast(m_Value(ref x)))) && (x.mType == destTy) && (!(x is Constant)))
		{
			// bitcast(logic(Y, bitcast(X))) --> logic'(bitcast(Y), X)
			let castedOp0 = builder.CreateBitCast(bo.GetOperand(0), destTy);
			return Instruction.CreateBinary(bo.mOpcode, castedOp0, x);
		}

		// Canonicalize vector bitcasts to come before vector bitwise logic with a
		// constant. This eases recognition of special constants for later ops.
		// Example:
		// icmp u/s (a ^ signmask), (b ^ signmask) --> icmp s/u a, b
		Constant c = null;
		if (Match(bo.GetOperand(1), m_Constant(ref c)))
		{
			// bitcast (logic X, C) --> logic (bitcast X, C')
			let castedOp0 = builder.CreateBitCast(bo.GetOperand(0), destTy);
			let castedC = builder.CreateBitCast(c, destTy);
			return Instruction.CreateBinary(bo.mOpcode, castedOp0, castedC);
		}

		return null;
	}

	/// Change the type of a select if we can eliminate a bitcast.
	static Instruction FoldBitCastSelect(Instruction bitCast, FoldingBuilder builder)
	{
		Value cond = null;
		Value tVal = null;
		Value fVal = null;
		if (!Match(bitCast.GetOperand(0), m_OneUse(m_Select(m_Value(ref cond), m_Value(ref tVal), m_Value(ref fVal)))))
			return null;

		// A vector select must maintain the same number of elements in its operands.
		let condTy = cond.mType;
		let destTy = bitCast.mType;
		if (let condVTy = condTy.AsVector)
		{
			if (!destTy.IsVector || (condVTy.ElementCount != destTy.ElementCount))
				return null;
		}

		// FIXME: This transform is restricted from changing the select between
		// scalars and vectors to avoid backend problems caused by creating
		// potentially illegal operations. If a fix-up is added to handle that
		// situation, we can remove this check.
		if (destTy.IsVector != tVal.mType.IsVector)
			return null;

		let sel = (Instruction)bitCast.GetOperand(0);
		Value x = null;
		if (Match(tVal, m_OneUse(m_BitCast(m_Value(ref x)))) && (x.mType == destTy) && (!(x is Constant)))
		{
			// bitcast(select(Cond, bitcast(X), Y)) --> select'(Cond, X, bitcast(Y))
			let castedVal = builder.CreateBitCast(fVal, destTy);
			return Instruction.CreateSelect(cond, x, castedVal, "", null, sel);
		}

		if (Match(fVal, m_OneUse(m_BitCast(m_Value(ref x)))) && (x.mType == destTy) && (!(x is Constant)))
		{
			// bitcast(select(Cond, Y, bitcast(X))) --> select'(Cond, bitcast(Y), X)
			let castedVal = builder.CreateBitCast(tVal, destTy);
			return Instruction.CreateSelect(cond, castedVal, x, "", null, sel);
		}

		return null;
	}

	/// Check if all users of CI are StoreInsts.
	static bool HasStoreUsersOnly(Instruction ci)
	{
		for (let u in ci.Users)
		{
			if (!IsStoreInst(u))
				return false;
		}
		return true;
	}

	/// Fold (bitcast (or (and (bitcast X to int), signmask), nneg Y) to fp) to
	/// copysign((bitcast Y to fp), X)
	static Value FoldCopySignIdioms(Instruction ci, FoldingBuilder builder, SimplifyQuery sq)
	{
		Value x = null;
		Value y = null;
		let fTy = ci.mType;
		if (!fTy.IsFPOrFPVector)
			return null;
		if (!Match(ci, m_ElementWiseBitCast(m_c_Or(m_And(m_ElementWiseBitCast(m_Value(ref x)), m_SignMask()), m_Value(ref y)))))
			return null;
		if (x.mType != fTy)
			return null;
		if (!IsKnownNonNegative(y, sq))
			return null;

		return builder.CreateCopySign(builder.CreateBitCast(y, fTy), x);
	}

	/// Given an expression that CanEvaluateTruncated or CanEvaluateSExtd returns
	/// true for, actually insert the code to evaluate the expression.
	public Value EvaluateInDifferentType(Value v, IRType ty, bool isSigned)
	{
		let processed = scope Dictionary<Value, Value>();
		return EvaluateInDifferentTypeImpl(v, ty, isSigned, this, processed);
	}

	/// Determine if a pair of casts can be replaced by a single cast.
	///
	/// \param CI1 The first of a pair of casts.
	/// \param CI2 The second of a pair of casts.
	///
	/// \return 0 if the cast pair cannot be eliminated, otherwise returns an
	/// Instruction::CastOps value for a cast that can replace the pair, casting
	/// CI1->getSrcTy() to CI2->getDstTy().
	///
	/// \see CastInst::isEliminableCastPair
	public Opcode? IsEliminableCastPair(Instruction ci1, Instruction ci2)
	{
		let srcTy = ci1.GetOperand(0).mType;
		let midTy = ci1.mType;
		let dstTy = ci2.mType;

		Opcode firstOp = ci1.mOpcode;
		Opcode secondOp = ci2.mOpcode;
		let srcIntPtrTy = srcTy.IsPtrOrPtrVector ? mLayout.GetIntPtrType(srcTy) : null;
		let dstIntPtrTy = dstTy.IsPtrOrPtrVector ? mLayout.GetIntPtrType(dstTy) : null;
		Opcode? res = Instruction.IsEliminableCastPair(firstOp, secondOp, srcTy, midTy, dstTy, mLayout);

		// We don't want to form an inttoptr or ptrtoint that converts to an integer
		// type that differs from the pointer size.
		if (((res == .IntToPtr) && (srcTy != dstIntPtrTy)) || ((res == .PtrToInt) && (dstTy != srcIntPtrTy)))
			return null;

		return res;
	}

	/// Implement the transforms common to all CastInst visitors.
	public Instruction CommonCastTransforms(Instruction ci)
	{
		let src = ci.GetOperand(0);
		let ty = ci.mType;

		if (let res = InstructionSimplify.SimplifyCastInst(ci.mOpcode, src, ty, mSQ.GetWithInstruction(ci)))
			return ReplaceInstUsesWith(ci, res);

		// Try to eliminate a cast of a cast.
		if (let cSrc = AsCastInst(src))
		{
			// A->B->C cast
			{
				let newOpc = IsEliminableCastPair(cSrc, ci);
				if (newOpc.HasValue)
				{
					// The first cast (CSrc) is eliminable so we need to fix up or replace
					// the second cast (CI). CSrc will then have a good chance of being dead.
					let res = Instruction.CreateCast(newOpc.Value, cSrc.GetOperand(0), ty);
					// Point debug users of the dying cast to the new one.
					if (cSrc.HasOneUse)
						Local.ReplaceAllDbgUsesWith(cSrc, res, ci, mTree);
					return res;
				}
			}
		}

		if (let sel = AsSelectInst(src))
		{
			// We are casting a select. Try to fold the cast into the select if the
			// select does not have a compare instruction with matching operand types
			// or the select is likely better done in a narrow type.
			// Creating a select with operands that are different sizes than its
			// condition may inhibit other folds and lead to worse codegen.
			let cmp = sel.GetOperand(0) as CmpInst;
			if ((cmp == null) || (cmp.GetOperand(0).mType != sel.mType) ||
				((ci.mOpcode == .Trunc) && ShouldChangeType(ci.GetOperand(0).mType, ci.mType)))
			{
				// If it's a bitcast involving vectors, make sure it has the same number
				// of elements on both sides.
				if ((ci.mOpcode != .BitCast) || Match(ci, m_ElementWiseBitCast(m_Value())))
				{
					if (let nv = FoldOpIntoSelect(ci, sel))
					{
						Local.ReplaceAllDbgUsesWith(sel, nv, ci, mTree);
						return nv;
					}
				}
			}
		}

		// If we are casting a PHI, then fold the cast into the PHI.
		if (let pn = src as PHINode)
		{
			// Don't do this if it would create a PHI node with an illegal type from a
			// legal type.
			if (!src.mType.IsInteger || !ci.mType.IsInteger || ShouldChangeType(ci.GetOperand(0).mType, ci.mType))
			{
				if (let nv = FoldOpIntoPhi(ci, pn))
					return nv;
			}
		}

		// Canonicalize a unary shuffle after the cast if neither operation changes
		// the size or element size of the input vector.
		// TODO: We could allow size-changing ops if that doesn't harm codegen.
		// cast (shuffle X, Mask) --> shuffle (cast X), Mask
		Value x = null;
		Span<int32> mask = default;
		if (Match(src, m_OneUse(m_Shuffle(m_Value(ref x), m_Undef(), m_Mask(ref mask)))))
		{
			// TODO: Allow scalable vectors?
			let srcTy = x.mType.AsFixedVector;
			let destTy = ty.AsFixedVector;
			if ((srcTy != null) && (destTy != null) && (((int)srcTy.NumElements) == ((int)destTy.NumElements)) &&
				(((uint64)srcTy.PrimitiveSizeInBits) == ((uint64)destTy.PrimitiveSizeInBits)))
			{
				let castX = mBuilder.CreateCast(ci.mOpcode, x, destTy);
				return ShuffleVectorInst.Create(castX, mask);
			}
		}

		return null;
	}

	/// Funnel/Rotate left/right may occur in a wider type than necessary because of
	/// type promotion rules. Try to narrow the inputs and convert to funnel shift.
	public Instruction NarrowFunnelShift(Instruction trunc)
	{
		// Bail out on strange types. It is possible to handle some of these patterns
		// even with non-power-of-2 sizes, but it is not a likely scenario.
		let destTy = trunc.mType;
		int narrowWidth = destTy.ScalarSizeInBits;
		int wideWidth = trunc.GetOperand(0).mType.ScalarSizeInBits;
		if (!MathExtras.IsPowerOf2((uint64)narrowWidth))
			return null;

		// First, find an or'd pair of opposite shifts:
		// trunc (or (lshr ShVal0, ShAmt0), (shl ShVal1, ShAmt1))
		Instruction or0 = null;
		Instruction or1 = null;
		if (!Match(trunc.GetOperand(0), m_OneUse(m_Or(m_BinOp(ref or0), m_BinOp(ref or1)))))
			return null;

		Value shVal0 = null;
		Value shVal1 = null;
		Value shAmt0 = null;
		Value shAmt1 = null;
		if ((!Match(or0, m_OneUse(m_LogicalShift(m_Value(ref shVal0), m_Value(ref shAmt0))))) ||
			(!Match(or1, m_OneUse(m_LogicalShift(m_Value(ref shVal1), m_Value(ref shAmt1))))) || (or0.mOpcode == or1.mOpcode))
			return null;

		// Canonicalize to or(shl(ShVal0, ShAmt0), lshr(ShVal1, ShAmt1)).
		if (or0.mOpcode == .LShr)
		{
			Swap!(or0, or1);
			Swap!(shVal0, shVal1);
			Swap!(shAmt0, shAmt1);
		}

		// Match the shift amount operands for a funnel/rotate pattern. This always
		// matches a subtraction on the R operand.
		Value MatchShiftAmount(Value l, Value r, int width)
		{
			// The shift amounts may add up to the narrow bit width:
			// (shl ShVal0, L) | (lshr ShVal1, Width - L)
			// If this is a funnel shift (different operands are shifted), then the
			// shift amount can not over-shift (create poison) in the narrow type.
			int maxShiftAmountWidth = MathExtras.Log2((uint64)(narrowWidth));
			let hiBitMask = ~APInt.LowBitsSet(wideWidth, maxShiftAmountWidth);
			if ((shVal0 == shVal1) || MaskedValueIsZero(l, hiBitMask))
			{
				if (Match(r, m_OneUse(m_Sub(m_SpecificInt((uint64)width), m_Specific(l)))))
					return l;
			}

			// The following patterns currently only work for rotation patterns.
			// TODO: Add more general funnel-shift compatible patterns.
			if (shVal0 != shVal1)
				return null;

			// The shift amount may be masked with negation:
			// (shl ShVal0, (X & (Width - 1))) | (lshr ShVal1, ((-X) & (Width - 1)))
			Value x = null;
			int mask = width - 1;
			if (Match(l, m_And(m_Value(ref x), m_SpecificInt((uint64)mask))) && Match(r, m_And(m_Neg(m_Specific(x)), m_SpecificInt((uint64)mask))))
				return x;

			// Same as above, but the shift amount may be extended after masking:
			if (Match(l, m_ZExt(m_And(m_Value(ref x), m_SpecificInt((uint64)mask)))) &&
				Match(r, m_ZExt(m_And(m_Neg(m_Specific(x)), m_SpecificInt((uint64)mask)))))
				return x;

			return null;
		}

		var shAmt = MatchShiftAmount(shAmt0, shAmt1, narrowWidth);
		bool isFshl = true;
		// Sub on LSHR.
		if (shAmt == null)
		{
			shAmt = MatchShiftAmount(shAmt1, shAmt0, narrowWidth);
			isFshl = false;
			// Sub on SHL.
		}
		if (shAmt == null)
			return null;

		// The right-shifted value must have high zeros in the wide type (for example
		// from 'zext', 'and' or 'shift'). High bits of the left-shifted value are
		// truncated, so those do not matter.
		let hiBitMask = APInt.HighBitsSet(wideWidth, wideWidth - narrowWidth);
		if (!MaskedValueIsZero(shVal1, hiBitMask, trunc))
			return null;

		// Adjust the width of ShAmt for narrowed funnel shift operation:
		// - Zero-extend if ShAmt is narrower than the destination type.
		// - Truncate if ShAmt is wider, discarding non-significant high-order bits.
		// This prepares ShAmt for llvm.fshl.i8(trunc(ShVal), trunc(ShVal),
		// zext/trunc(ShAmt)).
		let narrowShAmt = mBuilder.CreateZExtOrTrunc(shAmt, destTy);

		Value x = null;
		Value y = null;
		y = mBuilder.CreateTrunc(shVal0, destTy);
		x = y;
		if (shVal0 != shVal1)
			y = mBuilder.CreateTrunc(shVal1, destTy);
		IntrinsicID iid = (isFshl ? IntrinsicID.Fshl : IntrinsicID.Fshr);
		let f = Intrinsic.Get(iid).Declare(trunc.Module, params scope IRType[](destTy));
		return CallBase.Create(f, scope Value[](x, y, narrowShAmt));
	}

	/// Try to narrow the width of math or bitwise logic instructions by pulling a
	/// truncate ahead of binary operators.
	public Instruction NarrowBinOp(Instruction trunc)
	{
		let srcTy = trunc.GetOperand(0).mType;
		let destTy = trunc.mType;
		int srcWidth = srcTy.ScalarSizeInBits;
		int destWidth = destTy.ScalarSizeInBits;

		if (!srcTy.IsVector && !ShouldChangeType(srcTy, destTy))
			return null;

		Instruction binOp = null;
		if (!Match(trunc.GetOperand(0), m_OneUse(m_BinOp(ref binOp))))
			return null;

		let binOp0 = binOp.GetOperand(0);
		let binOp1 = binOp.GetOperand(1);
		switch (binOp.mOpcode)
		{
		case .And, .Or, .Xor, .Add, .Sub, .Mul:
			Constant c = null;
			if (Match(binOp0, m_Constant(ref c)))
			{
				// trunc (binop C, X) --> binop (trunc C', X)
				let narrowC = ConstantExpr.Trunc(c, destTy);
				let truncX = mBuilder.CreateTrunc(binOp1, destTy);
				return Instruction.CreateBinary(binOp.mOpcode, narrowC, truncX);
			}
			if (Match(binOp1, m_Constant(ref c)))
			{
				// trunc (binop X, C) --> binop (trunc X, C')
				let narrowC = ConstantExpr.Trunc(c, destTy);
				let truncX = mBuilder.CreateTrunc(binOp0, destTy);
				return Instruction.CreateBinary(binOp.mOpcode, truncX, narrowC);
			}
			Value x = null;
			if (Match(binOp0, m_ZExtOrSExt(m_Value(ref x))) && (x.mType == destTy))
			{
				// trunc (binop (ext X), Y) --> binop X, (trunc Y)
				let narrowOp1 = mBuilder.CreateTrunc(binOp1, destTy);
				return Instruction.CreateBinary(binOp.mOpcode, x, narrowOp1);
			}
			if (Match(binOp1, m_ZExtOrSExt(m_Value(ref x))) && (x.mType == destTy))
			{
				// trunc (binop Y, (ext X)) --> binop (trunc Y), X
				let narrowOp0 = mBuilder.CreateTrunc(binOp0, destTy);
				return Instruction.CreateBinary(binOp.mOpcode, narrowOp0, x);
			}
		case .LShr, .AShr:
			// trunc (*shr (trunc A), C) --> trunc(*shr A, C)
			Value a = null;
			Constant c = null;
			if (Match(binOp0, m_Trunc(m_Value(ref a))) && Match(binOp1, m_Constant(ref c)))
			{
				int maxShiftAmt = srcWidth - destWidth;
				// If the shift is small enough, all zero/sign bits created by the shift
				// are removed by the trunc.
				if (Match(c, m_SpecificInt_ICMP(CmpPredicate.IULE, APInt(srcWidth, (uint64)maxShiftAmt))))
				{
					let oldShift = (Instruction)trunc.GetOperand(0);
					bool isExact = oldShift.IsExact;
					if (var shAmt = ConstantFolding.ConstantFoldIntegerCast(c, a.mType, true, mLayout))
					{
						shAmt = Constant.MergeUndefsWith(shAmt, c);
						let shift = (oldShift.mOpcode == .AShr) ? mBuilder.CreateAShr(a, shAmt, oldShift.Name, isExact) :
							mBuilder.CreateLShr(a, shAmt, oldShift.Name, isExact);
						return Instruction.CreateTruncOrBitCast(shift, destTy);
					}
				}
			}
		default:
			break;
		}

		if (let narrowOr = NarrowFunnelShift(trunc))
			return narrowOr;

		return null;
	}

	public Instruction VisitTrunc(Instruction trunc)
	{
		var trunc;
		if (let result = CommonCastTransforms(trunc))
			return result;

		let src = trunc.GetOperand(0);
		let destTy = trunc.mType;
		let srcTy = src.mType;
		int destWidth = destTy.ScalarSizeInBits;
		int srcWidth = srcTy.ScalarSizeInBits;

		// Attempt to truncate the entire input expression tree to the destination
		// type.   Only do this if the dest type is a simple type, don't convert the
		// expression tree to something weird like i93 unless the source is also
		// strange.
		if ((destTy.IsVector || ShouldChangeType(srcTy, destTy)) && TypeEvaluationHelper.CanEvaluateTruncated(src, destTy, this, trunc))
		{
			// If this cast is a truncate, evaluting in a different type always
			// eliminates the cast, so it is always a win.
			let res = EvaluateInDifferentType(src, destTy, false);
			return ReplaceInstUsesWith(trunc, res);
		}

		// For integer types, check if we can shorten the entire input expression to
		// DestWidth * 2, which won't allow removing the truncate, but reducing the
		// width may enable further optimizations, e.g. allowing for larger
		// vectorization factors.
		if (let destITy = destTy.AsInteger)
		{
			if ((destWidth * 2) < srcWidth)
			{
				let newDestTy = destITy.ExtendedType;
				if (ShouldChangeType(srcTy, newDestTy) && TypeEvaluationHelper.CanEvaluateTruncated(src, newDestTy, this, trunc))
				{
					let res = EvaluateInDifferentType(src, newDestTy, false);
					return Instruction.CreateCast(.Trunc, res, destTy);
				}
			}
		}

		// See if we can simplify any instructions used by the input whose sole
		// purpose is to compute bits we don't care about.
		if (SimplifyDemandedInstructionBits(trunc))
			return trunc;

		if (destWidth == 1)
		{
			let zero = Constant.NullValue(srcTy);

			Value x = null;
			APInt c1 = default;
			Constant c2 = null;
			if (Match(src, m_OneUse(m_Shr(m_Shl(m_Power2(ref c1), m_Value(ref x)), m_ImmConstant(ref c2)))))
			{
				// trunc ((C1 << X) >> C2) to i1 --> X == (C2-cttz(C1)), where C1 is pow2
				let log2C1 = ConstantInt.Get(srcTy, (uint64)c1.ExactLogBase2());
				let cmpC = ConstantExpr.Sub(c2, log2C1);
				return CmpInst.Create(.IEQ, x, cmpC);
			}

			if (Match(src, m_Shr(m_Value(ref x), m_SpecificInt((uint64)(srcWidth - 1)))))
			{
				// trunc (ashr X, BW-1) to i1 --> icmp slt X, 0
				// trunc (lshr X, BW-1) to i1 --> icmp slt X, 0
				return CmpInst.Create(.ISLT, x, zero);
			}

			Constant c = null;
			if (Match(src, m_OneUse(m_LShr(m_Value(ref x), m_ImmConstant(ref c)))))
			{
				// trunc (lshr X, C) to i1 --> icmp ne (and X, C'), 0
				let one = ConstantInt.Get(srcTy, APInt(srcWidth, 1));
				let maskC = mBuilder.CreateShl(one, c);
				let and = mBuilder.CreateAnd(x, maskC);
				return CmpInst.Create(.INE, and, zero);
			}
			if (Match(src, m_OneUse(m_c_Or(m_LShr(m_Value(ref x), m_ImmConstant(ref c)), m_Deferred(ref x)))))
			{
				// trunc (or (lshr X, C), X) to i1 --> icmp ne (and X, C'), 0
				let one = ConstantInt.Get(srcTy, APInt(srcWidth, 1));
				let maskC = mBuilder.CreateShl(one, c);
				let and = mBuilder.CreateAnd(x, mBuilder.CreateOr(maskC, one));
				return CmpInst.Create(.INE, and, zero);
			}

			{
				APInt c = default;
				if (Match(src, m_Shl(m_APInt(ref c), m_Value(ref x))) && ((c[0] ? 1 : 0) == 1))
				{
					// trunc (C << X) to i1 --> X == 0, where C is odd
					return CmpInst.Create(.IEQ, x, zero);
				}
			}

			if (trunc.HasNoUnsignedWrap || trunc.HasNoSignedWrap)
			{
				Value x = null;
				Value y = null;
				if (Match(src, m_Xor(m_Value(ref x), m_Value(ref y))))
					return CmpInst.Create(.INE, x, y);
			}
		}

		Value a = null;
		Value b = null;
		Constant c = null;
		if (Match(src, m_LShr(m_SExt(m_Value(ref a)), m_Constant(ref c))))
		{
			int aWidth = a.mType.ScalarSizeInBits;
			int maxShiftAmt = srcWidth - Math.Max(destWidth, aWidth);
			let oldSh = (Instruction)src;
			bool isExact = oldSh.IsExact;

			// If the shift is small enough, all zero bits created by the shift are
			// removed by the trunc.
			if (Match(c, m_SpecificInt_ICMP(CmpPredicate.IULE, APInt(srcWidth, (uint64)maxShiftAmt))))
			{
				Constant GetNewShAmt(int width)
				{
					let maxAmt = ConstantInt.Get(srcTy, (uint64)(width - 1), false);
					let cmp = ConstantFolding.ConstantFoldCompareInstOperands(CmpPredicate.IULT, c, maxAmt, mLayout);
					let shAmt = ConstantFold.FoldSelect(cmp, c, maxAmt);
					return ConstantFolding.ConstantFoldCastOperand(.Trunc, shAmt, a.mType, mLayout);
				}

				// trunc (lshr (sext A), C) --> ashr A, C
				if (a.mType == destTy)
				{
					var shAmt = GetNewShAmt(destWidth);
					shAmt = Constant.MergeUndefsWith(shAmt, c);
					return isExact ? Instruction.CreateExactAShr(a, shAmt) : Instruction.CreateAShr(a, shAmt);
				}
				// The types are mismatched, so create a cast after shifting:
				// trunc (lshr (sext A), C) --> sext/trunc (ashr A, C)
				if (src.HasOneUse)
				{
					let shAmt = GetNewShAmt(aWidth);
					let shift = mBuilder.CreateAShr(a, shAmt, "", isExact);
					return Instruction.CreateIntegerCast(shift, destTy, true);
				}
			}
			// TODO: Mask high bits with 'and'.
		}

		if (let inst = NarrowBinOp(trunc))
			return inst;

		if (let inst = ShrinkSplatShuffle(trunc, mBuilder))
			return inst;

		if (let inst = ShrinkInsertElt(trunc, mBuilder))
			return inst;

		if (src.HasOneUse && (srcTy.IsVector || ShouldChangeType(srcTy, destTy)))
		{
			// Transform "trunc (shl X, cst)" -> "shl (trunc X), cst" so long as the
			// dest type is native and cst < dest size.
			if (Match(src, m_Shl(m_Value(ref a), m_Constant(ref c))) && (!Match(a, m_Shr(m_Value(), m_Constant()))))
			{
				// Skip shifts of shift by constants. It undoes a combine in
				// FoldShiftByConstant and is the extend in reg pattern.
				var threshold = APInt(c.mType.ScalarSizeInBits, (uint64)destWidth);
				if (Match(c, m_SpecificInt_ICMP(CmpPredicate.IULT, threshold)))
				{
					let newTrunc = mBuilder.CreateTrunc(a, destTy, scope $"{a.Name}.tr");
					return Instruction.CreateBinary(.Shl, newTrunc, ConstantExpr.Trunc(c, destTy));
				}
			}
		}

		if (let inst = FoldVecTruncToExtElt(trunc, this))
			return inst;

		if (let inst = FoldVecExtTruncToExtElt(trunc, this))
			return inst;

		// trunc (ctlz_i32(zext(A), B) --> add(ctlz_i16(A, B), C)
		if (Match(src, m_OneUse(m_Intrinsic(.Ctlz, m_ZExt(m_Value(ref a)), m_Value(ref b)))))
		{
			int aWidth = a.mType.ScalarSizeInBits;
			if ((aWidth == destWidth) && (aWidth > MathExtras.Log2((uint64)(srcWidth))))
			{
				let widthDiff = ConstantInt.Get(a.mType, (uint64)(srcWidth - aWidth));
				let narrowCtlz = mBuilder.CreateIntrinsic(IntrinsicID.Ctlz, scope IRType[](trunc.mType), scope Value[](a, b));
				return Instruction.CreateAdd(narrowCtlz, widthDiff);
			}
		}

		if (Match(src, m_VScale()))
		{
			if ((trunc.Func != null) && trunc.Func.HasFnAttribute(.VScaleRange))
			{
				let attr = trunc.Func.GetFnAttribute(.VScaleRange);
				if (let maxVScale = attr.VScaleRangeMax)
				{
					if (MathExtras.Log2((uint64)(maxVScale)) < destWidth)
						return ReplaceInstUsesWith(trunc, mBuilder.CreateVScale(destTy));
				}
			}
		}

		if ((destWidth == 1) && (trunc.HasNoUnsignedWrap || trunc.HasNoSignedWrap) &&
			ValueTracking.IsKnownNonZero(src, mSQ.GetWithInstruction(trunc)))
			return ReplaceInstUsesWith(trunc, ConstantInt.True(destTy));

		bool changed = false;
		if (!trunc.HasNoSignedWrap && (ComputeMaxSignificantBits(src, trunc) <= destWidth))
		{
			trunc.SetHasNoSignedWrap(true);
			changed = true;
		}
		if (!trunc.HasNoUnsignedWrap && MaskedValueIsZero(src, APInt.BitsSet(srcWidth, destWidth, srcWidth), trunc))
		{
			trunc.SetHasNoUnsignedWrap(true);
			changed = true;
		}

		APInt c1 = default;
		Value v1 = null;
		// OP = { lshr, ashr }
		// trunc ( OP i8 C1, V1) to i1 -> icmp eq V1, log_2(C1) iff C1 is power of 2
		if ((destWidth == 1) && Match(src, m_Shr(m_Power2(ref c1), m_Value(ref v1))))
		{
			let right = ConstantInt.Get(v1.mType, (uint64)c1.CountTrailingZeros());
			return CmpInst.Create(.IEQ, v1, right);
		}

		// OP = { lshr, ashr }
		// trunc ( OP i8 C1, V1) to i1 -> icmp ult V1, log_2(C1 + 1) iff (C1 + 1) is
		// power of 2
		if ((destWidth == 1) && Match(src, m_Shr(m_LowBitMask(ref c1), m_Value(ref v1))))
		{
			let right = ConstantInt.Get(v1.mType, (uint64)c1.CountTrailingOnes());
			return CmpInst.Create(.IULT, v1, right);
		}

		// OP = { lshr, ashr }
		// trunc ( OP i8 C1, V1) to i1 -> icmp ugt V1, cttz(C1) - 1 iff (C1) is
		// negative power of 2
		if ((destWidth == 1) && Match(src, m_Shr(m_NegatedPower2(ref c1), m_Value(ref v1))))
		{
			let right = ConstantInt.Get(v1.mType, (uint64)c1.CountTrailingZeros());
			return CmpInst.Create(.IUGE, v1, right);
		}

		return changed ? trunc : null;
	}

	/// Transform (zext icmp) to bitwise / integer operations in order to
	/// eliminate it.
	///
	/// \param ICI The icmp of the (zext icmp) pair we are interested in.
	/// \parem CI The zext of the (zext icmp) pair we are interested in.
	///
	/// \return null if the transformation cannot be performed. If the
	/// transformation can be performed the new instruction that replaces the
	/// (zext icmp) pair will be returned.
	public Instruction TransformZExtICmp(CmpInst cmp, Instruction zext)
	{
		// If we are just checking for a icmp eq of a single bit and zext'ing it
		// to an integer, then shift the bit to the appropriate place and then
		// cast to integer to avoid the comparison.
		// FIXME: This set of transforms does not check for extra uses and/or creates
		//        an extra instruction (an optional final cast is not included
		//        in the transform comments). We may also want to favor icmp over
		//        shifts in cases of equal instructions because icmp has better
		//        analysis in general (invert the transform).
		APInt op1CV = default;
		if (Match(cmp.GetOperand(1), m_APInt(ref op1CV)))
		{
			// zext (x <s  0) to i32 --> x>>u31      true if signbit set.
			if ((cmp.mPredicate == .ISLT) && op1CV.IsZero)
			{
				var in_ = cmp.GetOperand(0);
				let sh = ConstantInt.Get(in_.mType, (uint64)(in_.mType.ScalarSizeInBits - 1));
				in_ = mBuilder.CreateLShr(in_, sh, scope $"{in_.Name}.lobit");
				if (in_.mType != zext.mType)
					in_ = mBuilder.CreateIntCast(in_, zext.mType, false);

				return ReplaceInstUsesWith(zext, in_);
			}

			// zext (X == 0) to i32 --> X^1      iff X has only the low bit set.
			// zext (X == 0) to i32 --> (X>>1)^1 iff X has only the 2nd bit set.
			// zext (X != 0) to i32 --> X        iff X has only the low bit set.
			// zext (X != 0) to i32 --> X>>1     iff X has only the 2nd bit set.
			if (op1CV.IsZero && cmp.mPredicate.IsEquality)
			{
				// Exactly 1 possible 1? But not the high-bit because that is
				// canonicalized to this form.
				let known = ComputeKnownBits(cmp.GetOperand(0), zext);
				let knownZeroMask = ~known.mZero;
				int shAmt = knownZeroMask.LogBase2;
				bool isExpectShAmt = knownZeroMask.IsPowerOf2 && (zext.mType.ScalarSizeInBits != (shAmt + 1));
				if (isExpectShAmt && ((cmp.GetOperand(0).mType == zext.mType) || (cmp.mPredicate == .INE) || (shAmt == 0)))
				{
					var in_ = cmp.GetOperand(0);
					if (shAmt != 0)
					{
						// Perform a logical shr by shiftamt.
						// Insert the shift to put the result in the low bit.
						in_ = mBuilder.CreateLShr(in_, ConstantInt.Get(in_.mType, (uint64)shAmt), scope $"{in_.Name}.lobit");
					}

					// Toggle the low bit for "X == 0".
					if (cmp.mPredicate == .IEQ)
						in_ = mBuilder.CreateXor(in_, ConstantInt.Get(in_.mType, 1));

					if (zext.mType == in_.mType)
						return ReplaceInstUsesWith(zext, in_);

					let intCast = mBuilder.CreateIntCast(in_, zext.mType, false);
					return ReplaceInstUsesWith(zext, intCast);
				}
			}
		}

		if (cmp.mPredicate.IsEquality)
		{
			// Test if a bit is clear/set using a shifted-one mask:
			// zext (icmp eq (and X, (1 << ShAmt)), 0) --> and (lshr (not X), ShAmt), 1
			// zext (icmp ne (and X, (1 << ShAmt)), 0) --> and (lshr X, ShAmt), 1
			Value x = null;
			Value shAmt = null;
			if (cmp.HasOneUse && Match(cmp.GetOperand(1), m_ZeroInt()) &&
				Match(cmp.GetOperand(0), m_OneUse(m_c_And(m_Shl(m_One(), m_Value(ref shAmt)), m_Value(ref x)))))
			{
				let and = (Instruction)cmp.GetOperand(0);
				let shift = and.GetOperand((x == and.GetOperand(0)) ? 1 : 0);
				if ((zext.mType == and.mType) || (cmp.mPredicate != .IEQ) || shift.HasOneUse)
				{
					if (cmp.mPredicate == .IEQ)
						x = mBuilder.CreateNot(x);
					let lshr = mBuilder.CreateLShr(x, shAmt);
					let and1 = mBuilder.CreateAnd(lshr, ConstantInt.Get(x.mType, 1));
					return ReplaceInstUsesWith(zext, mBuilder.CreateZExtOrTrunc(and1, zext.mType));
				}
			}
		}

		return null;
	}

	public Instruction VisitZExt(Instruction zext)
	{
		var zext;
		// If this zero extend is only used by a truncate, let the truncate be
		// eliminated before we try to optimize this zext.
		if (zext.HasOneUse && IsTruncInst(zext.UserBack) && (!(zext.GetOperand(0) is Constant)))
			return null;

		// If one of the common conversion will work, do it.
		if (let result = CommonCastTransforms(zext))
			return result;

		let src = zext.GetOperand(0);
		let srcTy = src.mType;
		let destTy = zext.mType;

		// zext nneg bool x -> 0
		if (srcTy.IsIntOrIntVectorOf(1) && zext.HasNonNeg)
			return ReplaceInstUsesWith(zext, Constant.NullValue(zext.mType));

		// Try to extend the entire expression tree to the wide destination type.
		int bitsToClear = 0;
		if (ShouldChangeType(srcTy, destTy) && TypeEvaluationHelper.CanEvaluateZExtd(src, destTy, ref bitsToClear, this, zext))
		{
			// Okay, we can transform this!  Insert the new expression now.
			let res = EvaluateInDifferentType(src, destTy, false);

			// Preserve debug values referring to Src if the zext is its last use.
			if (let srcOp = src as Instruction)
			{
				if (srcOp.HasOneUse)
					Local.ReplaceAllDbgUsesWith(srcOp, res, zext, mTree);
			}

			int srcBitsKept = srcTy.ScalarSizeInBits - bitsToClear;
			int destBitSize = destTy.ScalarSizeInBits;

			// If the high bits are already filled with zeros, just replace this
			// cast with the result.
			if (MaskedValueIsZero(res, APInt.HighBitsSet(destBitSize, destBitSize - srcBitsKept), zext))
				return ReplaceInstUsesWith(zext, res);

			// We need to emit an AND to clear the high bits.
			let c = ConstantInt.Get(res.mType, APInt.LowBitsSet(destBitSize, srcBitsKept));
			return Instruction.CreateAnd(res, c);
		}

		// If this is a TRUNC followed by a ZEXT then we are dealing with integral
		// types and if the sizes are just right we can convert this into a logical
		// 'and' which will be much cheaper than the pair of casts.
		if (let cSrc = AsTruncInst(src))
		{
			// A->B->C cast
			// TODO: Subsume this into EvaluateInDifferentType.
			// Get the sizes of the types involved.  We know that the intermediate type
			// will be smaller than A or C, but don't know the relation between A and C.
			let a = cSrc.GetOperand(0);
			int srcSize = a.mType.ScalarSizeInBits;
			int midSize = cSrc.mType.ScalarSizeInBits;
			int dstSize = destTy.ScalarSizeInBits;
			// If we're actually extending zero bits, then if
			// SrcSize <  DstSize: zext(a & mask)
			// SrcSize == DstSize: a & mask
			// SrcSize  > DstSize: trunc(a) & mask
			if (srcSize < dstSize)
			{
				let andValue = APInt.LowBitsSet(srcSize, midSize);
				let andConst = ConstantInt.Get(a.mType, andValue);
				let and = mBuilder.CreateAnd(a, andConst, scope $"{cSrc.Name}.mask");
				return Instruction.CreateCast(.ZExt, and, destTy);
			}

			if (srcSize == dstSize)
			{
				let andValue = APInt.LowBitsSet(srcSize, midSize);
				return Instruction.CreateAnd(a, ConstantInt.Get(a.mType, andValue));
			}
			if (srcSize > dstSize)
			{
				let trunc = mBuilder.CreateTrunc(a, destTy);
				let andValue = APInt.LowBitsSet(dstSize, midSize);
				return Instruction.CreateAnd(trunc, ConstantInt.Get(trunc.mType, andValue));
			}
		}

		if (let cmp = AsICmpInst(src))
			return TransformZExtICmp(cmp, zext);

		// zext(trunc(X) & C) -> (X & zext(C)).
		Constant c = null;
		Value x = null;
		if (Match(src, m_OneUse(m_And(m_Trunc(m_Value(ref x)), m_Constant(ref c)))) && (x.mType == destTy))
			return Instruction.CreateAnd(x, mBuilder.CreateZExt(c, destTy));

		// zext((trunc(X) & C) ^ C) -> ((X & zext(C)) ^ zext(C)).
		Value and = null;
		if (Match(src, m_OneUse(m_Xor(m_Value(ref and), m_Constant(ref c)))) &&
			Match(and, m_OneUse(m_And(m_Trunc(m_Value(ref x)), m_Specific(c)))) && (x.mType == destTy))
		{
			let zc = mBuilder.CreateZExt(c, destTy);
			return Instruction.CreateXor(mBuilder.CreateAnd(x, zc), zc);
		}

		// If we are truncating, masking, and then zexting back to the original type,
		// that's just a mask. This is not handled by canEvaluateZextd if the
		// intermediate values have extra uses. This could be generalized further for
		// a non-constant mask operand.
		// zext (and (trunc X), C) --> and X, (zext C)
		if (Match(src, m_And(m_Trunc(m_Value(ref x)), m_Constant(ref c))) && (x.mType == destTy))
		{
			let zextC = mBuilder.CreateZExt(c, destTy);
			return Instruction.CreateAnd(x, zextC);
		}

		if (Match(src, m_VScale()))
		{
			if ((zext.Func != null) && zext.Func.HasFnAttribute(.VScaleRange))
			{
				let attr = zext.Func.GetFnAttribute(.VScaleRange);
				if (let maxVScale = attr.VScaleRangeMax)
				{
					int typeWidth = src.mType.ScalarSizeInBits;
					if (MathExtras.Log2((uint64)(maxVScale)) < typeWidth)
						return ReplaceInstUsesWith(zext, mBuilder.CreateVScale(destTy));
				}
			}
		}

		if (!zext.HasNonNeg)
		{
			// If this zero extend is only used by a shift, add nneg flag.
			if (zext.HasOneUse && (srcTy.ScalarSizeInBits > MathExtras.Log2Ceil((uint64)destTy.ScalarSizeInBits)) &&
				Match(zext.UserBack, m_Shift(m_Value(), m_Specific(zext))))
			{
				zext.SetNonNeg();
				return zext;
			}

			if (IsKnownNonNegative(src, mSQ.GetWithInstruction(zext)))
			{
				zext.SetNonNeg();
				return zext;
			}
		}

		return null;
	}

	/// Transform (sext icmp) to bitwise / integer operations to eliminate the icmp.
	public Instruction TransformSExtICmp(CmpInst cmp, Instruction sext)
	{
		let op0 = cmp.GetOperand(0);
		let op1 = cmp.GetOperand(1);
		CmpPredicate pred = cmp.mPredicate;

		// Don't bother if Op1 isn't of vector or integer type.
		if (!op1.mType.IsIntOrIntVector)
			return null;

		if ((pred == .ISLT) && Match(op1, m_ZeroInt()))
		{
			// sext (x <s 0) --> ashr x, 31 (all ones if negative)
			let sh = ConstantInt.Get(op0.mType, (uint64)(op0.mType.ScalarSizeInBits - 1));
			var in_ = mBuilder.CreateAShr(op0, sh, scope $"{op0.Name}.lobit");
			if (in_.mType != sext.mType)
				in_ = mBuilder.CreateIntCast(in_, sext.mType, true);

			return ReplaceInstUsesWith(sext, in_);
		}

		if (let op1C = op1 as ConstantInt)
		{
			// If we know that only one bit of the LHS of the icmp can be set and we
			// have an equality comparison with zero or a power of 2, we can transform
			// the icmp and sext into bitwise/integer operations.
			if (cmp.HasOneUse && cmp.mPredicate.IsEquality && (op1C.mValue.IsZero || op1C.mValue.IsPowerOf2))
			{
				let known = ComputeKnownBits(op0, sext);

				let knownZeroMask = ~known.mZero;
				if (knownZeroMask.IsPowerOf2)
				{
					var in_ = cmp.GetOperand(0);

					// If the icmp tests for a known zero bit we can constant fold it.
					if (!op1C.mValue.IsZero && (op1C.mValue != knownZeroMask))
					{
						let v = (pred == .INE) ? Constant.AllOnesValue(sext.mType) : Constant.NullValue(sext.mType);
						return ReplaceInstUsesWith(sext, v);
					}

					if ((!op1C.mValue.IsZero) == (pred == .INE))
					{
						// sext ((x & 2^n) == 0)   -> (x >> n) - 1
						// sext ((x & 2^n) != 2^n) -> (x >> n) - 1
						int shiftAmt = knownZeroMask.CountTrailingZeros();
						// Perform a right shift to place the desired bit in the LSB.
						if (shiftAmt != 0)
							in_ = mBuilder.CreateLShr(in_, ConstantInt.Get(in_.mType, (uint64)shiftAmt));

						// At this point "In" is either 1 or 0. Subtract 1 to turn
						// {1, 0} -> {0, -1}.
						in_ = mBuilder.CreateAdd(in_, Constant.AllOnesValue(in_.mType), "sext");
					}
					else
					{
						// sext ((x & 2^n) != 0)   -> (x << bitwidth-n) a>> bitwidth-1
						// sext ((x & 2^n) == 2^n) -> (x << bitwidth-n) a>> bitwidth-1
						int shiftAmt = knownZeroMask.CountLeadingZeros();
						// Perform a left shift to place the desired bit in the MSB.
						if (shiftAmt != 0)
							in_ = mBuilder.CreateShl(in_, ConstantInt.Get(in_.mType, (uint64)shiftAmt));

						// Distribute the bit over the whole bit width.
						in_ = mBuilder.CreateAShr(in_, ConstantInt.Get(in_.mType, (uint64)(knownZeroMask.Width - 1)), "sext");
					}

					if (sext.mType == in_.mType)
						return ReplaceInstUsesWith(sext, in_);
					return Instruction.CreateIntegerCast(in_, sext.mType, true);
				}
			}
		}

		return null;
	}

	public Instruction VisitSExt(Instruction sext)
	{
		// If this sign extend is only used by a truncate, let the truncate be
		// eliminated before we try to optimize this sext.
		if (sext.HasOneUse && IsTruncInst(sext.UserBack))
			return null;

		if (let inst = CommonCastTransforms(sext))
			return inst;

		let src = sext.GetOperand(0);
		let srcTy = src.mType;
		let destTy = sext.mType;
		int srcBitSize = srcTy.ScalarSizeInBits;
		int destBitSize = destTy.ScalarSizeInBits;

		// If the value being extended is zero or positive, use a zext instead.
		if (IsKnownNonNegative(src, mSQ.GetWithInstruction(sext)))
		{
			let ci = Instruction.CreateCast(.ZExt, src, destTy);
			ci.SetNonNeg(true);
			return ci;
		}

		// Try to extend the entire expression tree to the wide destination type.
		bool shouldExtendExpression = true;
		Value truncSrc = null;
		// It is not desirable to extend expression in the trunc + sext pattern when
		// destination type is narrower than original (pre-trunc) type.
		if (Match(src, m_Trunc(m_Value(ref truncSrc))))
		{
			if (truncSrc.mType.ScalarSizeInBits > destBitSize)
				shouldExtendExpression = false;
		}
		if (shouldExtendExpression && ShouldChangeType(srcTy, destTy) && TypeEvaluationHelper.CanEvaluateSExtd(src, destTy))
		{
			// Okay, we can transform this!  Insert the new expression now.
			let res = EvaluateInDifferentType(src, destTy, true);

			// If the high bits are already filled with sign bit, just replace this
			// cast with the result.
			if (ComputeNumSignBits(res, sext) > (destBitSize - srcBitSize))
				return ReplaceInstUsesWith(sext, res);

			// We need to emit a shl + ashr to do the sign extend.
			let shAmt = ConstantInt.Get(destTy, (uint64)(destBitSize - srcBitSize));
			return Instruction.CreateAShr(mBuilder.CreateShl(res, shAmt, "sext"), shAmt);
		}

		var x = truncSrc;
		if (x != null)
		{
			// If the input has more sign bits than bits truncated, then convert
			// directly to final type.
			int xBitSize = x.mType.ScalarSizeInBits;
			bool hasNSW = ((Instruction)src).HasNoSignedWrap;
			if (hasNSW || (ComputeNumSignBits(x, sext) > (xBitSize - srcBitSize)))
			{
				let res = Instruction.CreateIntegerCast(x, destTy, true);
				{
					let resTrunc = AsTruncInst(res);
					if ((resTrunc != null) && hasNSW)
						resTrunc.SetHasNoSignedWrap(true);
				}
				return res;
			}

			// If input is a trunc from the destination type, then convert into shifts.
			if (src.HasOneUse && (x.mType == destTy))
			{
				// sext (trunc X) --> ashr (shl X, C), C
				let shAmt = ConstantInt.Get(destTy, (uint64)(destBitSize - srcBitSize));
				return Instruction.CreateAShr(mBuilder.CreateShl(x, shAmt), shAmt);
			}

			// If we are replacing shifted-in high zero bits with sign bits, convert
			// the logic shift to arithmetic shift and eliminate the cast to
			// intermediate type:
			// sext (trunc (lshr Y, C)) --> sext/trunc (ashr Y, C)
			Value y = null;
			if (src.HasOneUse && Match(x, m_LShr(m_Value(ref y), m_SpecificIntAllowPoison((uint64)(xBitSize - srcBitSize)))))
			{
				let ashr = mBuilder.CreateAShr(y, (uint64)(xBitSize - srcBitSize));
				return Instruction.CreateIntegerCast(ashr, destTy, true);
			}
		}

		if (let cmp = AsICmpInst(src))
			return TransformSExtICmp(cmp, sext);

		// If the input is a shl/ashr pair of a same constant, then this is a sign
		// extension from a smaller value.  If we could trust arbitrary bitwidth
		// integers, we could turn this into a truncate to the smaller bit and then
		// use a sext for the whole extension.  Since we don't, look deeper and check
		// for a truncate.  If the source and dest are the same type, eliminate the
		// trunc and extend and just do shifts.  For example, turn:
		//   %a = trunc i32 %i to i8
		//   %b = shl i8 %a, C
		//   %c = ashr i8 %b, C
		//   %d = sext i8 %c to i32
		// into:
		//   %a = shl i32 %i, 32-(8-C)
		//   %d = ashr i32 %a, 32-(8-C)
		Value a = null;
		// TODO: Eventually this could be subsumed by EvaluateInDifferentType.
		Constant ba = null;
		Constant ca = null;
		if (Match(src, m_AShr(m_Shl(m_Trunc(m_Value(ref a)), m_Constant(ref ba)), m_ImmConstant(ref ca))) && ba.IsElementWiseEqual(ca) &&
			(a.mType == destTy))
		{
			let wideCurrShAmt = ConstantFolding.ConstantFoldCastOperand(.SExt, ca, destTy, mLayout);
			let numLowbitsLeft = ConstantExpr.Sub(ConstantInt.Get(destTy, (uint64)srcTy.ScalarSizeInBits), wideCurrShAmt);
			var newShAmt = ConstantExpr.Sub(ConstantInt.Get(destTy, (uint64)destTy.ScalarSizeInBits), numLowbitsLeft);
			newShAmt = Constant.MergeUndefsWith(Constant.MergeUndefsWith(newShAmt, ba), ca);
			a = mBuilder.CreateShl(a, newShAmt, sext.Name);
			return Instruction.CreateAShr(a, newShAmt);
		}

		// Splatting a bit of constant-index across a value:
		// sext (ashr (trunc iN X to iM), M-1) to iN --> ashr (shl X, N-M), N-1
		// If the dest type is different, use a cast (adjust use check).
		if (Match(src, m_OneUse(m_AShr(m_Trunc(m_Value(ref x)), m_SpecificInt((uint64)(srcBitSize - 1))))))
		{
			let xTy = x.mType;
			int xBitSize = xTy.ScalarSizeInBits;
			let shlAmtC = ConstantInt.Get(xTy, (uint64)(xBitSize - srcBitSize));
			let ashrAmtC = ConstantInt.Get(xTy, (uint64)(xBitSize - 1));
			if (xTy == destTy)
				return Instruction.CreateAShr(mBuilder.CreateShl(x, shlAmtC), ashrAmtC);
			if (((Instruction)src).GetOperand(0).HasOneUse)
			{
				let ashr = mBuilder.CreateAShr(mBuilder.CreateShl(x, shlAmtC), ashrAmtC);
				return Instruction.CreateIntegerCast(ashr, destTy, true);
			}
		}

		if (Match(src, m_VScale()))
		{
			if ((sext.Func != null) && sext.Func.HasFnAttribute(.VScaleRange))
			{
				let attr = sext.Func.GetFnAttribute(.VScaleRange);
				if (let maxVScale = attr.VScaleRangeMax)
				{
					if (MathExtras.Log2((uint64)(maxVScale)) < (srcBitSize - 1))
						return ReplaceInstUsesWith(sext, mBuilder.CreateVScale(destTy));
				}
			}
		}

		return null;
	}

	public Instruction VisitFPTrunc(Instruction fpt)
	{
		if (let inst = CommonCastTransforms(fpt))
			return inst;

		// If we have fptrunc(OpI (fpextend x), (fpextend y)), we would like to
		// simplify this expression to avoid one or more of the trunc/extend
		// operations if we can do so without changing the numerical results.
		//
		// The exact manner in which the widths of the operands interact to limit
		// what we can and cannot do safely varies from operation to operation, and
		// is explained below in the various case statements.
		let ty = fpt.mType;
		let bo = AsBinaryOperator(fpt.GetOperand(0));
		if ((bo != null) && bo.HasOneUse)
		{
			bool preferBFloat = (ty.ScalarType.mKind == .BFloat);
			let lhsMinType = GetMinimumFPType(bo.GetOperand(0), preferBFloat);
			let rhsMinType = GetMinimumFPType(bo.GetOperand(1), preferBFloat);
			int opWidth = bo.mType.FPMantissaWidth;
			int lhsWidth = lhsMinType.FPMantissaWidth;
			int rhsWidth = rhsMinType.FPMantissaWidth;
			int srcWidth = Math.Max(lhsWidth, rhsWidth);
			int dstWidth = ty.FPMantissaWidth;
			switch (bo.mOpcode)
			{
			case .FAdd, .FSub:
				// For addition and subtraction, the infinitely precise result can
				// essentially be arbitrarily wide; proving that double rounding
				// will not occur because the result of OpI is exact (as we will for
				// FMul, for example) is hopeless.  However, we *can* nonetheless
				// frequently know that double rounding cannot occur (or that it is
				// innocuous) by taking advantage of the specific structure of
				// infinitely-precise results that admit double rounding.
				//
				// Specifically, if OpWidth >= 2*DstWdith+1 and DstWidth is sufficient
				// to represent both sources, we can guarantee that the double
				// rounding is innocuous (See p50 of Figueroa's 2000 PhD thesis,
				// "A Rigorous Framework for Fully Supporting the IEEE Standard ..."
				// for proof of this fact).
				//
				// Note: Figueroa does not consider the case where DstFormat !=
				// SrcFormat.  It's possible (likely even!) that this analysis
				// could be tightened for those cases, but they are rare (the main
				// case of interest here is (float)((double)float + float)).
				if ((opWidth >= ((2 * dstWidth) + 1)) && (dstWidth >= srcWidth))
				{
					let lhs = mBuilder.CreateFPTrunc(bo.GetOperand(0), ty);
					let rhs = mBuilder.CreateFPTrunc(bo.GetOperand(1), ty);
					let ri = Instruction.CreateBinary(bo.mOpcode, lhs, rhs);
					ri.CopyFastMathFlags(bo);
					return ri;
				}
			case .FMul:
				// For multiplication, the infinitely precise result has at most
				// LHSWidth + RHSWidth significant bits; if OpWidth is sufficient
				// that such a value can be exactly represented, then no double
				// rounding can possibly occur; we can safely perform the operation
				// in the destination format if it can represent both sources.
				if ((opWidth >= (lhsWidth + rhsWidth)) && (dstWidth >= srcWidth))
				{
					let lhs = mBuilder.CreateFPTrunc(bo.GetOperand(0), ty);
					let rhs = mBuilder.CreateFPTrunc(bo.GetOperand(1), ty);
					return Instruction.CreateFMulFMF(lhs, rhs, bo);
				}
			case .FDiv:
				// For division, we use again use the bound from Figueroa's
				// dissertation.  I am entirely certain that this bound can be
				// tightened in the unbalanced operand case by an analysis based on
				// the diophantine rational approximation bound, but the well-known
				// condition used here is a good conservative first pass.
				// TODO: Tighten bound via rigorous analysis of the unbalanced case.
				if ((opWidth >= (2 * dstWidth)) && (dstWidth >= srcWidth))
				{
					let lhs = mBuilder.CreateFPTrunc(bo.GetOperand(0), ty);
					let rhs = mBuilder.CreateFPTrunc(bo.GetOperand(1), ty);
					return Instruction.CreateFDivFMF(lhs, rhs, bo);
				}
			case .FRem:
				// Remainder is straightforward.  Remainder is always exact, so the
				// type of OpI doesn't enter into things at all.  We simply evaluate
				// in whichever source type is larger, then convert to the
				// destination type.
				if (srcWidth == opWidth)
					break;
				Value lhs = null;
				Value rhs = null;
				if (lhsWidth == srcWidth)
				{
					lhs = mBuilder.CreateFPTrunc(bo.GetOperand(0), lhsMinType);
					rhs = mBuilder.CreateFPTrunc(bo.GetOperand(1), lhsMinType);
				}
				else
				{
					lhs = mBuilder.CreateFPTrunc(bo.GetOperand(0), rhsMinType);
					rhs = mBuilder.CreateFPTrunc(bo.GetOperand(1), rhsMinType);
				}

				let exactResult = mBuilder.CreateFRemFMF(lhs, rhs, bo);
				return Instruction.CreateFPCast(exactResult, ty);
			default:
				break;
			}
		}

		// (fptrunc (fneg x)) -> (fneg (fptrunc x))
		Value x = null;
		let op = fpt.GetOperand(0) as Instruction;
		if ((op != null) && op.HasOneUse)
		{
			var fmf = fpt.FastMathFlags;
			if (let fpmo = AsFPMathOperator(op))
				fmf &= fpmo.FastMathFlags;

			if (Match(op, m_FNeg(m_Value(ref x))))
			{
				let innerTrunc = mBuilder.CreateFPTruncFMF(x, ty, fmf);
				let neg = mBuilder.CreateFNegFMF(innerTrunc, fmf);
				return ReplaceInstUsesWith(fpt, neg);
			}

			// If we are truncating a select that has an extended operand, we can
			// narrow the other operand and do the select as a narrow op.
			Value cond = null;
			Value x = null;
			Value y = null;
			if (Match(op, m_Select(m_Value(ref cond), m_FPExt(m_Value(ref x)), m_Value(ref y))) && (x.mType == ty))
			{
				// fptrunc (select Cond, (fpext X), Y --> select Cond, X, (fptrunc Y)
				let narrowY = mBuilder.CreateFPTruncFMF(y, ty, fmf);
				let sel = mBuilder.CreateSelectFMF(cond, x, narrowY, fmf, "narrow.sel", op);
				return ReplaceInstUsesWith(fpt, sel);
			}
			if (Match(op, m_Select(m_Value(ref cond), m_Value(ref y), m_FPExt(m_Value(ref x)))) && (x.mType == ty))
			{
				// fptrunc (select Cond, Y, (fpext X) --> select Cond, (fptrunc Y), X
				let narrowY = mBuilder.CreateFPTruncFMF(y, ty, fmf);
				let sel = mBuilder.CreateSelectFMF(cond, narrowY, x, fmf, "narrow.sel", op);
				return ReplaceInstUsesWith(fpt, sel);
			}
		}

		if (let ii = AsIntrinsicInst(fpt.GetOperand(0)))
		{
			switch (ii.IntrinsicID)
			{
			case .Ceil, .Fabs, .Floor, .Nearbyint, .Rint, .Round, .Roundeven, .Trunc:
				let src = ii.GetOperand(0);
				if (!src.HasOneUse)
					break;

				// Except for fabs, this transformation requires the input of the unary FP
				// operation to be itself an fpext from the type to which we're
				// truncating.
				if (ii.IntrinsicID != .Fabs)
				{
					let fpExtSrc = AsFPExtInst(src);
					if ((fpExtSrc == null) || (fpExtSrc.GetOperand(0).mType != ty))
						break;
				}

				// Do unary FP operation on smaller type.
				// (fptrunc (fabs x)) -> (fabs (fptrunc x))
				let innerTrunc = mBuilder.CreateFPTrunc(src, ty);
				let overload = Intrinsic.Get(ii.IntrinsicID).Declare(fpt.Module, params scope IRType[](ty));
				let newCI = CallBase.Create(overload, scope Value[](innerTrunc), ii.Name);
				newCI.CopyOperandBundles(ii);
				// A normal value may be converted to an infinity. It means that we cannot
				// propagate ninf from the intrinsic. So we propagate FMF from fptrunc.
				newCI.CopyFastMathFlags(fpt);
				return newCI;
			default:
				break;
			}
		}

		if (let inst = ShrinkInsertElt(fpt, mBuilder))
			return inst;

		let src = fpt.GetOperand(0);
		if (IsSIToFPInst(src) || IsUIToFPInst(src))
		{
			let fpCast = (Instruction)src;
			if (IsKnownExactCastIntToFP(fpCast, this))
				return Instruction.CreateCast(fpCast.mOpcode, fpCast.GetOperand(0), ty);
		}

		return null;
	}

	public Instruction VisitFPExt(Instruction fpExt)
	{
		// If the source operand is a cast from integer to FP and known exact, then
		// cast the integer operand directly to the destination type.
		let ty = fpExt.mType;
		let src = fpExt.GetOperand(0);
		if (IsSIToFPInst(src) || IsUIToFPInst(src))
		{
			let fpCast = (Instruction)src;
			if (IsKnownExactCastIntToFP(fpCast, this))
				return Instruction.CreateCast(fpCast.mOpcode, fpCast.GetOperand(0), ty);
		}

		return CommonCastTransforms(fpExt);
	}

	/// fpto{s/u}i({u/s}itofp(X)) --> X or zext(X) or sext(X) or trunc(X)
	/// This is safe if the intermediate type has enough bits in its mantissa to
	/// accurately represent all values of X.  For example, this won't work with
	/// i64 -> float -> i64.
	public Instruction FoldItoFPtoI(Instruction fi)
	{
		if (!IsUIToFPInst(fi.GetOperand(0)) && !IsSIToFPInst(fi.GetOperand(0)))
			return null;

		let opI = (Instruction)fi.GetOperand(0);
		let x = opI.GetOperand(0);
		let xType = x.mType;
		let destType = fi.mType;
		bool isOutputSigned = IsFPToSIInst(fi);

		// Since we can assume the conversion won't overflow, our decision as to
		// whether the input will fit in the float should depend on the minimum
		// of the input range and output range.
		// This means this is also safe for a signed input and unsigned output, since
		// a negative input would lead to undefined behavior.
		if (!IsKnownExactCastIntToFP(opI, this))
		{
			// The first cast may not round exactly based on the source integer width
			// and FP width, but the overflow UB rules can still allow this to fold.
			// If the destination type is narrow, that means the intermediate FP value
			// must be large enough to hold the source value exactly.
			// For example, (uint8_t)((float)(uint32_t 16777217) is undefined behavior.
			int outputSize = (int)destType.ScalarSizeInBits;
			if (outputSize > opI.mType.FPMantissaWidth)
				return null;
		}

		if (destType.ScalarSizeInBits > xType.ScalarSizeInBits)
		{
			bool isInputSigned = IsSIToFPInst(opI);
			if (isInputSigned && isOutputSigned)
				return Instruction.CreateCast(.SExt, x, destType);
			return Instruction.CreateCast(.ZExt, x, destType);
		}
		if (destType.ScalarSizeInBits < xType.ScalarSizeInBits)
			return Instruction.CreateCast(.Trunc, x, destType);

		return ReplaceInstUsesWith(fi, x);
	}

	public Instruction VisitFPToUI(Instruction fi)
	{
		if (let inst = FoldItoFPtoI(fi))
			return inst;

		if (let inst = FoldFPtoI(fi, this))
			return inst;

		return CommonCastTransforms(fi);
	}

	public Instruction VisitFPToSI(Instruction fi)
	{
		if (let inst = FoldItoFPtoI(fi))
			return inst;

		if (let inst = FoldFPtoI(fi, this))
			return inst;

		return CommonCastTransforms(fi);
	}

	public Instruction VisitUIToFP(Instruction ci)
	{
		var ci;
		if (let r = CommonCastTransforms(ci))
			return r;
		if (!ci.HasNonNeg && IsKnownNonNegative(ci.GetOperand(0), mSQ))
		{
			ci.SetNonNeg();
			return ci;
		}
		return null;
	}

	public Instruction VisitSIToFP(Instruction ci)
	{
		if (let r = CommonCastTransforms(ci))
			return r;
		if (IsKnownNonNegative(ci.GetOperand(0), mSQ))
		{
			let ui = Instruction.CreateCast(.UIToFP, ci.GetOperand(0), ci.mType);
			ui.SetNonNeg(true);
			return ui;
		}
		return null;
	}

	public Instruction VisitIntToPtr(Instruction ci)
	{
		// If the source integer type is not the intptr_t type for this target, do a
		// trunc or zext to the intptr_t type, then inttoptr of it.  This allows the
		// cast to be exposed to other transforms.
		int as_ = ci.mType.AddressSpace;
		if (ci.GetOperand(0).mType.ScalarSizeInBits != mLayout.PointerBits(as_))
		{
			let ty = ci.GetOperand(0).mType.WithNewType(ci.Context.GetInt(mLayout.PointerBits(as_)));
			let p = mBuilder.CreateZExtOrTrunc(ci.GetOperand(0), ty);
			return Instruction.CreateCast(.IntToPtr, p, ci.mType);
		}

		// Replace (inttoptr (add (ptrtoint %Base), %Offset)) with
		// (getelementptr i8, %Base, %Offset) if the pointer is only used as integer
		// value.
		Value baseValue = null;
		Value offset = null;
		bool UsesPointerAsInt(User u)
		{
			if ((IsICmpInst(u) || IsPtrToIntInst(u)))
				return true;
			if (let p = u as PHINode)
				return p.HasOneUse && (IsICmpInst(p.UserBack) || IsPtrToIntInst(p.UserBack));
			return false;
		}
		if (Match(ci.GetOperand(0), m_OneUse(m_c_Add(m_PtrToIntSameSize(mLayout, m_Value(ref baseValue)), m_Value(ref offset)))) &&
			(ci.mType.AddressSpace == baseValue.mType.AddressSpace) && AllOf(ci.Users, scope => UsesPointerAsInt))
			return GetElementPtrInst.Create(mBuilder.mContext.Int8Type, baseValue, scope Value[](offset));

		if (let inst = CommonCastTransforms(ci))
			return inst;

		return null;
	}

	public Value FoldPtrToIntOrAddrOfGEP(IRType intTy, Value ptr)
	{
		var ptr;
		// Look through chain of one-use GEPs.
		let ptrTy = ptr.mType;
		let geps = scope List<User>();
		while (true)
		{
			let gep = AsGEPOperator(ptr);
			if ((gep == null) || !gep.HasOneUse)
				break;
			geps.Add(gep);
			ptr = gep.GetOperand(0);
		}

		// Don't handle case where GEP converts from pointer to vector.
		if (geps.IsEmpty || (ptrTy != ptr.mType))
			return null;

		// Check whether we know the integer value of the base pointer.
		Value res = null;
		let idxTy = mLayout.GetIndexType(ptrTy);
		if (Match(ptr, m_OneUse(m_IntToPtr(m_Value(ref res)))) && (res.mType == intTy) && (intTy == idxTy))
		{
			// pass
		}
		else if (ptr is ConstantPointerNull)
			res = Constant.NullValue(idxTy);
		else
			return null;

		// Perform the entire operation on integers instead.
		for (int i = geps.Count - 1; i >= 0; i--)
		{
			let gep = geps[i];
			let offset = EmitGEPOffset(gep);
			res = mBuilder.CreateAdd(res, offset, "", gep.HasNoUnsignedWrap);
		}
		return mBuilder.CreateZExtOrTrunc(res, intTy);
	}

	public Instruction VisitPtrToInt(Instruction ci)
	{
		// If the destination integer type is not the intptr_t type for this target,
		// do a ptrtoint to intptr_t then do a trunc or zext.  This allows the cast
		// to be exposed to other transforms.
		let srcOp = ci.GetOperand(0);
		let srcTy = srcOp.mType;
		let ty = ci.mType;
		int as_ = srcTy.AddressSpace;
		int tySize = ty.ScalarSizeInBits;
		int ptrSize = mLayout.PointerBits(as_);
		if (tySize != ptrSize)
		{
			let intPtrTy = srcTy.WithNewType(ci.Context.GetInt(mLayout.PointerBits(as_)));
			let p = mBuilder.CreatePtrToInt(srcOp, intPtrTy);
			return Instruction.CreateIntegerCast(p, ty, false);
		}

		// (ptrtoint (ptrmask P, M))
		//    -> (and (ptrtoint P), M)
		// This is generally beneficial as `and` is better supported than `ptrmask`.
		Value ptr = null;
		Value mask = null;
		if (Match(srcOp, m_OneUse(m_Intrinsic(.Ptrmask, m_Value(ref ptr), m_Value(ref mask)))) && (mask.mType == ty))
			return Instruction.CreateAnd(mBuilder.CreatePtrToInt(ptr, ty), mask);

		if (let v = FoldPtrToIntOrAddrOfGEP(ty, srcOp))
			return ReplaceInstUsesWith(ci, v);

		Value vec = null;
		Value scalar = null;
		Value index = null;
		if (Match(srcOp, m_OneUse(m_InsertElt(m_IntToPtr(m_Value(ref vec)), m_Value(ref scalar), m_Value(ref index)))) && (vec.mType == ty))
		{
			// Convert the scalar to int followed by insert to eliminate one cast:
			// p2i (ins (i2p Vec), Scalar, Index --> ins Vec, (p2i Scalar), Index
			let newCast = mBuilder.CreatePtrToInt(scalar, ty.ScalarType);
			return Instruction.CreateInsertElement(vec, newCast, index);
		}

		return CommonCastTransforms(ci);
	}

	public Instruction VisitPtrToAddr(Instruction ci)
	{
		let srcOp = ci.GetOperand(0);
		let ty = ci.mType;

		// (ptrtoaddr (ptrmask P, M))
		//    -> (and (ptrtoaddr P), M)
		// This is generally beneficial as `and` is better supported than `ptrmask`.
		Value ptr = null;
		Value mask = null;
		if (Match(srcOp, m_OneUse(m_Intrinsic(.Ptrmask, m_Value(ref ptr), m_Value(ref mask)))) && (mask.mType == ty))
			return Instruction.CreateAnd(mBuilder.CreatePtrToAddr(ptr, mLayout.GetIndexType(ptr.mType)), mask);

		if (let v = FoldPtrToIntOrAddrOfGEP(ty, srcOp))
			return ReplaceInstUsesWith(ci, v);

		// FIXME: Implement variants of ptrtoint folds.
		return CommonCastTransforms(ci);
	}

	/// This function handles following case
	///
	///     A  ->  B    cast
	///     PHI
	///     B  ->  A    cast
	///
	/// All the related PHI nodes can be replaced by new PHI nodes with type A.
	/// The uses of CI can be changed to the new PHI node corresponding to PN.
	public Instruction OptimizeBitCastFromPhi(Instruction ci, PHINode pn)
	{
		// BitCast used by Store can be handled in InstCombineLoadStoreAlloca.cpp.
		if (HasStoreUsersOnly(ci))
			return null;

		let src = ci.GetOperand(0);
		let srcTy = src.mType;
		// Type B
		let destTy = ci.mType;

		// Type A
		let phiWorklist = scope List<PHINode>();
		let oldPhiNodes = scope SetVector<PHINode>();

		// Find all of the A->B casts and PHI nodes.
		// We need to inspect all related PHI nodes, but PHIs can be cyclic, so
		// OldPhiNodes is used to track all known PHI nodes, before adding a new
		// PHI to PhiWorklist, it is checked against and added to OldPhiNodes first.
		phiWorklist.Add(pn);
		oldPhiNodes.Add(pn);
		while (!phiWorklist.IsEmpty)
		{
			let oldPN = phiWorklist.PopBack();
			for (let incValue in oldPN.IncomingValues)
			{
				if (incValue is Constant)
					continue;

				if (let li = AsLoadInst(incValue))
				{
					// If there is a sequence of one or more load instructions, each loaded
					// value is used as address of later load instruction, bitcast is
					// necessary to change the value type, don't optimize it. For
					// simplicity we give up if the load address comes from another load.
					let addr = li.GetOperand(0);
					if ((addr == ci) || IsLoadInst(addr))
						return null;
					// Don't tranform "load <256 x i32>, <256 x i32>*" to
					// "load x86_amx, x86_amx*", because x86_amx* is invalid.
					// TODO: Remove this check when bitcast between vector and x86_amx
					// is replaced with a specific intrinsic.
					if ((destTy.mKind == .X86AMX))
						return null;
					if (li.HasOneUse && li.IsSimple)
						continue;
					// If a LoadInst has more than one use, changing the type of loaded
					// value may create another bitcast.
					return null;
				}

				if (let pNode = incValue as PHINode)
				{
					if (oldPhiNodes.Add(pNode))
						phiWorklist.Add(pNode);
					continue;
				}

				let bci = AsBitCastInst(incValue);
				// We can't handle other instructions.
				if (bci == null)
					return null;

				// Verify it's a A->B cast.
				let tyA = bci.GetOperand(0).mType;
				let tyB = bci.mType;
				if ((tyA != destTy) || (tyB != srcTy))
					return null;
			}
		}

		// Check that each user of each old PHI node is something that we can
		// rewrite, so that all of the old PHI nodes can be cleaned up afterwards.
		for (let oldPN in oldPhiNodes)
		{
			for (let v in oldPN.Users)
			{
				if (let si = AsStoreInst(v))
				{
					if (!si.IsSimple || (si.GetOperand(0) != oldPN))
						return null;
				}
				else if (let bci = AsBitCastInst(v))
				{
					// Verify it's a B->A cast.
					let tyB = bci.GetOperand(0).mType;
					let tyA = bci.mType;
					if ((tyA != destTy) || (tyB != srcTy))
						return null;
				}
				else if (let phi = v as PHINode)
				{
					// As long as the user is another old PHI node, then even if we don't
					// rewrite it, the PHI web we're considering won't have any users
					// outside itself, so it'll be dead.
					if (!oldPhiNodes.Contains(phi))
						return null;
				}
				else
					return null;
			}
		}

		// For each old PHI node, create a corresponding new PHI node with a type A.
		let newPNodes = scope Dictionary<PHINode, PHINode>();
		for (let oldPN in oldPhiNodes)
		{
			mBuilder.SetInsertPoint(oldPN);
			let newPN = mBuilder.CreatePHI(destTy, oldPN.NumIncoming);
			newPNodes[oldPN] = newPN;
		}

		// Fill in the operands of new PHI nodes.
		for (let oldPN in oldPhiNodes)
		{
			let newPN = newPNodes[oldPN];
			for (int j = 0, int e = oldPN.NumIncoming; j != e; j++)
			{
				let v = oldPN.GetIncomingValue(j);
				Value newV = null;
				if (let c = v as Constant)
					newV = ConstantExpr.BitCast(c, destTy);
				else if (let li = AsLoadInst(v))
				{
					// Explicitly perform load combine to make sure no opposing transform
					// can remove the bitcast in the meantime and trigger an infinite loop.
					mBuilder.SetInsertPoint(li);
					newV = CombineLoadToNewType(li, destTy);
					// Remove the old load and its use in the old phi, which itself becomes
					// dead once the whole transform finishes.
					ReplaceInstUsesWith(li, PoisonValue.Get(li.mType));
					EraseInstFromFunction(li);
				}
				else if (let bci = AsBitCastInst(v))
					newV = bci.GetOperand(0);
				else if (let prevPN = v as PHINode)
					newV = newPNodes[prevPN];
				newPN.AddIncoming(newV, oldPN.GetIncomingBlock(j));
			}
		}

		// Traverse all accumulated PHI nodes and process its users,
		// which are Stores and BitcCasts. Without this processing
		// NewPHI nodes could be replicated and could lead to extra
		// moves generated after DeSSA.
		// If there is a store with type B, change it to type A.
		// Replace users of BitCast B->A with NewPHI. These will help
		// later to get rid off a closure formed by OldPHI nodes.
		Instruction retVal = null;
		for (let oldPN in oldPhiNodes)
		{
			let newPN = newPNodes[oldPN];
			for (let v in oldPN.Users)
			{
				if (let si = AsStoreInst(v))
				{
					mBuilder.SetInsertPoint(si);
					let newBC = (Instruction)mBuilder.CreateBitCast(newPN, srcTy);
					si.SetOperand(0, newBC);
					mWorklist.Push(si);
				}
				else if (let bci = AsBitCastInst(v))
				{
					let tyB = bci.GetOperand(0).mType;
					let tyA = bci.mType;
					let inst = ReplaceInstUsesWith(bci, newPN);
					if (bci == ci)
						retVal = inst;
				}
				else if (let phi = v as PHINode)
				{
				}
				else
					Runtime.FatalError("all uses should be handled");
			}
		}

		return retVal;
	}

	public Instruction VisitBitCast(Instruction ci)
	{
		// If the operands are integer typed then apply the integer transforms,
		// otherwise just apply the common ones.
		let src = ci.GetOperand(0);
		let srcTy = src.mType;
		let destTy = ci.mType;

		// Get rid of casts from one type to the same type. These are useless and can
		// be replaced by the operand.
		if (destTy == src.mType)
			return ReplaceInstUsesWith(ci, src);

		if (destTy.IsFixedVector)
		{
			if (srcTy.IsInteger)
			{
				// If this is a cast from an integer to vector, check to see if the input
				// is a trunc or zext of a bitcast from vector.  If so, we can replace all
				// the casts with a shuffle and (potentially) a bitcast.
				if (IsTruncInst(src) || IsZExtInst(src))
				{
					let srcCast = (Instruction)src;
					if (let bcIn = AsBitCastInst(srcCast.GetOperand(0)))
					{
						if (bcIn.GetOperand(0).mType.IsVector)
						{
							if (let inst = OptimizeVectorResizeWithIntegerBitCasts(bcIn.GetOperand(0), destTy, this))
								return inst;
						}
					}
				}

				// If the input is an 'or' instruction, we may be doing shifts and ors to
				// assemble the elements of the vector manually.  Try to rip the code out
				// and replace it with insertelements.
				if (let v = OptimizeIntegerToVectorInsertions(ci, this))
					return ReplaceInstUsesWith(ci, v);
			}
		}

		if (let srcVTy = srcTy.AsFixedVector)
		{
			if (((int)srcVTy.NumElements) == 1)
			{
				// If our destination is not a vector, then make this a straight
				// scalar-scalar cast.
				if (!destTy.IsVector)
				{
					let elem = mBuilder.CreateExtractElement(src, Constant.NullValue(ci.Context.Int32Type));
					return Instruction.CreateCast(.BitCast, elem, destTy);
				}

				// Otherwise, see if our source is an insert. If so, then use the scalar
				// component directly:
				// bitcast (inselt <1 x elt> V, X, 0) to <n x m> --> bitcast X to <n x m>
				if (let insElt = AsInsertElementInst(src))
					return Instruction.CreateCast(.BitCast, insElt.GetOperand(1), destTy);
			}

			// Convert an artificial vector insert into more analyzable bitwise logic.
			int bitWidth = destTy.ScalarSizeInBits;
			Value x = null;
			Value y = null;
			uint64 indexC = 0;
			if (Match(src, m_OneUse(m_InsertElt(m_OneUse(m_BitCast(m_Value(ref x))), m_Value(ref y), m_ConstantInt(ref indexC)))) &&
				destTy.IsInteger && (x.mType == destTy) && y.mType.IsInteger && IsDesirableIntType(bitWidth))
			{
				// Adjust for big endian - the LSBs are at the high index.
				if (mLayout.mBigEndian)
					indexC = ((uint64)(((int)srcVTy.NumElements) - 1)) - indexC;

				// We only handle (endian-normalized) insert to index 0. Any other insert
				// would require a left-shift, so that is an extra instruction.
				if (indexC == 0)
				{
					// bitcast (inselt (bitcast X), Y, 0) --> or (and X, MaskC), (zext Y)
					int eltWidth = y.mType.ScalarSizeInBits;
					let maskC = APInt.HighBitsSet(bitWidth, bitWidth - eltWidth);
					let andX = mBuilder.CreateAnd(x, maskC);
					let zextY = mBuilder.CreateZExt(y, destTy);
					return Instruction.CreateOr(andX, zextY);
				}
			}
		}

		if (let shuf = src as ShuffleVectorInst)
		{
			// Okay, we have (bitcast (shuffle ..)).  Check to see if this is
			// a bitcast to a vector with the same # elts.
			let shufOp0 = shuf.GetOperand(0);
			let shufOp1 = shuf.GetOperand(1);
			let shufElts = shuf.mType.ElementCount;
			let srcVecElts = shufOp0.mType.ElementCount;
			if (shuf.HasOneUse && destTy.IsVector && (destTy.ElementCount == shufElts) && (shufElts == srcVecElts))
			{
				Instruction tmp = null;
				// If either of the operands is a cast from CI.getType(), then
				// evaluating the shuffle in the casted destination's type will allow
				// us to eliminate at least one cast.
				if ((((tmp = AsBitCastInst(shufOp0)) != null) && (tmp.GetOperand(0).mType == destTy)) ||
					(((tmp = AsBitCastInst(shufOp1)) != null) && (tmp.GetOperand(0).mType == destTy)))
				{
					let lhs = mBuilder.CreateBitCast(shufOp0, destTy);
					let rhs = mBuilder.CreateBitCast(shufOp1, destTy);
					// Return a new shuffle vector.  Use the same element ID's, as we
					// know the vector types match #elts.
					return ShuffleVectorInst.Create(lhs, rhs, shuf.mMask);
				}
			}

			// A bitcasted-to-scalar and byte/bit reversing shuffle is better recognized
			// as a byte/bit swap:
			// bitcast <N x i8> (shuf X, undef, <N, N-1,...0>) -> bswap (bitcast X)
			// bitcast <N x i1> (shuf X, undef, <N, N-1,...0>) -> bitreverse (bitcast X)
			if (destTy.IsInteger && ((shufElts % 2) == 0) && shuf.HasOneUse && shuf.IsReverse)
			{
				IntrinsicID intrinsicNum = .None;
				if (mLayout.IsLegalInteger(destTy.ScalarSizeInBits) && (srcTy.ScalarSizeInBits == 8))
					intrinsicNum = IntrinsicID.Bswap;
				else if (srcTy.ScalarSizeInBits == 1)
					intrinsicNum = IntrinsicID.Bitreverse;
				if (intrinsicNum != .None)
				{
					let bswapOrBitreverse = Intrinsic.Get(intrinsicNum).Declare(ci.Module, params scope IRType[](destTy));
					let scalarX = mBuilder.CreateBitCast(shufOp0, destTy);
					return CallBase.Create(bswapOrBitreverse, scope Value[](scalarX));
				}
			}
		}

		// Handle the A->B->A cast, and there is an intervening PHI node.
		if (let pn = src as PHINode)
		{
			if (let inst = OptimizeBitCastFromPhi(ci, pn))
				return inst;
		}

		if (let inst = CanonicalizeBitCastExtElt(ci, this))
			return inst;

		if (let inst = FoldBitCastBitwiseLogic(ci, mBuilder))
			return inst;

		if (let inst = FoldBitCastSelect(ci, mBuilder))
			return inst;

		if (let v = FoldCopySignIdioms(ci, mBuilder, mSQ.GetWithInstruction(ci)))
			return ReplaceInstUsesWith(ci, v);

		return CommonCastTransforms(ci);
	}

	public Instruction VisitAddrSpaceCast(Instruction ci)
	{
		return CommonCastTransforms(ci);
	}
}
