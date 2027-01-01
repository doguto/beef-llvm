// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/DemandedBits.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Analysis;

/// Which bits of integers have an influence on what the function does. For vectors a bit counts when it does in any lane.
class DemandedBits : IAnalysis<DemandedBits>
{
	public static Self Run(IRFunction func, AnalysisManager analyses) =>
		new .(func, analyses.Get<AssumptionCache>(func), analyses.Get<DominatorTree>(func));
	public static bool DependsOnlyOnCFG => false;
	public static bool IsStateless => false;

	IRFunction mFunc;
	AssumptionCache mAssumptions;
	DominatorTree mTree;
	/// Integer instructions that are used at all, with the bits that matter.
	Dictionary<Instruction, APInt> mAliveBits = new .() ~ delete _;
	/// Other instructions that are used.
	HashSet<Instruction> mVisited = new .() ~ delete _;
	/// Uses of which no bit matters. Those in instructions without a demanded bit are not listed.
	HashSet<Use*> mDeadUses = new .() ~ delete _;

	/// The analysis runs at the first question, as upstream's does: passes that changed the function before that see the result for its new state.
	bool mIsAnalyzed;

	public this(IRFunction func, AssumptionCache assumptions, DominatorTree tree)
	{
		mFunc = func;
		mAssumptions = assumptions;
		mTree = tree;
	}

	static bool IsAlwaysLive(Instruction inst) => inst.IsTerminator || inst.IsEHPad || inst.MayHaveSideEffects;

	static APInt DetermineLiveOperandBitsAddCarry(int operandNo, APInt aOut, KnownBits lhs, KnownBits rhs, bool carryZero, bool carryOne)
	{

		// The following check should be done by the caller, as it also indicates
		// that LHS and RHS don't need to be computed.
		//
		// if (AOut.isMask())
		//   return AOut;
		// Boundary bits' carry out is unaffected by their carry in.
		let bound = (lhs.mZero & rhs.mZero) | (lhs.mOne & rhs.mOne);

		// First, the alive carry bits are determined from the alive output bits:
		// Let demand ripple to the right but only up to any set bit in Bound.
		//   AOut         = -1----
		//   Bound        = ----1-
		//   ACarry&~AOut = --111-
		let rBound = bound.ReverseBits();
		let raOut = aOut.ReverseBits();
		let rProp = raOut + (raOut | (~rBound));
		let raCarry = rProp ^ (~rBound);
		let aCarry = raCarry.ReverseBits();

		// Then, the alive input bits are determined from the alive carry bits:
		APInt neededToMaintainCarryZero = default;
		APInt neededToMaintainCarryOne = default;
		if (operandNo == 0)
		{
			neededToMaintainCarryZero = lhs.mZero | (~rhs.mZero);
			neededToMaintainCarryOne = lhs.mOne | (~rhs.mOne);
		}
		else
		{
			neededToMaintainCarryZero = rhs.mZero | (~lhs.mZero);
			neededToMaintainCarryOne = rhs.mOne | (~lhs.mOne);
		}

		// As in computeForAddCarry
		let possibleSumZero = ((~lhs.mZero) + (~rhs.mZero)) + APInt(((~lhs.mZero) + (~rhs.mZero)).Width, (!carryZero) ? 1 : 0);
		let possibleSumOne = (lhs.mOne + rhs.mOne) + APInt((lhs.mOne + rhs.mOne).Width, carryOne ? 1 : 0);

		// The below is simplified from
		//
		// APInt CarryKnownZero = ~(PossibleSumZero ^ LHS.Zero ^ RHS.Zero);
		// APInt CarryKnownOne = PossibleSumOne ^ LHS.One ^ RHS.One;
		// APInt CarryUnknown = ~(CarryKnownZero | CarryKnownOne);
		//
		// APInt NeededToMaintainCarry =
		//   (CarryKnownZero & NeededToMaintainCarryZero) |
		//   (CarryKnownOne  & NeededToMaintainCarryOne) |
		//   CarryUnknown;
		let neededToMaintainCarry = ((~possibleSumZero) | neededToMaintainCarryZero) & (possibleSumOne | neededToMaintainCarryOne);

		let ab = aOut | (aCarry & neededToMaintainCarry);
		return ab;
	}

	void DetermineLiveOperandBits(Instruction userI, Value val, int operandNo, APInt aOut, ref APInt ab, ref KnownBits known,
		ref KnownBits known2, ref bool knownBitsComputed)
	{
		int bitWidth = ab.Width;

		// We're called once per operand, but for some instructions, we need to
		// compute known bits of both operands in order to determine the live bits of
		// either (when both operands are instructions themselves). We don't,
		// however, want to do this twice, so we cache the result in APInts that live
		// in the caller. For the two-relevant-operands case, both operand values are
		// provided here.
		void ComputeKnownBits(int bitWidth, Value v1, Value v2)
		{
			if (knownBitsComputed)
				return;
			knownBitsComputed = true;

			let dl = userI.DataLayout;
			known = KnownBits(bitWidth);
			ValueTracking.ComputeKnownBits(v1, ref known, dl, mAssumptions, userI, mTree);

			if (v2 != null)
			{
				known2 = KnownBits(bitWidth);
				ValueTracking.ComputeKnownBits(v2, ref known2, dl, mAssumptions, userI, mTree);
			}
		}
		void GetShiftedRange(uint64 min, uint64 max, bool shiftLeft)
		{
			APInt ShiftF(APInt mask, int shiftAmnt)
			{
				return shiftLeft ? mask.Shl(shiftAmnt) : mask.LShr(shiftAmnt);
			}
			ab = APInt.Zero(bitWidth);
			uint64 loopRange = max - min;
			var mask = aOut;
			var shifted = aOut;
			// AOut | (AOut << 1) | ... | (AOut << (ShiftAmnt - 1)
			for (int shiftAmnt = 1; ((uint64)shiftAmnt) <= loopRange; shiftAmnt <<= 1)
			{
				if ((loopRange & ((uint64)shiftAmnt)) != 0)
				{
					// Account for (LoopRange - ShiftAmnt, LoopRange]
					mask |= ShiftF(shifted, (int)((loopRange - ((uint64)shiftAmnt)) + 1));
					// Clears the low bit.
					loopRange -= (uint64)shiftAmnt;
				}
				// [0, ShiftAmnt) -> [0, ShiftAmnt * 2)
				shifted |= ShiftF(shifted, shiftAmnt);
			}
			ab = ShiftF(mask, (int)min);
		}

		switch (userI.mOpcode)
		{
		case .Call, .Invoke:
			if (let ii = InstCast.AsIntrinsicInst(userI))
			{
				switch (ii.IntrinsicID)
				{
				case .Bswap:
					// The alive bits of the input are the swapped alive bits of
					// the output.
					ab = aOut.ByteSwap();
				case .Bitreverse:
					// The alive bits of the input are the reversed alive bits of
					// the output.
					ab = aOut.ReverseBits();
				case .Ctlz:
					if (operandNo == 0)
					{
						// We need some output bits, so we need all bits of the
						// input to the left of, and including, the leftmost bit
						// known to be one.
						ComputeKnownBits(bitWidth, val, null);
						ab = APInt.HighBitsSet(bitWidth, Math.Min(bitWidth, known.CountMaxLeadingZeros + 1));
					}
				case .Cttz:
					if (operandNo == 0)
					{
						// We need some output bits, so we need all bits of the
						// input to the right of, and including, the rightmost bit
						// known to be one.
						ComputeKnownBits(bitWidth, val, null);
						ab = APInt.LowBitsSet(bitWidth, Math.Min(bitWidth, known.CountMaxTrailingZeros + 1));
					}
				case .Fshl, .Fshr:
					APInt sa = default;
					if (operandNo == 2)
					{
						// Shift amount is modulo the bitwidth. For powers of two we have
						// SA % BW == SA & (BW - 1).
						if (MathExtras.IsPowerOf2((uint64)bitWidth))
							ab = APInt(bitWidth, (uint64)(bitWidth - 1));
					}
					else if (Match(ii.GetOperand(2), m_APInt(ref sa)))
					{
						// Normalize to funnel shift left. APInt shifts of BitWidth are well-
						// defined, so no need to special-case zero shifts here.
						uint64 shiftAmt = sa.URem((uint64)bitWidth);
						if (ii.IntrinsicID == .Fshr)
							shiftAmt = ((uint64)bitWidth) - shiftAmt;

						if (operandNo == 0)
							ab = aOut.LShr((int)shiftAmt);
						else if (operandNo == 1)
							ab = aOut.Shl((int)(((uint64)bitWidth) - shiftAmt));
					}
				case .Umax, .Umin, .Smax, .Smin:
					// If low bits of result are not demanded, they are also not demanded
					// for the min/max operands.
					ab = APInt.BitsSet(bitWidth, aOut.CountTrailingZeros(), bitWidth);
				default:
					break;
				}
			}
		case .Add:
			if (aOut.IsMask)
				ab = aOut;
			else
			{
				ComputeKnownBits(bitWidth, userI.GetOperand(0), userI.GetOperand(1));
				ab = DemandedBits.DetermineLiveOperandBitsAdd(operandNo, aOut, known, known2);
			}
		case .Sub:
			if (aOut.IsMask)
				ab = aOut;
			else
			{
				ComputeKnownBits(bitWidth, userI.GetOperand(0), userI.GetOperand(1));
				ab = DemandedBits.DetermineLiveOperandBitsSub(operandNo, aOut, known, known2);
			}
		case .Mul:
			// Find the highest live output bit. We don't need any more input
			// bits than that (adds, and thus subtracts, ripple only to the
			// left).
			ab = APInt.LowBitsSet(bitWidth, aOut.ActiveBits);
		case .Shl:
			if (operandNo == 0)
			{
				APInt shiftAmtC = default;
				if (Match(userI.GetOperand(1), m_APInt(ref shiftAmtC)))
				{
					uint64 shiftAmt = shiftAmtC.LimitedValue((uint64)(bitWidth - 1));
					ab = aOut.LShr((int)shiftAmt);

					// If the shift is nuw/nsw, then the high bits are not dead
					// (because we've promised that they *must* be zero).
					if (userI.HasNoSignedWrap)
						ab |= APInt.HighBitsSet(bitWidth, (int)(shiftAmt + 1));
					else if (userI.HasNoUnsignedWrap)
						ab |= APInt.HighBitsSet(bitWidth, (int)shiftAmt);
				}
				else
				{
					ComputeKnownBits(bitWidth, userI.GetOperand(1), null);
					uint64 min = known.MinValue.LimitedValue((uint64)(bitWidth - 1));
					uint64 max = known.MaxValue.LimitedValue((uint64)(bitWidth - 1));
					// similar to Lshr case
					GetShiftedRange(min, max, false);
					if (userI.HasNoSignedWrap)
						ab |= APInt.HighBitsSet(bitWidth, (int)(max + 1));
					else if (userI.HasNoUnsignedWrap)
						ab |= APInt.HighBitsSet(bitWidth, (int)max);
				}
			}
		case .LShr:
			if (operandNo == 0)
			{
				APInt shiftAmtC = default;
				if (Match(userI.GetOperand(1), m_APInt(ref shiftAmtC)))
				{
					uint64 shiftAmt = shiftAmtC.LimitedValue((uint64)(bitWidth - 1));
					ab = aOut.Shl((int)shiftAmt);

					// If the shift is exact, then the low bits are not dead
					// (they must be zero).
					if (userI.IsExact)
						ab |= APInt.LowBitsSet(bitWidth, (int)shiftAmt);
				}
				else
				{
					ComputeKnownBits(bitWidth, userI.GetOperand(1), null);
					uint64 min = known.MinValue.LimitedValue((uint64)(bitWidth - 1));
					uint64 max = known.MaxValue.LimitedValue((uint64)(bitWidth - 1));
					// Suppose AOut == 0b0000 0001
					// [min, max] = [1, 3]
					// iteration 1 shift by 1 mask is 0b0000 0011
					// iteration 2 shift by 2 mask is 0b0000 1111
					// iteration 3, shiftAmnt = 4 > max - min, we stop.
					//
					// After the iterations we need one more shift by min,
					// to move from 0b0000 1111 to --> 0b0001 1110.
					// The loop populates the mask relative to (0,...,max-min),
					// but we need coverage from (min, max).
					// This is why the shift by min is needed.
					GetShiftedRange(min, max, true);
					if (userI.IsExact)
						ab |= APInt.LowBitsSet(bitWidth, (int)max);
				}
			}
		case .AShr:
			if (operandNo == 0)
			{
				APInt shiftAmtC = default;
				if (Match(userI.GetOperand(1), m_APInt(ref shiftAmtC)))
				{
					uint64 shiftAmt = shiftAmtC.LimitedValue((uint64)(bitWidth - 1));
					ab = aOut.Shl((int)shiftAmt);
					// Because the high input bit is replicated into the
					// high-order bits of the result, if we need any of those
					// bits, then we must keep the highest input bit.
					if (!(aOut & APInt.HighBitsSet(bitWidth, (int)shiftAmt)).IsZero)
						ab.SetSignBit();

					// If the shift is exact, then the low bits are not dead
					// (they must be zero).
					if (userI.IsExact)
						ab |= APInt.LowBitsSet(bitWidth, (int)shiftAmt);
				}
				else
				{
					ComputeKnownBits(bitWidth, userI.GetOperand(1), null);
					uint64 min = known.MinValue.LimitedValue((uint64)(bitWidth - 1));
					uint64 max = known.MaxValue.LimitedValue((uint64)(bitWidth - 1));
					GetShiftedRange(min, max, true);
					if ((max != 0) && (!(aOut & APInt.HighBitsSet(bitWidth, (int)max)).IsZero))
					{
						// Suppose AOut = 0011 1100
						// [min, max] = [1, 3]
						// ShiftAmount = 1 : Mask is 1000 0000
						// ShiftAmount = 2 : Mask is 1100 0000
						// ShiftAmount = 3 : Mask is 1110 0000
						// The Mask with Max covers every case in [min, max],
						// so we are done
						ab.SetSignBit();
					}
					// If the shift is exact, then the low bits are not dead
					// (they must be zero).
					if (userI.IsExact)
						ab |= APInt.LowBitsSet(bitWidth, (int)max);
				}
			}
		case .And:
			ab = aOut;

			// For bits that are known zero, the corresponding bits in the
			// other operand are dead (unless they're both zero, in which
			// case they can't both be dead, so just mark the LHS bits as
			// dead).
			ComputeKnownBits(bitWidth, userI.GetOperand(0), userI.GetOperand(1));
			if (operandNo == 0)
				ab &= ~known2.mZero;
			else
				ab &= ~(known.mZero & (~known2.mZero));
		case .Or:
			ab = aOut;

			// For bits that are known one, the corresponding bits in the
			// other operand are dead (unless they're both one, in which
			// case they can't both be dead, so just mark the LHS bits as
			// dead).
			ComputeKnownBits(bitWidth, userI.GetOperand(0), userI.GetOperand(1));
			if (operandNo == 0)
				ab &= ~known2.mOne;
			else
				ab &= ~(known.mOne & (~known2.mOne));
		case .Xor, .PHI:
			ab = aOut;
		case .Trunc:
			ab = aOut.ZExt(bitWidth);
		case .ZExt:
			ab = aOut.Trunc(bitWidth);
		case .SExt:
			ab = aOut.Trunc(bitWidth);
			// Because the high input bit is replicated into the
			// high-order bits of the result, if we need any of those
			// bits, then we must keep the highest input bit.
			if (!(aOut & APInt.HighBitsSet(aOut.Width, aOut.Width - bitWidth)).IsZero)
				ab.SetSignBit();
		case .Select:
			if (operandNo != 0)
				ab = aOut;
		case .ExtractElement:
			if (operandNo == 0)
				ab = aOut;
		case .InsertElement, .ShuffleVector:
			if ((operandNo == 0) || (operandNo == 1))
				ab = aOut;
		default:
			break;
		}
	}

	void PerformAnalysis()
	{
		if (mIsAnalyzed)
			return;
		mIsAnalyzed = true;
		let worklist = scope SetVector<Instruction>();
		// The roots are instructions that are certain to be live.
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!IsAlwaysLive(inst))
					continue;
				if (inst.mType.IsIntOrIntVector)
				{
					if (mAliveBits.TryAdd(inst, APInt(inst.mType.ScalarSizeInBits, 0)))
						worklist.Add(inst);
					continue;
				}
				for (let use in inst.OperandUses)
				{
					if (let source = use.mValue as Instruction)
					{
						if (source.mType.IsIntOrIntVector)
							mAliveBits[source] = APInt.AllOnes(source.mType.ScalarSizeInBits);
						else
							mVisited.Add(source);
						worklist.Add(source);
					}
				}
			}
		}

		while (!worklist.IsEmpty)
		{
			let user = worklist.PopBack();
			APInt alive = default;
			bool inputIsDead = false;
			if (user.mType.IsIntOrIntVector)
			{
				alive = mAliveBits[user];
				inputIsDead = alive.IsZero && !IsAlwaysLive(user);
			}
			KnownBits known = .(), known2 = .();
			bool isKnownComputed = false;
			for (let use in user.OperandUses)
			{
				let inst = use.mValue as Instruction;
				if ((inst == null) && !(use.mValue is Argument))
					continue;
				let type = use.mValue.mType;
				if (type.IsIntOrIntVector)
				{
					let width = type.ScalarSizeInBits;
					var bits = APInt.AllOnes(width);
					if (inputIsDead)
						bits = APInt(width, 0);
					else
					{
						DetermineLiveOperandBits(user, use.mValue, use.OperandIndex, alive, ref bits, ref known, ref known2, ref isKnownComputed);
						if (bits.IsZero)
							mDeadUses.Add(use);
						else
							mDeadUses.Remove(use);
					}
					if (inst == null)
						continue;
					// Look at the operand again when more of its bits matter now.
					if (mAliveBits.TryGetValue(inst, let old))
					{
						bits |= old;
						if (bits == old)
							continue;
					}
					mAliveBits[inst] = bits;
					worklist.Add(inst);
				}
				else if ((inst != null) && mVisited.Add(inst))
					worklist.Add(inst);
			}
		}
	}

	/// All bits for values other than integers.
	public APInt GetDemandedBits(Instruction inst)
	{
		PerformAnalysis();
		if (mAliveBits.TryGetValue(inst, let bits))
			return bits;
		return APInt.AllOnes((int)mFunc.DataLayout.TypeSizeInBits(inst.mType.ScalarType));
	}

	public APInt GetDemandedBits(Use* use)
	{
		let user = (Instruction)use.mUser;
		let type = use.mValue.mType;
		let width = (int)mFunc.DataLayout.TypeSizeInBits(type.ScalarType);
		if (!type.IsIntOrIntVector)
			return APInt.AllOnes(width);
		if (IsUseDead(use))
			return APInt(width, 0);
		var bits = APInt.AllOnes(width);
		KnownBits known = .(), known2 = .();
		bool isKnownComputed = false;
		DetermineLiveOperandBits(user, use.mValue, use.OperandIndex, GetDemandedBits(user), ref bits, ref known, ref known2, ref isKnownComputed);
		return bits;
	}

	/// The analysis did not reach the instruction.
	public bool IsInstructionDead(Instruction inst)
	{
		PerformAnalysis();
		return !mVisited.Contains(inst) && !mAliveBits.ContainsKey(inst) && !IsAlwaysLive(inst);
	}

	/// No bit of the operand matters here.
	public bool IsUseDead(Use* use)
	{
		if (!use.mValue.mType.IsIntOrIntVector)
			return false;
		let user = (Instruction)use.mUser;
		if (IsAlwaysLive(user))
			return false;
		PerformAnalysis();
		if (mDeadUses.Contains(use))
			return true;
		// Of an instruction without demanded bits the uses were not recorded one by one.
		if (user.mType.IsIntOrIntVector && mAliveBits.TryGetValue(user, let bits))
			return bits.IsZero;
		return false;
	}

	/// Compute alive bits of one addition operand from alive output and known
	/// operand bits
	public static APInt DetermineLiveOperandBitsAdd(int operandNo, APInt aOut, KnownBits lhs, KnownBits rhs)
	{
		return DetermineLiveOperandBitsAddCarry(operandNo, aOut, lhs, rhs, true, false);
	}

	/// Compute alive bits of one subtraction operand from alive output and known
	/// operand bits
	public static APInt DetermineLiveOperandBitsSub(int operandNo, APInt aOut, KnownBits lhs, KnownBits rhs)
	{
		KnownBits nrhs = .();
		nrhs.mZero = rhs.mOne;
		nrhs.mOne = rhs.mZero;
		return DetermineLiveOperandBitsAddCarry(operandNo, aOut, lhs, nrhs, false, true);
	}
}
