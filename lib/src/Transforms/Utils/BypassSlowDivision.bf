// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/BypassSlowDivision.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

/// Contains an optimization for div and rem on architectures that execute short instructions significantly faster than longer
/// instructions. For example, on Intel Atom 32-bit divides are slow enough that during runtime it is profitable to check the value of the
/// operands, and if they are positive and less than 256 use an unsigned 8-bit divide.
class BypassSlowDivision
{
	struct QuotRemPair
	{
		public Value mQuotient;
		public Value mRemainder;

		public this(Value quotient, Value remainder)
		{
			mQuotient = quotient;
			mRemainder = remainder;
		}
	}

	/// A quotient and remainder, plus a BB from which they logically "originate".
	/// If you use Quotient or Remainder in a Phi node, you should use BB as its
	/// corresponding predecessor.
	struct QuotRemWithBB
	{
		public BasicBlock mBB;
		public Value mQuotient;
		public Value mRemainder;
	}

	/// The result of a division in the current block.
	struct CacheEntry
	{
		public bool mIsSigned;
		public Value mDividend;
		public Value mDivisor;
		public QuotRemPair mPair;
	}

	enum ValueRange
	{
		/// Operand definitely fits into BypassType. No runtime checks are needed.
		case KnownShort;
		/// A runtime check is required, as value range is unknown.
		case Unknown;
		/// Operand is unlikely to fit into BypassType. The bypassing should be
		/// disabled.
		case LikelyLong;
	}

	bool mIsValidTask;
	Instruction mSlowDivOrRem;
	IRType mBypassType;
	BasicBlock mMainBB;

	BasicBlock NewBlock(BasicBlock next)
	{
		let block = new BasicBlock(next.Context);
		next.mFunc.Insert(block, next);
		return block;
	}

	bool IsSignedOp => (mSlowDivOrRem.mOpcode == .SDiv) || (mSlowDivOrRem.mOpcode == .SRem);

	bool IsDivisionOp => (mSlowDivOrRem.mOpcode == .SDiv) || (mSlowDivOrRem.mOpcode == .UDiv);

	IRType SlowType => mSlowDivOrRem.mType;

	this(Instruction i, Dictionary<int, int> bypassWidths)
	{
		switch (i.mOpcode)
		{
		case .UDiv, .SDiv, .URem, .SRem:
			mSlowDivOrRem = i;
		default:
			return;
		}
		// Skip division on vector types. Only optimize integer instructions.
		let slowType = mSlowDivOrRem.mType;
		if (!slowType.IsInteger)
			return;
		// Skip if this bitwidth is not bypassed.
		if (!bypassWidths.TryGetValue(slowType.BitWidth, let bypassWidth))
			return;
		// Get type for div/rem instruction with bypass bitwidth.
		mBypassType = i.Context.GetInt(bypassWidth);
		// The original basic block.
		mMainBB = i.mParent;
		// The instruction is indeed a slow div or rem operation.
		mIsValidTask = true;
	}

	/// Reuses previously-computed dividend or remainder from the current BB if
	/// operands and operation are identical. Otherwise calls insertFastDivAndRem to
	/// perform the optimization and caches the resulting dividend and remainder.
	/// If no replacement can be generated, nullptr is returned.
	Value GetReplacement(List<CacheEntry> cache)
	{
		// First, make sure that the task is valid.
		if (!mIsValidTask)
			return null;
		// Then, look for a value in Cache.
		let key = (IsSignedOp, mSlowDivOrRem.GetOperand(0), mSlowDivOrRem.GetOperand(1));
		for (let entry in cache)
		{
			if ((entry.mIsSigned == key.0) && (entry.mDividend == key.1) && (entry.mDivisor == key.2))
				return IsDivisionOp ? entry.mPair.mQuotient : entry.mPair.mRemainder;
		}
		// If previous instance does not exist, try to insert fast div.
		// Bail out if insertFastDivAndRem has failed.
		if (!(InsertFastDivAndRem() case .Ok(let value)))
			return null;
		cache.Add(.() { mIsSigned = key.0, mDividend = key.1, mDivisor = key.2, mPair = value });
		return IsDivisionOp ? value.mQuotient : value.mRemainder;
	}

	/// Check if a value looks like a hash.
	/// The routine is expected to detect values computed using the most common hash
	/// algorithms. Typically, hash computations end with one of the following
	/// instructions:
	/// 1) MUL with a constant wider than BypassType
	/// 2) XOR instruction
	/// And even if we are wrong and the value is not a hash, it is still quite
	/// unlikely that such values will fit into BypassType.
	/// To detect string hash algorithms like FNV we have to look through PHI-nodes.
	/// It is implemented as a depth-first search for values that look neither long
	/// nor hash-like.
	bool IsHashLikeValue(Value v, HashSet<Instruction> visited)
	{
		let i = v as Instruction;
		if (i == null)
			return false;
		switch (i.mOpcode)
		{
		case .Xor:
			return true;
		case .Mul:
			// After Constant Hoisting pass, long constants may be represented as
			// bitcast instructions. As a result, some constants may look like an
			// instruction at first, and an additional check is necessary to find out if
			// an operand is actually a constant.
			let op1 = i.GetOperand(1);
			var c = op1 as ConstantInt;
			if ((c == null) && InstCast.IsBitCastInst(op1))
				c = ((Instruction)op1).GetOperand(0) as ConstantInt;
			return (c != null) && (c.mValue.SignificantBits > mBypassType.BitWidth);
		case .PHI:
			if (visited.Count >= 16)
				return false;
			// Do not visit nodes that have been visited already. We return true because
			// it means that we couldn't find any value that doesn't look hash-like.
			if (!visited.Add(i))
				return true;
			for (let incoming in ((PHINode)i).IncomingValues)
			{
				if ((GetValueRange(incoming, visited) != .LikelyLong) && !(incoming is UndefValue))
					return false;
			}
			return true;
		default:
			return false;
		}
	}

	/// Check if an integer value fits into our bypass type.
	ValueRange GetValueRange(Value v, HashSet<Instruction> visited)
	{
		let shortLen = mBypassType.BitWidth;
		let longLen = v.mType.BitWidth;
		int hiBits = longLen - shortLen;
		let loc = mSlowDivOrRem.DataLayout;
		let known = ValueTracking.ComputeKnownBits(v, loc);
		if (known.CountMinLeadingZeros >= hiBits)
			return .KnownShort;
		if (known.CountMaxLeadingZeros < hiBits)
			return .LikelyLong;
		// Long integer divisions are often used in hashtable implementations. It's
		// not worth bypassing such divisions because hash values are extremely
		// unlikely to have enough leading zeros. The call below tries to detect
		// values that are unlikely to fit BypassType (including hashes).
		if (IsHashLikeValue(v, visited))
			return .LikelyLong;
		return .Unknown;
	}

	/// Add new basic block for slow div and rem operations and put it before
	/// SuccessorBB.
	QuotRemWithBB CreateSlowBB(BasicBlock successorBB)
	{
		QuotRemWithBB divRemPair = default;
		divRemPair.mBB = NewBlock(successorBB);
		let builder = scope FoldingBuilder(divRemPair.mBB.Context);
		builder.SetInsertPoint(divRemPair.mBB);
		builder.mLocation = mSlowDivOrRem.DebugLoc;
		let dividend = mSlowDivOrRem.GetOperand(0);
		let divisor = mSlowDivOrRem.GetOperand(1);
		if (IsSignedOp)
		{
			divRemPair.mQuotient = builder.Binary(.SDiv, dividend, divisor);
			divRemPair.mRemainder = builder.Binary(.SRem, dividend, divisor);
		}
		else
		{
			divRemPair.mQuotient = builder.Binary(.UDiv, dividend, divisor);
			divRemPair.mRemainder = builder.Binary(.URem, dividend, divisor);
		}
		builder.Br(successorBB);
		return divRemPair;
	}

	/// Add new basic block for fast div and rem operations and put it before
	/// SuccessorBB.
	QuotRemWithBB CreateFastBB(BasicBlock successorBB)
	{
		QuotRemWithBB divRemPair = default;
		divRemPair.mBB = NewBlock(successorBB);
		let builder = scope FoldingBuilder(divRemPair.mBB.Context);
		builder.SetInsertPoint(divRemPair.mBB);
		builder.mLocation = mSlowDivOrRem.DebugLoc;
		let dividend = mSlowDivOrRem.GetOperand(0);
		let divisor = mSlowDivOrRem.GetOperand(1);
		let shortDivisorV = builder.Cast(.Trunc, divisor, mBypassType);
		let shortDividendV = builder.Cast(.Trunc, dividend, mBypassType);
		// udiv/urem because this optimization only handles positive numbers.
		let shortQV = builder.Binary(.UDiv, shortDividendV, shortDivisorV);
		let shortRV = builder.Binary(.URem, shortDividendV, shortDivisorV);
		divRemPair.mQuotient = builder.Cast(.ZExt, shortQV, SlowType);
		divRemPair.mRemainder = builder.Cast(.ZExt, shortRV, SlowType);
		builder.Br(successorBB);
		return divRemPair;
	}

	/// Creates Phi nodes for result of Div and Rem.
	QuotRemPair CreateDivRemPhiNodes(QuotRemWithBB lhs, QuotRemWithBB rhs, BasicBlock phiBB)
	{
		let builder = scope FoldingBuilder(phiBB.Context);
		builder.SetInsertPoint(phiBB, phiBB.mFirst, true);
		builder.mLocation = mSlowDivOrRem.DebugLoc;
		let quoPhi = builder.Phi(SlowType);
		quoPhi.AddIncoming(lhs.mQuotient, lhs.mBB);
		quoPhi.AddIncoming(rhs.mQuotient, rhs.mBB);
		let remPhi = builder.Phi(SlowType);
		remPhi.AddIncoming(lhs.mRemainder, lhs.mBB);
		remPhi.AddIncoming(rhs.mRemainder, rhs.mBB);
		return .(quoPhi, remPhi);
	}

	/// Creates a runtime check to test whether both the divisor and dividend fit
	/// into BypassType. The check is inserted at the end of MainBB. True return
	/// value means that the operands fit. Either of the operands may be NULL if it
	/// doesn't need a runtime check.
	Value InsertOperandRuntimeCheck(Value op1, Value op2)
	{
		let builder = scope FoldingBuilder(mMainBB.Context);
		builder.SetInsertPoint(mMainBB);
		builder.mLocation = mSlowDivOrRem.DebugLoc;
		Value orV = null;
		if ((op1 != null) && (op2 != null))
			orV = builder.Binary(.Or, op1, op2);
		else
			orV = (op1 != null) ? op1 : op2;
		// Check whether the operands are larger than the bypass type.
		let andV = builder.Binary(.And, orV, ConstantInt.Get(orV.mType, APInt.BitsSetFrom(orV.mType.BitWidth, mBypassType.BitWidth)));
		// Compare operand values
		let zeroV = Constant.NullValue(SlowType);
		return builder.Compare(.IEQ, andV, zeroV);
	}

	/// Substitutes the div/rem instruction with code that checks the value of the
	/// operands and uses a shorter-faster div/rem instruction when possible.
	Result<QuotRemPair> InsertFastDivAndRem()
	{
		let dividend = mSlowDivOrRem.GetOperand(0);
		let divisor = mSlowDivOrRem.GetOperand(1);
		let setL = scope HashSet<Instruction>();
		let dividendRange = GetValueRange(dividend, setL);
		if (dividendRange == .LikelyLong)
			return .Err;
		let setR = scope HashSet<Instruction>();
		let divisorRange = GetValueRange(divisor, setR);
		if (divisorRange == .LikelyLong)
			return .Err;
		let dividendShort = dividendRange == .KnownShort;
		let divisorShort = divisorRange == .KnownShort;
		if (dividendShort && divisorShort)
		{
			// If both operands are known to be short then just replace the long
			// division with a short one in-place.  Since we're not introducing control
			// flow in this case, narrowing the division is always a win, even if the
			// divisor is a constant (and will later get replaced by a multiplication).
			let builder = scope FoldingBuilder(mSlowDivOrRem);
			let truncDividend = builder.Cast(.Trunc, dividend, mBypassType);
			let truncDivisor = builder.Cast(.Trunc, divisor, mBypassType);
			let truncDiv = builder.Binary(.UDiv, truncDividend, truncDivisor);
			let truncRem = builder.Binary(.URem, truncDividend, truncDivisor);
			let extDiv = builder.Cast(.ZExt, truncDiv, SlowType);
			let extRem = builder.Cast(.ZExt, truncRem, SlowType);
			return .Ok(QuotRemPair(extDiv, extRem));
		}
		if (divisor is ConstantInt)
		{
			// If the divisor is not a constant, DAGCombiner will convert it to a
			// multiplication by a magic constant.  It isn't clear if it is worth
			// introducing control flow to get a narrower multiply.
			return .Err;
		}
		// After Constant Hoisting pass, long constants may be represented as
		// bitcast instructions. As a result, some constants may look like an
		// instruction at first, and an additional check is necessary to find out if
		// an operand is actually a constant.
		let bci = InstCast.AsBitCastInst(divisor);
		if (bci != null)
		{
			if ((bci.mParent == mSlowDivOrRem.mParent) && (bci.GetOperand(0) is ConstantInt))
				return .Err;
		}
		let builder = scope FoldingBuilder(mMainBB.Context);
		builder.SetInsertPoint(mMainBB);
		builder.mLocation = mSlowDivOrRem.DebugLoc;
		if (dividendShort && !IsSignedOp)
		{
			// If the division is unsigned and Dividend is known to be short, then
			// either
			// 1) Divisor is less or equal to Dividend, and the result can be computed
			//    with a short division.
			// 2) Divisor is greater than Dividend. In this case, no division is needed
			//    at all: The quotient is 0 and the remainder is equal to Dividend.
			// So instead of checking at runtime whether Divisor fits into BypassType,
			// we emit a runtime check to differentiate between these two cases. This
			// lets us entirely avoid a long div.
			// Split the basic block before the div/rem.
			let successorBB = BasicBlockUtils.SplitBasicBlock(mSlowDivOrRem);
			// Remove the unconditional branch from MainBB to SuccessorBB.
			mMainBB.mLast.EraseFromParent();
			QuotRemWithBB main = default;
			main.mBB = mMainBB;
			main.mQuotient = Constant.NullValue(SlowType);
			main.mRemainder = dividend;
			let fast = CreateFastBB(successorBB);
			let result = CreateDivRemPhiNodes(fast, main, successorBB);
			let cmpV = builder.Compare(.IUGE, dividend, divisor);
			builder.CondBr(cmpV, fast.mBB, successorBB);
			return result;
		}
		else
		{
			// General case. Create both slow and fast div/rem pairs and choose one of
			// them at runtime.
			// Split the basic block before the div/rem.
			let successorBB = BasicBlockUtils.SplitBasicBlock(mSlowDivOrRem);
			// Remove the unconditional branch from MainBB to SuccessorBB.
			mMainBB.mLast.EraseFromParent();
			let fast = CreateFastBB(successorBB);
			let slow = CreateSlowBB(successorBB);
			let result = CreateDivRemPhiNodes(fast, slow, successorBB);
			let cmpV = InsertOperandRuntimeCheck(dividendShort ? null : dividend, divisorShort ? null : divisor);
			builder.CondBr(cmpV, fast.mBB, slow.mBB);
			return result;
		}
	}

	/// This optimization identifies DIV/REM instructions in a BB that can be
	/// profitably bypassed and carried out with a shorter, faster divide.
	public static bool Run(BasicBlock bb, Dictionary<int, int> bypassWidths)
	{
		let perBBDivCache = scope List<CacheEntry>();
		var madeChange = false;
		var next = bb.mFirst;
		while (next != null)
		{
			// We may add instructions immediately after I, but we want to skip over
			// them.
			let i = next;
			next = next.mNext;
			// Ignore dead code to save time and avoid bugs.
			if (!i.HasUses)
				continue;
			let task = scope Self(i, bypassWidths);
			let replacement = task.GetReplacement(perBBDivCache);
			if (replacement != null)
			{
				i.ReplaceAllUsesWith(replacement);
				i.EraseFromParent();
				madeChange = true;
			}
		}
		// Above we eagerly create divs and rems, as pairs, so that we can efficiently
		// create divrem machine instructions.  Now erase any unused divs / rems so we
		// don't leave extra instructions sitting around.
		let results = scope WeakValueList();
		for (let entry in perBBDivCache)
		{
			results.Add(entry.mPair.mQuotient);
			results.Add(entry.mPair.mRemainder);
		}
		while (!results.IsEmpty)
		{
			let value = results.PopBack();
			if (value != null)
				Local.RecursivelyDeleteTriviallyDeadInstructions(value);
		}
		return madeChange;
	}
}
