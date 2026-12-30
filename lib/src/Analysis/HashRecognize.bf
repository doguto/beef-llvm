// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/HashRecognize.cpp and llvm/include/llvm/Analysis/HashRecognize.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using static BeefLLVM.Analysis.SCEVPatternMatch;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Analysis;

/// A loop that divides by a polynomial over GF(2), one bit per iteration, as for a cyclic redundancy check.
struct PolynomialInfo
{
	/// The number of bits processed.
	public int mTripCount;
	/// The initial CRC.
	public Value mStart;
	public APInt mPolynomial;
	/// The CRC at the end of an iteration.
	public Instruction mComputed;
	/// The most significant bit goes first.
	public bool mIsBigEndian;
	/// The data, if it is not combined with the initial CRC already.
	public Value mData;
}

/// Recognizes loops that compute a CRC bit by bit.
class HashRecognize
{
	/// A phi node with the operation that makes its next value. In a simple recurrence mStep is the other operand of that.
	/// In a conditional one it is a select between values that both come from the operation.
	struct Recurrence
	{
		public PHINode mPhi;
		public Instruction mOperation;
		public Value mStart, mStep;
		public APInt? mConstant;

		public bool IsFound => mOperation != null;
	}

	Loop mLoop;
	ScalarEvolution mEvolution;

	public this(Loop loop, ScalarEvolution evolution)
	{
		mLoop = loop;
		mEvolution = evolution;
	}

	/// Adds the operands of inst inside of the loop.
	void AddOperands(Instruction inst, List<Instruction> work)
	{
		for (int i < inst.NumOperands)
		{
			let operand = inst.GetOperand(i) as Instruction;
			if ((operand != null) && mLoop.Contains(operand.mParent))
				work.Add(operand);
		}
	}

	/// The block computes something that the roots do not need, or they need something from outside.
	bool HasStrayInstructions(List<Instruction> roots)
	{
		let visited = scope HashSet<Instruction>();
		let work = scope List<Instruction>(roots.GetEnumerator());
		while (!work.IsEmpty)
		{
			let inst = work.PopBack();
			if (!visited.Add(inst) || (inst.mOpcode == .PHI))
				continue;
			for (int i < inst.NumOperands)
			{
				if (let operand = inst.GetOperand(i) as Instruction)
				{
					if (!mLoop.Contains(operand.mParent))
						return true;
					work.Add(operand);
				}
			}
		}
		int count = 0;
		for (let inst in mLoop.Latch.Instructions)
			count++;
		return count != visited.Count;
	}

	/// The operation on the phi node that inst is computed from. Also finds the constant of the only xor with one on the way,
	/// and fails if there are more.
	Instruction FindOperation(ref Recurrence recurrence, Instruction inst)
	{
		let work = scope List<Instruction>()..Add(inst);
		while (!work.IsEmpty)
		{
			let current = work.PopBack();
			if (current.mOpcode == .PHI)
				continue;
			if (Match(current, m_c_BinOp(m_Value(), m_Specific(recurrence.mPhi))))
				return current;
			if (current.mOpcode == .Xor)
			{
				if (recurrence.mConstant.HasValue)
					return null;
				APInt constant = default;
				if (Match(current, m_c_BinOp(m_APInt(ref constant), m_Value())))
					recurrence.mConstant = constant;
			}
			AddOperands(current, work);
		}
		return null;
	}

	bool MatchConditional(PHINode phi, ref Recurrence recurrence)
	{
		recurrence.mPhi = phi;
		if (phi.NumIncoming != 2)
			return false;
		for (int i < 2)
		{
			let select = phi.GetIncomingValue(i) as Instruction;
			if ((select == null) || (select.mOpcode != .Select) || !(select.GetOperand(0) is CmpInst))
				continue;
			let ifTrue = select.GetOperand(1) as Instruction, ifFalse = select.GetOperand(2) as Instruction;
			if ((ifTrue == null) || (ifFalse == null))
				continue;
			let operation = FindOperation(ref recurrence, ifTrue);
			let other = FindOperation(ref recurrence, ifFalse);
			if ((operation == null) || (operation != other) || !recurrence.mConstant.HasValue)
				return false;
			recurrence.mOperation = operation;
			recurrence.mStart = phi.GetIncomingValue(1 - i);
			recurrence.mStep = select;
			return true;
		}
		return false;
	}

	/// Finds the recurrence of the CRC and, if there is one, that of the data. False if there are other phi nodes.
	bool FindRecurrences(PHINode induction, out Recurrence data, out Recurrence crc)
	{
		data = default;
		crc = default;
		int count = 0;
		for (let phi in mLoop.Latch.Phis)
			count++;
		if ((count != 2) && (count != 3))
			return false;
		for (let phi in mLoop.Latch.Phis)
		{
			if (phi == induction)
				continue;
			if (!data.IsFound && ValueTracking.MatchSimpleRecurrence(phi, ref data.mOperation, ref data.mStart, ref data.mStep))
				data.mPhi = phi;
			if (!crc.IsFound)
				MatchConditional(phi, ref crc);
		}
		return (count == 2) || (data.IsFound && crc.IsFound);
	}

	/// The step of the CRC has to select the value without the polynomial if the bit that is shifted out is clear.
	static bool IsBitCheckWellFormed(Recurrence crc, Recurrence data, bool isBigEndian)
	{
		let select = (Instruction)crc.mStep;
		SameSignPredicate predicate = default;
		Value left = null;
		APInt right = default;
		if (!Match(select.GetOperand(0), m_ICmp(ref predicate, m_Value(ref left), m_APInt(ref right))))
			return false;
		// Without a recurrence of data that part of the pattern matches nothing.
		let source = m_CombineOr(m_Specific(crc.mPhi),
			m_c_Xor(m_ZExtOrTruncOrSelf(m_Specific(crc.mPhi)), m_ZExtOrTruncOrSelf(m_Specific(data.mPhi))));
		if (isBigEndian ? !Match(left, source) : !Match(left, m_c_And(source, m_One())))
			return false;

		let width = right.Width;
		let allowed = ConstantRange.MakeAllowedICmpRegion(predicate.mPredicate, ConstantRange(right));
		let bitIsClear = ConstantRange(APInt.Zero(width), isBigEndian ? APInt.SignedMin(width) : APInt(width, 1));
		Value ifClear, ifSet;
		if (allowed == bitIsClear)
		{
			ifClear = select.GetOperand(1);
			ifSet = select.GetOperand(2);
		}
		else if (allowed.Inverse() == bitIsClear)
		{
			ifClear = select.GetOperand(2);
			ifSet = select.GetOperand(1);
		}
		else
			return false;
		return (ifClear == crc.mOperation) && Match(ifSet, m_c_Xor(m_Specific(crc.mOperation), m_SpecificInt(crc.mConstant.Value)));
	}

	/// The condition of the select depends on an xor of the two phi nodes, casts aside.
	bool DependsOnXor(Instruction select, PHINode a, PHINode b)
	{
		let work = scope List<Instruction>()..Add((Instruction)select.GetOperand(0));
		while (!work.IsEmpty)
		{
			let inst = work.PopBack();
			if (inst.mOpcode == .PHI)
				continue;
			if (Match(inst, m_c_Xor(m_ZExtOrTruncOrSelf(m_Specific(a)), m_ZExtOrTruncOrSelf(m_Specific(b)))))
				return true;
			AddOperands(inst, work);
		}
		return false;
	}

	/// True for a multiplication by two, false for a division by two, null for anything else.
	bool? IsBigEndianShift(Value value)
	{
		if (!value.mType.IsInteger)
			return null;
		let s = mEvolution.GetSCEV(value);
		if (Match(s, m_scev_UDiv(m_SCEV(), m_scev_SpecificInt(2))))
			return false;
		if (Match(s, m_scev_Mul(m_scev_SpecificInt(2), m_SCEV())))
			return true;
		return null;
	}

	/// Returns null on success, or why the loop does not compute a CRC.
	public String Recognize(out PolynomialInfo info)
	{
		info = default;
		if (!mLoop.IsInnermost)
			return "Loop is not innermost";
		let latch = mLoop.Latch, exit = mLoop.ExitBlock;
		let induction = mLoop.CanonicalInductionVariable;
		if ((latch == null) || (exit == null) || (induction == null) || (mLoop.mBlocks.Count != 1))
			return "Loop not in canonical form";
		let tripCount = mEvolution.GetSmallConstantTripCount(mLoop);
		if ((tripCount == 0) || (tripCount % 8 != 0))
			return "Unable to find a small constant byte-multiple trip count";
		if (!FindRecurrences(induction, var data, var crc))
			return "Found stray PHI";
		if (!crc.IsFound)
			return "Unable to find conditional recurrence";
		let isBigEndian = IsBigEndianShift(crc.mOperation);
		if (!isBigEndian.HasValue)
			return "Loop with non-unit bitshifts";
		let select = (Instruction)crc.mStep;
		if (data.IsFound)
		{
			if (IsBigEndianShift(data.mOperation) != isBigEndian)
				return "Loop with non-unit bitshifts";
			// Each is used by its shift and by the xor, or by a cast for that.
			if (!crc.mPhi.HasNUses(2) || !data.mPhi.HasNUses(2) || (GetUniqueUndroppableUser(data.mOperation) != data.mPhi))
				return "Recurrences have stray uses";
			if (!DependsOnXor(select, data.mPhi, crc.mPhi))
				return "Recurrences not intertwined with XOR";
		}
		let bits = (data.IsFound ? data.mStart : crc.mStart).mType.BitWidth;
		if (tripCount > bits)
			return "Loop iterations exceed bitwidth of data";
		// The loop is in LCSSA form.
		bool isUsed = false;
		for (let use in select.Uses)
		{
			if (let user = use.mUser as Instruction)
				isUsed |= user.mParent == exit;
		}
		if (!isUsed)
			return "Unable to find use of computed value in loop exit block";
		if (!IsBitCheckWellFormed(crc, data, isBigEndian.Value))
			return "Malformed significant-bit check";
		let roots = scope List<Instruction>();
		roots.Add(select);
		roots.Add((Instruction)induction.GetValueFor(latch));
		roots.Add((Instruction)latch.Terminator.GetOperand(0));
		roots.Add(latch.Terminator);
		if (data.IsFound)
			roots.Add(data.mOperation);
		if (HasStrayInstructions(roots))
			return "Found stray unvisited instructions";
		info = .() { mTripCount = tripCount, mStart = crc.mStart, mPolynomial = crc.mConstant.Value, mComputed = select,
			mIsBigEndian = isBigEndian.Value, mData = data.mStart };
		return null;
	}

	static User GetUniqueUndroppableUser(Value value)
	{
		User result = null;
		for (let use in value.Uses)
		{
			if ((use.mUser as CallBase)?.IsDroppable == true)
				continue;
			if ((result != null) && (result != use.mUser))
				return null;
			result = use.mUser;
		}
		return result;
	}

	/// The effect of each byte on the CRC, computed after Sarwate.
	public static void GetTable(APInt polynomial, bool isBigEndian, ref APInt[256] table)
	{
		let width = polynomial.Width;
		let zero = APInt.Zero(width);
		table[0] = zero;
		if (isBigEndian)
		{
			var crc = APInt.SignedMin(width);
			for (int i = 1; i < 256; i <<= 1)
			{
				crc = crc.Shl(1) ^ (crc.IsNegative ? polynomial : zero);
				for (int j < i)
					table[i + j] = crc ^ table[j];
			}
			return;
		}
		var crc = APInt(width, 1);
		for (int i = 128; i != 0; i >>= 1)
		{
			crc = crc.LShr(1) ^ (crc[0] ? polynomial : zero);
			for (int j = 0; j < 256; j += i << 1)
				table[i + j] = crc ^ table[j];
		}
	}

	static void Print(Value value, String text)
	{
		if (let inst = value as Instruction)
			AsmWriter.PrintInstruction(inst, text);
		else
			value.ToString(text);
		text.Append("\n");
	}

	static void PrintLocation(MDNode location, String text)
	{
		let scopeNode = DebugInfo.GetNode(location, "scope");
		if (let file = DebugInfo.GetNode(scopeNode, "file")?.GetField("filename")?.mText)
			text.Append(StringView(file)..Trim('"'));
		text.AppendF($":{DebugInfo.GetNumber(location, "line")}");
		let column = DebugInfo.GetNumber(location, "column");
		if (column != 0)
			text.AppendF($":{column}");
		if (let inlinedAt = DebugInfo.GetNode(location, "inlinedAt"))
		{
			text.Append(" @[ ");
			PrintLocation(inlinedAt, text);
			text.Append(" ]");
		}
	}

	public override void ToString(String text)
	{
		if (!mLoop.IsInnermost)
			return;
		let func = mLoop.Header.mFunc;
		text.AppendF($"HashRecognize: Checking a loop in '{func.Name}' from ");
		if (let location = mLoop.StartLocation)
			PrintLocation(location, text);
		else
			text.Append(func.mModule.mIdentifier);
		text.Append("\n");
		let failure = Recognize(let info);
		if (failure != null)
		{
			text.AppendF($"Did not find a hash algorithm\nReason: {failure}\n");
			return;
		}
		text.AppendF($"Found{info.mIsBigEndian ? " big-endian " : " little-endian "}CRC-{info.mPolynomial.Width} loop with trip count {info.mTripCount}\n");
		text.Append("  Initial CRC: ");
		Print(info.mStart, text);
		text.Append("  Generating polynomial: ");
		info.mPolynomial.ToString(text, 10, false);
		text.Append("\n  Computed CRC: ");
		Print(info.mComputed, text);
		if (info.mData != null)
		{
			text.Append("  Auxiliary data: ");
			Print(info.mData, text);
		}
		text.Append("  Computed CRC lookup table:\n");
		APInt[256] table = default;
		GetTable(info.mPolynomial, info.mIsBigEndian, ref table);
		for (int i < 256)
		{
			table[i].ToString(text, 10, false);
			text.Append((i % 16 == 15) ? '\n' : ' ');
		}
	}
}

/// print<hash-recognize>
class HashRecognizePrinterPass : LoopPass
{
	public override bool IsRequired => true;

	public override bool Run(Loop loop, LoopPassContext context)
	{
		Console.Error.Write(scope HashRecognize(loop, context.mEvolution).ToString(.. scope .()));
		return false;
	}
}
