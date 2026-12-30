// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/Reassociate.cpp and llvm/include/llvm/Transforms/Scalar/Reassociate.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// reassociate: orders the operands of commutative expressions so that constants fold and equal parts meet, as in
/// 4 + (x + 5) -> x + (4 + 5).
///
/// Every value gets a rank: 0 for constants, then arguments, then instructions in reverse post order, so values from
/// inner loops rank higher than those from outside. Operands are sorted by falling rank.
class ReassociatePass : FunctionPass
{
	/// An operand of the expression being worked on.
	struct Entry : this(uint32 mRank, Value mValue);

	/// Instructions to look at again, in order of insertion, without duplicates.
	class RedoList
	{
		/// Removed ones leave null behind.
		List<Instruction> mItems = new .() ~ delete _;
		Dictionary<Instruction, int> mPositions = new .() ~ delete _;
		int mStart;

		public bool IsEmpty => mPositions.IsEmpty;

		public void Add(Instruction inst)
		{
			if (mPositions.TryAdd(inst, mItems.Count))
				mItems.Add(inst);
		}

		public void Remove(Instruction inst)
		{
			if (mPositions.GetAndRemove(inst) case .Ok(let pair))
				mItems[pair.value] = null;
			if (IsEmpty)
			{
				mItems.Clear();
				mStart = 0;
			}
		}

		public Instruction PopFront()
		{
			while (mItems[mStart] == null)
				mStart++;
			let inst = mItems[mStart];
			Remove(inst);
			return inst;
		}

		public Instruction PopBack()
		{
			while (mItems.Back == null)
				mItems.PopBack();
			let inst = mItems.Back;
			Remove(inst);
			return inst;
		}

		public void CopyTo(RedoList other)
		{
			for (let inst in mItems)
			{
				if (inst != null)
					other.Add(inst);
			}
		}
	}

	/// Two operands of the same kind of operation, in either order.
	struct Pair : IHashable
	{
		Opcode mOpcode;
		Value mA, mB;

		public this(Opcode opcode, Value a, Value b)
		{
			mOpcode = opcode;
			bool swap = Address(b) < Address(a);
			mA = swap ? b : a;
			mB = swap ? a : b;
		}

		static int Address(Value value) => (int)Internal.UnsafeCastToPtr(value) >> 4;
		public int GetHashCode() => (Address(mA) &* 31 &+ Address(mB)) &* 31 &+ (int)mOpcode;
		public static bool operator==(Self a, Self b) => (a.mOpcode == b.mOpcode) && (a.mA == b.mA) && (a.mB == b.mB);
	}

	/// Longer expressions are not searched for pairs, which takes quadratic time.
	const int cMaxPairedOperands = 10;

	Dictionary<BasicBlock, uint32> mBlockRanks = new .() ~ delete _;
	Dictionary<Value, uint32> mRanks = new .() ~ delete _;
	RedoList mRedo = new .() ~ delete _;
	/// How many expressions have both operands.
	Dictionary<Pair, int> mPairs = new .() ~ delete _;
	/// Addresses in mPairs may come back for new instructions, to which the counts do not apply.
	HashSet<Value> mErased = new .() ~ delete _;
	bool mChanged;

	/// Floating-point operations may be reordered only with these flags. Unlike Instruction.IsAssociative this holds
	/// for subtractions as well.
	static bool HasAssociativeFlags(Instruction inst) => inst.HasAllowReassoc && inst.HasNoSignedZeros;

	/// The value as an operation that may be taken apart: of one of the kinds given, with a single use.
	static Instruction AsReassociable(Value value, Opcode opcode, Opcode? otherOpcode = null)
	{
		let inst = value as Instruction;
		if ((inst == null) || !inst.IsBinaryOp || !inst.HasOneUse || ((inst.mOpcode != opcode) && (inst.mOpcode != otherOpcode)))
			return null;
		return (!inst.IsFPMathOperator || HasAssociativeFlags(inst)) ? inst : null;
	}

	static Instruction FirstUser(Instruction inst) => (Instruction)inst.mUseList?.mUser;
	static bool IsNegation(Value value) => Match(value, m_Neg(m_Value())) || Match(value, m_FNeg(m_Value()));

	void BuildRanks(IRFunction func, List<BasicBlock> blocks)
	{
		uint32 rank = 2;
		for (let argument in func.mArgs)
			mRanks[argument] = ++rank;
		for (let block in blocks)
		{
			var blockRank = (++rank) << 16;
			mBlockRanks[block] = blockRank;
			// Instructions that cannot move get different ranks within the block.
			for (let inst in block.Instructions)
			{
				if (ValueTracking.MayHaveNonDefUseDependency(inst))
					mRanks[inst] = ++blockRank;
			}
		}
	}

	uint32 GetRank(Value value)
	{
		if (mRanks.TryGetValue(value, let known))
			return known;
		let inst = value as Instruction;
		if (inst == null)
			return 0;
		// One more than the highest operand. Phi nodes have a rank already, so this ends.
		uint32 rank = 0;
		let maxRank = mBlockRanks.GetValueOrDefault(inst.mParent);
		for (int i = 0; (i < inst.NumOperands) && (rank != maxRank); i++)
			rank = Math.Max(rank, GetRank(inst.GetOperand(i)));
		// x, -x and ~x share a rank so that they become neighbours.
		if (!Match(inst, m_Not(m_Value())) && !IsNegation(inst))
			rank++;
		mRanks[inst] = rank;
		return rank;
	}

	Entry MakeEntry(Value value) => .(GetRank(value), value);

	/// Puts constants on the right and sorts other operands by rising rank.
	void CanonicalizeOperands(Instruction inst)
	{
		let lhs = inst.GetOperand(0), rhs = inst.GetOperand(1);
		if ((lhs == rhs) || (rhs is Constant))
			return;
		if ((lhs is Constant) || (GetRank(rhs) < GetRank(lhs)))
		{
			inst.SwapOperands(0, 1);
			mChanged = true;
		}
	}

	/// Counts in how many expressions each pair of operands appears.
	void BuildPairs(List<BasicBlock> blocks)
	{
		let worklist = scope List<Value>(), operands = scope List<Value>();
		let seen = scope HashSet<Pair>();
		for (let block in blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!inst.IsBinaryOp || !inst.IsAssociative)
					continue;
				// Only roots of expressions count.
				if (inst.HasOneUse && (FirstUser(inst).mOpcode == inst.mOpcode))
					continue;
				worklist..Clear()..Add(inst.GetOperand(0))..Add(inst.GetOperand(1));
				operands.Clear();
				while (!worklist.IsEmpty && (operands.Count <= cMaxPairedOperands))
				{
					let value = worklist.PopBack();
					let inner = value as Instruction;
					if ((inner == null) || (inner.mOpcode != inst.mOpcode) || !inner.HasOneUse)
					{
						operands.Add(value);
						continue;
					}
					// Unreachable code may refer to itself.
					for (int i < 2)
					{
						if (inner.GetOperand(i) != inner)
							worklist.Add(inner.GetOperand(i));
					}
				}
				if (operands.Count > cMaxPairedOperands)
					continue;
				seen.Clear();
				for (int i < operands.Count)
				{
					for (int j = i + 1; j < operands.Count; j++)
					{
						let pair = Pair(inst.mOpcode, operands[i], operands[j]);
						if (!seen.Add(pair))
							continue;
						if (!mPairs.TryAdd(pair, 1))
							mPairs[pair]++;
					}
				}
			}
		}
	}

	int GetScore(Opcode opcode, Value a, Value b)
	{
		if (!mPairs.TryGetValue(.(opcode, a, b), let score) || mErased.Contains(a) || mErased.Contains(b))
			return 0;
		return score;
	}

	void Forget(Instruction inst)
	{
		mRanks.Remove(inst);
		mRedo.Remove(inst);
		mErased.Add(inst);
	}

	/// Erases a dead instruction. Operands without further uses go to the list.
	void EraseDead(Instruction inst, RedoList list)
	{
		let operands = scope List<Value>()..AppendRange(inst.Operands);
		Forget(inst);
		list.Remove(inst);
		Local.SalvageDebugInfo(inst);
		inst.EraseFromParent();
		for (let operand in operands)
		{
			if (let source = operand as Instruction)
			{
				if (!source.HasUses)
					list.Add(source);
			}
		}
	}

	/// Erases a dead instruction and looks again at the expressions of its operands.
	void Erase(Instruction inst)
	{
		let operands = scope List<Value>()..AppendRange(inst.Operands);
		Forget(inst);
		Local.SalvageDebugInfo(inst);
		inst.EraseFromParent();
		let visited = scope HashSet<Instruction>();
		for (let operand in operands)
		{
			var source = operand as Instruction;
			if (source == null)
				continue;
			// The work happens at the root of an expression.
			let opcode = source.mOpcode;
			while (source.HasOneUse && (FirstUser(source).mOpcode == opcode) && visited.Add(source))
				source = FirstUser(source);
			// Instructions without rank are in unreachable code.
			if (mRanks.ContainsKey(source))
				mRedo.Add(source);
		}
		mChanged = true;
	}

	/// Looks through an expression for operations with negative floating-point constants.
	static void FindNegatible(Value value, List<Instruction> found)
	{
		let inst = value as Instruction;
		if ((inst == null) || !inst.HasOneUse || ((inst.mOpcode != .FMul) && (inst.mOpcode != .FDiv)))
			return;
		// Constants on the wrong side are left for a later visit.
		let lhs = inst.GetOperand(0), rhs = inst.GetOperand(1);
		if (Match(lhs, m_Constant()) && ((inst.mOpcode == .FMul) || Match(rhs, m_Constant())))
			return;
		APFloat number = default;
		if (((inst.mOpcode == .FDiv) && Match(lhs, m_APFloat(ref number)) && number.IsNegative) || (Match(rhs, m_APFloat(ref number)) && number.IsNegative))
			found.Add(inst);
		FindNegatible(lhs, found);
		FindNegatible(rhs, found);
	}

	/// Makes the constants below one operand of an fadd or fsub positive, and exchanges the two opcodes if the signs do
	/// not cancel. Returns the instruction that stands for inst now, or null if nothing changed.
	Instruction MakeConstantsPositive(Instruction inst, Instruction subtree, Value other)
	{
		let found = scope List<Instruction>();
		FindNegatible(subtree, found);
		if (found.IsEmpty)
			return null;
		// The new subtraction would be taken apart again, without end.
		let isOdd = found.Count % 2 == 1;
		if ((inst.mOpcode == .FAdd) && isOdd && ShouldBreakUpSubtract(inst))
			return null;
		for (let negatible in found)
		{
			for (int i < 2)
			{
				APFloat number = default;
				if (Match(negatible.GetOperand(i), m_APFloat(ref number)))
					negatible.SetOperand(i, ConstantFP.Get(negatible.mType, number.Abs()));
			}
		}
		mChanged = true;
		if (!isOdd)
			return inst;
		let builder = scope FoldingBuilder(inst);
		let result = builder.Binary((inst.mOpcode == .FSub) ? .FAdd : .FSub, other, subtree, default, inst.mFlags & .FastMath);
		inst.ReplaceAllUsesWith(result);
		mRedo.Add(inst);
		return result as Instruction;
	}

	/// x + (y * -c) -> x - (y * c) and the like, for more equal expressions.
	Instruction CanonicalizeNegativeConstants(Instruction start)
	{
		var inst = start;
		for (int step < 3)
		{
			if (inst.mOpcode != ((step == 2) ? .FSub : .FAdd))
				continue;
			let side = (step == 1) ? 0 : 1;
			let subtree = inst.GetOperand(side) as Instruction;
			if ((subtree != null) && subtree.HasOneUse)
				inst = MakeConstantsPositive(inst, subtree, inst.GetOperand(1 - side)) ?? inst;
		}
		return inst;
	}

	/// Notes that replacement took the place of inst, which is dead now.
	Instruction Replaced(Instruction inst, Instruction replacement)
	{
		mRedo.Add(inst);
		mChanged = true;
		return replacement;
	}

	/// A negation of a product that is not itself part of a product.
	static bool IsNegatedProduct(Instruction inst, Opcode product)
	{
		if (!IsNegation(inst) || (AsReassociable(inst.GetOperand(inst.IsBinaryOp ? 1 : 0), product) == null))
			return false;
		return !inst.HasOneUse || (AsReassociable(FirstUser(inst), product) == null);
	}

	/// Rewrites the instruction and, if it is the root of one, its expression. Erases nothing.
	void Optimize(Instruction start)
	{
		var inst = start;
		if (!inst.IsBinaryOp && !inst.IsUnaryOp)
			return;
		if ((inst.mOpcode == .Shl) && (inst.GetOperand(1) is ConstantInt))
		{
			if ((AsReassociable(inst.GetOperand(0), .Mul) != null) || (inst.HasOneUse && (AsReassociable(FirstUser(inst), .Mul, .Add) != null)))
				inst = Replaced(inst, ConvertShiftToMul(inst));
		}
		if (inst.IsCommutative)
			CanonicalizeOperands(inst);
		inst = CanonicalizeNegativeConstants(inst);
		if (inst.IsFPMathOperator && !HasAssociativeFlags(inst))
			return;
		// The order of conditions may come from short-circuit evaluation, which should stay as it is.
		if (inst.mType.IsIntOrIntVectorOf(1))
			return;
		if ((inst.mOpcode == .Or) && ShouldConvertOrToAdd(inst) && !IsLoadCombineCandidate(inst) &&
			(inst.IsDisjoint || ValueTracking.HaveNoCommonBitsSet(inst.GetOperand(0), inst.GetOperand(1), .(inst.DataLayout, inst))))
			inst = Replaced(inst, ConvertOrToAdd(inst));
		if ((inst.mOpcode == .Sub) || (inst.mOpcode == .FSub) || (inst.mOpcode == .FNeg))
		{
			if (ShouldBreakUpSubtract(inst))
				inst = Replaced(inst, BreakUpSubtract(inst));
			else if (IsNegatedProduct(inst, (inst.mOpcode == .Sub) ? .Mul : .FMul))
			{
				let product = LowerNegateToMultiply(inst);
				// The users may be able to use it now.
				RedoBinaryUsers(product);
				inst = Replaced(inst, product);
			}
		}
		if (!inst.IsAssociative)
			return;
		if (inst.HasOneUse)
		{
			// Inner nodes wait for the root, which avoids quadratic work.
			let user = FirstUser(inst);
			if (user.mOpcode == inst.mOpcode)
			{
				if ((user != inst) && (user.mParent == inst.mParent))
					mRedo.Add(user);
				return;
			}
			// A subtraction of a sum is taken apart first.
			if (((inst.mOpcode == .Add) && (user.mOpcode == .Sub)) || ((inst.mOpcode == .FAdd) && (user.mOpcode == .FSub)))
				return;
		}
		ReassociateExpression(inst);
	}

	/// Replaces the root of an expression by a value that is no longer one.
	void ReplaceRoot(Instruction root, Value value)
	{
		// This happens to expressions in unreachable code that refer to themselves.
		if (value == root)
			return;
		root.ReplaceAllUsesWith(value);
		mRedo.Add(root);
	}

	void ReassociateExpression(Instruction root)
	{
		let leaves = scope List<Leaf>();
		var flags = OverflowTracking();
		mChanged |= Linearize(root, leaves, ref flags);
		let entries = scope List<Entry>();
		for (let leaf in leaves)
		{
			let entry = MakeEntry(leaf.mValue);
			for (uint64 i = 0; i < leaf.mWeight; i++)
				entries.Add(entry);
		}
		SortEntries(entries);

		if (let value = OptimizeExpression(root, entries))
		{
			if (value != root)
			{
				if ((root.DebugLoc != null) && (let inst = value as Instruction))
					inst.DebugLoc = root.DebugLoc;
			}
			ReplaceRoot(root, value);
			return;
		}

		// Constants go to the innermost operation, except for the -1 of a product that is only added to something: there
		// the negation belongs on the outside, so that the addition can become a subtraction.
		if (root.HasOneUse)
		{
			let user = FirstUser(root).mOpcode;
			let number = entries.Back.mValue as ConstantInt;
			let fpNumber = entries.Back.mValue as ConstantFP;
			if (((root.mOpcode == .Mul) && (user == .Add) && (number != null) && number.mValue.IsAllOnes) ||
				((root.mOpcode == .FMul) && (user == .FAdd) && (fpNumber != null) && fpNumber.IsExactlyValue(-1.0)))
				entries.Insert(0, entries.PopBack());
		}
		if (entries.Count == 1)
		{
			let value = entries[0].mValue;
			if ((value != root) && (let inst = value as Instruction))
				inst.DebugLoc = root.DebugLoc;
			ReplaceRoot(root, value);
			return;
		}
		if ((entries.Count > 2) && (entries.Count <= cMaxPairedOperands))
			MoveCommonPairToEnd(root, entries);
		Rewrite(root, entries, flags);
	}

	/// Puts the pair of operands that occurs most often into the innermost operation, where CSE can find it.
	void MoveCommonPairToEnd(Instruction root, List<Entry> entries)
	{
		// Only values from the first block seen are considered, so that no unrelated parts of the function meet. The last
		// value does not count, as the innermost operation depends on the one before it. Values without a block belong to
		// the entry block.
		int limit = 0;
		BasicBlock first = null;
		for (int i = entries.Count - 2; i >= 0; i--)
		{
			let block = (entries[i].mValue as Instruction)?.mParent ?? root.Func.mFirst;
			if (first == null)
				first = block;
			else if (block != first)
			{
				limit = i + 1;
				break;
			}
		}
		int bestScore = 1;
		uint32 bestRank = 0;
		int bestA = 0, bestB = 0;
		for (int b = entries.Count - 1; b > limit; b--)
		{
			for (int a = b - 1; a >= limit; a--)
			{
				let score = GetScore(root.mOpcode, entries[a].mValue, entries[b].mValue);
				// Among equals, the pair that is available first wins.
				let rank = Math.Max(entries[a].mRank, entries[b].mRank);
				if ((score > bestScore) || ((score == bestScore) && (rank < bestRank)))
				{
					bestScore = score;
					bestRank = rank;
					bestA = a;
					bestB = b;
				}
			}
		}
		if (bestScore <= 1)
			return;
		let entryA = entries[bestA], entryB = entries[bestB];
		entries.RemoveAt(bestB);
		entries.RemoveAt(bestA);
		entries.Add(entryA);
		entries.Add(entryB);
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		// Without unreachable blocks, whose circular values could keep the pass busy forever.
		let blocks = GraphUtils.GetReversePostOrder(func.mFirst, .. scope List<BasicBlock>());
		mChanged = false;
		BuildRanks(func, blocks);
		BuildPairs(blocks);
		let dead = scope RedoList();
		for (let block in blocks)
		{
			Instruction next;
			for (var inst = block.mFirst; inst != null; inst = next)
			{
				if (Local.IsTriviallyDead(inst))
				{
					next = inst.mNext;
					Erase(inst);
				}
				else
				{
					Optimize(inst);
					next = inst.mNext;
				}
			}
			// What is dead goes first, as further uses keep operations from being rewritten.
			mRedo.CopyTo(dead);
			while (!dead.IsEmpty)
			{
				let inst = dead.PopBack();
				if (Local.IsTriviallyDead(inst))
				{
					EraseDead(inst, dead);
					mChanged = true;
				}
			}
			while (!mRedo.IsEmpty)
			{
				let inst = mRedo.PopFront();
				if (Local.IsTriviallyDead(inst))
					Erase(inst);
				else
					Optimize(inst);
			}
		}
		mBlockRanks.Clear();
		mRanks.Clear();
		mPairs.Clear();
		mErased.Clear();
		return mChanged ? .CFG() : .All();
	}
}
