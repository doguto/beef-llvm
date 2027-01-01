// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/IVDescriptors.cpp and llvm/include/llvm/Analysis/IVDescriptors.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.Analysis.SCEVPatternMatch;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Analysis;

enum RecurKind
{
	case None;
	case Add;
	case Sub;
	/// A chain of adds and subs
	case AddChainWithSubs;
	case Mul;
	case Or;
	case And;
	case Xor;
	case SMin;
	case SMax;
	case UMin;
	case UMax;
	case FAdd;
	case FMul;
	case FMin;
	case FMax;
	/// With the meaning of llvm.minnum and llvm.maxnum, including NaNs
	case FMinNum;
	case FMaxNum;
	case FMinimum;
	case FMaximum;
	case FMinimumNum;
	case FMaximumNum;
	/// Sum of products with llvm.fmuladd(a * b + sum)
	case FMulAdd;
	/// select(cmp(), x, y) where one of x and y is loop invariant and the other is the recurrence
	case AnyOf;
	/// select(icmp(), x, y) where one of x and y is a decreasing induction and the other is the recurrence
	case FindFirstIVSMin;
	case FindFirstIVUMin;
	/// The same with an increasing induction
	case FindLastIVSMax;
	case FindLastIVUMax;

	public bool IsInteger => ((this >= Add) && (this <= UMax)) || (this >= AnyOf);
	public bool IsFloatingPoint => (this != None) && !IsInteger;
	public bool IsIntMinMax => (this >= SMin) && (this <= UMax);
	public bool IsFPMinMaxNum => (this == FMinNum) || (this == FMaxNum);
	public bool IsFPMinMax => (this >= FMin) && (this <= FMaximumNum);
	public bool IsMinMax => IsIntMinMax || IsFPMinMax;
	public bool IsAnyOf => this == AnyOf;
	public bool IsFindFirstIV => (this == FindFirstIVSMin) || (this == FindFirstIVUMin);
	public bool IsFindLastIV => (this == FindLastIVSMax) || (this == FindLastIVUMax);
	public bool IsFindIV => IsFindFirstIV || IsFindLastIV;
	public bool IsSigned => (this == SMax) || (this == SMin) || (this == FindFirstIVSMin) || (this == FindLastIVSMax);

	public Opcode Opcode
	{
		get
		{
			switch (this)
			{
			case Sub: return .Sub;
			case AddChainWithSubs, Add: return .Add;
			case Mul: return .Mul;
			case Or: return .Or;
			case And: return .And;
			case Xor: return .Xor;
			case FMul: return .FMul;
			case FMulAdd, FAdd: return .FAdd;
			case SMax, SMin, UMax, UMin: return .ICmp;
			case FMax, FMin, FMaximum, FMinimum, FMaximumNum, FMinimumNum: return .FCmp;
			default: Runtime.FatalError("Unknown recurrence operation");
			}
		}
	}
}

/// A reduction: a header phi whose value passes through a chain of operations of one kind and is used outside of the loop only
/// in its final form.
class RecurrenceDescriptor
{
	/// What one instruction contributes to a chain
	public struct InstDesc
	{
		public bool mIsRecurrence;
		/// The last instruction in a min/max pattern (the select), or the current recurrence instruction otherwise.
		public Instruction mPatternInst;
		public RecurKind mKind;
		/// Does not allow reassociation.
		public Instruction mExactFPMathInst;

		public this(bool isRecurrence, Instruction inst, Instruction exact = null)
		{
			mIsRecurrence = isRecurrence;
			mPatternInst = inst;
			mKind = .None;
			mExactFPMathInst = exact;
		}

		public this(Instruction inst, RecurKind kind, Instruction exact = null)
		{
			mIsRecurrence = true;
			mPatternInst = inst;
			mKind = kind;
			mExactFPMathInst = exact;
		}
	}

	/// The last store of the running value to an address that does not change in the loop
	public MemoryInst mIntermediateStore;
	WeakValue mStartValue ~ delete _;
	/// The instruction whose value is used outside the loop.
	public Instruction mLoopExitInstr;
	public RecurKind mKind;
	/// The flags all operations have
	public FastMathFlags mFMF;
	/// First instance of non-reassociative floating-point in the use-chain
	public Instruction mExactFPMathInst;
	public IRType mType;
	/// The narrower type is extended by sign.
	public bool mIsSigned;
	/// Can be treated as an in-order reduction.
	public bool mIsOrdered;
	/// The phi has in-loop users outside the chain. This is relevant for min/max reductions that are part of a FindLastIV pattern.
	public bool mPhiHasUsesOutsideReductionChain;
	/// Instructions used for type-promoting the recurrence
	public HashSet<Instruction> mCastInsts = new .() ~ delete _;
	public int mMinWidthCastToRecurrenceType;

	this(Value start, RecurKind kind, IRType type)
	{
		mStartValue = new .(start);
		mKind = kind;
		mType = type;
	}

	public Value StartValue => mStartValue.Value;
	public Opcode Opcode => mKind.Opcode;
	public bool HasExactFPMath => mExactFPMathInst != null;

	/// The value that stands for "never found" in the vector form of a FindIV reduction.
	public Value SentinelValue
	{
		get
		{
			let type = StartValue.mType;
			return ConstantInt.Get(type, GetSentinel(mKind, mKind.IsSigned, type.BitWidth));
		}
	}

	static APInt GetSentinel(RecurKind kind, bool isSigned, int width)
	{
		if (kind.IsFindLastIV)
			return isSigned ? APInt.SignedMin(width) : APInt.Zero(width);
		return isSigned ? APInt.SignedMax(width) : APInt.AllOnes(width);
	}

	static bool AreAllUsesIn(Instruction inst, HashSet<Instruction> set)
	{
		for (let operand in inst.Operands)
		{
			if (!(operand is Instruction) || !set.Contains((Instruction)operand))
				return false;
		}
		return true;
	}

	static bool HasMultipleUsesOf(Instruction inst, HashSet<Instruction> insts, int maxNumUses)
	{
		int count = 0;
		for (let operand in inst.Operands)
		{
			if ((operand is Instruction) && insts.Contains((Instruction)operand))
				count++;
			if (count > maxNumUses)
				return true;
		}
		return false;
	}

	/// Looks through an 'and' that keeps the low bits of the phi: the reduction may have been promoted from a narrower type.
	static Instruction LookThroughAnd(PHINode phi, ref IRType type, HashSet<Instruction> visited, HashSet<Instruction> casts)
	{
		if (!phi.HasOneUse)
			return phi;
		APInt mask = default;
		Instruction inst = null;
		let user = (Instruction)phi.mUseList.mUser;
		// Matches either I & 2^x-1 or 2^x-1 & I. If we find a match, we update the type with a new integer type of the corresponding bit width.
		if (Match(user, m_And(m_Instruction(ref inst), m_APInt(ref mask))))
		{
			let bits = (mask + 1).ExactLogBase2;
			if (bits > 0)
			{
				type = phi.Context.GetInt(bits);
				visited.Add(phi);
				casts.Add(user);
				return user;
			}
		}
		return phi;
	}

	/// The minimal type that can hold the recurrence, and whether it is extended by sign.
	static IRType ComputeRecurrenceType(Instruction exit, DemandedBits demandedBits, AssumptionCache assumptions, DominatorTree tree, out bool isSigned)
	{
		isSigned = false;
		let layout = exit.Module.mDataLayout;
		let typeBits = (int)layout.SizeInBits(exit.mType);
		int width = typeBits;
		if (demandedBits != null)
		{
			// Use the demanded bits analysis to determine the bits that are live out of the exit instruction, rounding up to the nearest power of two.
			// If the use of demanded bits results in a smaller bit width, we know the value must be positive, because if this were not the case, the sign
			// bit would have been demanded.
			width = demandedBits.GetDemandedBits(exit).ActiveBits;
		}
		if ((width == typeBits) && (assumptions != null) && (tree != null))
		{
			// If demanded bits wasn't able to limit the bit width, we can try to use value tracking instead. This can be the case, for example, if the
			// value may be negative.
			width = typeBits - ValueTracking.ComputeNumSignBits(exit, layout, assumptions, null, tree);
			if (!ValueTracking.ComputeKnownBits(exit, layout).IsNonNegative)
			{
				// Make sure at least one sign bit is included in the result, so it will get properly sign-extended.
				isSigned = true;
				width++;
			}
		}
		return exit.Context.GetInt((width <= 1) ? 1 : 1 << (64 - MathExtras.CountLeadingZeros((uint64)width - 1)));
	}

	/// Collects casts from the recurrence type, and finds the narrowest type cast to it.
	static void CollectCasts(Loop loop, Instruction exit, IRType type, HashSet<Instruction> casts, ref int minWidth)
	{
		let worklist = scope List<Instruction>() { exit };
		let visited = scope HashSet<Instruction>();
		minWidth = uint32.MaxValue;
		while (!worklist.IsEmpty)
		{
			let value = worklist.PopBack();
			visited.Add(value);
			if (value.IsCast)
			{
				if (value.GetOperand(0).mType == type)
				{
					// If the source type of a cast instruction is equal to the recurrence type, it will be eliminated, and should be ignored in the
					// vectorizer cost model.
					casts.Add(value);
					continue;
				}
				if (value.mType == type)
				{
					// The minimum width is used by the vectorizer when finding the widest type for in-loop reductions without any loads/stores.
					minWidth = Math.Min(minWidth, value.GetOperand(0).mType.ScalarSizeInBits);
					continue;
				}
			}
			// Add all operands to the work list if they are loop-varying values that we haven't yet visited.
			for (let operand in value.Operands)
			{
				if (let inst = operand as Instruction)
				{
					if (loop.Contains(inst.mParent) && !visited.Contains(inst))
						worklist.Add(inst);
				}
			}
		}
	}

	/// Whether floating point operations can be done in their order without unsafe math.
	static bool CheckOrdered(RecurKind kind, Instruction exact, Instruction exit, PHINode phi)
	{
		// Currently only FAdd and FMulAdd are supported.
		if ((kind != .FAdd) && (kind != .FMulAdd))
			return false;
		if ((kind == .FAdd) && (exit.mOpcode != .FAdd))
			return false;
		if ((kind == .FMulAdd) && !IsFMulAdd(exit))
			return false;
		// Ensure the exit instruction has only one user other than the reduction PHI
		if ((exit != exact) || exit.HasNUsesOrMore(3))
			return false;
		// The only pattern accepted is the one in which the reduction PHI is used as one of the operands of the exit instruction
		if ((kind == .FAdd) && (exit.GetOperand(0) != phi) && (exit.GetOperand(1) != phi))
			return false;
		return (kind != .FMulAdd) || (exit.GetOperand(2) == phi);
	}

	public static bool IsFMulAdd(Instruction inst) => inst.IntrinsicID == .Fmuladd;

	static RecurrenceDescriptor GetMinMaxWithOutsideUsers(PHINode phi, RecurKind kind, Loop loop)
	{
		let latch = loop.Latch;
		if (latch == null)
			return null;
		let next = phi.GetValueFor(latch);
		if (phi.HasOneUse || !next.HasOneUse || !kind.IsIntMinMax)
			return null;
		Value a = null, b = null;
		bool isMatch;
		switch (kind)
		{
		case .UMax: isMatch = Match(next, m_UMax(m_Value(ref a), m_Value(ref b)));
		case .UMin: isMatch = Match(next, m_UMin(m_Value(ref a), m_Value(ref b)));
		case .SMax: isMatch = Match(next, m_SMax(m_Value(ref a), m_Value(ref b)));
		default: isMatch = Match(next, m_SMin(m_Value(ref a), m_Value(ref b)));
		}
		if (!isMatch || (a == b) || ((a != phi) && (b != phi)))
			return null;
		let result = new RecurrenceDescriptor(phi.GetValueFor(loop.Preheader), kind, phi.mType);
		result.mMinWidthCastToRecurrenceType = uint32.MaxValue;
		result.mPhiHasUsesOutsideReductionChain = true;
		return result;
	}

	/// Recognizes a reduction of a certain kind. Null if the phi is not one.
	public static RecurrenceDescriptor AddReductionVar(PHINode phi, RecurKind asked, Loop loop, FastMathFlags funcFMF, DemandedBits demandedBits = null,
		AssumptionCache assumptions = null, DominatorTree tree = null, ScalarEvolution evolution = null)
	{
		var kind = asked;
		if (phi.NumIncoming != 2)
			return null;
		// Reduction variables are only found in the loop header block.
		if (phi.mParent != loop.Header)
			return null;
		// Check for min/max reduction variables that feed other users in the loop.
		if (let result = GetMinMaxWithOutsideUsers(phi, kind, loop))
			return result;

		// Obtain the reduction start value from the value that comes from the loop preheader.
		let startValue = phi.GetValueFor(loop.Preheader);

		// ExitInstruction is the single value which is used outside the loop. We only allow for a single reduction value to be used outside the loop.
		// This includes users of the reduction, variables (which form a cycle which ends in the phi node).
		Instruction exitInst = null;
		// By the end of the algorithm this variable will be either empty or having intermediate reduction value stored in invariant address.
		MemoryInst intermediateStore = null;
		bool foundOperation = false;
		// We start with the PHI node and scan for all of the users of this instruction. All users must be instructions that can be used as reduction
		// variables (such as ADD). We must have a single out-of-block user. The cycle must include the original PHI.
		bool foundStartPhi = false;
		// To recognize min/max patterns formed by a icmp select sequence, we store the number of instruction we saw from the recognized min/max pattern, to
		// make sure we only see exactly the two instructions.
		int cmpSelectCount = 0;
		var desc = InstDesc(false, null);

		// Data used for determining if the recurrence has been type-promoted.
		var type = phi.mType;
		let casts = scope HashSet<Instruction>();
		Instruction start = phi;
		bool isSigned = false;
		let visited = scope HashSet<Instruction>();
		let worklist = scope List<Instruction>();

		// Return early if the recurrence kind does not match the type of Phi. If the recurrence kind is arithmetic, we attempt to look through AND operations
		// resulting from the type promotion performed by InstCombine. Vector operations are not limited to the legal integer widths, so we may be able to
		// evaluate the reduction in the narrower width. Check the scalar type to handle both scalar and vector types.
		if (type.IsFPOrFPVector)
		{
			if (!kind.IsFloatingPoint)
				return null;
		}
		else if (type.IsIntOrIntVector)
		{
			if (!kind.IsInteger)
				return null;
			if (!kind.IsMinMax)
				start = LookThroughAnd(phi, ref type, visited, casts);
		}
		else
		{
			// Pointer min/max may exist, but it is not supported as a reduction op.
			return null;
		}

		worklist.Add(start);
		visited.Add(start);

		// Start with all flags set because we will intersect this with the reduction flags from all the reduction operations.
		var flags = FastMathFlags.Fast;
		// The first instruction in the use-def chain of the Phi node that requires exact floating point operations.
		Instruction exact = null;

		// A value in the reduction can be used:
		//  - By the reduction:
		//      - Reduction operation:
		//        - One use of reduction value (safe).
		//        - Multiple use of reduction value (not safe).
		//      - PHI:
		//        - All uses of the PHI must be the reduction (safe).
		//        - Otherwise, not safe.
		//  - By instructions outside of the loop (safe).
		//      * One value may have several outside users, but all outside uses must be of the same value.
		//  - By store instructions with a loop invariant address (safe with the following restrictions):
		//      * If there are several stores, all must have the same address.
		//      * Final value should be stored in that loop invariant address.
		//  - By an instruction that is not part of the reduction (not safe).
		//    This is either:
		//      * An instruction type other than PHI or the reduction operation.
		//      * A PHI in the header other than the initial PHI.
		while (!worklist.IsEmpty)
		{
			let cur = worklist.PopBack();
			// Store instructions are allowed iff it is the store of the reduction value to the same loop invariant memory location.
			if (cur.mOpcode == .Store)
			{
				let store = (MemoryInst)cur;
				if (evolution == null)
					return null;
				let pointer = evolution.GetSCEV(store.Pointer);
				// Check it is the same address as previous stores
				if ((intermediateStore != null) && (evolution.GetSCEV(intermediateStore.Pointer) != pointer))
					return null;
				if (!evolution.IsLoopInvariant(pointer, loop))
					return null;
				// IntermediateStore is always the last store in the loop.
				intermediateStore = store;
				continue;
			}

			// If the instruction has no users then this is a broken chain and can't be a reduction variable.
			if (!cur.HasUses)
				return null;
			let isPhi = cur is PHINode;
			let isSelect = cur.mOpcode == .Select;
			let isCompare = cur is CmpInst;

			// A header PHI use other than the original PHI.
			if ((cur != phi) && isPhi && (cur.mParent == phi.mParent))
				return null;

			// Reductions of instructions such as Div, and Sub is only possible if the LHS is the reduction variable.
			if (!cur.IsCommutative && !isPhi && !isSelect && !isCompare)
			{
				let left = cur.GetOperand(0) as Instruction;
				if ((left == null) || !visited.Contains(left))
					return null;
			}

			// Any reduction instruction must be of one of the allowed kinds. We ignore the starting value (the Phi or an AND instruction if the Phi has been
			// type-promoted).
			if (cur != start)
			{
				desc = DescribeInst(loop, phi, cur, kind, desc, funcFMF, evolution);
				exact = exact ?? desc.mExactFPMathInst;
				if (!desc.mIsRecurrence)
					return null;
				// FIXME: FMF is allowed on phi, but propagation is not handled correctly.
				if (InstCast.IsFPMathOperator(desc.mPatternInst) && !isPhi)
				{
					var current = desc.mPatternInst.FastMathFlags;
					if (desc.mPatternInst.mOpcode == .Select)
					{
						// Accept FMF on either fcmp or select of a min/max idiom.
						// TODO: This is a hack to work-around the fact that FMF may not be assigned/propagated correctly. If that problem is fixed or we
						//       standardize on fmin/fmax via intrinsics, this can be removed.
						if (let compare = InstCast.AsFCmpInst(desc.mPatternInst.GetOperand(0)))
							current = current | compare.FastMathFlags;
					}
					flags = flags & current;
				}
				// Update this reduction kind if we matched a new instruction.
				if (desc.mKind != .None)
					kind = desc.mKind;
			}

			// A conditional reduction operation must only have 2 or less uses in VisitedInsts.
			if (isSelect && ((kind == .FAdd) || (kind == .FMul)) && HasMultipleUsesOf(cur, visited, 2))
				return null;
			// A reduction operation must only have one use of the reduction value.
			if (!isPhi && !isSelect && !kind.IsMinMax && !kind.IsAnyOf && HasMultipleUsesOf(cur, visited, 1))
				return null;
			// All inputs to a PHI node must be a reduction value.
			if (isPhi && (cur != phi) && !ArePhiUsesIn((PHINode)cur, visited))
				return null;

			if (kind.IsIntMinMax && ((cur.mOpcode == .ICmp) || isSelect))
				cmpSelectCount++;
			if (kind.IsFPMinMax && ((cur.mOpcode == .FCmp) || isSelect))
				cmpSelectCount++;
			if (kind.IsAnyOf && isSelect)
				cmpSelectCount++;

			foundOperation |= !isPhi && (cur != start);

			// Process users of current instruction. Push non-PHI nodes after PHI nodes onto the stack. This way we are going to have seen all inputs to PHI
			// nodes once we get to them.
			let others = scope List<Instruction>();
			for (let use in cur.Uses)
			{
				let user = (Instruction)use.mUser;
				// If the user is a call to llvm.fmuladd then the instruction can only be the final operand.
				if (IsFMulAdd(user) && ((cur == user.GetOperand(0)) || (cur == user.GetOperand(1))))
					return null;

				// Check if we found the exit user.
				if (!loop.Contains(user.mParent))
				{
					// If we already know this instruction is used externally, move on to the next user.
					if (exitInst == cur)
						continue;
					// Exit if you find multiple values used outside or if the header phi node is being used. In this case the user uses the value of the
					// previous iteration, in which case we would loose "VF-1" iterations of the reduction operation if we vectorize.
					if ((exitInst != null) || (cur == phi))
						return null;
					// The instruction used by an outside user must be the last instruction before we feed back to the reduction phi. Otherwise, we loose
					// VF-1 operations on the value.
					if ((phi.GetIncomingValue(0) != cur) && (phi.GetIncomingValue(1) != cur))
						return null;
					exitInst = cur;
					continue;
				}

				// Process instructions only once (termination). Each reduction cycle value must only be used once, except by phi nodes and min/max reductions
				// which are represented as a cmp followed by a select.
				if (visited.Add(user))
				{
					if (user is PHINode)
						worklist.Add(user);
					else
					{
						// Reduction variable chain can only be stored somewhere but it can't be used as an address.
						if ((user.mOpcode == .Store) && (((MemoryInst)user).Pointer == cur))
							return null;
						others.Add(user);
					}
				}
				else if (!(user is PHINode))
				{
					if (!(user is CmpInst) && (user.mOpcode != .Select))
						return null;
					if (!DescribeConditional(user).mIsRecurrence && !DescribeAnyOf(loop, phi, user, .(false, null)).mIsRecurrence &&
						!DescribeMinMax(user, kind, .(false, null)).mIsRecurrence)
						return null;
				}
				// Remember that we completed the cycle.
				if (user == phi)
					foundStartPhi = true;
			}
			worklist.AddRange(others);
		}

		// This means we have seen one but not the other instruction of the pattern or more than just a select and cmp. Zero implies that we saw a
		// llvm.min/max intrinsic, which is always OK.
		if (kind.IsMinMax && (cmpSelectCount != 2) && (cmpSelectCount != 0))
			return null;
		if (kind.IsAnyOf && (cmpSelectCount != 1))
			return null;

		if (intermediateStore != null)
		{
			// Check that stored value goes to the phi node again. This way we make sure that the value stored in IntermediateStore is indeed the final
			// reduction value.
			let stored = intermediateStore.ValueOperand;
			if ((phi.GetIncomingValue(0) != stored) && (phi.GetIncomingValue(1) != stored))
				return null;
			// If there is an exit instruction it's value should be stored in IntermediateStore
			if ((exitInst != null) && (stored != exitInst))
				return null;
			// If all uses are inside the loop (intermediate stores), then the reduction value after the loop will be the one used in the last store.
			if (exitInst == null)
				exitInst = (Instruction)stored;
		}
		if (!foundStartPhi || !foundOperation || (exitInst == null))
			return null;
		let isOrdered = CheckOrdered(kind, exact, exitInst, phi);

		if (start != phi)
		{
			// If the starting value is not the same as the phi node, we speculatively looked through an 'and' instruction when evaluating a potential
			// arithmetic reduction to determine if it may have been type-promoted.
			//
			// We now compute the minimal bit width that is required to represent the reduction. If this is the same width that was indicated by the 'and',
			// we can represent the reduction in the smaller type. The 'and' instruction will be eliminated since it will essentially be a cast instruction
			// that can be ignore in the cost model. If we compute a different type than we did when evaluating the 'and', the 'and' will not be eliminated,
			// and we will end up with different kinds of operations in the recurrence expression (e.g., IntegerAND, IntegerADD). We give up if this is the
			// case.
			//
			// The vectorizer relies on InstCombine to perform the actual type-shrinking. It does this by inserting instructions to truncate the exit value of
			// the reduction to the width indicated by RecurrenceType and then extend this value back to the original width. If IsSigned is false, a 'zext'
			// instruction will be generated; otherwise, a 'sext' will be used.
			if (ComputeRecurrenceType(exitInst, demandedBits, assumptions, tree, out isSigned) != type)
				return null;
		}

		// Collect cast instructions and the minimum width used by the recurrence. If the starting value is not the same as the phi node and the computed
		// recurrence type is equal to the recurrence type, the recurrence expression will be represented in a narrower or wider type. If there are any cast
		// instructions that will be unnecessary, collect them in CastsFromRecurTy. Note that the 'and' instruction was already included in this list.
		let result = new RecurrenceDescriptor(startValue, kind, type);
		CollectCasts(loop, exitInst, type, casts, ref result.mMinWidthCastToRecurrenceType);
		result.mLoopExitInstr = exitInst;
		result.mIntermediateStore = intermediateStore;
		result.mFMF = flags;
		result.mExactFPMathInst = exact;
		result.mIsSigned = isSigned;
		result.mIsOrdered = isOrdered;
		for (let inst in casts)
			result.mCastInsts.Add(inst);
		return result;
	}

	/// Incoming blocks are operands of our phi nodes, unlike upstream's.
	static bool ArePhiUsesIn(PHINode phi, HashSet<Instruction> set)
	{
		for (let value in phi.IncomingValues)
		{
			if (!(value is Instruction) || !set.Contains((Instruction)value))
				return false;
		}
		return true;
	}

	static bool IsCompareSelect(Instruction inst, bool oneUse)
	{
		if (inst.mOpcode != .Select)
			return false;
		let condition = inst.GetOperand(0);
		return (condition is CmpInst) && (!oneUse || condition.HasOneUse);
	}

	// We are looking for loops that do something like this:
	//   int r = 0;
	//   for (int i = 0; i < n; i++) {
	//     if (src[i] > 3)
	//       r = 3;
	//   }
	// where the reduction value (r) only has two states, in this example 0 or 3. In general we can support vectorization of loops where 'r' flips between any
	// two non-constants, provided they are loop invariant. The only thing we actually care about at the end of the loop is whether or not any lane in the
	// selected vector is different from the start value. The final across-vector reduction after the loop simply involves choosing the start value if nothing
	// changed (0 in the example above) or the other selected value (3 in the example above).
	static InstDesc DescribeAnyOf(Loop loop, PHINode phi, Instruction inst, InstDesc prev)
	{
		// We must handle the select(cmp(),x,y) as a single instruction. Advance to the select.
		if ((inst is CmpInst) && inst.HasOneUse && (((Instruction)inst.mUseList.mUser).mOpcode == .Select))
			return .((Instruction)inst.mUseList.mUser, prev.mKind);
		if (!IsCompareSelect(inst, false))
			return .(false, inst);
		Value other;
		if (inst.GetOperand(1) == phi)
			other = inst.GetOperand(2);
		else if (inst.GetOperand(2) == phi)
			other = inst.GetOperand(1);
		else
			return .(false, inst);
		// We are looking for selects of the form:
		//   select(cmp(), phi, loop_invariant) or
		//   select(cmp(), loop_invariant, phi)
		return loop.IsInvariant(other) ? .(inst, .AnyOf) : .(false, inst);
	}

	// We are looking for loops that do something like this:
	//   int r = 0;
	//   for (int i = 0; i < n; i++) {
	//     if (src[i] > 3)
	//       r = i;
	//   }
	// The reduction value (r) is derived from either the values of an induction variable (i) sequence, or from the start value (0). Since 'i' is an induction
	// variable, the reduction value after the loop will be the maximum (increasing induction) or minimum (decreasing induction) value of 'i' that the
	// condition (src[i] > 3) is satisfied, or the start value (0 in the example above). When the start value of the induction variable 'i' is greater than the
	// minimum (increasing induction) or maximum (decreasing induction) value of the data type, we can use the minimum (increasing induction) or maximum
	// (decreasing induction) value of the data type as a sentinel value to replace the start value. This allows us to perform a single reduction max
	// (increasing induction) or min (decreasing induction) operation to obtain the final reduction result.
	static InstDesc DescribeFindIV(RecurKind kind, Loop loop, PHINode phi, Instruction inst, ScalarEvolution evolution)
	{
		if (!phi.HasOneUse)
			return .(false, inst);
		// We are looking for selects of the form:
		//   select(cmp(), phi, loop_induction) or
		//   select(cmp(), loop_induction, phi)
		if (!IsCompareSelect(inst, true))
			return .(false, inst);
		Value other;
		if (inst.GetOperand(2) == phi)
			other = inst.GetOperand(1);
		else if (inst.GetOperand(1) == phi)
			other = inst.GetOperand(2);
		else
			return .(false, inst);

		let type = other.mType;
		if (!evolution.IsSCEVable(type))
			return .(false, inst);
		let recurrence = evolution.GetSCEV(other);
		SCEV step = null;
		if (!SCEVPatternMatch.Match(recurrence, m_scev_AffineAddRec(m_SCEV(), m_SCEV(ref step), m_SpecificLoop(loop))))
			return .(false, inst);
		if ((kind.IsFindFirstIV && !evolution.IsKnownNegative(step)) || (kind.IsFindLastIV && !evolution.IsKnownPositive(step)))
			return .(false, inst);
		// Check if the minimum (FindLast) or maximum (FindFirst) value of the recurrence type can be used as a sentinel value: the induction variable must
		// never have it.
		bool CheckRange(bool isSigned)
		{
			let range = isSigned ? evolution.GetSignedRange(recurrence) : evolution.GetUnsignedRange(recurrence);
			return ConstantRange(GetSentinel(kind, isSigned, type.BitWidth)).Inverse().Contains(range);
		}
		if (CheckRange(true))
			return .(inst, kind.IsFindLastIV ? .FindLastIVSMax : .FindFirstIVSMin);
		if (CheckRange(false))
			return .(inst, kind.IsFindLastIV ? .FindLastIVUMax : .FindFirstIVUMin);
		return .(false, inst);
	}

	static InstDesc DescribeMinMax(Instruction inst, RecurKind kind, InstDesc prev)
	{
		if (!kind.IsMinMax)
			return .(false, inst);
		// We must handle the select(cmp()) as a single instruction. Advance to the select.
		if ((inst is CmpInst) && inst.HasOneUse && (((Instruction)inst.mUseList.mUser).mOpcode == .Select))
			return .((Instruction)inst.mUseList.mUser, prev.mKind);
		// Only match select with single use cmp condition, or a min/max intrinsic.
		if (!InstCast.IsIntrinsicInst(inst) && !IsCompareSelect(inst, true))
			return .(false, inst);
		// Look for a min/max pattern.
		if (Match(inst, m_UMin(m_Value(), m_Value())))
			return .(kind == .UMin, inst);
		if (Match(inst, m_UMax(m_Value(), m_Value())))
			return .(kind == .UMax, inst);
		if (Match(inst, m_SMax(m_Value(), m_Value())))
			return .(kind == .SMax, inst);
		if (Match(inst, m_SMin(m_Value(), m_Value())))
			return .(kind == .SMin, inst);
		if (Match(inst, m_OrdOrUnordFMin(m_Value(), m_Value())))
			return .(kind == .FMin, inst);
		if (Match(inst, m_OrdOrUnordFMax(m_Value(), m_Value())))
			return .(kind == .FMax, inst);
		switch (inst.IntrinsicID)
		{
		case .Minnum: return .(kind == .FMin, inst);
		case .Maxnum: return .(kind == .FMax, inst);
		case .Minimumnum: return .(kind == .FMinimumNum, inst);
		case .Maximumnum: return .(kind == .FMaximumNum, inst);
		case .Minimum: return .(kind == .FMinimum, inst);
		case .Maximum: return .(kind == .FMaximum, inst);
		default: return .(false, inst);
		}
	}

	/// An operation that a select applies to the phi only if a condition holds
	static InstDesc DescribeConditional(Instruction inst)
	{
		// Only handle single use cases for now.
		if (!IsCompareSelect(inst, true))
			return .(false, inst);
		let ifTrue = inst.GetOperand(1), ifFalse = inst.GetOperand(2);
		// Handle only when either of operands of select instruction is a PHI node for now.
		if ((ifTrue is PHINode) == (ifFalse is PHINode))
			return .(false, inst);
		let operation = ((ifTrue is PHINode) ? ifFalse : ifTrue) as Instruction;
		if ((operation == null) || !operation.IsBinaryOp)
			return .(false, inst);
		switch (operation.mOpcode)
		{
		case .FAdd, .FSub, .FMul:
			if (!operation.FastMathFlags.IsFast)
				return .(false, inst);
		case .Add, .Sub, .Mul:
		default: return .(false, inst);
		}
		let left = operation.GetOperand(0);
		let phi = (left is PHINode) ? left : operation.GetOperand(1);
		if (!(phi is Instruction) || (phi != ifFalse))
			return .(false, inst);
		return .(true, inst);
	}

	static InstDesc DescribeInst(Loop loop, PHINode phi, Instruction inst, RecurKind kind, InstDesc prev, FastMathFlags funcFMF, ScalarEvolution evolution)
	{
		let exact = inst.HasAllowReassoc ? null : inst;
		switch (inst.mOpcode)
		{
		case .PHI: return .(inst, prev.mKind, prev.mExactFPMathInst);
		case .Sub: return .((kind == .Sub) || (kind == .AddChainWithSubs), inst);
		case .Add: return .((kind == .Add) || (kind == .AddChainWithSubs), inst);
		case .Mul: return .(kind == .Mul, inst);
		case .And: return .(kind == .And, inst);
		case .Or: return .(kind == .Or, inst);
		case .Xor: return .(kind == .Xor, inst);
		case .FDiv, .FMul: return .(kind == .FMul, inst, exact);
		case .FSub, .FAdd: return .(kind == .FAdd, inst, exact);
		case .Select:
			if ((kind == .FAdd) || (kind == .FMul) || (kind == .Add) || (kind == .Mul) || (kind == .Sub) || (kind == .AddChainWithSubs))
				return DescribeConditional(inst);
			if (kind.IsFindIV && (evolution != null))
				return DescribeFindIV(kind, loop, phi, inst, evolution);
		case .FCmp, .ICmp, .Call:
		default: return .(false, inst);
		}
		if (kind.IsAnyOf)
			return DescribeAnyOf(loop, phi, inst, prev);
		let id = inst.IntrinsicID;
		if (kind.IsIntMinMax)
			return DescribeMinMax(inst, kind, prev);
		if (kind.IsFPMinMax)
		{
			let result = DescribeMinMax(inst, kind, prev);
			if (!result.mIsRecurrence)
				return .(false, inst);
			// minimum/minnum and maximum/maxnum intrinsics do not require nsz and nnan flags since NaN and signed zeroes are propagated in the intrinsic
			// implementation.
			if ((funcFMF.NoNaNs && funcFMF.NoSignedZeros) || (InstCast.IsFPMathOperator(inst) && inst.HasNoNaNs && inst.HasNoSignedZeros) ||
				(id == .Minimum) || (id == .Maximum) || (id == .Minimumnum) || (id == .Maximumnum))
				return result;
			// We may be able to vectorize FMax/FMin reductions using maxnum/minnum intrinsics with extra checks ensuring the vector loop handles only
			// non-NaN inputs.
			if (id == .Maxnum)
				return .(inst, .FMaxNum);
			if (id == .Minnum)
				return .(inst, .FMinNum);
			return .(false, inst);
		}
		if (IsFMulAdd(inst))
			return .(kind == .FMulAdd, inst, exact);
		return .(false, inst);
	}

	/// Recognizes a reduction of any kind. Null if the phi is not one.
	public static RecurrenceDescriptor Get(PHINode phi, Loop loop, DemandedBits demandedBits = null, AssumptionCache assumptions = null,
		DominatorTree tree = null, ScalarEvolution evolution = null)
	{
		let func = loop.Header.mFunc;
		FastMathFlags flags = .();
		flags.NoNaNs = func.GetFnAttribute("no-nans-fp-math")?.mString == "true";
		flags.NoSignedZeros = func.GetFnAttribute("no-signed-zeros-fp-math")?.mString == "true";
		for (let kind in RecurKind[?](.Add, .Sub, .AddChainWithSubs, .Mul, .Or, .And, .Xor, .SMax, .SMin, .UMax, .UMin, .AnyOf, .FindLastIVSMax,
			.FindFirstIVSMin, .FMul, .FAdd, .FMax, .FMin, .FMulAdd, .FMaximum, .FMinimum, .FMaximumNum, .FMinimumNum))
		{
			if (let result = AddReductionVar(phi, kind, loop, flags, demandedBits, assumptions, tree, evolution))
				return result;
		}
		return null;
	}

	/// Whether the phi is the value of an earlier iteration, and all its users can be placed behind the instruction that computes that value.
	public static bool IsFixedOrderRecurrence(PHINode phi, Loop loop, DominatorTree tree)
	{
		// Ensure the phi node is in the loop header and has two incoming values.
		if ((phi.mParent != loop.Header) || (phi.NumIncoming != 2))
			return false;
		// Ensure the loop has a preheader and a single latch block. The loop vectorizer will need the latch to set up the next iteration of the loop.
		let preheader = loop.Preheader;
		let latch = loop.Latch;
		if ((preheader == null) || (latch == null))
			return false;
		// Ensure the phi node's incoming blocks are the loop preheader and latch.
		if ((phi.GetBlockIndex(preheader) < 0) || (phi.GetBlockIndex(latch) < 0))
			return false;
		// Get the previous value. The previous value comes from the latch edge while the initial value comes from the preheader edge.
		var previous = phi.GetValueFor(latch) as Instruction;
		// If Previous is a phi in the header, go through incoming values from the latch until we find a non-phi value. Use this as the new Previous, all uses
		// in the header will be dominated by the original phi, but need to be moved after the non-phi previous value.
		let seenPhis = scope HashSet<PHINode>();
		while (true)
		{
			let previousPhi = previous as PHINode;
			if (previousPhi == null)
				break;
			if ((previousPhi.mParent != phi.mParent) || !seenPhis.Add(previousPhi))
				return false;
			previous = previousPhi.GetValueFor(latch) as Instruction;
		}
		if ((previous == null) || !loop.Contains(previous.mParent))
			return false;

		// Ensure every user of the phi node (recursively) is dominated by the previous value. The dominance requirement ensures the loop vectorizer will not
		// need to vectorize the initial value prior to the first iteration of the loop.
		// TODO: Consider extending this sinking to handle memory instructions.
		let seen = scope HashSet<Value>();
		let worklist = scope List<Instruction>() { phi };
		// Try to recursively sink instructions and their users after Previous.
		while (!worklist.IsEmpty)
		{
			let current = worklist.PopBack();
			for (let use in current.Uses)
			{
				let candidate = (Instruction)use.mUser;
				// Cyclic dependence.
				if (previous == candidate)
					return false;
				// We already are good w/o sinking.
				if (!seen.Add(candidate) || tree.Dominates(previous, candidate))
					continue;
				if ((candidate.mParent != phi.mParent) || candidate.MayHaveSideEffects || candidate.MayReadMemory || candidate.IsTerminator)
					return false;
				// If we reach a PHI node that is not dominated by Previous, we reached a header PHI. No need for sinking.
				if (candidate is PHINode)
					continue;
				// Sink User tentatively and check its users
				worklist.Add(candidate);
			}
		}
		return true;
	}

	/// Collects the operations from the phi to the exit value in order. Empty if they are not a plain chain.
	public void GetOperationChain(PHINode phi, Loop loop, List<Instruction> operations)
	{
		let isMinMax = mKind.IsMinMax;
		// Search down from the Phi to the LoopExitInstr, looking for instructions with a single user of the correct type for the reduction.
		// Note that we check that the type of the operand is correct for each item in the chain, including the last (the loop exit value). This can come up
		// from sub, which would otherwise be treated as an add reduction. MinMax also need to check for a pair of icmp/select.
		// FIXME: We also do not attempt to look through Select's yet, which might be part of the reduction chain, or attempt to looks through And's to find a
		// smaller bitwidth. Subs are also currently not allowed (which are usually treated as part of a add reduction) as they are expected to generally be
		// more expensive than out-of-loop reductions, and need to be costed more carefully.
		let expectedUses = isMinMax ? 2 : 1;
		Instruction GetNext(Instruction cur)
		{
			for (let use in cur.Uses)
			{
				let user = (Instruction)use.mUser;
				// We are expecting a icmp/select pair, which we go to the next select instruction if we can. We already know that Cur has 2 uses.
				if ((user is PHINode) || (isMinMax && (user.mOpcode != .Select)))
					continue;
				return user;
			}
			return null;
		}
		bool IsCorrectOpcode(Instruction cur)
		{
			if (isMinMax)
			{
				Value left = null, right = null;
				return SelectPatternResult.IsMinOrMax(ValueTracking.MatchSelectPattern(cur, ref left, ref right).mFlavor);
			}
			// Recognize a call to the llvm.fmuladd intrinsic.
			if (IsFMulAdd(cur) || ((cur.mOpcode == .Sub) && (mKind == .AddChainWithSubs)))
				return true;
			return cur.mOpcode == Opcode;
		}

		// Attempt to look through Phis which are part of the reduction chain
		int extraPhiUses = 0;
		var last = mLoopExitInstr;
		if (let exitPhi = mLoopExitInstr as PHINode)
		{
			if (exitPhi.NumIncoming != 2)
				return;
			if (exitPhi.GetIncomingValue(0) == phi)
				last = exitPhi.GetIncomingValue(1) as Instruction;
			else if (exitPhi.GetIncomingValue(1) == phi)
				last = exitPhi.GetIncomingValue(0) as Instruction;
			else
				return;
			extraPhiUses = 1;
		}

		// The loop exit instruction we check first (as a quick test) but add last. They will have one use from the phi and one from a LCSSA value, no matter
		// the type.
		if (!IsCorrectOpcode(last) || !mLoopExitInstr.HasNUses(2))
			return;
		// Check that the Phi has one (or two for min/max) uses, plus an extra use for conditional reductions.
		if (!phi.HasNUses(expectedUses + extraPhiUses))
			return;
		let start = operations.Count;
		var cur = GetNext(phi);
		// Each other instruction in the chain should have the expected number of uses and be the correct opcode.
		while (cur != last)
		{
			if ((cur == null) || !IsCorrectOpcode(cur) || !cur.HasNUses(expectedUses))
			{
				operations.RemoveRange(start, operations.Count - start);
				return;
			}
			operations.Add(cur);
			cur = GetNext(cur);
		}
		operations.Add(cur);
	}
}

enum InductionKind { None, Integer, Pointer, FloatingPoint }

/// A header phi that changes by an invariant step
class InductionDescriptor
{
	WeakValue mStartValue ~ delete _;
	public InductionKind mKind;
	public SCEV mStep;
	/// Instruction that advances the induction variable. Null for pointers and where it is no binary operation.
	public Instruction mInductionBinOp;
	/// Instructions used for type-casts of the induction variable, that are redundant when guarded with a runtime SCEV overflow check.
	public List<Instruction> mRedundantCasts = new .() ~ delete _;

	public this(Value start, InductionKind kind, SCEV step, Instruction binOp = null, List<Instruction> casts = null)
	{
		mStartValue = new .(start);
		mKind = kind;
		mStep = step;
		mInductionBinOp = binOp;
		if (casts != null)
			mRedundantCasts.AddRange(casts);
	}

	public Value StartValue => mStartValue.Value;
	public ConstantInt ConstIntStepValue => (mStep as SCEVConstant)?.mValue;
	public Instruction ExactFPMathInst =>
		((mKind == .FloatingPoint) && (mInductionBinOp != null) && !mInductionBinOp.HasAllowReassoc) ? mInductionBinOp : null;
	public Opcode? InductionOpcode => (mInductionBinOp != null) ? mInductionBinOp.mOpcode : null;

	static InductionDescriptor GetFP(PHINode phi, Loop loop, ScalarEvolution evolution)
	{
		if (loop.Header != phi.mParent)
			return null;
		// The loop may have multiple entrances or multiple exits; we can analyze this phi if it has a unique entry value and a unique backedge value.
		if (phi.NumIncoming != 2)
			return null;
		let backedge = loop.Contains(phi.GetIncomingBlock(0)) ? 0 : 1;
		let operation = phi.GetIncomingValue(backedge) as Instruction;
		if (operation == null)
			return null;
		Value addend = null;
		if ((operation.mOpcode == .FAdd) || (operation.mOpcode == .FSub))
		{
			if (operation.GetOperand(0) == phi)
				addend = operation.GetOperand(1);
			else if ((operation.mOpcode == .FAdd) && (operation.GetOperand(1) == phi))
				addend = operation.GetOperand(0);
		}
		if (addend == null)
			return null;
		// The addend should be loop invariant
		if ((addend is Instruction) && loop.Contains(((Instruction)addend).mParent))
			return null;
		// FP Step has unknown SCEV
		return new .(phi.GetIncomingValue(1 - backedge), .FloatingPoint, evolution.GetUnknown(addend), operation);
	}

	/// Collects the casts on the way from the phi to its next value that are redundant under the predicates.
	static bool GetCasts(PredicatedScalarEvolution predicated, SCEVUnknown phiExpr, SCEVAddRecExpr recurrence, List<Instruction> casts)
	{
		let phi = (PHINode)phiExpr.mValue;
		let loop = recurrence.mLoop;
		// Find any cast instructions that participate in the def-use chain of PhiScev in the loop.
		// FORNOW/TODO: We currently expect the def-use chain to include only two-operand instructions, where one of the operands is an invariant.
		// createAddRecFromPHIWithCasts() currently does not support anything more involved than that, so we keep the search simple. This can be
		// extended/generalized as needed.
		let latch = loop.Latch;
		if (latch == null)
			return false;
		var value = phi.GetValueFor(latch);
		if (value == null)
			return false;
		// Follow the def-use chain until the induction phi is reached. If on the way we encounter a Value that has the same SCEV Expr as the phi node, we can
		// consider the instructions we visit from that point as part of the cast-sequence that can be ignored.
		bool inCastSequence = false;
		while (value != phi)
		{
			let inst = value as Instruction;
			// If we encountered a phi node other than PN, or if we left the loop, we bail out.
			if ((inst == null) || !loop.Contains(inst.mParent))
				return false;
			let other = predicated.GetSCEV(value) as SCEVAddRecExpr;
			if ((other != null) && predicated.AreAddRecsEqualWithPreds(other, recurrence))
				inCastSequence = true;
			if (inCastSequence)
			{
				// Only the last instruction in the cast sequence is expected to have uses outside the induction def-use chain.
				if (!casts.IsEmpty && !inst.HasOneUse)
					return false;
				casts.Add(inst);
			}
			if (!inst.IsBinaryOp)
				return false;
			if (loop.IsInvariant(inst.GetOperand(0)))
				value = inst.GetOperand(1);
			else if (loop.IsInvariant(inst.GetOperand(1)))
				value = inst.GetOperand(0);
			else
				return false;
		}
		return inCastSequence;
	}

	/// Null if the phi is no induction. If it is allowed to assume, predicates may be added that make it one.
	public static InductionDescriptor Get(PHINode phi, Loop loop, PredicatedScalarEvolution predicated, bool assume = false)
	{
		let type = phi.mType;
		// Now we handle also FP induction but not trying to make a recurrent expression from the PHI node in-place.
		if (!type.IsInteger && !type.IsPointer && (type.mKind != .Float) && (type.mKind != .Double) && (type.mKind != .Half))
			return null;
		if (type.IsFloatingPoint)
			return GetFP(phi, loop, predicated.mSE);
		let phiExpr = predicated.GetSCEV(phi);
		var recurrence = phiExpr as SCEVAddRecExpr;
		// We need this expression to be an AddRecExpr.
		if (assume && (recurrence == null))
			recurrence = predicated.GetAsAddRec(phi);
		if (recurrence == null)
			return null;

		// If we started from an UnknownSCEV, and managed to build an addRecurrence only after enabling Assume with PSCEV, this means we may have encountered cast
		// instructions that required adding a runtime check in order to guarantee the correctness of the AddRecurrence respresentation of the induction.
		if ((phiExpr != recurrence) && (phiExpr is SCEVUnknown))
		{
			let casts = scope List<Instruction>();
			if (GetCasts(predicated, (SCEVUnknown)phiExpr, recurrence, casts))
				return Get(phi, loop, predicated.mSE, recurrence, casts);
		}
		return Get(phi, loop, predicated.mSE, recurrence);
	}

	public static InductionDescriptor Get(PHINode phi, Loop loop, ScalarEvolution evolution, SCEV expr = null, List<Instruction> casts = null)
	{
		// True for integer and pointer types
		if (!evolution.IsSCEVable(phi.mType))
			return null;
		// Check that the PHI is consecutive.
		SCEV step = null;
		// FIXME: We are currently matching the specific loop TheLoop; if it doesn't match, we should treat it as a uniform. Unfortunately, we don't currently
		// know how to handled uniform PHIs.
		if (!SCEVPatternMatch.Match(expr ?? evolution.GetSCEV(phi), m_scev_AffineAddRec(m_SCEV(), m_SCEV(ref step), m_SpecificLoop(loop))))
			return null;
		let start = phi.GetValueFor(loop.Preheader);
		let latch = loop.Latch;
		if (latch == null)
			return null;
		if (phi.mType.IsInteger)
			return new .(start, .Integer, step, InstCast.AsBinaryOperator(phi.GetValueFor(latch)), casts);
		// This allows induction variables w/non-constant steps.
		return new .(start, .Pointer, step);
	}
}

extension PredicatedScalarEvolution
{
	public bool AreAddRecsEqualWithPreds(SCEVAddRecExpr a, SCEVAddRecExpr b)
	{
		bool AreEqual(SCEV x, SCEV y) =>
			(x == y) || Predicate.Implies(mSE.GetEqualPredicate(x, y), mSE) || Predicate.Implies(mSE.GetEqualPredicate(y, x), mSE);
		return (a == b) || (AreEqual(a.mOperands[0], b.mOperands[0]) && AreEqual(a.GetStepRecurrence(mSE), b.GetStepRecurrence(mSE)));
	}
}
