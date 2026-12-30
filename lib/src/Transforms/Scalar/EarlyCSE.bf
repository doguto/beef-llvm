// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/EarlyCSE.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

static class CSEHash
{
	public static int Of(Object object) => (int)Internal.UnsafeCastToPtr(object) >> 4;
	public static int Mix(int hash, int value) => ((hash ^ value) &* 0x9E3779B97F4A7C1) ^ (hash >> 23);
	/// Does not depend on the order of the values.
	public static int MixPair(int hash, Object a, Object b) => Mix(hash, Of(a) &+ Of(b) &+ (Of(a) ^ Of(b)) &* 31);
}

/// A computation without side effects. Two are equal when they give the same result apart from flags, also with commuted operands.
struct SimpleValue : IHashable
{
	public Instruction mInst;

	public this(Instruction inst) { mInst = inst; }

	public static bool CanHandle(Instruction inst)
	{
		if ((inst.mOpcode == .Call))
		{
			let call = (CallBase)inst;
			if (let constrained = AsConstrainedFPIntrinsic(inst))
			{
				switch (constrained.IntrinsicID)
				{
				case .ExperimentalConstrainedFadd, .ExperimentalConstrainedFsub, .ExperimentalConstrainedFmul, .ExperimentalConstrainedFdiv,
					.ExperimentalConstrainedFrem, .ExperimentalConstrainedFptosi, .ExperimentalConstrainedSitofp, .ExperimentalConstrainedFptoui,
					.ExperimentalConstrainedUitofp, .ExperimentalConstrainedFcmp, .ExperimentalConstrainedFcmps:
					// Calls in between could change a dynamic rounding mode.
					let exceptions = constrained.ExceptionBehavior;
					let rounding = constrained.RoundingMode;
					return !((exceptions != null) && (exceptions.Value == .Strict)) && !((rounding != null) && (rounding.Value == .Dynamic));
				default:
				}
			}
			// A coroutine may resume in another thread, and reading the thread id does not count as memory access.
			return call.DoesNotAccessMemory && !call.Func.IsPresplitCoroutine;
		}
		if (inst.IsCast || inst.IsBinaryOp)
			return true;
		switch (inst.mOpcode)
		{
		case .FNeg, .ICmp, .FCmp, .Select, .ExtractElement, .InsertElement, .ShuffleVector, .ExtractValue, .InsertValue, .Freeze: return true;
		default: return false;
		}
	}

	/// Takes a select apart, looking through a not of the condition, and recognizes integer minima and maxima.
	/// This does not depend on flags, as instructions with different ones are equal here.
	static bool MatchSelect(Value value, out Value condition, out Value a, out Value b, out SelectPatternFlavor flavor)
	{
		condition = null;
		a = null;
		b = null;
		flavor = .Unknown;
		let select = AsSelectInst(value);
		if (select == null)
			return false;
		condition = select.GetOperand(0);
		a = select.GetOperand(1);
		b = select.GetOperand(2);
		Value inner = null;
		if (Match(condition, m_Not(m_Value(ref inner))))
		{
			condition = inner;
			Swap!(a, b);
		}
		SameSignPredicate predicate = .();
		if (!Match(condition, m_ICmp(ref predicate, m_Specific(a), m_Specific(b))))
		{
			if (!Match(condition, m_ICmp(ref predicate, m_Specific(b), m_Specific(a))))
				return true;
			predicate = predicate.Swapped;
		}
		switch (predicate.mPredicate)
		{
		case .IUGT, .IUGE: flavor = .UMax;
		case .IULT, .IULE: flavor = .UMin;
		case .ISGT, .ISGE: flavor = .SMax;
		case .ISLT, .ISLE: flavor = .SMin;
		default:
		}
		return true;
	}

	static CallBase AsCommutativeIntrinsic(Instruction inst)
	{
		let call = AsIntrinsicInst(inst);
		return ((call != null) && call.IsCommutative && (call.mNumArgs >= 2)) ? call : null;
	}

	public int GetHashCode()
	{
		int hash = (int)mInst.mOpcode;
		if (mInst.IsBinaryOp && mInst.IsCommutative)
			return CSEHash.MixPair(hash, mInst.GetOperand(0), mInst.GetOperand(1));
		if (let compare = mInst as CmpInst)
		{
			let predicate = Math.Min((int)compare.mPredicate, (int)compare.mPredicate.Swapped);
			return CSEHash.MixPair(CSEHash.Mix(hash, predicate), mInst.GetOperand(0), mInst.GetOperand(1));
		}
		if (MatchSelect(mInst, var condition, var a, var b, let flavor))
		{
			if (flavor != .Unknown)
				return CSEHash.MixPair(CSEHash.Mix(hash, (int)flavor), a, b);
			if (let compare = condition as CmpInst)
			{
				// The same with the inverse condition and swapped values.
				var predicate = compare.mPredicate;
				if (predicate.Inverse < predicate)
				{
					predicate = predicate.Inverse;
					Swap!(a, b);
				}
				hash = CSEHash.Mix(CSEHash.Mix(hash, (int)predicate), CSEHash.Of(compare.GetOperand(0)));
				hash = CSEHash.Mix(hash, CSEHash.Of(compare.GetOperand(1)));
			}
			else
				hash = CSEHash.Mix(hash, CSEHash.Of(condition));
			return CSEHash.Mix(CSEHash.Mix(hash, CSEHash.Of(a)), CSEHash.Of(b));
		}
		int start = 0;
		if (let call = AsCommutativeIntrinsic(mInst))
		{
			hash = CSEHash.MixPair(hash, call.GetOperand(0), call.GetOperand(1));
			start = 2;
		}
		else if (let relocate = AsGCRelocateInst(mInst))
		{
			// The other operands are positions in a list, so use what is there.
			hash = CSEHash.Mix(hash, CSEHash.Of(relocate.GetOperand(0)));
			return CSEHash.Mix(CSEHash.Mix(hash, CSEHash.Of(relocate.BasePtr)), CSEHash.Of(relocate.DerivedPtr));
		}
		for (int i = start; i < mInst.NumOperands; i++)
			hash = CSEHash.Mix(hash, CSEHash.Of(mInst.GetOperand(i)));
		if (mInst.IsCast)
			hash = CSEHash.Mix(hash, CSEHash.Of(mInst.mType));
		if (let indexed = mInst as ValueIndexInst)
		{
			for (let index in indexed.mIndices)
				hash = CSEHash.Mix(hash, (int)index);
		}
		return hash;
	}

	public static bool operator==(Self left, Self right)
	{
		let a = left.mInst, b = right.mInst;
		if (a.mOpcode != b.mOpcode)
			return false;
		if (a.IsIdenticalToWhenDefined(b, true))
		{
			// Convergent calls depend on which threads get there.
			let call = a as CallBase;
			return (call == null) || !call.IsConvergent || (a.mParent == b.mParent);
		}
		bool AreCommuted() => (a.GetOperand(0) == b.GetOperand(1)) && (a.GetOperand(1) == b.GetOperand(0));
		if (a.IsBinaryOp)
			return a.IsCommutative && AreCommuted();
		if (let compare = a as CmpInst)
			return AreCommuted() && (compare.mPredicate.Swapped == ((CmpInst)b).mPredicate);
		if (let call = AsCommutativeIntrinsic(a))
		{
			if (call.IntrinsicID == b.IntrinsicID)
			{
				if (!AreCommuted() || (a.NumOperands != b.NumOperands))
					return false;
				for (int i = 2; i < a.NumOperands; i++)
				{
					if (a.GetOperand(i) != b.GetOperand(i))
						return false;
				}
				return a.HasSameSpecialState(b, false, true);
			}
		}
		if (let relocateA = AsGCRelocateInst(a))
		{
			if (let relocateB = AsGCRelocateInst(b))
				return (a.GetOperand(0) == b.GetOperand(0)) && (relocateA.BasePtr == relocateB.BasePtr) && (relocateA.DerivedPtr == relocateB.DerivedPtr);
		}
		if (!MatchSelect(a, let conditionA, let trueA, let falseA, let flavorA))
			return false;
		if (!MatchSelect(b, let conditionB, let trueB, let falseB, let flavorB))
			return false;
		if (flavorA == flavorB)
		{
			if (flavorA != .Unknown)
				return ((trueA == trueB) && (falseA == falseB)) || ((trueA == falseB) && (falseA == trueB));
			if ((conditionA == conditionB) && (trueA == trueB) && (falseA == falseB))
				return true;
		}
		// Swapped values are fine if the condition is the inverse. Two nots in a row are not looked through,
		// because the hash does not do so either.
		if ((trueA != falseB) || (falseA != trueB))
			return false;
		let compareA = conditionA as CmpInst, compareB = conditionB as CmpInst;
		return (compareA != null) && (compareB != null) && (compareA.GetOperand(0) == compareB.GetOperand(0)) &&
			(compareA.GetOperand(1) == compareB.GetOperand(1)) && (compareA.mPredicate.Inverse == compareB.mPredicate);
	}
}

/// A call that only reads or only writes memory.
struct CallValue : IHashable
{
	public CallBase mCall;

	public this(CallBase call) { mCall = call; }

	public static bool CanHandle(Instruction inst)
	{
		if (inst.mOpcode != .Call)
			return false;
		let call = (CallBase)inst;
		return (call.OnlyReadsMemory() || call.OnlyWritesMemory()) && !call.Func.IsPresplitCoroutine;
	}

	public int GetHashCode()
	{
		int hash = 0;
		for (let operand in mCall.Operands)
			hash = CSEHash.Mix(hash, CSEHash.Of(operand));
		return hash;
	}

	public static bool operator==(Self a, Self b) => (!a.mCall.IsConvergent || (a.mCall.mParent == b.mCall.mParent)) && a.mCall.IsIdenticalToWhenDefined(b.mCall, true);
}

/// An address computation, compared by its offset if that is constant.
struct GEPValue : IHashable
{
	public GetElementPtrInst mInst;
	public int64? mOffset;

	public this(GetElementPtrInst inst, DataLayout layout)
	{
		mInst = inst;
		mOffset = null;
		APInt offset = .(layout.IndexBits(inst.mType.AddressSpace), 0);
		if (inst.AccumulateConstantOffset(layout, ref offset) && (offset.SignificantBits <= 64))
			mOffset = offset.SExtValue;
	}

	public int GetHashCode()
	{
		if (mOffset != null)
			return CSEHash.Mix(CSEHash.Of(mInst.GetOperand(0)), (int)mOffset.Value);
		int hash = 0;
		for (let operand in mInst.Operands)
			hash = CSEHash.Mix(hash, CSEHash.Of(operand));
		return hash;
	}

	public static bool operator==(Self a, Self b)
	{
		if (a.mInst.GetOperand(0) != b.mInst.GetOperand(0))
			return false;
		if ((a.mOffset != null) && (b.mOffset != null))
			return a.mOffset.Value == b.mOffset.Value;
		return a.mInst.IsIdenticalToWhenDefined(b.mInst);
	}
}

/// Goes down the dominator tree and replaces what was computed before, simplifying on the way.
/// Memory is covered by counting generations: every write starts a new one, and loads are only equal within one.
class EarlyCSE
{
	struct LoadValue
	{
		public Instruction mInst;
		public int mGeneration;
		/// Masked loads and stores only match each other.
		public bool mIsMasked;
		public bool mIsAtomic;
		public bool mIsLoad;
	}

	/// A load or store, plain or masked. Those of targets are not known here and count as calls.
	struct MemoryAccess
	{
		public Instruction mInst;
		public bool mIsMasked;
		public bool mIsLoad;
		public bool mIsStore;
		public Value mPointer;

		public this(Instruction inst)
		{
			this = default;
			mInst = inst;
			switch (inst.mOpcode)
			{
			case .Load: mIsLoad = true;
			case .Store: mIsStore = true;
			default:
				let id = inst.IntrinsicID;
				mIsMasked = (id == .MaskedLoad) || (id == .MaskedStore);
				mIsLoad = id == .MaskedLoad;
				mIsStore = id == .MaskedStore;
			}
			if (IsValid)
				mPointer = inst.GetOperand(mIsStore ? 1 : 0);
		}

		public bool IsValid => mIsLoad || mIsStore;
		public bool IsAtomic => !mIsMasked && mInst.IsAtomic;
		public bool IsVolatile => !mIsMasked && mInst.IsVolatile;
		public bool IsUnordered => mIsMasked || (((MemoryInst)mInst).mOrdering <= .Unordered && !mInst.IsVolatile);
		/// Upstream does not look at the type of masked accesses here.
		public IRType ValueType => mIsStore ? mInst.GetOperand(0).mType : mInst.mType;
	}

	struct StackNode
	{
		public DomNode mNode;
		public int mGeneration;
		public int mNextChild;
	}

	IRFunction mFunc;
	DominatorTree mTree;
	SimplifyQuery mQuery;
	int mGeneration;
	ScopedHashTable<SimpleValue, Value> mValues = new .() ~ delete _;
	ScopedHashTable<ValueKey, LoadValue> mLoads = new .() ~ delete _;
	/// From which generation on memory never changes.
	ScopedHashTable<MemoryLocation, int> mInvariants = new .() ~ delete _;
	ScopedHashTable<CallValue, (Instruction mInst, int mGeneration)> mCalls = new .() ~ delete _;
	ScopedHashTable<GEPValue, Instruction> mAddresses = new .() ~ delete _;

	struct ValueKey : this(Value mValue), IHashable
	{
		public int GetHashCode() => CSEHash.Of(mValue);
	}

	public this(IRFunction func, SimplifyQuery query)
	{
		mFunc = func;
		mTree = query.mTree;
		mQuery = query;
	}

	void EnterScope()
	{
		mValues.EnterScope();
		mLoads.EnterScope();
		mInvariants.EnterScope();
		mCalls.EnterScope();
		mAddresses.EnterScope();
	}

	void LeaveScope()
	{
		mValues.LeaveScope();
		mLoads.LeaveScope();
		mInvariants.LeaveScope();
		mCalls.LeaveScope();
		mAddresses.LeaveScope();
	}

	public bool Run()
	{
		bool changed = false;
		let stack = scope List<StackNode>();
		void Enter(DomNode node)
		{
			EnterScope();
			changed |= ProcessBlock(node.mBlock);
			stack.Add(.() { mNode = node, mGeneration = mGeneration });
		}
		Enter(mTree.mRootNode);
		while (!stack.IsEmpty)
		{
			var top = ref stack.Back;
			if (top.mNextChild == top.mNode.mChildren.Count)
			{
				LeaveScope();
				stack.PopBack();
				continue;
			}
			// Each child starts with the memory that the block leaves behind.
			mGeneration = top.mGeneration;
			Enter(top.mNode.mChildren[top.mNextChild++]);
		}
		return changed;
	}

	/// What is known in a block that is only reached with the condition true, or only with it false.
	bool ProcessCondition(Instruction condition, Instruction branch, BasicBlock block)
	{
		let isTrue = branch.GetSuccessor(0) == block;
		let known = isTrue ? ConstantInt.True(condition.mType) : ConstantInt.False(condition.mType);
		let worklist = scope List<Instruction>() { condition };
		let visited = scope HashSet<Instruction>();
		bool changed = false;
		while (!worklist.IsEmpty)
		{
			let part = worklist.PopBack();
			mValues.Add(.(part), known);
			if (Local.ReplaceDominatedUsesWith(part, known, mTree, BasicBlockEdge(branch.mParent, block)) != 0)
				changed = true;
			Value a = null, b = null;
			if (isTrue ? Match(part, m_LogicalAnd(m_Value(ref a), m_Value(ref b))) : Match(part, m_LogicalOr(m_Value(ref a), m_Value(ref b))))
			{
				for (let operand in Value[?](a, b))
				{
					let inst = operand as Instruction;
					if ((inst != null) && SimpleValue.CanHandle(inst) && visited.Add(inst))
						worklist.Add(inst);
				}
			}
		}
		return changed;
	}

	/// Memory that no longer changed when the generation began.
	bool IsInvariantAt(Instruction inst, int generation)
	{
		if ((inst.mOpcode == .Load) && inst.HasMetadataOf((.)MDKind.InvariantLoad))
			return true;
		let location = MemoryLocation.GetOrNone(inst);
		if (location == null)
			return false;
		if (!mInvariants.TryGet(location.Value, let start))
			return false;
		return start <= generation;
	}

	/// The value that is in memory if it can be used in place of a load, or which a store would write again.
	Value GetMatchingValue(LoadValue known, MemoryAccess access)
	{
		if ((known.mInst == null) || (known.mIsMasked != access.mIsMasked) || access.IsVolatile || !access.IsUnordered)
			return null;
		// An atomic load cannot become one that is not.
		if (access.mIsLoad && !known.mIsAtomic && access.IsAtomic)
			return null;
		Value result;
		if (access.mIsStore)
		{
			result = access.mInst.GetOperand(0);
			if ((known.mInst != result) || (result.mType != known.mInst.mType))
				return null;
		}
		else
		{
			result = known.mIsLoad ? known.mInst : known.mInst.GetOperand(0);
			if (result.mType != access.mInst.mType)
				return null;
		}
		if (access.mIsMasked && !IsMaskedMatch(known.mInst, access.mInst))
			return null;
		if ((known.mGeneration != mGeneration) && !IsInvariantAt(access.mInst, known.mGeneration))
			return null;
		return result;
	}

	/// Whether every lane that is on in a is also on in b.
	static bool IsSubmask(Value a, Value b)
	{
		if (a == b)
			return true;
		let maskA = a as ConstantAggregate, maskB = b as ConstantAggregate;
		if ((maskA == null) || (maskB == null) || (maskA.mType != maskB.mType))
			return false;
		for (int i < maskA.NumOperands)
		{
			let laneA = maskA.GetOperand(i), laneB = maskB.GetOperand(i);
			if ((laneA is ConstantInt) && ((ConstantInt)laneA).mValue.IsZero)
				continue;
			if ((laneB is ConstantInt) && !((ConstantInt)laneB).mValue.IsZero)
				continue;
			if ((laneA is UndefValue) || (laneB is UndefValue) || (laneA != laneB))
				return false;
		}
		return true;
	}

	static bool IsMaskedMatch(Instruction earlier, Instruction later)
	{
		bool IsLoad(Instruction inst) => inst.IntrinsicID == .MaskedLoad;
		Value Pointer(Instruction inst) => inst.GetOperand(IsLoad(inst) ? 0 : 1);
		Value Mask(Instruction inst) => inst.GetOperand(IsLoad(inst) ? 1 : 2);

		if (Pointer(earlier) != Pointer(later))
			return false;
		if (IsLoad(later))
		{
			// Lanes that are off have to be the same or arbitrary.
			if (IsLoad(earlier) && (Mask(earlier) == Mask(later)) && (earlier.GetOperand(2) == later.GetOperand(2)))
				return true;
			return (later.GetOperand(2) is UndefValue) && IsSubmask(Mask(later), Mask(earlier));
		}
		// A store of what was loaded, or a store that hides the earlier one.
		return IsLoad(earlier) ? IsSubmask(Mask(later), Mask(earlier)) : IsSubmask(Mask(earlier), Mask(later));
	}

	/// The later store makes the earlier one pointless.
	static bool IsOverriding(MemoryAccess earlier, MemoryAccess later)
	{
		if ((earlier.mPointer != later.mPointer) || (earlier.ValueType != later.ValueType) || (earlier.mIsMasked != later.mIsMasked))
			return false;
		if (!earlier.IsUnordered || !later.IsUnordered)
			return false;
		return !earlier.mIsMasked || IsMaskedMatch(earlier.mInst, later.mInst);
	}

	/// The value will also be used in place of inst, so it may only promise what both do.
	static void CombineFlags(Instruction inst, Value value)
	{
		let kept = value as Instruction;
		if (kept == null)
			return;
		// Where poison would be undefined behavior the flags can stay.
		if ((kept is Instruction) && (IsFPMathOperator(kept) || (kept.HasPoisonGeneratingFlags && !ValueTracking.ProgramUndefinedIfPoison(kept))))
			kept.AndIRFlags(inst);
		if ((inst is CallBase) && (kept is CallBase))
			((CallBase)kept).TryIntersectAttributes((CallBase)inst);
	}

	void Erase(Instruction inst) => inst.EraseFromParent();

	bool ProcessBlock(BasicBlock block)
	{
		bool changed = false;
		// Other ways to get here could have written memory.
		let pred = block.SinglePredecessor;
		if (pred == null)
			mGeneration++;
		else
		{
			let branch = pred.Terminator;
			if ((branch.mOpcode == .Br) && (branch.NumSuccessors == 2))
			{
				let condition = branch.GetOperand(0) as Instruction;
				if ((condition != null) && SimpleValue.CanHandle(condition))
					changed |= ProcessCondition(condition, branch, block);
			}
		}

		// The last store, as long as nothing has read memory since.
		Instruction lastStore = null;
		for (var inst = block.mFirst; inst != null; )
		{
			let next = inst.mNext;
			changed |= ProcessInstruction(inst, ref lastStore);
			inst = next;
		}
		return changed;
	}

	bool ProcessInstruction(Instruction inst, ref Instruction lastStore)
	{
		if (Local.IsTriviallyDead(inst, mQuery.mLibrary))
		{
			Local.SalvageDebugInfo(inst);
			Erase(inst);
			return true;
		}

		let id = inst.IntrinsicID;
		let isTrue = ConstantInt.True(mFunc.Context.Int1Type);
		switch (id)
		{
		case .Assume:
			let condition = inst.GetOperand(0) as Instruction;
			if ((condition != null) && SimpleValue.CanHandle(condition))
				mValues.Add(.(condition), isTrue);
			return false;
		// These do not really write memory.
		case .ExperimentalNoaliasScopeDecl, .Sideeffect, .Pseudoprobe: return false;
		case .InvariantStart:
			// Without a use it never ends. Stores before it can still be found dead by later ones.
			if (!inst.HasUses)
			{
				let location = MemoryLocation.GetForArgument((CallBase)inst, 1, mQuery.mLibrary);
				if (!mInvariants.TryGet(location, let start))
					mInvariants.Add(location, mGeneration);
			}
			return false;
		case .ExperimentalGuard:
			if (let condition = inst.GetOperand(0) as Instruction)
			{
				if (SimpleValue.CanHandle(condition))
				{
					if (mValues.TryGet(.(condition), let known))
					{
						if ((known is ConstantInt) && ((ConstantInt)known).mValue.IsOne)
						{
							Erase(inst);
							return true;
						}
						inst.SetOperand(0, known);
					}
					mValues.Add(.(condition), isTrue);
				}
			}
			// It reads all memory and writes none.
			lastStore = null;
			return false;
		default:
		}

		bool changed = false;
		if (let value = InstructionSimplify.Simplify(inst, mQuery))
		{
			if (inst.HasUses)
			{
				inst.ReplaceAllUsesWith(value);
				changed = true;
			}
			if (Local.IsTriviallyDead(inst, mQuery.mLibrary))
			{
				Erase(inst);
				return true;
			}
		}

		// The caller may read memory after unwinding.
		if (inst.MayThrow)
			lastStore = null;

		if (SimpleValue.CanHandle(inst))
		{
			if (!mValues.TryGet(.(inst), let value))
			{
				mValues.Add(.(inst), inst);
				return changed;
			}
			CombineFlags(inst, value);
			inst.ReplaceAllUsesWith(value);
			Erase(inst);
			return true;
		}

		let access = MemoryAccess(inst);
		if (access.mIsLoad)
		{
			// Nothing can be taken over across an ordered load, but the value it loads can be used later.
			if (!access.IsUnordered)
			{
				lastStore = null;
				mGeneration++;
			}
			if ((inst.mOpcode == .Load) && inst.HasMetadataOf((.)MDKind.InvariantLoad))
			{
				let location = MemoryLocation.Get(inst);
				if (!mInvariants.TryGet(location, let start))
					mInvariants.Add(location, mGeneration);
			}
			mLoads.TryGet(.(access.mPointer), let known);
			if (let value = GetMatchingValue(known, access))
			{
				if (known.mIsLoad)
				{
					if (let load = value as Instruction)
						Local.CombineMetadataForCSE(load, inst, false);
				}
				inst.ReplaceAllUsesWith(value);
				Erase(inst);
				return true;
			}
			AddLoadValue(access);
			lastStore = null;
			return changed;
		}

		if (inst.MayReadMemory && !access.mIsStore)
			lastStore = null;
		// An ordered or volatile store also counts as reading.
		if ((inst.mOpcode == .Store) && inst.MayReadMemory)
			lastStore = null;

		// Of two equal memsets a later pass may rather remove the first one.
		if (!access.mIsStore && CallValue.CanHandle(inst) && !IsMemSetInst(inst))
		{
			let call = (CallBase)inst;
			if (mCalls.TryGet(.(call), let known) && (known.mGeneration == mGeneration) && (known.mInst.MayReadMemory == inst.MayReadMemory))
			{
				CombineFlags(inst, known.mInst);
				inst.ReplaceAllUsesWith(known.mInst);
				Erase(inst);
				return true;
			}
			// The call belongs to the generation after its writes.
			if (inst.MayWriteMemory)
				mGeneration++;
			mCalls.Add(.(call), (inst, mGeneration));
			return changed;
		}

		if (let address = inst as GetElementPtrInst)
		{
			let key = GEPValue(address, mQuery.mLayout);
			if (!mAddresses.TryGet(key, let value))
			{
				mAddresses.Add(key, inst);
				return changed;
			}
			CombineFlags(inst, value);
			inst.ReplaceAllUsesWith(value);
			Erase(inst);
			return true;
		}

		// Later loads can move before a release fence. Stores cannot move after it, which is handled above.
		if ((inst.mOpcode == .Fence) && (((MemoryInst)inst).mOrdering == .Release))
			return changed;

		if (access.mIsStore)
		{
			// Writing back what was loaded changes nothing.
			if (mLoads.TryGet(.(access.mPointer), let known) && (known.mInst == GetMatchingValue(known, access)) && (known.mInst != null))
			{
				Erase(inst);
				return true;
			}
		}

		if (inst.MayWriteMemory)
		{
			mGeneration++;
			if (access.mIsStore)
			{
				if ((lastStore != null) && IsOverriding(MemoryAccess(lastStore), access))
				{
					Erase(lastStore);
					changed = true;
				}
				// The stored value is what is there now. This also holds for volatile stores.
				AddLoadValue(access);
				lastStore = (access.IsUnordered && !access.IsVolatile) ? inst : null;
			}
		}
		return changed;
	}

	void AddLoadValue(MemoryAccess access) => mLoads.Add(.(access.mPointer),
		.() { mInst = access.mInst, mGeneration = mGeneration, mIsMasked = access.mIsMasked, mIsAtomic = access.IsAtomic, mIsLoad = access.mIsLoad });
}

/// early-cse
class EarlyCSEPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let query = SimplifyQuery(func.DataLayout, analyses.Get<TargetLibraryInfo>(func), analyses.Get<DominatorTree>(func), analyses.Get<AssumptionCache>(func));
		return scope EarlyCSE(func, query).Run() ? .CFG() : .All();
	}
}
