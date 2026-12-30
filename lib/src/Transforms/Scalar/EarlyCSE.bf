// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/EarlyCSE.cpp. Memory intrinsics of targets are treated as unknown calls.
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

/// Removes trivially redundant instructions on a walk over the dominator tree: ones that simplify or are computed
/// already, loads of a value that is known, and stores that are overwritten right away or change nothing.
class EarlyCSEPass : FunctionPass
{
	/// Combines hashes of addresses and numbers.
	struct Hasher
	{
		public int mHash = 17;

		public void Add(int value) mut { mHash = (mHash ^ value) &* 0x9E3779B97F4A7C1 ^ (mHash >> 29); }
		public void Add(Object value) mut => Add((int)Internal.UnsafeCastToPtr(value) >> 4);

		public void AddOperands(Instruction inst, int start = 0) mut
		{
			for (int i = start; i < inst.NumOperands; i++)
				Add(inst.GetOperand(i));
		}
	}

	static bool IsBelow(Value a, Value b) => (int)Internal.UnsafeCastToPtr(a) < (int)Internal.UnsafeCastToPtr(b);

	static int HashCall(CallBase call)
	{
		var hasher = Hasher();
		// Convergent calls in different blocks must not be merged.
		if (call.IsConvergent)
			hasher.Add(call.mParent);
		hasher.AddOperands(call);
		return hasher.mHash;
	}

	/// An instruction whose result only depends on its operands. Keys are equal if one can replace the other.
	struct SimpleValue : IHashable
	{
		public Instruction mInst;

		public this(Instruction inst) { mInst = inst; }

		public static bool CanHandle(Instruction inst)
		{
			switch (inst.mOpcode)
			{
			case .Call:
				let call = (CallBase)inst;
				if (InstCast.IsConstrainedFPIntrinsic(call))
				{
					switch (call.IntrinsicID)
					{
					case .ExperimentalConstrainedFadd, .ExperimentalConstrainedFsub, .ExperimentalConstrainedFmul, .ExperimentalConstrainedFdiv,
						.ExperimentalConstrainedFrem, .ExperimentalConstrainedFptosi, .ExperimentalConstrainedSitofp, .ExperimentalConstrainedFptoui,
						.ExperimentalConstrainedUitofp, .ExperimentalConstrainedFcmp, .ExperimentalConstrainedFcmps:
						// The exception state and the rounding mode must not matter.
						let exceptions = call.ExceptionBehavior;
						let rounding = call.RoundingMode;
						return !(exceptions.HasValue && (exceptions.Value == .Strict)) && !(rounding.HasValue && (rounding.Value == .Dynamic));
					default:
					}
				}
				// A coroutine may continue on another thread, which changes what some of these return.
				return call.DoesNotAccessMemory && !call.Func.IsPresplitCoroutine;
			case .Select, .ExtractElement, .InsertElement, .ShuffleVector, .ExtractValue, .InsertValue, .Freeze, .ICmp, .FCmp, .FNeg: return true;
			default: return inst.mOpcode.IsCast || inst.mOpcode.IsBinaryOp;
			}
		}

		enum MinMax { None, SMin, SMax, UMin, UMax }

		/// Looks through a negated condition. Also tells whether an integer comparison makes the select a minimum or maximum.
		static bool MatchSelect(Instruction inst, out Value condition, out Value a, out Value b, out MinMax kind)
		{
			condition = a = b = null;
			kind = .None;
			if (inst.mOpcode != .Select)
				return false;
			condition = inst.GetOperand(0);
			a = inst.GetOperand(1);
			b = inst.GetOperand(2);
			Value inverted = null;
			if (Match(condition, m_Not(m_Value(ref inverted))))
			{
				condition = inverted;
				Swap!(a, b);
			}
			let compare = condition as CmpInst;
			if ((compare == null) || !compare.mPredicate.IsInt)
				return true;
			var predicate = compare.mPredicate;
			if ((compare.GetOperand(0) != a) || (compare.GetOperand(1) != b))
			{
				if ((compare.GetOperand(0) != b) || (compare.GetOperand(1) != a))
					return true;
				predicate = predicate.Swapped;
			}
			switch (predicate)
			{
			case .IUGT, .IUGE: kind = .UMax;
			case .IULT, .IULE: kind = .UMin;
			case .ISGT, .ISGE: kind = .SMax;
			case .ISLT, .ISLE: kind = .SMin;
			default:
			}
			return true;
		}

		public int GetHashCode()
		{
			var hasher = Hasher();
			hasher.Add((int)mInst.mOpcode);
			if (mInst.mOpcode.IsBinaryOp)
			{
				var lhs = mInst.GetOperand(0), rhs = mInst.GetOperand(1);
				if (mInst.mOpcode.IsCommutative && IsBelow(rhs, lhs))
					Swap!(lhs, rhs);
				hasher.Add(lhs);
				hasher.Add(rhs);
				return hasher.mHash;
			}
			if (let compare = mInst as CmpInst)
			{
				var lhs = compare.GetOperand(0), rhs = compare.GetOperand(1);
				var predicate = compare.mPredicate;
				if (IsBelow(rhs, lhs) || ((lhs == rhs) && (predicate.Swapped < predicate)))
				{
					Swap!(lhs, rhs);
					predicate = predicate.Swapped;
				}
				hasher.Add((int)predicate);
				hasher.Add(lhs);
				hasher.Add(rhs);
				return hasher.mHash;
			}
			if (MatchSelect(mInst, var condition, var a, var b, let kind))
			{
				if (kind != .None)
				{
					if (IsBelow(b, a))
						Swap!(a, b);
					hasher.Add((int)kind);
				}
				else if (let compare = condition as CmpInst)
				{
					// select (cmp p, x, y), a, b is the same as select (cmp !p, x, y), b, a.
					var predicate = compare.mPredicate;
					if (predicate.Inverse < predicate)
					{
						predicate = predicate.Inverse;
						Swap!(a, b);
					}
					hasher.Add((int)predicate);
					hasher.Add(compare.GetOperand(0));
					hasher.Add(compare.GetOperand(1));
				}
				else
					hasher.Add(condition);
				hasher.Add(a);
				hasher.Add(b);
				return hasher.mHash;
			}
			if (mInst.mOpcode.IsCast)
				hasher.Add(mInst.mType);
			if (let call = mInst as CallBase)
			{
				if (call.IsCommutative && (call.mNumArgs >= 2))
				{
					var lhs = call.GetOperand(0), rhs = call.GetOperand(1);
					if (IsBelow(rhs, lhs))
						Swap!(lhs, rhs);
					hasher.Add(lhs);
					hasher.Add(rhs);
					hasher.AddOperands(call, 2);
					return hasher.mHash;
				}
				if (InstCast.IsGCRelocateInst(call))
				{
					hasher.Add(call.GetOperand(0));
					hasher.Add(call.GetRelocated(1));
					hasher.Add(call.GetRelocated(2));
					return hasher.mHash;
				}
				return HashCall(call);
			}
			hasher.AddOperands(mInst);
			if (let indexed = mInst as ValueIndexInst)
			{
				for (let index in indexed.mIndices)
					hasher.Add(index);
			}
			return hasher.mHash;
		}

		public static bool operator==(Self keyA, Self keyB)
		{
			let instA = keyA.mInst, instB = keyB.mInst;
			if (instA.mOpcode != instB.mOpcode)
				return false;
			if (instA.IsIdenticalToWhenDefined(instB, true))
			{
				let call = instA as CallBase;
				return (call == null) || !call.IsConvergent || (instA.mParent == instB.mParent);
			}
			bool IsSwapped() => (instA.GetOperand(0) == instB.GetOperand(1)) && (instA.GetOperand(1) == instB.GetOperand(0));
			if (instA.mOpcode.IsBinaryOp)
				return instA.mOpcode.IsCommutative && IsSwapped();
			if (let compare = instA as CmpInst)
				return IsSwapped() && (compare.mPredicate.Swapped == ((CmpInst)instB).mPredicate);
			if (let callA = instA as CallBase)
			{
				let callB = (CallBase)instB;
				if ((callA.IntrinsicID == .None) || (callA.IntrinsicID != callB.IntrinsicID))
					return false;
				if (callA.IsCommutative && (callA.mNumArgs >= 2))
				{
					if (!IsSwapped() || (callA.mNumArgs != callB.mNumArgs))
						return false;
					for (int i = 2; i < callA.mNumArgs; i++)
					{
						if (callA.GetOperand(i) != callB.GetOperand(i))
							return false;
					}
					return callA.HasSameSpecialState(callB, false, true);
				}
				return InstCast.IsGCRelocateInst(callA) && (callA.GetOperand(0) == callB.GetOperand(0))
					&& (callA.GetRelocated(1) == callB.GetRelocated(1)) && (callA.GetRelocated(2) == callB.GetRelocated(2));
			}

			// Minimums and maximums with exchanged operands, and selects with inverted conditions.
			if (!MatchSelect(instA, let conditionA, let a1, let b1, let kindA))
				return false;
			MatchSelect(instB, let conditionB, let a2, let b2, let kindB);
			if (kindA == kindB)
			{
				if (kindA != .None)
					return ((a1 == a2) && (b1 == b2)) || ((a1 == b2) && (b1 == a2));
				if ((conditionA == conditionB) && (a1 == a2) && (b1 == b2))
					return true;
			}
			if ((a1 != b2) || (b1 != a2))
				return false;
			let compareA = conditionA as CmpInst, compareB = conditionB as CmpInst;
			return (compareA != null) && (compareB != null) && (compareA.GetOperand(0) == compareB.GetOperand(0))
				&& (compareA.GetOperand(1) == compareB.GetOperand(1)) && (compareA.mPredicate.Inverse == compareB.mPredicate);
		}
	}

	/// A call that only reads or only writes memory.
	struct CallValue : IHashable
	{
		public CallBase mCall;

		public this(CallBase call) { mCall = call; }

		public static bool CanHandle(Instruction inst)
		{
			let call = inst as CallBase;
			return (inst.mOpcode == .Call) && (call.OnlyReadsMemory() || call.OnlyWritesMemory()) && !inst.Func.IsPresplitCoroutine;
		}

		public int GetHashCode() => HashCall(mCall);
		public static bool operator==(Self a, Self b)
		{
			if (a.mCall.IsConvergent && (a.mCall.mParent != b.mCall.mParent))
				return false;
			return a.mCall.IsIdenticalToWhenDefined(b.mCall, true);
		}
	}

	/// Address computations, which are equal if they add the same constant to the same pointer.
	struct GEPValue : IHashable
	{
		public GetElementPtrInst mGEP;
		public int64? mOffset;

		public this(GetElementPtrInst gep, DataLayout layout)
		{
			mGEP = gep;
			mOffset = null;
			var offset = APInt(layout.IndexBits(gep.mType.ScalarType.AddressSpace), 0);
			if (gep.AccumulateConstantOffset(layout, ref offset) && (offset.SignificantBits <= 64))
				mOffset = offset.SExtValue;
		}

		public int GetHashCode()
		{
			var hasher = Hasher();
			if (!mOffset.HasValue)
			{
				hasher.AddOperands(mGEP);
				return hasher.mHash;
			}
			hasher.Add(mGEP.GetOperand(0));
			hasher.Add((int)mOffset.Value);
			return hasher.mHash;
		}

		public static bool operator==(Self a, Self b)
		{
			if (a.mGEP.GetOperand(0) != b.mGEP.GetOperand(0))
				return false;
			if (a.mOffset.HasValue && b.mOffset.HasValue)
				return a.mOffset.Value == b.mOffset.Value;
			return a.mGEP.IsIdenticalToWhenDefined(b.mGEP);
		}
	}

	struct PointerKey : IHashable
	{
		public Value mPointer;

		public this(Value pointer) { mPointer = pointer; }
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mPointer) >> 4;
		public static bool operator==(Self a, Self b) => a.mPointer == b.mPointer;
	}

	/// What a load, store, masked load or masked store does.
	struct MemoryAccessInfo
	{
		public Instruction mInst;
		public IntrinsicID mIntrinsic = .None;
		/// Null for everything else.
		public Value mPointer = null;
		public bool mIsLoad = false, mIsStore = false;

		public this(Instruction inst)
		{
			mInst = inst;
			if (let call = inst as CallBase)
			{
				mIntrinsic = call.IntrinsicID;
				mIsLoad = mIntrinsic == .MaskedLoad;
				mIsStore = mIntrinsic == .MaskedStore;
				if (mIsLoad || mIsStore)
					mPointer = inst.GetOperand(mIsLoad ? 0 : 1);
				return;
			}
			mIsLoad = inst.mOpcode == .Load;
			mIsStore = inst.mOpcode == .Store;
			if (mIsLoad || mIsStore)
				mPointer = ((MemoryInst)inst).Pointer;
		}

		public bool IsValid => mPointer != null;
		public bool IsMasked => IsValid && (mIntrinsic != .None);
		public bool IsAtomic => IsValid && !IsMasked && ((MemoryInst)mInst).IsAtomic;
		public bool IsVolatile => IsValid && !IsMasked && mInst.IsVolatile;
		/// Neither volatile nor more than unordered.
		public bool IsUnordered => !IsValid || IsMasked || ((MemoryInst)mInst).IsUnordered;
		public Value StoredValue => mInst.GetOperand(0);
		public IRType ValueType => mIsLoad ? mInst.mType : StoredValue.mType;
		public Value Mask => mInst.GetOperand(mIsLoad ? 1 : 2);
	}

	/// The value that memory has at some address, from a load or store.
	struct KnownMemory
	{
		public Instruction mDef = null;
		public int mGeneration = 0;
		public bool mIsMasked = false, mIsAtomic = false, mIsLoad = false;

		public this() { }
		public this(MemoryAccessInfo access, int generation)
		{
			mDef = access.mInst;
			mGeneration = generation;
			mIsMasked = access.IsMasked;
			mIsAtomic = access.IsAtomic;
			mIsLoad = access.mIsLoad;
		}
	}

	/// A node on the walk over the tree, with the sizes of the tables when it was entered.
	struct NodeState
	{
		public DomNode mNode;
		public int mNextChild = 0;
		/// Of memory at the end of the block.
		public int mGeneration;
		public int mValues, mLoads, mInvariants, mCalls, mGEPs;
	}

	/// Clobber queries are expensive. Behind this many of them the defining access is used.
	const int cClobberLimit = 500;

	readonly bool mUseMemorySSA;
	TargetLibraryInfo mLibrary;
	DominatorTree mTree;
	MemorySSA mMemory;
	MemorySSAUpdater mUpdater;
	SimplifyQuery mQuery;
	int mNumClobberQueries;
	/// Counts changes of memory. What was loaded in the same generation is still there.
	int mGeneration;

	ScopedHashTable<SimpleValue, Value> mValues;
	ScopedHashTable<PointerKey, KnownMemory> mLoads;
	/// Locations that do not change any more, with the generation since when.
	ScopedHashTable<MemoryLocation, int> mInvariants;
	ScopedHashTable<CallValue, (Instruction call, int generation)> mCalls;
	ScopedHashTable<GEPValue, Value> mGEPs;

	public this(bool useMemorySSA)
	{
		mUseMemorySSA = useMemorySSA;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mLibrary = analyses.Get<TargetLibraryInfo>(func);
		mTree = analyses.Get<DominatorTree>(func);
		mMemory = mUseMemorySSA ? analyses.Get<MemorySSA>(func) : null;
		mUpdater = null;
		if (mMemory != null)
			mUpdater = scope:: .(mMemory);
		mQuery = .(func.mModule.mDataLayout, mLibrary, mTree, analyses.Get<AssumptionCache>(func));
		mNumClobberQueries = 0;
		mValues = scope .();
		mLoads = scope .();
		mInvariants = scope .();
		mCalls = scope .();
		mGEPs = scope .();
		if (!Walk())
			return PreservedAnalyses.All();
		return mUseMemorySSA ? PreservedAnalyses.CFG().Preserve<MemorySSA>() : PreservedAnalyses.CFG();
	}

	bool Walk()
	{
		bool changed = false;
		let stack = scope List<NodeState>();
		void Enter(DomNode node, int generation)
		{
			var state = NodeState()
				{
					mNode = node, mValues = mValues.Enter(), mLoads = mLoads.Enter(), mInvariants = mInvariants.Enter(), mCalls = mCalls.Enter(),
					mGEPs = mGEPs.Enter()
				};
			mGeneration = generation;
			changed |= ProcessBlock(node.mBlock);
			state.mGeneration = mGeneration;
			stack.Add(state);
		}
		Enter(mTree.mRootNode, 0);
		while (!stack.IsEmpty)
		{
			var state = ref stack.Back;
			if (state.mNextChild < state.mNode.mChildren.Count)
			{
				Enter(state.mNode.mChildren[state.mNextChild++], state.mGeneration);
				continue;
			}
			mValues.Leave(state.mValues);
			mLoads.Leave(state.mLoads);
			mInvariants.Leave(state.mInvariants);
			mCalls.Leave(state.mCalls);
			mGEPs.Leave(state.mGEPs);
			stack.PopBack();
		}
		return changed;
	}

	void Erase(Instruction inst)
	{
		if (mMemory != null)
			mUpdater.Remove(inst, true);
		inst.EraseFromParent();
	}

	// Memory

	/// Nothing changed the memory that later reads since earlier. Generations are those of the two.
	bool IsSameMemory(int earlierGeneration, int laterGeneration, Instruction earlier, Instruction later)
	{
		if (earlierGeneration == laterGeneration)
			return true;
		if (mMemory == null)
			return false;
		// MemorySSA knows that an instruction without an access does not touch memory that changes.
		let earlierAccess = mMemory.GetAccess(earlier), laterAccess = mMemory.GetAccess(later);
		if ((earlierAccess == null) || (laterAccess == null))
			return true;
		MemoryAccess clobber;
		if (mNumClobberQueries < cClobberLimit)
		{
			clobber = mMemory.Walker.GetClobber(laterAccess);
			mNumClobberQueries++;
		}
		else
			clobber = laterAccess.Defining;
		return mMemory.Dominates(clobber, earlierAccess);
	}

	bool IsInvariantAt(Instruction inst, int generation)
	{
		// A load that is marked could be made anywhere where the memory can be read.
		if ((inst.mOpcode == .Load) && (inst.GetMetadata((.)MDKind.InvariantLoad) != null))
			return true;
		let location = MemoryLocation.GetOrNone(inst);
		if (location == null)
			return false;
		return mInvariants.TryGet(location.Value, let since) && (since <= generation);
	}

	void AddInvariant(MemoryLocation location)
	{
		if (!mInvariants.TryGet(location, ?))
			mInvariants.Insert(location, mGeneration);
	}

	/// All lanes that a has are in b.
	static bool IsSubmask(Value a, Value b)
	{
		if (a == b)
			return true;
		if ((a is UndefValue) || (b is UndefValue))
			return false;
		let maskA = a as Constant, maskB = b as Constant;
		if ((maskA == null) || (maskB == null) || (maskA.mType != maskB.mType) || maskA.IsNullValue || maskB.IsNullValue || maskA.mType.IsScalable)
			return false;
		for (int i < (int)maskA.mType.NumElements)
		{
			let laneA = maskA.GetAggregateElement(i), laneB = maskB.GetAggregateElement(i);
			if ((laneA == null) || (laneB == null))
				return false;
			if (((laneA is ConstantInt) && ((ConstantInt)laneA).IsNullValue) || ((laneB is ConstantInt) && !((ConstantInt)laneB).IsNullValue))
				continue;
			if ((laneA is UndefValue) || (laneB is UndefValue) || (laneA != laneB))
				return false;
		}
		return true;
	}

	/// Whether earlier provides all lanes that the later access needs, or for two stores, overwrites all of the earlier one.
	static bool DoMasksMatch(MemoryAccessInfo earlier, MemoryAccessInfo later)
	{
		if (earlier.mPointer != later.mPointer)
			return false;
		if (earlier.mIsStore && later.mIsStore)
			return IsSubmask(earlier.Mask, later.Mask);
		if (later.mIsLoad)
		{
			// The lanes that are off must not matter, unless all is the same.
			let passThrough = later.mInst.GetOperand(2);
			if (earlier.mIsLoad && (earlier.Mask == later.Mask) && (earlier.mInst.GetOperand(2) == passThrough))
				return true;
			if (!(passThrough is UndefValue))
				return false;
		}
		return IsSubmask(later.Mask, earlier.Mask);
	}

	/// The value that a load or store at a known address may use: for a load the loaded value, for a store the load whose
	/// result it writes back. Null if there is none.
	Value GetMatchingValue(KnownMemory known, MemoryAccessInfo access)
	{
		if ((known.mDef == null) || (known.mIsMasked != access.IsMasked) || access.IsVolatile || !access.IsUnordered)
			return null;
		// An atomic load cannot be served from a plain one.
		if (access.mIsLoad && !known.mIsAtomic && access.IsAtomic)
			return null;
		let earlier = MemoryAccessInfo(known.mDef);
		Value result = null;
		if (access.mIsStore)
		{
			result = access.StoredValue;
			if (known.mDef != result)
				return null;
		}
		if (access.IsMasked && !DoMasksMatch(earlier, access))
			return null;
		if (!IsInvariantAt(access.mInst, known.mGeneration) && !IsSameMemory(known.mGeneration, mGeneration, known.mDef, access.mInst))
			return null;
		if (result != null)
			return result;
		result = earlier.mIsLoad ? earlier.mInst : earlier.StoredValue;
		return (result.mType == access.mInst.mType) ? result : null;
	}

	/// The later store writes to all that the earlier one wrote to, which is unordered.
	static bool IsOverwritten(MemoryAccessInfo earlier, MemoryAccessInfo later)
	{
		if ((earlier.mPointer != later.mPointer) || (earlier.ValueType != later.ValueType) || !later.IsUnordered || (earlier.IsMasked != later.IsMasked))
			return false;
		return !earlier.IsMasked || DoMasksMatch(earlier, later);
	}

	// Values

	/// Uses of a value that are dominated by one side of a branch on it know what it is.
	bool PropagateCondition(Instruction condition, Instruction branch, BasicBlock block)
	{
		let isTrue = branch.GetSuccessor(0) == block;
		let known = block.Context.GetBool(isTrue);
		bool changed = false;
		let worklist = scope List<Instruction>();
		let visited = scope HashSet<Instruction>();
		worklist.Add(condition);
		while (!worklist.IsEmpty)
		{
			let inst = worklist.PopBack();
			mValues.Insert(.(inst), known);
			changed |= Local.ReplaceDominatedUsesWith(inst, known, mTree, .(branch.mParent, block)) != 0;
			// If an and is true, both sides are; if an or is false, so are both sides.
			Value left = null, right = null;
			let isBoth = isTrue ? Match(inst, m_LogicalAnd(m_Value(ref left), m_Value(ref right)))
				: Match(inst, m_LogicalOr(m_Value(ref left), m_Value(ref right)));
			if (!isBoth)
				continue;
			for (let side in Value[?](left, right))
			{
				let operand = side as Instruction;
				if ((operand != null) && SimpleValue.CanHandle(operand) && visited.Add(operand))
					worklist.Add(operand);
			}
		}
		return changed;
	}

	/// Makes the flags and attributes of the value that stays right for the instruction it replaces.
	static void CombineFlags(Instruction from, Value to)
	{
		let inst = to as Instruction;
		if (inst == null)
			return;
		// If poison would be undefined behavior anyway, the flags are right for both.
		if (inst.IsFPMathOperator || (inst.HasPoisonGeneratingFlags && !ValueTracking.ProgramUndefinedIfPoison(inst)))
			inst.AndIRFlags(from);
		if ((from is CallBase) && (to is CallBase))
			((CallBase)to).TryIntersectAttributes((CallBase)from);
	}

	void ReplaceAndErase(Instruction inst, Value value)
	{
		if (inst.HasUses)
			inst.ReplaceAllUsesWith(value);
		Erase(inst);
	}

	bool ProcessBlock(BasicBlock block)
	{
		bool changed = false;
		let context = block.Context;
		let pred = block.SinglePredecessor;
		// Memory may have changed on another way here.
		if (pred == null)
			mGeneration++;
		else
		{
			let branch = pred.Terminator;
			if ((branch.mOpcode == .Br) && (branch.NumOperands == 3))
			{
				let condition = branch.GetOperand(0) as Instruction;
				if ((condition != null) && SimpleValue.CanHandle(condition))
					changed |= PropagateCondition(condition, branch, block);
			}
		}

		// The last store, as long as nothing may have read from memory since.
		Instruction lastStore = null;
		Instruction next = null;
		for (var inst = block.mFirst; inst != null; inst = next)
		{
			next = inst.mNext;
			if (Local.IsTriviallyDead(inst, mLibrary))
			{
				Local.SalvageDebugInfo(inst);
				Erase(inst);
				changed = true;
				continue;
			}

			if (let call = inst as CallBase)
			{
				bool isDone = true;
				switch (call.IntrinsicID)
				{
				case .Assume:
					let condition = call.GetOperand(0) as Instruction;
					if ((condition != null) && SimpleValue.CanHandle(condition))
						mValues.Insert(.(condition), context.GetBool(true));
				// These claim to write memory, but do not.
				case .ExperimentalNoaliasScopeDecl, .Sideeffect, .Pseudoprobe:
				case .InvariantStart:
					// With users there may be an invariant.end.
					if (!inst.HasUses)
						AddInvariant(MemoryLocation.GetForArgument(call, 1, mLibrary));
				case .ExperimentalGuard:
					// A guard that stays may read any memory, but does not write.
					if (ProcessGuard(call))
						changed = true;
					else
						lastStore = null;
				default: isDone = false;
				}
				if (isDone)
					continue;
			}

			if (let value = InstructionSimplify.Simplify(inst, mQuery))
			{
				if (inst.HasUses)
				{
					inst.ReplaceAllUsesWith(value);
					changed = true;
				}
				if (Local.IsTriviallyDead(inst, mLibrary))
				{
					Erase(inst);
					changed = true;
					continue;
				}
			}

			if (inst.MayThrow)
				lastStore = null;

			if (SimpleValue.CanHandle(inst))
			{
				if (mValues.TryGet(.(inst), let value))
				{
					CombineFlags(inst, value);
					ReplaceAndErase(inst, value);
					changed = true;
				}
				else
					mValues.Insert(.(inst), inst);
				continue;
			}

			let access = MemoryAccessInfo(inst);
			if (access.mIsLoad)
			{
				if (access.IsVolatile || !access.IsUnordered)
				{
					lastStore = null;
					mGeneration++;
				}
				if (!access.IsMasked && (inst.GetMetadata((.)MDKind.InvariantLoad) != null))
					AddInvariant(MemoryLocation.Get(inst));
				mLoads.TryGet(.(access.mPointer), let known);
				if (let value = GetMatchingValue(known, access))
				{
					if (known.mIsLoad && (value is Instruction))
						Local.CombineMetadataForCSE((Instruction)value, inst, false);
					ReplaceAndErase(inst, value);
					changed = true;
					continue;
				}
				mLoads.Insert(.(access.mPointer), .(access, mGeneration));
				lastStore = null;
				continue;
			}

			// Ordered stores count as reading, masked ones do not.
			if (inst.MayReadMemory && !access.IsMasked)
				lastStore = null;

			if (CallValue.CanHandle(inst) && !access.mIsStore && !InstCast.IsMemSetInst(inst))
			{
				let call = (CallBase)inst;
				if (mCalls.TryGet(.(call), let known) && IsSameMemory(known.generation, mGeneration, known.call, inst)
					&& (known.call.MayReadMemory == inst.MayReadMemory))
				{
					CombineFlags(inst, known.call);
					ReplaceAndErase(inst, known.call);
					changed = true;
					continue;
				}
				if (inst.MayWriteMemory)
					mGeneration++;
				mCalls.Insert(.(call), (call, mGeneration));
				continue;
			}

			if (let gep = inst as GetElementPtrInst)
			{
				let key = GEPValue(gep, mQuery.mLayout);
				if (mGEPs.TryGet(key, let value))
				{
					CombineFlags(inst, value);
					ReplaceAndErase(inst, value);
					changed = true;
				}
				else
					mGEPs.Insert(key, inst);
				continue;
			}

			// Loads may move over a release fence upwards, so values stay known. That it reads keeps stores alive.
			if ((inst.mOpcode == .Fence) && (((MemoryInst)inst).mOrdering == .Release))
				continue;

			// Writing back what was just loaded.
			if (access.mIsStore && mLoads.TryGet(.(access.mPointer), let known))
			{
				if (GetMatchingValue(known, access) == known.mDef)
				{
					Erase(inst);
					changed = true;
					continue;
				}
			}

			if (!inst.MayWriteMemory)
				continue;
			mGeneration++;
			if (!access.mIsStore)
				continue;
			if ((lastStore != null) && IsOverwritten(.(lastStore), access))
			{
				Erase(lastStore);
				changed = true;
			}
			mLoads.Insert(.(access.mPointer), .(access, mGeneration));
			lastStore = access.IsUnordered ? inst : null;
		}
		return changed;
	}

	/// A guard goes if its condition is known to hold. Behind it, it does.
	bool ProcessGuard(CallBase guard)
	{
		let condition = guard.GetOperand(0) as Instruction;
		if ((condition == null) || !SimpleValue.CanHandle(condition))
			return false;
		if (mValues.TryGet(.(condition), let known))
		{
			if ((known is ConstantInt) && ((ConstantInt)known).mValue.IsOne)
			{
				Erase(guard);
				return true;
			}
			guard.SetOperand(0, known);
		}
		mValues.Insert(.(condition), guard.Context.GetBool(true));
		return false;
	}
}
