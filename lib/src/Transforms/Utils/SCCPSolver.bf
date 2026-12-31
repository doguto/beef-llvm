// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SCCPSolver.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using static BeefLLVM.Analysis.InstructionSimplify;
using static BeefLLVM.Analysis.ValueTracking;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

/// Sparse conditional constant propagation: assumes that blocks cannot be reached and values are unknown until shown otherwise.
class SCCPSolver
{
	/// How often a range may grow before it is given up, where recursion could widen it step by step.
	const int cMaxRangeExtensions = 10;

	struct Edge : this(BasicBlock mFrom, BasicBlock mTo), IHashable
	{
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mFrom) * 31 ^ ((int)Internal.UnsafeCastToPtr(mTo) >> 4);
	}

	DataLayout mLayout;
	/// Null if functions of more than one kind of library are looked at: then mAnalyses has it.
	TargetLibraryInfo mLibrary;
	AnalysisManager mAnalyses;
	BumpAllocator mAlloc = new .() ~ delete _;
	HashSet<BasicBlock> mExecutable = new .() ~ delete _;
	/// Executable blocks that have been gone through at least once.
	HashSet<BasicBlock> mVisited = new .() ~ delete _;
	/// One state, or for structs one for each field.
	Dictionary<Value, ValueLatticeElement*> mStates = new .() ~ delete _;
	/// What functions return, by field for structs, when all returns are seen.
	Dictionary<IRFunction, ValueLatticeElement*> mReturns = new .() ~ delete _;
	List<IRFunction> mReturnOrder = new .() ~ delete _;
	/// Contents of globals of which all accesses are seen.
	Dictionary<GlobalVariable, ValueLatticeElement*> mGlobals = new .() ~ delete _;
	/// Functions of which all calls are seen.
	SetVector<IRFunction> mArgumentTracked = new .() ~ delete _;
	/// Functions of which the return value is needed as it is.
	public HashSet<IRFunction> mMustPreserveReturns = new .() ~ delete _;
	/// Instructions to look at again.
	SetVector<Instruction> mInstWorklist = new .() ~ delete _;
	List<BasicBlock> mBlockWorklist = new .() ~ delete _;
	/// The instruction reached in a block that is gone through for the first time.
	Instruction mCurrent;
	HashSet<Edge> mFeasibleEdges = new .() ~ delete _;
	Dictionary<IRFunction, PredicateInfo> mPredicates = new .() ~ DeleteDictionaryAndValues!(_);
	/// Instructions that depend on a value without using it.
	Dictionary<Value, SetVector<Instruction>> mAdditionalUsers = new .() ~ DeleteDictionaryAndValues!(_);
	/// What followed from the results of calls that go to other functions now.
	SetVector<Instruction> mInvalidated = new .() ~ delete _;
	/// What simplification created. Nothing is known about these.
	HashSet<Value> mInserted = new .() ~ delete _;

	public this(DataLayout layout, TargetLibraryInfo library)
	{
		mLayout = layout;
		mLibrary = library;
	}

	/// For a whole module.
	public this(DataLayout layout, AnalysisManager analyses)
	{
		mLayout = layout;
		mAnalyses = analyses;
	}

	public static bool CanTrackArguments(IRFunction func) => func.mLinkage.IsLocal && !func.HasAddressTaken;
	public static bool CanTrackReturns(IRFunction func) => func.HasExactDefinition && !func.HasFnAttribute(.Naked);

	/// A call of llvm.scmp or llvm.ucmp.
	static CallBase AsThreeWayCompare(Instruction inst) => ((inst.IntrinsicID == .Scmp) || (inst.IntrinsicID == .Ucmp)) ? (CallBase)inst : null;

	static bool HasAttachedCall(CallBase call)
	{
		if (call.mBundles != null)
		{
			for (let bundle in call.mBundles)
			{
				if (bundle.mTag == "clang.arc.attachedcall")
					return true;
			}
		}
		return false;
	}

	static int NumFields(IRType type) => type.IsStruct ? type.mContained.Count : 1;

	/// The state of a value, or of a field if it is a struct. Constants are known from the start.
	ValueLatticeElement* GetState(Value value, int field = 0)
	{
		if (mStates.TryAdd(value, ?, var states))
		{
			let count = NumFields(value.mType);
			*states = new:mAlloc ValueLatticeElement[count]*;
			for (int i < count)
				(*states)[i] = default;
			if (let constant = value as Constant)
			{
				if (!value.mType.IsStruct)
					(*states)[0].MarkConstant(constant);
				else
				{
					for (int i < count)
					{
						if (let element = constant.GetAggregateElement(i))
							(*states)[i].MarkConstant(element);
						else
							(*states)[i].MarkOverdefined();
					}
				}
			}
		}
		return *states + field;
	}

	ValueLatticeElement* MakeStates(IRType type)
	{
		let count = NumFields(type);
		let states = new:mAlloc ValueLatticeElement[count]*;
		for (int i < count)
			states[i] = default;
		return states;
	}

	static bool IsConstant(ValueLatticeElement state) => state.HasSingleValue;
	static bool IsOverdefined(ValueLatticeElement state) => !state.IsUnknownOrUndef && !state.HasSingleValue;

	Constant GetConstant(ValueLatticeElement state, IRType type)
	{
		if (state.IsConstant)
			return state.ConstantValue;
		if (state.IsConstantRange() && (let element = state.RangeValue.SingleElement))
			return ConstantInt.Get(type, element);
		return null;
	}

	// ---- What to solve

	public void AddPredicateInfo(IRFunction func, DominatorTree tree, AssumptionCache assumptions) =>
		mPredicates[func] = new .(func, tree, assumptions);

	public void RemoveCopies(IRFunction func)
	{
		if (mPredicates.TryGetValue(func, let info))
			info.RemoveCopies();
	}

	public void AddTrackedFunction(IRFunction func)
	{
		if (func.ReturnType.IsVoid || !mReturns.TryAdd(func, MakeStates(func.ReturnType)))
			return;
		mReturnOrder.Add(func);
	}

	public void AddArgumentTrackedFunction(IRFunction func) => mArgumentTracked.Add(func);
	public bool IsArgumentTracked(IRFunction func) => mArgumentTracked.Contains(func);

	public void TrackGlobal(GlobalVariable global)
	{
		if (global.mValueType.IsAggregate)
			return;
		let state = MakeStates(global.mValueType);
		state.MarkConstant(global.Initializer);
		mGlobals[global] = state;
	}

	public ValueLatticeElement? GetGlobalState(GlobalVariable global) => mGlobals.TryGetValue(global, let state) ? *state : null;

	public void TrackArgument(Argument argument)
	{
		if (argument.mType.IsStruct)
			MarkOverdefined(argument);
		else
			Merge(argument, GetArgumentState(argument));
	}

	static ValueLatticeElement GetArgumentState(Argument argument)
	{
		if (argument.mType.IsIntOrIntVector && (let range = argument.Range))
			return .Range(range);
		if (argument.HasNonNullAttr())
			return .Not(Constant.NullValue(argument.mType));
		return .Overdefined;
	}

	public bool MarkBlockExecutable(BasicBlock block)
	{
		if (!mExecutable.Add(block))
			return false;
		mBlockWorklist.Add(block);
		return true;
	}

	public bool IsBlockExecutable(BasicBlock block) => mExecutable.Contains(block);
	public bool IsEdgeFeasible(BasicBlock from, BasicBlock to) => mFeasibleEdges.Contains(.(from, to));

	public void Solve(Span<IRFunction> funcs)
	{
		bool isResolved;
		repeat
		{
			Solve();
			isResolved = true;
			for (let func in funcs)
				isResolved &= !ResolveUndefs(func);
		}
		while (!isResolved);
	}

	void Solve()
	{
		while (!mBlockWorklist.IsEmpty || !mInstWorklist.IsEmpty)
		{
			while (!mInstWorklist.IsEmpty)
				Visit(mInstWorklist.PopBack());
			while (!mBlockWorklist.IsEmpty)
			{
				let block = mBlockWorklist.PopBack();
				mVisited.Add(block);
				for (let inst in block.Instructions)
				{
					mCurrent = inst;
					Visit(inst);
				}
				mCurrent = null;
			}
		}
	}

	/// For functions that were called and are not any more.
	public void MarkFunctionUnreachable(IRFunction func)
	{
		for (let block in func.Blocks)
			mExecutable.Remove(block);
	}

	public ValueLatticeElement GetValueState(Value value) => *GetState(value);

	/// For a copy of a function that is only called with certain constants. Other arguments are like those of the original.
	public void SetArguments(IRFunction clone, IRFunction original, Span<(Argument formal, Constant actual)> constants)
	{
		int next = 0;
		for (let argument in clone.mArgs)
		{
			let old = original.mArgs[argument.mIndex];
			let isConstant = (next < constants.Length) && (constants[next].formal == old);
			let isStruct = argument.mType.IsStruct;
			for (int i < NumFields(argument.mType))
			{
				if (isConstant)
					GetState(argument, i).MarkConstant(isStruct ? constants[next].actual.GetAggregateElement(i) : constants[next].actual);
				else
				{
					// Looking up the second one may move the table, but not the states.
					let state = GetState(old, i);
					*GetState(argument, i) = *state;
				}
			}
			if (isConstant)
				next++;
		}
	}

	/// All that the function returns is constant.
	public bool IsReturnKnown(IRFunction func)
	{
		let states = mReturns[func];
		for (int i < NumFields(func.ReturnType))
		{
			// Of a struct, each field has to be known.
			if (func.ReturnType.IsStruct ? !IsConstant(states[i]) : IsOverdefined(states[i]))
				return false;
		}
		return true;
	}

	/// The call goes to another function now, so forgets what followed from its result.
	public void ResetCall(CallBase call)
	{
		let worklist = scope List<Instruction>() { call };
		while (!worklist.IsEmpty)
		{
			let inst = worklist.PopBack();
			if (!mInvalidated.Add(inst) || !mExecutable.Contains(inst.mParent))
				continue;
			Value value = null;
			if (inst.mOpcode == .Ret)
			{
				if (mReturns.TryGetValue(inst.Func, let states))
				{
					for (int i < NumFields(inst.Func.ReturnType))
						states[i] = default;
					value = inst.Func;
				}
			}
			else if (mStates.TryGetValue(inst, let states))
			{
				for (int i < NumFields(inst.mType))
					states[i] = default;
				value = inst;
			}
			if (value == null)
				continue;
			for (let use in value.Uses)
			{
				if (let user = use.mUser as Instruction)
					worklist.Add(user);
			}
			if (mAdditionalUsers.TryGetValue(value, let users))
				worklist.AddRange(users.mItems);
		}
		VisitCallResult(call);
	}

	public void SolveInvalidated()
	{
		bool isResolved;
		repeat
		{
			Solve();
			isResolved = true;
			for (let inst in mInvalidated.mItems)
				isResolved &= !ResolveUndef(inst);
		}
		while (!isResolved);
		mInvalidated.Clear();
	}

	/// Instructions with an undef operand have no result while solving, as undef may still become a certain constant.
	/// What is left in the end has to get some result, else it would look unreachable.
	bool ResolveUndefs(IRFunction func)
	{
		bool changed = false;
		for (let block in func.Blocks)
		{
			if (!mExecutable.Contains(block))
				continue;
			for (let inst in block.Instructions)
				changed |= ResolveUndef(inst);
		}
		return changed;
	}

	bool ResolveUndef(Instruction inst)
	{
		if (inst.mType.IsVoid)
			return false;
		// The results of functions that are looked at and of loads from tracked globals are determined later.
		if (let call = inst as CallBase)
		{
			if ((call.CalledFunction != null) && mReturns.ContainsKey(call.CalledFunction))
				return false;
		}
		if (inst.mType.IsStruct)
		{
			// These follow from their operands.
			if ((inst.mOpcode == .ExtractValue) || (inst.mOpcode == .InsertValue))
				return false;
			for (int i < NumFields(inst.mType))
			{
				let state = GetState(inst, i);
				if (state.IsUnknown)
				{
					state.MarkOverdefined();
					PushUsers(inst);
					return true;
				}
			}
			return false;
		}
		if (!GetState(inst).IsUnknown || (inst.mOpcode == .Load))
			return false;
		return MarkOverdefined(inst);
	}

	// ---- Changes of states

	void Push(Instruction inst)
	{
		// The rest of a block that is gone through for the first time will be reached anyway.
		if ((mCurrent != null) && (inst.mParent == mCurrent.mParent) && !inst.ComesBefore(mCurrent))
			return;
		if (mVisited.Contains(inst.mParent))
			mInstWorklist.Add(inst);
	}

	void PushUsers(Value value)
	{
		for (let use in value.Uses)
		{
			if (let user = use.mUser as Instruction)
				Push(user);
		}
		if (mAdditionalUsers.TryGetValue(value, let users))
		{
			for (let user in users.mItems)
				Push(user);
		}
	}

	void AddAdditionalUser(Value value, Instruction user)
	{
		if (mAdditionalUsers.TryAdd(value, ?, var users))
			*users = new .();
		(*users).Add(user);
	}

	bool MarkOverdefined(Value value)
	{
		bool changed = false;
		for (int i < NumFields(value.mType))
			changed |= GetState(value, i).MarkOverdefined();
		if (changed)
			PushUsers(value);
		return changed;
	}

	void MarkConstant(Value value, Constant constant)
	{
		if (GetState(value).MarkConstant(constant))
			PushUsers(value);
	}

	void MarkNotNull(Value value)
	{
		if (GetState(value).MarkNotConstant(Constant.NullValue(value.mType)))
			PushUsers(value);
	}

	/// Includes new results of the value.
	void Merge(Value value, ValueLatticeElement result, MergeOptions options = .(), int field = 0)
	{
		if (GetState(value, field).MergeIn(result, options))
			PushUsers(value);
	}

	static MergeOptions WideningLimit => .WidenSteps(cMaxRangeExtensions);

	void MarkEdgeExecutable(BasicBlock from, BasicBlock to)
	{
		if (!mFeasibleEdges.Add(.(from, to)) || MarkBlockExecutable(to))
			return;
		// The block was reachable before, but its phis have one more value now.
		for (let phi in to.Phis)
			Push(phi);
	}

	// ---- Instructions

	void Visit(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .PHI: VisitPhi((PHINode)inst);
		case .Ret: VisitReturn(inst);
		case .Br, .Switch, .IndirectBr, .CleanupRet, .CatchRet: VisitTerminator(inst);
		case .CatchSwitch:
			MarkOverdefined(inst);
			VisitTerminator(inst);
		case .Call: VisitCall((CallBase)inst);
		case .Invoke, .CallBr:
			VisitCall((CallBase)inst);
			VisitTerminator(inst);
		case .Resume, .Unreachable, .Fence:
		case .ExtractValue: VisitExtractValue((ValueIndexInst)inst);
		case .InsertValue: VisitInsertValue((ValueIndexInst)inst);
		case .Select: VisitSelect(inst);
		case .FNeg: VisitUnary(inst);
		case .Freeze: VisitFreeze(inst);
		case .ICmp, .FCmp: VisitCompare((CmpInst)inst);
		case .GetElementPtr: VisitGetElementPtr((GetElementPtrInst)inst);
		case .Alloca:
			if (IRFunction.IsNullPointerDefined(inst.Func, inst.mType.AddressSpace))
				MarkOverdefined(inst);
			else
				MarkNotNull(inst);
		case .Store: VisitStore((MemoryInst)inst);
		case .Load: VisitLoad((MemoryInst)inst);
		default:
			if (inst.IsCast)
				VisitCast(inst);
			else if (inst.IsBinaryOp)
				VisitBinary(inst);
			else
				MarkOverdefined(inst);
		}
	}

	bool IsFullyOverdefined(Instruction inst)
	{
		for (int i < NumFields(inst.mType))
		{
			if (!GetState(inst, i).IsOverdefined)
				return false;
		}
		return true;
	}

	void VisitPhi(PHINode phi)
	{
		// Very many inputs would take too long, as each new one leads here again.
		if (phi.NumIncoming > 64)
		{
			MarkOverdefined(phi);
			return;
		}
		if (IsFullyOverdefined(phi))
			return;
		let feasible = scope List<int>();
		for (int i < phi.NumIncoming)
		{
			if (IsEdgeFeasible(phi.GetIncomingBlock(i), phi.mParent))
				feasible.Add(i);
		}
		for (int field < NumFields(phi.mType))
		{
			var merged = *GetState(phi, field);
			if (phi.mType.IsStruct && merged.IsOverdefined)
				continue;
			for (let i in feasible)
			{
				merged.MergeIn(*GetState(phi.GetIncomingValue(i), field));
				if (merged.IsOverdefined)
					break;
			}
			// Each input may extend the range once, and the phi once more.
			Merge(phi, merged, .WidenSteps(feasible.Count + 1), field);
			let state = GetState(phi, field);
			state.NumRangeExtensions = Math.Max(feasible.Count, state.NumRangeExtensions);
		}
	}

	void VisitReturn(Instruction inst)
	{
		if (inst.NumOperands == 0)
			return;
		let func = inst.mParent.mFunc;
		if (!mReturns.TryGetValue(func, let states))
			return;
		let result = inst.GetOperand(0);
		for (int i < NumFields(result.mType))
		{
			if (states[i].MergeIn(*GetState(result, i)))
				PushUsers(func);
		}
	}

	void VisitTerminator(Instruction inst)
	{
		let feasible = scope bool[inst.NumSuccessors];
		GetFeasibleSuccessors(inst, feasible);
		for (int i < feasible.Count)
		{
			if (feasible[i])
				MarkEdgeExecutable(inst.mParent, inst.GetSuccessor(i));
		}
	}

	void GetFeasibleSuccessors(Instruction inst, bool[] feasible)
	{
		void All()
		{
			for (var flag in ref feasible)
				flag = true;
		}

		switch (inst.mOpcode)
		{
		case .Br:
			if (feasible.Count == 1)
			{
				feasible[0] = true;
				return;
			}
			let state = *GetState(inst.GetOperand(0));
			if (let constant = GetConstant(state, inst.GetOperand(0).mType) as ConstantInt)
				feasible[constant.mValue.IsZero ? 1 : 0] = true;
			else if (!state.IsUnknownOrUndef)
				All();
		case .Switch:
			if (inst.NumCases == 0)
			{
				feasible[0] = true;
				return;
			}
			let state = *GetState(inst.GetOperand(0));
			if (let constant = GetConstant(state, inst.GetOperand(0).mType) as ConstantInt)
			{
				feasible[inst.FindCaseValue(constant) + 1] = true;
				return;
			}
			if (state.IsConstantRange(false))
			{
				let range = state.RangeValue;
				int numReachable = 0;
				for (int i < inst.NumCases)
				{
					if (range.Contains(((ConstantInt)inst.GetCaseValue(i)).mValue))
					{
						feasible[i + 1] = true;
						numReachable++;
					}
				}
				feasible[0] = range.IsSizeLargerThan((uint64)numReachable);
				return;
			}
			if (!state.IsUnknownOrUndef)
				All();
		case .IndirectBr:
			let state = *GetState(inst.GetOperand(0));
			let address = GetConstant(state, inst.GetOperand(0).mType) as BlockAddress;
			if (address == null)
			{
				if (!state.IsUnknownOrUndef)
					All();
				return;
			}
			for (int i < feasible.Count)
			{
				if (inst.GetSuccessor(i) == address.Block)
				{
					feasible[i] = true;
					return;
				}
			}
		default: All();
		}
	}

	void VisitCast(Instruction inst)
	{
		if (GetState(inst).IsOverdefined)
			return;
		let operand = inst.GetOperand(0);
		if ((inst.mOpcode == .BitCast) && (inst.mType == operand.mType) &&
			mPredicates.TryGetValue(inst.mParent.mFunc, let info) && (let fact = info.GetFact(inst)))
		{
			VisitCopy(inst, operand, fact);
			return;
		}
		let state = *GetState(operand);
		if (state.IsUnknownOrUndef)
			return;
		if (let constant = GetConstant(state, operand.mType))
		{
			if (let folded = ConstantFolding.ConstantFoldCastOperand(inst.mOpcode, constant, inst.mType, mLayout))
			{
				Merge(inst, .Get(folded));
				return;
			}
		}
		if (inst.mType.IsIntOrIntVector && operand.mType.IsIntOrIntVector && (inst.mOpcode != .BitCast))
		{
			let range = state.AsConstantRange(operand.mType, false);
			let width = inst.mType.ScalarSizeInBits;
			Merge(inst, .Range((inst.mOpcode == .Trunc) ? range.Truncate(width, inst.NoWrapKind) : range.CastOp(inst.mOpcode, width)));
		}
		else
			MarkOverdefined(inst);
	}

	/// A copy made because a condition holds from here on.
	void VisitCopy(Instruction inst, Value source, PredicateFact fact)
	{
		let sourceState = *GetState(source);
		let constraint = fact.Constraint;
		if (constraint == null)
		{
			Merge(inst, sourceState);
			return;
		}
		let predicate = constraint.Value.mPredicate;
		let other = constraint.Value.mOtherOp;
		let condition = *GetState(other);
		// Wait until something is known, as nothing can be taken back.
		if (condition.IsUnknown)
		{
			AddAdditionalUser(other, inst);
			return;
		}
		if (condition.IsConstantRange() || sourceState.IsConstantRange())
		{
			let width = source.mType.ScalarSizeInBits;
			var imposed = ConstantRange.GetFull(width);
			if (condition.IsConstantRange())
				imposed = ConstantRange.MakeAllowedICmpRegion(predicate, condition.RangeValue);
			var range = sourceState.AsConstantRange(source.mType, true);
			// An unknown source is taken as unlimited.
			if (range.IsEmptySet)
				range = ConstantRange.GetFull(width);
			var result = imposed.IntersectWith(range);
			// Keep the information x != y in preference to an arbitrary other approximation.
			if (!range.Contains(result) && (range.SingleMissingElement != null))
				result = range;
			// The new range is only valid as long as the condition is.
			AddAdditionalUser(other, inst);
			// The condition excludes undef.
			Merge(inst, .Range(result, false));
			return;
		}
		if ((predicate == .IEQ) && (condition.IsConstant || condition.IsNotConstant))
		{
			AddAdditionalUser(other, inst);
			Merge(inst, condition);
			return;
		}
		if ((predicate == .INE) && condition.IsConstant)
		{
			AddAdditionalUser(other, inst);
			Merge(inst, .Not(condition.ConstantValue));
			return;
		}
		Merge(inst, sourceState);
	}

	void VisitExtractValue(ValueIndexInst inst)
	{
		let aggregate = inst.GetOperand(0);
		if (inst.mType.IsStruct || GetState(inst).IsOverdefined || (inst.mIndices.Count != 1) || !aggregate.mType.IsStruct)
		{
			MarkOverdefined(inst);
			return;
		}
		let index = (int)inst.mIndices[0];
		if (let call = AsWithOverflowInst(aggregate))
			VisitExtractOfWithOverflow(inst, call, index);
		else
			Merge(inst, *GetState(aggregate, index));
	}

	void VisitExtractOfWithOverflow(ValueIndexInst inst, CallBase call, int index)
	{
		let a = call.GetOperand(0), b = call.GetOperand(1);
		AddAdditionalUser(a, inst);
		AddAdditionalUser(b, inst);
		let stateA = *GetState(a), stateB = *GetState(b);
		if (stateA.IsUnknownOrUndef || stateB.IsUnknownOrUndef)
			return;
		let rangeA = stateA.AsConstantRange(a.mType, false), rangeB = stateB.AsConstantRange(a.mType, false);
		if (index == 0)
		{
			Merge(inst, .Range(rangeA.BinaryOp(call.IntrinsicBinaryOp, rangeB)));
			return;
		}
		if (ConstantRange.MakeGuaranteedNoWrapRegion(call.IntrinsicBinaryOp, rangeB, call.IntrinsicNoWrapKind).Contains(rangeA))
			MarkConstant(inst, ConstantInt.False(inst.mType));
		else
			MarkOverdefined(inst);
	}

	void VisitInsertValue(ValueIndexInst inst)
	{
		if (!inst.mType.IsStruct || (inst.mIndices.Count != 1))
		{
			MarkOverdefined(inst);
			return;
		}
		let value = inst.GetOperand(1);
		for (int i < NumFields(inst.mType))
		{
			if (i != (int)inst.mIndices[0])
				Merge(inst, *GetState(inst.GetOperand(0), i), .(), i);
			else
				Merge(inst, value.mType.IsStruct ? .Overdefined : *GetState(value), .(), i);
		}
	}

	void VisitSelect(Instruction inst)
	{
		if (inst.mType.IsStruct || GetState(inst).IsOverdefined)
		{
			MarkOverdefined(inst);
			return;
		}
		let condition = *GetState(inst.GetOperand(0));
		if (condition.IsUnknownOrUndef)
			return;
		if (let constant = GetConstant(condition, inst.GetOperand(0).mType) as ConstantInt)
		{
			Merge(inst, *GetState(inst.GetOperand(constant.mValue.IsZero ? 2 : 1)));
			return;
		}
		let ifTrue = *GetState(inst.GetOperand(1)), ifFalse = *GetState(inst.GetOperand(2));
		let state = GetState(inst);
		bool changed = state.MergeIn(ifTrue);
		changed |= state.MergeIn(ifFalse);
		if (changed)
			PushUsers(inst);
	}

	void VisitUnary(Instruction inst)
	{
		let state = *GetState(inst.GetOperand(0));
		if (GetState(inst).IsOverdefined || state.IsUnknownOrUndef)
			return;
		if (IsConstant(state) && (let folded = ConstantFolding.ConstantFoldUnaryOpOperand(inst.mOpcode, GetConstant(state, inst.mType), mLayout)))
			MarkConstant(inst, folded);
		else
			MarkOverdefined(inst);
	}

	void VisitFreeze(Instruction inst)
	{
		if (inst.mType.IsStruct)
		{
			MarkOverdefined(inst);
			return;
		}
		let state = *GetState(inst.GetOperand(0));
		if (GetState(inst).IsOverdefined || state.IsUnknownOrUndef)
			return;
		if (IsConstant(state) && IsGuaranteedNotToBeUndefOrPoison(GetConstant(state, inst.mType)))
			MarkConstant(inst, GetConstant(state, inst.mType));
		else
			MarkOverdefined(inst);
	}

	void VisitBinary(Instruction inst)
	{
		let a = inst.GetOperand(0), b = inst.GetOperand(1);
		let stateA = *GetState(a), stateB = *GetState(b);
		if (GetState(inst).IsOverdefined || stateA.IsUnknownOrUndef || stateB.IsUnknownOrUndef)
			return;
		if (stateA.IsOverdefined && stateB.IsOverdefined)
		{
			MarkOverdefined(inst);
			return;
		}
		// One constant can be enough, as in and x, 0.
		if (stateA.IsConstant || stateB.IsConstant)
		{
			let valueA = IsConstant(stateA) ? GetConstant(stateA, a.mType) : a;
			let valueB = IsConstant(stateB) ? GetConstant(stateB, b.mType) : b;
			SimplifyQuery query = .(mLayout);
			query.mContext = inst;
			if (let constant = SimplifyBinOp(inst.mOpcode, valueA, valueB, query) as Constant)
			{
				ValueLatticeElement result = .();
				// The operands may include undef.
				result.MarkConstant(constant, true);
				Merge(inst, result);
				return;
			}
		}
		if (!inst.mType.IsIntOrIntVector)
		{
			MarkOverdefined(inst);
			return;
		}
		let rangeA = stateA.AsConstantRange(inst.mType, false), rangeB = stateB.AsConstantRange(inst.mType, false);
		Merge(inst, .Range(IsOverflowingBinaryOperator(inst) ? rangeA.OverflowingBinaryOp(inst.mOpcode, rangeB, inst.NoWrapKind) :
			rangeA.BinaryOp(inst.mOpcode, rangeB)));
	}

	void VisitCompare(CmpInst inst)
	{
		if (GetState(inst).IsOverdefined)
			return;
		let a = *GetState(inst.GetOperand(0)), b = *GetState(inst.GetOperand(1));
		if (let result = a.GetCompare(inst.mPredicate, inst.mType, b, mLayout))
		{
			ValueLatticeElement state = .();
			state.MarkConstant(result);
			Merge(inst, state);
			return;
		}
		if ((a.IsUnknownOrUndef || b.IsUnknownOrUndef) && !IsConstant(*GetState(inst)))
			return;
		MarkOverdefined(inst);
	}

	void VisitGetElementPtr(GetElementPtrInst inst)
	{
		if (GetState(inst).IsOverdefined)
			return;
		let pointer = *GetState(inst.GetOperand(0));
		if (pointer.IsUnknownOrUndef)
			return;
		if (pointer.IsNotConstant && pointer.ConstantValue.IsNullValue)
		{
			if (inst.HasNoUnsignedWrap || (inst.IsInBounds && !IRFunction.IsNullPointerDefined(inst.Func, inst.mType.ScalarType.AddressSpace)))
				MarkNotNull(inst);
			else
				MarkOverdefined(inst);
			return;
		}
		let operands = scope List<Constant>();
		for (let operand in inst.Operands)
		{
			let state = *GetState(operand);
			if (state.IsUnknownOrUndef)
				return;
			let constant = GetConstant(state, operand.mType);
			if (constant == null)
			{
				MarkOverdefined(inst);
				return;
			}
			operands.Add(constant);
		}
		if (let folded = ConstantFolding.ConstantFoldInstOperands(inst, operands, mLayout))
			MarkConstant(inst, folded);
		else
			MarkOverdefined(inst);
	}

	void VisitStore(MemoryInst inst)
	{
		let value = inst.GetOperand(0);
		if (value.mType.IsStruct || mGlobals.IsEmpty)
			return;
		let global = inst.GetOperand(1) as GlobalVariable;
		ValueLatticeElement* state = null;
		if ((global == null) || !mGlobals.TryGetValue(global, out state))
			return;
		if (state.MergeIn(*GetState(value)))
			PushUsers(global);
		if (state.IsOverdefined)
			mGlobals.Remove(global);
	}

	void VisitLoad(MemoryInst inst)
	{
		if (inst.mType.IsStruct || inst.IsVolatile || GetState(inst).IsOverdefined)
		{
			MarkOverdefined(inst);
			return;
		}
		let pointer = inst.GetOperand(0);
		let state = *GetState(pointer);
		if (state.IsUnknownOrUndef)
			return;
		if (IsConstant(state))
		{
			let constant = GetConstant(state, pointer.mType);
			if (constant is ConstantPointerNull)
			{
				// Undefined behavior, which leaves the result unknown.
				if (IRFunction.IsNullPointerDefined(inst.Func, pointer.mType.AddressSpace))
					MarkOverdefined(inst);
				return;
			}
			if (let global = constant as GlobalVariable)
			{
				if (mGlobals.TryGetValue(global, let content))
				{
					Merge(inst, *content, WideningLimit);
					return;
				}
			}
			if (let folded = ConstantFolding.ConstantFoldLoadFromConstPtr(constant, inst.mType, mLayout))
			{
				MarkConstant(inst, folded);
				return;
			}
		}
		Merge(inst, GetStateFromAttributes(inst));
	}

	/// What attributes and metadata of an instruction say about its result.
	static ValueLatticeElement GetStateFromAttributes(Instruction inst)
	{
		if (let call = inst as CallBase)
		{
			if (inst.mType.IsIntOrIntVector && (let range = call.Range))
				return .Range(range);
			if (inst.mType.IsPointer && call.IsReturnNonNull)
				return .Not(Constant.NullValue(inst.mType));
		}
		if (inst.mType.IsIntOrIntVector && (let ranges = inst.GetMetadata((.)MDKind.Range)))
			return .Range(ConstantRange.GetConstantRangeFromMetadata(ranges));
		if (inst.HasMetadataOf((.)MDKind.NonNull))
			return .Not(Constant.NullValue(inst.mType));
		return .Overdefined;
	}

	void VisitCall(CallBase call)
	{
		VisitCallResult(call);
		VisitCallArguments(call);
	}

	void VisitUnknownCall(CallBase call)
	{
		let func = call.CalledFunction;
		if (call.mType.IsVoid)
			return;
		if (call.mType.IsStruct)
		{
			MarkOverdefined(call);
			return;
		}
		if ((func != null) && func.IsDeclaration && ConstantFolding.CanConstantFoldCallTo(call, func))
		{
			let operands = scope List<Constant>();
			for (let argument in call.Args)
			{
				if (argument.mType.IsStruct)
				{
					MarkOverdefined(call);
					return;
				}
				if (argument.mType.IsMetadata)
					continue;
				let state = *GetState(argument);
				if (state.IsUnknownOrUndef)
					return;
				if (IsOverdefined(state))
				{
					MarkOverdefined(call);
					return;
				}
				operands.Add(GetConstant(state, argument.mType));
			}
			if (IsOverdefined(*GetState(call)))
			{
				MarkOverdefined(call);
				return;
			}
			if (let folded = ConstantFolding.ConstantFoldCall(call, func, operands, mLibrary ?? mAnalyses.Get<TargetLibraryInfo>(call.Func)))
			{
				MarkConstant(call, folded);
				return;
			}
		}
		Merge(call, GetStateFromAttributes(call));
	}

	/// The arguments of functions of which all calls are seen.
	void VisitCallArguments(CallBase call)
	{
		let func = call.CalledFunction;
		if ((func == null) || !mArgumentTracked.Contains(func))
			return;
		MarkBlockExecutable(func.mFirst);
		for (let argument in func.mArgs)
		{
			let value = call.GetOperand(@argument.Index);
			// The callee gets a copy, which it can write to.
			if (argument.HasByValAttr && !OnlyReadsMemory(func))
			{
				MarkOverdefined(argument);
				continue;
			}
			if (argument.mType.IsStruct)
			{
				for (int i < NumFields(argument.mType))
					Merge(argument, *GetState(value, i), WideningLimit, i);
			}
			else
				Merge(argument, GetState(value).Intersect(GetArgumentState(argument)), WideningLimit);
		}
	}

	static bool OnlyReadsMemory(IRFunction func)
	{
		// No access that writes.
		let memory = func.GetFnAttribute(.Memory);
		return (memory != null) && ((memory.mInt & 0xAAA) == 0);
	}

	void VisitCallResult(CallBase call)
	{
		let id = call.IntrinsicID;
		if (id == .Vscale)
		{
			Merge(call, .Range(GetVScaleRange(call.Func, call.mType.ScalarSizeInBits)));
			return;
		}
		if (id == .ExperimentalGetVectorLength)
		{
			// At most the smaller one of both, and the count itself if that fits.
			let countValue = call.GetOperand(0), factor = call.GetOperand(1);
			let width = Math.Max(countValue.mType.ScalarSizeInBits, factor.mType.ScalarSizeInBits);
			let count = GetState(countValue).AsConstantRange(countValue.mType, false).ZeroExtend(width);
			var maxLanes = GetState(factor).AsConstantRange(factor.mType, false).ZeroExtend(width);
			if (((ConstantInt)call.GetOperand(2)).mValue.IsOne)
				maxLanes = maxLanes.Multiply(GetVScaleRange(call.Func, width));
			var result = ConstantRange.GetNonEmpty(APInt(width, 0), APInt.UMin(count.UnsignedMax, maxLanes.UnsignedMax) + APInt(width, 1));
			if (count.Icmp(.IULE, maxLanes))
				result = count;
			Merge(call, .Range(result.Truncate(call.mType.ScalarSizeInBits)));
			return;
		}
		if (ConstantRange.IsIntrinsicSupported(id))
		{
			let ranges = scope List<ConstantRange>();
			for (let operand in call.Args)
			{
				let state = *GetState(operand);
				if (state.IsUnknownOrUndef)
					return;
				ranges.Add(state.AsConstantRange(operand.mType, false));
			}
			Merge(call, .Range(ConstantRange.Intrinsic(id, ranges)));
			return;
		}
		let func = call.CalledFunction;
		ValueLatticeElement* states = null;
		if ((func == null) || func.IsDeclaration || !mReturns.TryGetValue(func, out states))
		{
			VisitUnknownCall(call);
			return;
		}
		for (int i < NumFields(func.ReturnType))
			Merge(call, states[i], WideningLimit, i);
	}

	// ---- Use of the results

	public Constant GetConstantOrNull(Value value)
	{
		if (!value.mType.IsStruct)
		{
			let state = *GetState(value);
			if (IsOverdefined(state))
				return null;
			return IsConstant(state) ? GetConstant(state, value.mType) : UndefValue.Get(value.mType);
		}
		let fields = scope List<Constant>();
		for (int i < NumFields(value.mType))
		{
			let state = *GetState(value, i);
			if (IsOverdefined(state))
				return null;
			let type = value.mType.mContained[i];
			fields.Add(IsConstant(state) ? GetConstant(state, type) : UndefValue.Get(type));
		}
		return value.Context.GetAggregate(value.mType, fields);
	}

	public bool TryToReplaceWithConstant(Value value)
	{
		let constant = GetConstantOrNull(value);
		if (constant == null)
			return false;
		if (let call = value as CallBase)
		{
			// The result of these has to stay as it is.
			if ((call.IsMustTailCall && !Local.WouldBeTriviallyDead(call)) || HasAttachedCall(call))
			{
				if (call.CalledFunction != null)
					mMustPreserveReturns.Add(call.CalledFunction);
				return false;
			}
		}
		value.ReplaceAllUsesWith(constant);
		return true;
	}

	ConstantRange GetRange(Value value)
	{
		if (let constant = value as Constant)
			return constant.ToConstantRange();
		if (mInserted.Contains(value))
			return ConstantRange.GetFull(value.mType.ScalarSizeInBits);
		return GetState(value).AsConstantRange(value.mType, false);
	}

	/// An instruction like the given one with other operands, before it.
	static Instruction Create(Opcode opcode, Instruction inst, params Span<Value> operands)
	{
		let result = new Instruction(opcode, inst.mType);
		for (let operand in operands)
			result.AddOperand(operand);
		result.InsertBefore(inst);
		return result;
	}

	/// Try to use Inst's value range from Solver to infer the NUW flag.
	bool RefineInstruction(Instruction inst)
	{
		bool changed = false;

		if (IsOverflowingBinaryOperator(inst))
		{
			if (inst.HasNoSignedWrap && inst.HasNoUnsignedWrap)
				return false;

			let rangeA = GetRange(inst.GetOperand(0));
			let rangeB = GetRange(inst.GetOperand(1));
			if (!inst.HasNoUnsignedWrap)
			{
				let nuwRange = ConstantRange.MakeGuaranteedNoWrapRegion((Opcode)inst.mOpcode, rangeB, .NUW);
				if (nuwRange.Contains(rangeA))
				{
					inst.SetHasNoUnsignedWrap();
					changed = true;
				}
			}
			if (!inst.HasNoSignedWrap)
			{
				let nswRange = ConstantRange.MakeGuaranteedNoWrapRegion((Opcode)inst.mOpcode, rangeB, .NSW);
				if (nswRange.Contains(rangeA))
				{
					inst.SetHasNoSignedWrap();
					changed = true;
				}
			}
		}
		else if (IsPossiblyNonNegInst(inst) && (!inst.HasNonNeg))
		{
			let range = GetRange(inst.GetOperand(0));
			if (range.IsAllNonNegative)
			{
				inst.SetNonNeg();
				changed = true;
			}
		}
		else if (var ti = AsTruncInst(inst))
		{
			if (ti.HasNoSignedWrap && ti.HasNoUnsignedWrap)
				return false;

			let range = GetRange(inst.GetOperand(0));
			uint64 destWidth = (uint64)ti.mType.ScalarSizeInBits;
			if (!ti.HasNoUnsignedWrap)
			{
				if (((uint64)range.ActiveBits) <= destWidth)
				{
					ti.SetHasNoUnsignedWrap(true);
					changed = true;
				}
			}
			if (!ti.HasNoSignedWrap)
			{
				if (((uint64)range.MinSignedBits) <= destWidth)
				{
					ti.SetHasNoSignedWrap(true);
					changed = true;
				}
			}
		}
		else if (var gep = inst as GetElementPtrInst)
		{
			if (gep.HasNoUnsignedWrap || !gep.mFlags.HasFlag(.NUSW))
				return false;

			bool allNonNegative = true;
			for (int i = 1; i < gep.NumOperands; i++)
				allNonNegative &= GetRange(gep.GetOperand(i)).IsAllNonNegative;
			if (allNonNegative)
			{
				gep.SetNoWrapFlags(gep.GEPFlags | GEPNoWrapFlags.NoUnsignedWrap());
				changed = true;
			}
		}

		return changed;
	}

	/// Try to replace signed instructions with their unsigned equivalent.
	bool ReplaceSignedInst(Instruction inst)
	{
		// Determine if a signed value is known to be >= 0.
		bool IsNonNegative(Value v)
		{
			return GetRange(v).IsAllNonNegative;
		}

		Instruction newInst = null;
		switch (inst.mOpcode)
		{
		case .SIToFP, .SExt:
			// If the source value is not negative, this is a zext/uitofp.
			let op0 = inst.GetOperand(0);
			if (!IsNonNegative(op0))
				return false;
			newInst = Create((inst.mOpcode == .SExt) ? .ZExt : .UIToFP, inst, op0);
			newInst.SetNonNeg();
		case .AShr:
			// If the shifted value is not negative, this is a logical shift right.
			let op0 = inst.GetOperand(0);
			if (!IsNonNegative(op0))
				return false;
			newInst = Create(.LShr, inst, op0, inst.GetOperand(1));
			newInst.SetIsExact(inst.IsExact);
		case .SDiv, .SRem:
			// If both operands are not negative, this is the same as udiv/urem.
			let op0 = inst.GetOperand(0);
			let op1 = inst.GetOperand(1);
			if ((!IsNonNegative(op0)) || (!IsNonNegative(op1)))
				return false;
			Opcode newOpcode = (inst.mOpcode == .SDiv) ? Opcode.UDiv : Opcode.URem;
			newInst = Create(newOpcode, inst, op0, op1);
			if (inst.mOpcode == .SDiv)
				newInst.SetIsExact(inst.IsExact);
		default:
			return false;
		}

		// Wire up the new instruction and update state.
		Local.TakeName(newInst, inst);
		mInserted.Add(newInst);
		inst.ReplaceAllUsesWith(newInst);
		newInst.DebugLoc = inst.DebugLoc;
		mStates.Remove(inst);
		inst.EraseFromParent();
		return true;
	}

	/// Try to use Inst's value range from Solver to simplify it.
	Value SimplifyInstruction(Instruction inst)
	{

		Value x = null;
		APInt rhsc = default;
		// Remove masking operations.
		if (Match(inst, m_And(m_Value(ref x), m_LowBitMask(ref rhsc))))
		{
			let lRange = GetRange(x);
			if (lRange.UnsignedMax.ULe(rhsc))
				return x;
		}

		// Check if we can simplify [us]cmp(X, Y) to X - Y.
		if (let cmp = AsThreeWayCompare(inst))
		{
			let lhs = cmp.GetOperand(0);
			let rhs = cmp.GetOperand(1);
			int bitWidth = lhs.mType.ScalarSizeInBits;
			// Bail out on 1-bit comparisons.
			if (bitWidth == 1)
				return null;
			let lRange = GetRange(lhs);
			if (lRange.IsSizeLargerThan(3))
				return null;
			let rRange = GetRange(rhs);
			if (rRange.IsSizeLargerThan(3))
				return null;
			let rhsLower = rRange.Sub(ConstantRange(APInt(bitWidth, 1)));
			let rhsUpper = rRange.Add(ConstantRange(APInt(bitWidth, 1)));
			CmpPredicate pred = (cmp.IntrinsicID == .Scmp) ? CmpPredicate.ISLE : CmpPredicate.IULE;
			if ((!rhsLower.Icmp(pred, lRange)) || (!lRange.Icmp(pred, rhsUpper)))
				return null;

			var builder = scope FoldingBuilder(inst);
			var sub = builder.CreateSub(lhs, rhs, inst.Name, false, cmp.IntrinsicID == .Scmp);
			mInserted.Add(sub);
			if (sub.mType != inst.mType)
			{
				sub = builder.CreateSExtOrTrunc(sub, inst.mType);
				mInserted.Add(sub);
			}
			return sub;
		}

		// Relax range checks.
		if (let iCmp = AsICmpInst(inst))
		{
			Value x = null;
			ConstantRange? MatchTwoInstructionExactRangeCheck()
			{
				APInt rhsc = default;
				if (!Match(iCmp.GetOperand(1), m_APInt(ref rhsc)))
					return null;

				let lhs = iCmp.GetOperand(0);
				CmpPredicate pred = iCmp.mPredicate;
				APInt offset = default;
				if (Match(lhs, m_OneUse(m_AddLike(m_Value(ref x), m_APInt(ref offset)))))
					return ConstantRange.MakeExactICmpRegion(pred, rhsc).Sub(ConstantRange(offset));
				// Match icmp eq/ne X & NegPow2, C
				if (iCmp.mPredicate.IsEquality)
				{
					APInt mask = default;
					if (Match(lhs, m_OneUse(m_And(m_Value(ref x), m_NegatedPower2(ref mask)))) &&
						(rhsc.CountTrailingZeros() >= mask.CountTrailingZeros()))
					{
						let cr = ConstantRange(rhsc, rhsc - mask);
						return (pred == .IEQ) ? cr : cr.Inverse();
					}
				}
				return null;
			}

			if (let cr = MatchTwoInstructionExactRangeCheck())
			{
				let lRange = GetRange(x);
				// Early exit if we know nothing about X.
				if (lRange.IsFullSet)
					return null;
				Value ConvertCRToICmp(ConstantRange? newCR)
				{
					CmpPredicate pred = default;
					APInt rhs = default;
					// Check if we can represent NewCR as an icmp predicate.
					if (newCR.HasValue && newCR.Value.GetEquivalentICmp(ref pred, ref rhs))
					{
						var builder = scope FoldingBuilder(inst);
						let newICmp = builder.CreateICmp(pred, x, ConstantInt.Get(x.mType, rhs));
						mInserted.Add(newICmp);
						return newICmp;
					}
					return null;
				}
				// We are allowed to refine the comparison to either true or false for out
				// of range inputs.
				// Here we refine the comparison to false, and check if we can narrow the
				// range check to a simpler test.
				if (let v = ConvertCRToICmp(cr.ExactIntersectWith(lRange)))
					return v;
				// Here we refine the comparison to true, i.e. we relax the range check.
				if (let v = ConvertCRToICmp(cr.ExactUnionWith(lRange.Inverse())))
					return v;
			}
		}

		return null;
	}

	/// Uses what was found in a block that is executable.
	public bool SimplifyBlock(BasicBlock block)
	{
		bool changed = false;
		for (var inst = block.mFirst; inst != null; )
		{
			let next = inst.mNext;
			defer { inst = next; }
			if (inst.mType.IsVoid)
				continue;
			if (TryToReplaceWithConstant(inst))
			{
				if (Local.WouldBeTriviallyDead(inst))
					inst.EraseFromParent();
				changed = true;
			}
			else if (ReplaceSignedInst(inst) || RefineInstruction(inst))
				changed = true;
			else if (let value = SimplifyInstruction(inst))
			{
				inst.ReplaceAllUsesWith(value);
				inst.EraseFromParent();
				changed = true;
			}
		}
		return changed;
	}

	/// Deletes the ways that are never taken. A switch whose default is never taken gets one that is unreachable, shared by the function.
	public bool RemoveNonFeasibleEdges(BasicBlock block, ref BasicBlock unreachable, DomTreeUpdater updater = null)
	{
		let successors = block.GetSuccessors(.. scope .());
		let feasible = scope HashSet<BasicBlock>();
		for (let successor in successors)
		{
			if (IsEdgeFeasible(block, successor))
				feasible.Add(successor);
		}
		bool hasOther = false;
		for (let successor in successors)
			hasOther |= !feasible.Contains(successor);
		if (!hasOther)
			return false;

		let end = block.Terminator;
		let updates = scope List<CFGUpdate>();
		if (feasible.Count <= 1)
		{
			// Without any successor the condition is undef or poison, and with one, only that remains.
			BasicBlock only = null;
			for (let successor in feasible)
				only = successor;
			bool hasSeen = false;
			for (let successor in successors)
			{
				if ((successor == only) && !hasSeen)
					hasSeen = true;
				else
				{
					successor.RemovePredecessor(block, true);
					updates.Add(.Delete(block, successor));
				}
			}
			let builder = scope FoldingBuilder(end);
			if (only == null)
				builder.CreateUnreachable();
			else
				builder.Br(only).DebugLoc = end.DebugLoc;
			end.EraseFromParent();
			updater?.ApplyUpdatesPermissive(updates);
			return true;
		}

		let profile = scope SwitchProfile(end);
		let defaultBlock = end.SwitchDefault;
		if (!feasible.Contains(defaultBlock))
		{
			if (unreachable == null)
			{
				unreachable = new BasicBlock(block.Context);
				block.mFunc.Insert(unreachable, defaultBlock);
				block.mFunc.mSymbols.SetName(unreachable, "default.unreachable");
				unreachable.Insert(new Instruction(.Unreachable, block.Context.VoidType));
			}
			defaultBlock.RemovePredecessor(block, true);
			end.SetOperand(1, unreachable);
			updates.Add(.Delete(block, defaultBlock));
			updates.Add(.Insert(block, unreachable));
		}
		for (int i = 0; i < end.NumCases; )
		{
			let target = end.GetCaseBlock(i);
			if (feasible.Contains(target))
			{
				i++;
				continue;
			}
			target.RemovePredecessor(block, true);
			profile.RemoveCase(i);
			updates.Add(.Delete(block, target));
		}
		updater?.ApplyUpdatesPermissive(updates);
		return true;
	}

	/// The value may be more than one thing. Of a struct, some field.
	public bool IsOverdefined(Value value)
	{
		for (int i < NumFields(value.mType))
		{
			if (IsOverdefined(*GetState(value, i)))
				return true;
		}
		return false;
	}

	/// Functions whose result is known, so that nobody looks at what they return.
	public void GetFunctionsWithKnownReturn(List<IRFunction> funcs)
	{
		for (let func in mReturnOrder)
		{
			let states = mReturns[func];
			bool isKnown = true;
			for (int i < NumFields(func.ReturnType))
				isKnown &= IsConstant(states[i]) || (!func.ReturnType.IsStruct && states[i].IsUnknownOrUndef);
			if (isKnown)
				funcs.Add(func);
		}
	}

	/// Puts what is known about results of functions in attributes.
	public void InferReturnAttributes()
	{
		for (let func in mReturnOrder)
		{
			if (!func.ReturnType.IsStruct)
				InferAttribute(func, -1, *mReturns[func]);
		}
	}

	public void InferArgumentAttributes()
	{
		for (let func in mArgumentTracked.mItems)
		{
			if (!IsBlockExecutable(func.mFirst))
				continue;
			for (let argument in func.mArgs)
			{
				if (!argument.mType.IsStruct)
					InferAttribute(func, argument.mIndex, *GetState(argument));
			}
		}
	}

	/// The index is that of an argument, or -1 for the result.
	static void InferAttribute(IRFunction func, int index, ValueLatticeElement state)
	{
		let set = (index < 0) ? func.mAttributes.mRet : func.mAttributes.GetParam(index);
		IRAttribute attr = null;
		if (state.IsConstantRange() && !state.RangeValue.IsSingleElement)
		{
			// The attribute would make undef poison.
			if (state.IsRangeOrUndef)
				return;
			var range = state.RangeValue;
			if (let old = set?.Get(.Range))
				range = range.IntersectWith(ConstantRange(old.mBounds[0], old.mBounds[1]));
			attr = new .(.Range);
			attr.mType = ((index < 0) ? func.ReturnType : func.mArgs[index].mType).ScalarType;
			attr.mBounds = new .();
			attr.mBounds.Add(range.Lower);
			attr.mBounds.Add(range.Upper);
		}
		else if (state.IsNotConstant && state.ConstantValue.mType.IsPointer && state.ConstantValue.IsNullValue && (set?.Get(.NonNull) == null))
			attr = new .(.NonNull);
		if (attr == null)
			return;
		let builder = scope AttrBuilder();
		builder.AddAll(set);
		builder.Remove(attr.mKind);
		builder.Add(attr);
		let result = builder.Build(func.Context);
		if (index < 0)
			func.mAttributes.mRet = result;
		else
			func.mAttributes.SetParam(index, result);
	}
}
