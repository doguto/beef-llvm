// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/FunctionSpecialization.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// Estimates how much of a function goes away if arguments are constants.
class InstCostVisitor
{
	IRFunction mFunc;
	AnalysisManager mAnalyses;
	TargetTransformInfo mTarget;
	SCCPSolver mSolver;
	DataLayout mLayout;
	/// Null for terminators that were looked at.
	Dictionary<Value, Constant> mKnown = new .() ~ delete _;
	/// Blocks that constants make unreachable.
	HashSet<BasicBlock> mDead = new .() ~ delete _;
	HashSet<Instruction> mVisitedPhis = new .() ~ delete _;
	/// Phi nodes that may turn out to be constant once all arguments were looked at.
	List<Instruction> mPendingPhis = new .() ~ delete _;
	/// The value because of which an instruction is visited, and its constant.
	Value mLastValue;
	Constant mLastConstant;
	int mMaxPredecessors, mMaxIncoming, mMaxIterations;

	public this(IRFunction func, AnalysisManager analyses, SCCPSolver solver)
	{
		mFunc = func;
		mAnalyses = analyses;
		mTarget = analyses.Get<TargetTransformInfo>(func);
		mSolver = solver;
		mLayout = func.mModule.mDataLayout;
		mMaxPredecessors = analyses.GetOption("funcspec-max-block-predecessors", 2);
		mMaxIncoming = analyses.GetOption("funcspec-max-incoming-phi-values", 8);
		mMaxIterations = analyses.GetOption("funcspec-max-discovery-iterations", 100);
	}

	bool IsExecutable(BasicBlock block) => mSolver.IsBlockExecutable(block) && !mDead.Contains(block);

	bool CanEliminateSuccessor(BasicBlock block, BasicBlock target)
	{
		int count = 0;
		for (let pred in target.GetPredecessors(.. scope .()))
		{
			if ((count++ >= mMaxPredecessors) || ((pred != block) && (pred != target) && IsExecutable(pred)))
				return false;
		}
		return true;
	}

	/// What goes away if the blocks do, including those that can only be reached from them.
	InstructionCost EstimateBlocks(List<BasicBlock> worklist)
	{
		InstructionCost size = 0;
		while (!worklist.IsEmpty)
		{
			let block = worklist.PopBack();
			if (!mDead.Add(block))
				continue;
			for (let inst in block.Instructions)
			{
				if (!mKnown.ContainsKey(inst))
					size += mTarget.GetInstructionCost(inst, .CodeSize);
			}
			let end = block.Terminator;
			for (int i < end.NumSuccessors)
			{
				let next = end.GetSuccessor(i);
				if (IsExecutable(next) && CanEliminateSuccessor(block, next))
					worklist.Add(next);
			}
		}
		return size;
	}

	Constant FindConstant(Value value)
	{
		if (let constant = value as Constant)
			return constant;
		if (let constant = mSolver.GetConstantOrNull(value))
			return constant;
		return mKnown.TryGetValue(value, let known) ? known : null;
	}

	public InstructionCost GetSizeSavingsFromPendingPhis()
	{
		InstructionCost size = 0;
		while (!mPendingPhis.IsEmpty)
		{
			let phi = mPendingPhis.PopBack();
			if (IsExecutable(phi.mParent))
				size += GetSizeSavings(phi);
		}
		return size;
	}

	public InstructionCost GetSizeSavingsForArgument(Argument argument, Constant constant)
	{
		InstructionCost size = 0;
		for (let use in argument.Uses)
		{
			let user = use.mUser as Instruction;
			if ((user != null) && IsExecutable(user.mParent))
				size += GetSizeSavings(user, argument, constant);
		}
		return size;
	}

	/// Has to come after the size savings, which find out what is constant.
	public InstructionCost GetLatencySavings()
	{
		let frequencies = mAnalyses.Get<BlockFrequencyInfo>(mFunc);
		InstructionCost total = 0;
		for (let value in mKnown.Keys)
		{
			let inst = value as Instruction;
			if (inst == null)
				continue;
			let weight = frequencies[inst.mParent].mValue / frequencies.Entry.mValue;
			total += (int)weight * mTarget.GetInstructionCost(inst, .Latency);
		}
		return total;
	}

	InstructionCost GetSizeSavings(Instruction user, Value value = null, Constant constant = null)
	{
		if (mKnown.ContainsKey(user))
			return 0;
		mLastValue = value;
		mLastConstant = null;
		if (value != null)
		{
			mKnown.TryAdd(value, constant);
			mLastConstant = mKnown[value];
		}
		InstructionCost size = 0;
		var constant;
		if (user.mOpcode == .Switch)
			size = EstimateSwitch(user);
		else if (user.mOpcode == .Br)
			size = EstimateBranch(user);
		else
		{
			constant = Visit(user);
			if (constant == null)
				return 0;
		}
		// Terminators are not constant, but this way they count only once.
		mKnown.TryAdd(user, constant);
		size += mTarget.GetInstructionCost(user, .CodeSize);
		for (let use in user.Uses)
		{
			let next = use.mUser as Instruction;
			if ((next != null) && (next != user) && IsExecutable(next.mParent))
				size += GetSizeSavings(next, user, constant);
		}
		return size;
	}

	InstructionCost EstimateSwitch(Instruction inst)
	{
		let condition = mLastConstant as ConstantInt;
		if ((inst.GetOperand(0) != mLastValue) || (condition == null))
			return 0;
		let target = inst.GetSuccessor(inst.FindCaseValue(condition) + 1);
		let worklist = scope List<BasicBlock>();
		for (int i < inst.NumCases)
		{
			let block = inst.GetCaseBlock(i);
			if ((block != target) && IsExecutable(block) && CanEliminateSuccessor(inst.mParent, block))
				worklist.Add(block);
		}
		return EstimateBlocks(worklist);
	}

	InstructionCost EstimateBranch(Instruction inst)
	{
		if ((inst.NumSuccessors != 2) || (inst.GetOperand(0) != mLastValue))
			return 0;
		let dead = inst.GetSuccessor(mLastConstant.IsOneValue ? 1 : 0);
		let worklist = scope List<BasicBlock>();
		if (IsExecutable(dead) && CanEliminateSuccessor(inst.mParent, dead))
			worklist.Add(dead);
		return EstimateBlocks(worklist);
	}

	/// The constant that the instruction gives, or null.
	Constant Visit(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .PHI: return VisitPhi((PHINode)inst);
		case .Freeze: return ValueTracking.IsGuaranteedNotToBeUndefOrPoison(mLastConstant) ? mLastConstant : null;
		case .Call, .Invoke, .CallBr: return VisitCall((CallBase)inst);
		case .Load:
			return (mLastConstant is ConstantPointerNull) ? null : ConstantFolding.ConstantFoldLoadFromConstPtr(mLastConstant, inst.mType, mLayout);
		case .GetElementPtr:
			let operands = scope List<Constant>();
			for (int i < inst.NumOperands)
			{
				let constant = FindConstant(inst.GetOperand(i));
				if (constant == null)
					return null;
				operands.Add(constant);
			}
			return ConstantFolding.ConstantFoldInstOperands(inst, operands, mLayout);
		case .Select:
			if (inst.GetOperand(0) == mLastValue)
				return FindConstant(inst.GetOperand(mLastConstant.IsNullValue ? 2 : 1));
			if (let condition = FindConstant(inst.GetOperand(0)))
			{
				if (((inst.GetOperand(1) == mLastValue) && condition.IsOneValue) || ((inst.GetOperand(2) == mLastValue) && condition.IsNullValue))
					return mLastConstant;
			}
			return null;
		case .ICmp, .FCmp: return VisitCompare((CmpInst)inst);
		case .FNeg: return ConstantFolding.ConstantFoldUnaryOpOperand(inst.mOpcode, mLastConstant, mLayout);
		default:
			if (inst.IsCast)
				return ConstantFolding.ConstantFoldCastOperand(inst.mOpcode, mLastConstant, inst.mType, mLayout);
			if (!inst.IsBinaryOp)
				return null;
			let isRight = inst.GetOperand(1) == mLastValue;
			let otherValue = inst.GetOperand(isRight ? 0 : 1);
			let other = FindConstant(otherValue) ?? otherValue;
			return InstructionSimplify.SimplifyBinOp(inst.mOpcode, isRight ? other : mLastConstant, isRight ? mLastConstant : other, SimplifyQuery(mLayout))
				as Constant;
		}
	}

	Constant VisitCompare(CmpInst inst)
	{
		let isRight = inst.GetOperand(1) == mLastValue;
		let otherValue = inst.GetOperand(isRight ? 0 : 1);
		if (let other = FindConstant(otherValue))
			return ConstantFolding.ConstantFoldCompareInstOperands(inst.mPredicate, isRight ? other : mLastConstant, isRight ? mLastConstant : other, mLayout);
		let known = ValueLatticeElement.Get(mLastConstant);
		let state = mSolver.GetValueState(otherValue);
		return isRight ? state.GetCompare(inst.mPredicate, inst.mType, known, mLayout) : known.GetCompare(inst.mPredicate, inst.mType, state, mLayout);
	}

	Constant VisitCall(CallBase call)
	{
		let func = call.CalledFunction;
		if ((func == null) || !ConstantFolding.CanConstantFoldCallTo(call, func))
			return null;
		let operands = scope List<Constant>();
		// Upstream goes through all operands but the callee.
		for (int i < call.NumOperands)
		{
			let value = call.GetOperand(i);
			if (value == call.Callee)
				continue;
			if (value is MetadataAsValue)
				return null;
			let constant = FindConstant(value);
			if (constant == null)
				return null;
			operands.Add(constant);
		}
		return ConstantFolding.ConstantFoldCall(call, func, operands);
	}

	/// Whether an incoming value of a phi node does not matter: the node itself, or what comes from a dead block.
	bool IsIgnored(PHINode phi, int index)
	{
		let inst = phi.GetIncomingValue(index) as Instruction;
		return (inst != null) && ((inst == phi) || !IsExecutable(phi.GetIncomingBlock(index)));
	}

	Constant VisitPhi(PHINode phi)
	{
		if (phi.NumIncoming > mMaxIncoming)
			return null;
		let isNew = mVisitedPhis.Add(phi);
		Constant result = null;
		bool hasPhi = false;
		for (int i < phi.NumIncoming)
		{
			if (IsIgnored(phi, i))
				continue;
			let value = phi.GetIncomingValue(i);
			if (let constant = FindConstant(value))
			{
				if (result == null)
					result = constant;
				if (constant != result)
					return null;
				continue;
			}
			if (isNew)
			{
				mPendingPhis.Add(phi);
				return null;
			}
			if (!(value is PHINode))
				return null;
			hasPhi = true;
		}
		return ((result == null) || !hasPhi || OnlyGets(phi, result)) ? result : null;
	}

	/// Whether the constant is all that reaches the node through other phi nodes.
	bool OnlyGets(PHINode root, Constant expected)
	{
		let seen = scope HashSet<PHINode>();
		let worklist = scope List<PHINode>() { root };
		int iterations = 0;
		while (!worklist.IsEmpty)
		{
			let phi = worklist.PopBack();
			if ((++iterations > mMaxIterations) || (phi.NumIncoming > mMaxIncoming))
				return false;
			if (!seen.Add(phi))
				continue;
			for (int i < phi.NumIncoming)
			{
				if (IsIgnored(phi, i))
					continue;
				let value = phi.GetIncomingValue(i);
				if (let constant = FindConstant(value))
				{
					if (constant != expected)
						return false;
					continue;
				}
				let other = value as PHINode;
				if (other == null)
					return false;
				worklist.Add(other);
			}
		}
		return true;
	}
}

/// Makes copies of functions for constant arguments.
class FunctionSpecializer
{
	class Spec
	{
		public IRFunction mFunc;
		public IRFunction mClone;
		public List<(Argument formal, Constant actual)> mArgs = new .() ~ delete _;
		public int mScore, mSize;
		public List<CallBase> mCalls = new .() ~ delete _;
	}

	class Metrics
	{
		public CodeMetrics mCode;
	}

	Module mModule;
	SCCPSolver mSolver;
	AnalysisManager mAnalyses;
	SetVector<IRFunction> mSpecializations = new .() ~ delete _;
	SetVector<IRFunction> mDeadFunctions = new .() ~ delete _;
	Dictionary<IRFunction, Metrics> mMetrics = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<IRFunction, int> mGrowth = new .() ~ delete _;
	int mNumGlobals;
	bool mForce, mForLiterals, mOnAddress;
	int mMaxClones, mMinFunctionSize, mMaxGrowth, mMinSizeSavings, mMinLatencySavings, mMinInliningBonus, mMaxRuns;

	public this(Module module, SCCPSolver solver, AnalysisManager analyses)
	{
		mModule = module;
		mSolver = solver;
		mAnalyses = analyses;
		mForce = GetFlag("force-specialization", false);
		mForLiterals = GetFlag("funcspec-for-literal-constant", true);
		mOnAddress = GetFlag("funcspec-on-address", false);
		mMaxClones = analyses.GetOption("funcspec-max-clones", 3);
		mMinFunctionSize = analyses.GetOption("funcspec-min-function-size", 500);
		mMaxGrowth = analyses.GetOption("funcspec-max-codesize-growth", 3);
		mMinSizeSavings = analyses.GetOption("funcspec-min-codesize-savings", 20);
		mMinLatencySavings = analyses.GetOption("funcspec-min-latency-savings", 20);
		mMinInliningBonus = analyses.GetOption("funcspec-min-inlining-bonus", 300);
		mMaxRuns = analyses.GetOption("funcspec-max-iters", 10);
	}

	bool GetFlag(StringView name, bool otherwise)
	{
		for (let text in StringView[?]("", "=true", "=1"))
		{
			if (mAnalyses.HasFlag(scope $"{name}{text}"))
				return true;
		}
		return otherwise && !mAnalyses.HasFlag(scope $"{name}=false") && !mAnalyses.HasFlag(scope $"{name}=0");
	}

	public bool IsDead(IRFunction func) => mDeadFunctions.Contains(func);

	public void Run()
	{
		for (int i < mMaxRuns)
		{
			if (!RunOnce())
				break;
		}
	}

	/// For loops that change what the users refer to.
	static void GetUsers(IRFunction func, List<User> users)
	{
		for (let use in func.Uses)
			users.Add(use.mUser);
	}

	/// Whether a function was specialized.
	bool RunOnce()
	{
		let specs = scope List<Spec>();
		defer { ClearAndDeleteItems!(specs); }
		let ranges = scope Dictionary<IRFunction, (int start, int end)>();
		int candidates = 0;
		for (let func in mModule.mFunctions)
		{
			if (!IsCandidate(func))
				continue;
			let isNew = mMetrics.TryAdd(func, ?, var metrics);
			if (isNew)
			{
				*metrics = new .();
				let ephemerals = CodeMetrics.GetEphemeralValues(null, mAnalyses.Get<AssumptionCache>(func), .. scope .());
				for (let block in func.Blocks)
					(*metrics).mCode.Add(block, mAnalyses.Get<TargetTransformInfo>(func), ephemerals);
			}
			let code = (*metrics).mCode;
			let needsSize = !mForce && (mForLiterals || !func.HasFnAttribute(.NoInline));
			// Small functions will be inlined.
			if (code.mCannotDuplicate || !code.mNumInsts.IsValid || (needsSize && (code.mNumInsts < mMinFunctionSize)))
				continue;
			if (!mForLiterals && !isNew && !code.mIsRecursive)
				continue;
			if (isNew && code.mIsRecursive)
				PromoteStackValues(func);
			let start = specs.Count;
			FindSpecializations(func, code.mNumInsts.mValue, specs);
			if (specs.Count == start)
				continue;
			ranges[func] = (start, specs.Count);
			candidates++;
		}
		if (candidates == 0)
			return false;

		let best = scope List<int>();
		ChooseBest(specs, Math.Min(candidates * mMaxClones, specs.Count), best);
		let originals = scope SetVector<IRFunction>();
		let clones = scope List<IRFunction>();
		for (let index in best)
		{
			let spec = specs[index];
			mGrowth.TryAdd(spec.mFunc, ?, let growth);
			*growth += spec.mSize;
			spec.mClone = CreateSpecialization(spec);
			for (let call in spec.mCalls)
			{
				call.SetOperand(call.NumOperands - 1, spec.mClone);
				MoveCount(call, spec);
			}
			clones.Add(spec.mClone);
			originals.Add(spec.mFunc);
		}
		mSolver.Solve(clones);

		// Recursive calls, and calls for which other copies were made.
		for (let func in originals.mItems)
		{
			let range = ranges[func];
			UpdateCalls(func, ((Span<Spec>)specs).Slice(range.start, range.end - range.start));
		}
		for (let func in clones)
		{
			if (func.ReturnType.IsVoid || !mSolver.IsReturnKnown(func))
				continue;
			for (let user in GetUsers(func, .. scope .()))
			{
				let call = user as CallBase;
				if ((call != null) && (call.CalledFunction == func))
					mSolver.ResetCall(call);
			}
		}
		mSolver.SolveInvalidated();
		for (let func in originals.mItems)
		{
			if (mMetrics[func].mCode.mIsRecursive)
				PromoteStackValues(func);
		}
		return true;
	}

	/// The first ones if that is all, else those with the highest scores in the order of upstream's heap.
	static void ChooseBest(List<Spec> specs, int count, List<int> best)
	{
		for (int i < count)
			best.Add(i);
		if ((specs.Count == count) || (count == 0))
			return;
		// The worst one is on top.
		bool IsBetter(int a, int b) => (specs[a].mScore != specs[b].mScore) ? (specs[a].mScore > specs[b].mScore) : (a > b);
		void SiftDown(int start, int size)
		{
			var at = start;
			while (at * 2 + 1 < size)
			{
				var child = at * 2 + 1;
				if ((child + 1 < size) && IsBetter(best[child], best[child + 1]))
					child++;
				if (!IsBetter(best[at], best[child]))
					break;
				Swap!(best[at], best[child]);
				at = child;
			}
		}
		for (int i = count / 2 - 1; i >= 0; i--)
			SiftDown(i, count);
		for (int i = count; i < specs.Count; i++)
		{
			best.Add(i);
			for (int at = count; (at > 0) && IsBetter(best[(at - 1) / 2], best[at]); at = (at - 1) / 2)
				Swap!(best[(at - 1) / 2], best[at]);
			Swap!(best[0], best[count]);
			SiftDown(0, count);
			best.PopBack();
		}
	}

	/// The copy gets the calls that the profile counted at this place.
	void MoveCount(CallBase call, Spec spec)
	{
		let count = mAnalyses.Get<BlockFrequencyInfo>(call.Func).GetProfileCount(call.mParent);
		if (!count.HasValue)
			return;
		let old = spec.mClone.EntryCount;
		if (old == null)
			return;
		InlineProfile.SetEntryCount(spec.mClone, count.Value + old.mValue.ZExtValue);
		if (let original = spec.mFunc.EntryCount)
		{
			if (original.mValue.ZExtValue >= count.Value)
				InlineProfile.SetEntryCount(spec.mFunc, original.mValue.ZExtValue - count.Value);
		}
	}

	/// Has to come last.
	public void RemoveDeadFunctions()
	{
		for (let func in mDeadFunctions.mItems)
		{
			mAnalyses.Clear(func);
			for (let user in GetUsers(func, .. scope .()))
			{
				let call = (Instruction)user;
				call.ReplaceAllUsesWith(call.Context.GetPoison(call.mType));
				call.EraseFromParent();
			}
			mModule.Erase(func);
		}
		for (let func in mSpecializations.mItems)
		{
			if (!mDeadFunctions.Contains(func))
				RemoveCopies(func);
		}
	}

	/// Removes what the solver inserted to tell values apart by conditions.
	static void RemoveCopies(IRFunction func)
	{
		for (let block in func.Blocks)
		{
			for (var inst = block.mFirst; inst != null;)
			{
				let next = inst.mNext;
				if ((inst.mOpcode == .BitCast) && (inst.mType == inst.GetOperand(0).mType))
				{
					inst.ReplaceAllUsesWith(inst.GetOperand(0));
					inst.EraseFromParent();
				}
				inst = next;
			}
		}
	}

	bool IsCandidate(IRFunction func) => !func.IsDeclaration && !func.mArgs.IsEmpty && !func.HasFnAttribute(.NoDuplicate) && !mSpecializations.Contains(func) &&
		!func.HasOptSize && mSolver.IsBlockExecutable(func.mFirst) && !func.HasFnAttribute(.AlwaysInline);

	bool IsInteresting(Argument argument)
	{
		let type = argument.mType;
		if (!argument.HasUses || (!type.IsPointer && (!mForLiterals || (!type.IsInteger && !type.IsFloatingPoint && !type.IsStruct))))
			return false;
		let func = argument.mFunc;
		if (func.mAttributes.HasParam(argument.mIndex, .ByVal) && !func.OnlyReadsMemory)
			return false;
		return !mSolver.IsArgumentTracked(func) || mSolver.IsOverdefined(argument);
	}

	/// The constant that an argument of a call always is, if a copy for it makes sense.
	Constant GetCandidate(Value value)
	{
		if (value is PoisonValue)
			return null;
		let constant = (value as Constant) ?? mSolver.GetConstantOrNull(value);
		if ((constant != null) && constant.mType.IsPointer && !constant.IsNullValue)
		{
			let global = ValueTracking.GetUnderlyingObject(constant) as GlobalVariable;
			if ((global != null) && !global.mIsConstant && !mOnAddress)
				return null;
		}
		return constant;
	}

	void FindSpecializations(IRFunction func, int size, List<Spec> specs)
	{
		let arguments = scope List<Argument>();
		for (let argument in func.mArgs)
		{
			if (IsInteresting(argument))
				arguments.Add(argument);
		}
		if (arguments.IsEmpty)
			return;
		let start = specs.Count;
		for (let user in func.Users)
		{
			let call = user as CallBase;
			if ((call == null) || (call.mOpcode == .CallBr) || (call.CalledFunction != func) || call.HasFnAttr(.MinSize) ||
				!mSolver.IsBlockExecutable(call.mParent))
				continue;
			let spec = new Spec() { mFunc = func };
			for (let argument in arguments)
			{
				if (let constant = GetCandidate(call.GetOperand(argument.mIndex)))
					spec.mArgs.Add((argument, constant));
			}
			if (spec.mArgs.IsEmpty)
			{
				delete spec;
				continue;
			}
			// Recursive calls get the best copy once all are known.
			let isRecursive = call.Func == func;
			Spec same = null;
			for (int i = start; i < specs.Count; i++)
			{
				if (IsSame(specs[i], spec))
					same = specs[i];
			}
			if ((same != null) || !IsProfitable(spec, size))
			{
				if (!isRecursive)
					same?.mCalls.Add(call);
				delete spec;
				continue;
			}
			if (!isRecursive)
				spec.mCalls.Add(call);
			specs.Add(spec);
		}
	}

	static bool IsSame(Spec a, Spec b)
	{
		if (a.mArgs.Count != b.mArgs.Count)
			return false;
		for (int i < a.mArgs.Count)
		{
			if ((a.mArgs[i].formal != b.mArgs[i].formal) || (a.mArgs[i].actual != b.mArgs[i].actual))
				return false;
		}
		return true;
	}

	/// Sets the score and the size as well.
	bool IsProfitable(Spec spec, int size)
	{
		InstructionCost saved = 0;
		let visitor = scope InstCostVisitor(spec.mFunc, mAnalyses, mSolver);
		for (let argument in spec.mArgs)
		{
			saved += visitor.GetSizeSavingsForArgument(argument.formal, argument.actual);
			spec.mScore += GetInliningBonus(argument.formal, argument.actual);
		}
		saved += visitor.GetSizeSavingsFromPendingPhis();
		let sizeSavings = saved.mValue;
		// Upstream calculates without sign, so more savings than instructions give a huge number.
		spec.mSize = (int)(uint32)(size - sizeSavings);
		if (mForce || (spec.mScore > (int)((uint32)(mMinInliningBonus * size) / 100)))
			return true;
		if (sizeSavings < mMinSizeSavings * size / 100)
			return false;
		let latencySavings = visitor.GetLatencySavings().mValue;
		if (latencySavings < mMinLatencySavings * size / 100)
			return false;
		mGrowth.TryGetValue(spec.mFunc, let growth);
		if ((int)(uint32)(growth + spec.mSize) / size > mMaxGrowth)
			return false;
		spec.mScore += Math.Max(sizeSavings, latencySavings);
		return true;
	}

	/// Indirect calls that become direct may be inlined.
	int GetInliningBonus(Argument argument, Constant constant)
	{
		let callee = constant.StripPointerCasts() as IRFunction;
		if (callee == null)
			return 0;
		int bonus = 0;
		for (let user in argument.Users)
		{
			let call = user as CallBase;
			if ((call == null) || (call.mOpcode == .CallBr) || (call.Callee != argument) || (call.mFunctionType != callee.mValueType))
				continue;
			let settings = scope InlineParams(mAnalyses);
			settings.mThreshold += InlineParams.cIndirectCallThreshold;
			let cost = InlineCostAnalyzer.GetCostOf(call, callee, settings, mAnalyses);
			if (cost.IsAlways)
				bonus += settings.mThreshold;
			else if (cost.IsVariable && (cost.Delta > 0))
				bonus += cost.Delta;
		}
		return Math.Max(bonus, 0);
	}

	IRFunction CreateSpecialization(Spec spec)
	{
		let func = spec.mFunc;
		let map = scope ValueMap();
		let clone = CloneFunction.Clone(func, map);
		mModule.mSymbols.SetName(clone, scope $"{func.Name}.specialized.{mSpecializations.Count + 1}");
		RemoveCopies(clone);
		clone.mLinkage = .Internal;
		clone.mVisibility = .Default;
		clone.mDLLStorage = .Default;
		if (func.EntryCount != null)
			InlineProfile.SetEntryCount(clone, 0);
		mSolver.SetArguments(clone, func, spec.mArgs);
		mSolver.MarkBlockExecutable(clone.mFirst);
		mSolver.AddArgumentTrackedFunction(clone);
		mSolver.AddTrackedFunction(clone);
		mSpecializations.Add(clone);
		return clone;
	}

	void UpdateCalls(IRFunction func, Span<Spec> specs)
	{
		let calls = scope List<CallBase>();
		for (let user in func.Users)
		{
			let call = user as CallBase;
			if ((call != null) && (call.CalledFunction == func) && mSolver.IsBlockExecutable(call.mParent))
				calls.Add(call);
		}
		int left = calls.Count;
		for (let call in calls)
		{
			Spec best = null;
			for (let spec in specs)
			{
				if ((spec.mClone == null) || ((best != null) && (spec.mScore <= best.mScore)))
					continue;
				bool matches = true;
				for (let argument in spec.mArgs)
					matches &= GetCandidate(call.GetOperand(argument.formal.mIndex)) == argument.actual;
				if (matches)
					best = spec;
			}
			if (best != null)
				call.SetOperand(call.NumOperands - 1, best.mClone);
			if ((best != null) || (call.Func == func))
				left--;
		}
		// Nobody needs the original any more.
		if ((left == 0) && mSolver.IsArgumentTracked(func) && !func.HasAddressTaken)
		{
			mSolver.MarkFunctionUnreachable(func);
			mDeadFunctions.Add(func);
		}
	}

	// ---- Constants in memory

	/// Recursive functions may pass on a constant in a variable on the stack. As a global it can lead to the next copy.
	void PromoteStackValues(IRFunction func)
	{
		for (let user in GetUsers(func, .. scope .()))
		{
			let call = user as CallBase;
			if ((call == null) || (call.mOpcode != .Call) || !mSolver.IsBlockExecutable(call.mParent))
				continue;
			for (int i < call.mNumArgs)
			{
				let value = call.GetOperand(i);
				if (!call.OnlyReadsMemory(i) || !value.mType.IsPointer)
					continue;
				if (let constant = GetStackValue(call, value))
				{
					call.SetOperand(i, mModule.AddGlobal(scope $"specialized.arg.{++mNumGlobals}", constant.mType, true, .Internal, constant));
				}
			}
		}
	}

	Constant GetStackValue(CallBase call, Value value)
	{
		let alloca = value.StripPointerCasts() as AllocaInst;
		if ((alloca == null) || !alloca.mAllocatedType.IsInteger)
			return null;
		Value stored = null;
		for (let user in alloca.Users)
		{
			if (user == call)
				continue;
			let store = user as MemoryInst;
			if ((store == null) || (store.mOpcode != .Store) || (stored != null) || store.IsVolatile)
				return null;
			stored = store.GetOperand(0);
		}
		return (stored != null) ? GetCandidate(stored) : null;
	}
}
