// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/LoopUnrollAnalyzer.cpp and of analyzeLoopUnrollCost in
// llvm/lib/Transforms/Scalar/LoopUnrollPass.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

/// Finds instructions that go away when a loop is unrolled completely.
class UnrolledInstAnalyzer
{
	struct Address
	{
		public Value mBase;
		public APInt mOffset;
	}

	Loop mLoop;
	ScalarEvolution mEvolution;
	SCEV mIteration;
	bool mIsFirst;
	/// The values in this iteration that are simpler than the original.
	Dictionary<Value, Value> mValues;
	/// Values that are at a constant distance from something in this iteration.
	Dictionary<Value, Address> mAddresses = new .() ~ delete _;

	public this(Loop loop, int iteration, ScalarEvolution evolution, Dictionary<Value, Value> values)
	{
		mLoop = loop;
		mEvolution = evolution;
		mIteration = evolution.GetConstant(loop.Header.Context.Int64Type, (uint64)iteration);
		mIsFirst = iteration == 0;
		mValues = values;
	}

	/// Whether the instruction costs nothing in the iteration.
	public bool Visit(Instruction inst)
	{
		let query = SimplifyQuery(inst.mParent.mFunc.mModule.mDataLayout);
		Value simplified = null;
		if (inst.IsBinaryOp)
			simplified = InstructionSimplify.SimplifyBinOp(inst.mOpcode, GetOperand(inst, 0), GetOperand(inst, 1), inst.FastMathFlags, query);
		else if (inst.IsCast)
		{
			let operand = mValues.TryGetValue(inst.GetOperand(0), let value) ? value : inst.GetOperand(0);
			if (ConstantFold.CastIsValid(inst.mOpcode, operand.mType, inst.mType))
				simplified = InstructionSimplify.SimplifyCastInst(inst.mOpcode, operand, inst.mType, query);
		}
		else if (inst.mOpcode == .Load)
			return VisitLoad((MemoryInst)inst);
		else if (let compare = inst as CmpInst)
		{
			let a = GetOperand(inst, 0), b = GetOperand(inst, 1);
			if (!(a is Constant) && !(b is Constant) && !compare.mPredicate.IsSigned && mAddresses.TryGetValue(a, let left)
				&& mAddresses.TryGetValue(b, let right) && (left.mBase == right.mBase))
				simplified = inst.Context.GetInt(inst.mType, ConstantFold.CompareIntegers(compare.mPredicate, left.mOffset, right.mOffset) ? 1 : 0);
			else
				simplified = InstructionSimplify.SimplifyCmpInst(compare.mPredicate, a, b, query);
		}
		if (simplified != null)
		{
			mValues[inst] = simplified;
			return true;
		}
		// Phi nodes in the header are replaced by a value of the previous iteration.
		return SimplifyWithSCEV(inst) || ((inst.mOpcode == .PHI) && (inst.mParent == mLoop.Header));
	}

	Value GetOperand(Instruction inst, int index)
	{
		let operand = inst.GetOperand(index);
		if (!(operand is Constant) && mValues.TryGetValue(operand, let value))
			return value;
		return operand;
	}

	bool SimplifyWithSCEV(Instruction inst)
	{
		if (!mEvolution.IsSCEVable(inst.mType))
			return false;
		let s = mEvolution.GetSCEV(inst);
		if (let constant = s as SCEVConstant)
		{
			mValues[inst] = constant.mValue;
			return true;
		}
		// An invariant value has to be computed only once.
		if (!mIsFirst && mEvolution.IsLoopInvariant(s, mLoop))
			return true;
		let rec = s as SCEVAddRecExpr;
		if ((rec == null) || (rec.mLoop != mLoop))
			return false;
		let current = rec.EvaluateAtIteration(mIteration, mEvolution);
		if (let constant = current as SCEVConstant)
		{
			mValues[inst] = constant.mValue;
			return true;
		}
		let baseValue = mEvolution.GetPointerBase(s) as SCEVUnknown;
		if (baseValue == null)
			return false;
		if (let offset = mEvolution.ComputeConstantDifference(current, baseValue))
			mAddresses[inst] = .() { mBase = baseValue.mValue, mOffset = offset };
		return false;
	}

	/// A load from a constant table may have a known result.
	bool VisitLoad(MemoryInst load)
	{
		if (!mAddresses.TryGetValue(load.Pointer, let address))
			return false;
		let global = address.mBase as GlobalVariable;
		if ((global == null) || !global.HasDefinitiveInitializer || !global.mIsConstant)
			return false;
		let result = ConstantFolding.ConstantFoldLoadFromConst(global.Initializer, load.mType, address.mOffset, load.mParent.mFunc.mModule.mDataLayout);
		if (result == null)
			return false;
		mValues[load] = result;
		return true;
	}
}

/// Goes through all iterations of an innermost loop to find what is left of them after unrolling completely.
class UnrolledCostAnalysis
{
	struct InstState : IHashable
	{
		public Instruction mInst;
		public int mIteration;

		public this(Instruction inst, int iteration)
		{
			mInst = inst;
			mIteration = iteration;
		}

		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mInst) * 31 + mIteration;
		public static bool operator==(Self a, Self b) => (a.mInst == b.mInst) && (a.mIteration == b.mIteration);
	}

	enum State { Free, Needed, Counted }

	struct Edge : IHashable
	{
		public BasicBlock mFrom, mTo;

		public this(BasicBlock from, BasicBlock to)
		{
			mFrom = from;
			mTo = to;
		}

		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mFrom) * 31 + (int)Internal.UnsafeCastToPtr(mTo);
		public static bool operator==(Self a, Self b) => (a.mFrom == b.mFrom) && (a.mTo == b.mTo);
	}

	Loop mLoop;
	ScalarEvolution mEvolution;
	TargetTransformInfo mTarget;
	TargetCostKind mKind;
	Dictionary<InstState, State> mStates = new .() ~ delete _;
	Dictionary<Value, Value> mValues = new .() ~ delete _;
	SetVector<BasicBlock> mBlocks = new .() ~ delete _;
	SetVector<Edge> mExits = new .() ~ delete _;
	List<Instruction> mWork = new .() ~ delete _;
	List<Instruction> mFromPrevious = new .() ~ delete _;
	public InstructionCost mUnrolled = 0;
	/// The cost of all instructions executed by the original.
	public InstructionCost mRolled = 0;

	public this(Loop loop, ScalarEvolution evolution, TargetTransformInfo target)
	{
		mLoop = loop;
		mEvolution = evolution;
		mTarget = target;
		mKind = loop.Header.mFunc.HasMinSize ? .CodeSize : .SizeAndLatency;
	}

	/// Returns false if unrolling does not simplify anything or the result is larger than the limit.
	public bool Run(int tripCount, HashSet<Value> ephemerals, uint32 maxSize)
	{
		let header = mLoop.Header;
		let phiValues = scope List<Value>();
		for (int iteration < tripCount)
		{
			phiValues.Clear();
			for (let phi in header.Phis)
			{
				var value = phi.GetValueFor((iteration == 0) ? mLoop.Preheader : mLoop.Latch);
				if ((iteration != 0) && mValues.TryGetValue(value, let simplified))
					value = simplified;
				phiValues.Add(value);
			}
			mValues.Clear();
			int index = 0;
			for (let phi in header.Phis)
				mValues[phi] = phiValues[index++];

			let analyzer = scope UnrolledInstAnalyzer(mLoop, iteration, mEvolution, mValues);
			mBlocks.Clear();
			mBlocks.Add(header);
			for (int i = 0; i < mBlocks.Count; i++)
			{
				let block = mBlocks[i];
				for (let inst in block.Instructions)
				{
					// Those must be unknown to AddCost.
					if (ephemerals.Contains(inst))
						continue;
					mRolled += mTarget.GetInstructionCost(inst, mKind);
					let isFree = analyzer.Visit(inst);
					mStates[.(inst, iteration)] = isFree ? .Free : .Needed;
					if (isFree)
						continue;
					if (inst.mOpcode == .Call)
					{
						let callee = ((CallBase)inst).CalledFunction;
						if ((callee == null) || mTarget.IsLoweredToCall(callee))
							return false;
					}
					if (inst.MayHaveSideEffects)
						AddCost(inst, iteration);
					if (mUnrolled > maxSize)
						return false;
				}
				let branch = block.Terminator;
				if (let known = GetKnownSuccessor(branch))
				{
					AddSuccessor(block, known);
					continue;
				}
				for (let successor in block.GetSuccessors(.. scope .()))
					AddSuccessor(block, successor);
				AddCost(branch, iteration);
			}
			if (mUnrolled == mRolled)
				return false;
		}
		while (!mExits.IsEmpty)
		{
			let edge = mExits.PopBack();
			for (let phi in edge.mTo.Phis)
			{
				let inst = phi.GetValueFor(edge.mFrom) as Instruction;
				if ((inst != null) && mLoop.Contains(inst.mParent))
					AddCost(inst, tripCount - 1);
			}
		}
		return true;
	}

	void AddSuccessor(BasicBlock block, BasicBlock successor)
	{
		if (mLoop.Contains(successor))
			mBlocks.Add(successor);
		else
			mExits.Add(.(block, successor));
	}

	BasicBlock GetKnownSuccessor(Instruction branch)
	{
		if ((branch.mOpcode != .Switch) && ((branch.mOpcode != .Br) || (branch.NumSuccessors != 2)))
			return null;
		let condition = mValues.TryGetValue(branch.GetOperand(0), let value) ? value : branch.GetOperand(0);
		if (condition is UndefValue)
			return branch.GetSuccessor(0);
		let constant = condition as ConstantInt;
		if (constant == null)
			return null;
		if (branch.mOpcode == .Br)
			return branch.GetSuccessor(constant.mValue.IsZero ? 1 : 0);
		for (int i < branch.NumCases)
		{
			if (branch.GetCaseValue(i) == constant)
				return branch.GetCaseBlock(i);
		}
		return branch.SwitchDefault;
	}

	/// Counts an instruction that is needed, with what it needs, once for each iteration.
	void AddCost(Instruction root, int last)
	{
		mWork.Add(root);
		let operands = scope List<Value>();
		for (int iteration = last;; iteration--)
		{
			while (!mWork.IsEmpty)
			{
				let inst = mWork.PopBack();
				let key = InstState(inst, iteration);
				if (!mStates.TryGetValue(key, let state) || (state == .Counted))
					continue;
				mStates[key] = .Counted;
				if ((inst.mOpcode == .PHI) && (inst.mParent == mLoop.Header))
				{
					if (iteration == 0)
						continue;
					let source = ((PHINode)inst).GetValueFor(mLoop.Latch) as Instruction;
					if ((source != null) && mLoop.Contains(source.mParent))
						mFromPrevious.Add(source);
					continue;
				}
				let step = (inst.mOpcode == .PHI) ? 2 : 1;
				if (state != .Free)
				{
					operands.Clear();
					for (int i = 0; i < inst.NumOperands; i += step)
						operands.Add(mValues.TryGetValue(inst.GetOperand(i), let value) ? value : inst.GetOperand(i));
					mUnrolled += mTarget.GetInstructionCost(inst, operands, mKind);
				}
				for (int i = 0; i < inst.NumOperands; i += step)
				{
					let operand = inst.GetOperand(i) as Instruction;
					if ((operand != null) && mLoop.Contains(operand.mParent))
						mWork.Add(operand);
				}
			}
			if (mFromPrevious.IsEmpty)
				break;
			mWork.AddRange(mFromPrevious);
			mFromPrevious.Clear();
		}
	}
}
