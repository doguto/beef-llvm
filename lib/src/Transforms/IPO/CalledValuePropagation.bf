// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/CalledValuePropagation.cpp, llvm/include/llvm/Analysis/SparsePropagation.h and
// llvm/lib/Analysis/ValueLatticeUtils.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// called-value-propagation: finds out which functions an indirect call can reach, and notes them in !callees.
class CalledValuePropagationPass : ModulePass
{
	/// The most functions that one value is followed for.
	const int cMaxFunctions = 4;

	enum Group { Register, Return, Memory }

	struct Key : this(Value mValue, Group mGroup), IHashable
	{
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mValue) + (int)mGroup;
	}

	/// The functions that a value may be, in order of name. mCount is only meaningful for such a set.
	struct State
	{
		public enum Kind { Undefined, Functions, Overdefined }
		public Kind mKind;
		public int mCount;
		public IRFunction[cMaxFunctions] mFunctions;

		public static Self Overdefined { get { Self result = default; result.mKind = .Overdefined; return result; } }

		public static bool operator==(Self a, Self b)
		{
			if ((a.mKind != b.mKind) || (a.mCount != b.mCount))
				return false;
			for (int i < a.mCount)
			{
				if (a.mFunctions[i] != b.mFunctions[i])
					return false;
			}
			return true;
		}
	}

	/// Only loads and stores of whole values use the variable.
	public static bool CanTrackGlobal(GlobalVariable global)
	{
		if (global.mIsConstant || !global.mLinkage.IsLocal || !global.HasDefinitiveInitializer)
			return false;
		for (let user in global.Users)
		{
			let access = user as MemoryInst;
			if ((access == null) || access.IsVolatile)
				return false;
			if (access.mOpcode == .Store)
			{
				if ((access.GetOperand(0) == global) || (access.GetOperand(0).mType != global.mValueType))
					return false;
			}
			else if ((access.mOpcode != .Load) || (access.mType != global.mValueType))
				return false;
		}
		return true;
	}

	class Solver
	{
		Dictionary<Key, State> mStates = new .() ~ delete _;
		HashSet<BasicBlock> mExecutable = new .() ~ delete _;
		HashSet<BasicBlockEdge> mEdges = new .() ~ delete _;
		List<Value> mValues = new .() ~ delete _;
		List<BasicBlock> mBlocks = new .() ~ delete _;
		public SetVector<CallBase> mIndirectCalls = new .() ~ delete _;

		static State Compute(Constant constant)
		{
			State result = default;
			result.mKind = .Functions;
			if (constant is ConstantPointerNull)
				return result;
			if (let func = constant.StripPointerCasts() as IRFunction)
			{
				result.mFunctions[result.mCount++] = func;
				return result;
			}
			return .Overdefined;
		}

		static State Compute(Key key)
		{
			if (key.mGroup == .Register)
			{
				if (key.mValue is Instruction)
					return default;
				if (let argument = key.mValue as Argument)
					return SCCPSolver.CanTrackArguments(argument.mFunc) ? default(State) : .Overdefined;
				if (let constant = key.mValue as Constant)
					return Compute(constant);
				return .Overdefined;
			}
			if (let global = key.mValue as GlobalVariable)
				return CanTrackGlobal(global) ? Compute(global.Initializer) : .Overdefined;
			return SCCPSolver.CanTrackReturns((IRFunction)key.mValue) ? default(State) : .Overdefined;
		}

		/// The state of a value that the solver came across.
		public State? GetExisting(Key key)
		{
			if (mStates.TryGetValue(key, let known))
				return known;
			return null;
		}

		public State Get(Key key)
		{
			if (mStates.TryGetValue(key, let known))
				return known;
			let state = Compute(key);
			mStates[key] = state;
			return state;
		}

		static State Merge(State a, State b)
		{
			if ((a.mKind == .Overdefined) || (b.mKind == .Overdefined))
				return .Overdefined;
			if ((a.mKind == .Undefined) && (b.mKind == .Undefined))
				return default;
			State result = default;
			result.mKind = .Functions;
			int i = 0, j = 0;
			while ((i < a.mCount) || (j < b.mCount))
			{
				IRFunction next;
				if (i == a.mCount)
					next = b.mFunctions[j++];
				else if (j == b.mCount)
					next = a.mFunctions[i++];
				else if (a.mFunctions[i] == b.mFunctions[j])
				{
					next = a.mFunctions[i++];
					j++;
				}
				else
					next = ((a.mFunctions[i].Name <=> b.mFunctions[j].Name) < 0) ? a.mFunctions[i++] : b.mFunctions[j++];
				if (result.mCount == cMaxFunctions)
					return .Overdefined;
				result.mFunctions[result.mCount++] = next;
			}
			return result;
		}

		void Update(Key key, State state)
		{
			if (mStates.TryGetValue(key, let known) && (known == state))
				return;
			mStates[key] = state;
			mValues.Add(key.mValue);
		}

		public void MarkExecutable(BasicBlock block)
		{
			if (mExecutable.Add(block))
				mBlocks.Add(block);
		}

		/// Conditions are never followed, so a branch goes nowhere or everywhere.
		bool IsFeasible(Instruction terminator)
		{
			if ((terminator.mOpcode != .Switch) && !((terminator.mOpcode == .Br) && terminator.IsConditional))
				return true;
			return Get(.(terminator.GetOperand(0), .Register)).mKind != .Undefined;
		}

		void VisitPhi(PHINode phi)
		{
			let key = Key(phi, .Register);
			var state = Get(key);
			if (state.mKind == .Overdefined)
				return;
			if (phi.NumIncoming > 64)
			{
				Update(key, .Overdefined);
				return;
			}
			for (int i < phi.NumIncoming)
			{
				if (!IsFeasible(phi.GetIncomingBlock(i).Terminator))
					continue;
				let incoming = Get(.(phi.GetIncomingValue(i), .Register));
				if (!(incoming == state))
					state = Merge(state, incoming);
				if (state.mKind == .Overdefined)
					break;
			}
			Update(key, state);
		}

		void VisitCall(CallBase call)
		{
			let func = call.CalledFunction;
			if (func == null)
				mIndirectCalls.Add(call);
			if ((func == null) || !SCCPSolver.CanTrackReturns(func))
			{
				if (!call.mType.IsVoid)
					Update(.(call, .Register), .Overdefined);
				return;
			}
			MarkExecutable(func.mFirst);
			for (let argument in func.mArgs)
			{
				let formal = Key(argument, .Register);
				Update(formal, Merge(Get(formal), Get(.(call.GetOperand(argument.mIndex), .Register))));
			}
			if (!call.mType.IsVoid)
				Update(.(call, .Register), Merge(Get(.(call, .Register)), Get(.(func, .Return))));
		}

		void Visit(Instruction inst)
		{
			let key = Key(inst, .Register);
			switch (inst.mOpcode)
			{
			case .PHI:
				VisitPhi((PHINode)inst);
				return;
			case .Call, .Invoke:
				VisitCall((CallBase)inst);
			case .Load:
				if (let global = inst.GetOperand(0) as GlobalVariable)
					Update(key, Merge(Get(key), Get(.(global, .Memory))));
				else
					Update(key, .Overdefined);
			case .Ret:
				if (!inst.Func.ReturnType.IsVoid)
				{
					let result = Key(inst.Func, .Return);
					Update(result, Merge(Get(.(inst.GetOperand(0), .Register)), Get(result)));
				}
			case .Select:
				Update(key, Merge(Get(.(inst.GetOperand(1), .Register)), Get(.(inst.GetOperand(2), .Register))));
			case .Store:
				if (let global = inst.GetOperand(1) as GlobalVariable)
					Update(.(global, .Memory), Merge(Get(.(inst.GetOperand(0), .Register)), Get(.(global, .Memory))));
			default:
				if (inst.HasUses)
					Update(key, .Overdefined);
			}
			if (!inst.IsTerminator || !IsFeasible(inst))
				return;
			for (int i < inst.NumSuccessors)
			{
				let target = inst.GetSuccessor(i);
				if (!mEdges.Add(.(inst.mParent, target)))
					continue;
				if (!mExecutable.Contains(target))
				{
					MarkExecutable(target);
					continue;
				}
				for (let phi in target.Phis)
					VisitPhi(phi);
			}
		}

		public void Solve()
		{
			while (!mBlocks.IsEmpty || !mValues.IsEmpty)
			{
				while (!mValues.IsEmpty)
				{
					for (let use in mValues.PopBack().Uses)
					{
						let inst = use.mUser as Instruction;
						if ((inst != null) && mExecutable.Contains(inst.mParent))
							Visit(inst);
					}
				}
				while (!mBlocks.IsEmpty)
				{
					for (let inst in mBlocks.PopBack().Instructions)
						Visit(inst);
				}
			}
		}
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let solver = scope Solver();
		for (let func in module.mFunctions)
		{
			if (!func.IsDeclaration && !SCCPSolver.CanTrackArguments(func))
				solver.MarkExecutable(func.mFirst);
		}
		solver.Solve();
		for (let call in solver.mIndirectCalls)
		{
			let known = solver.GetExisting(.(call.Callee, .Register));
			if (!known.HasValue)
				continue;
			let state = known.Value;
			if ((state.mKind != .Functions) || (state.mCount == 0))
				continue;
			let callees = scope List<Metadata>();
			for (int i < state.mCount)
				callees.Add(module.mContext.GetValueMetadata(state.mFunctions[i]));
			call.SetMetadata(module.mContext.GetMDKind("callees"), module.mContext.GetTuple(params callees));
		}
		return .All();
	}
}
