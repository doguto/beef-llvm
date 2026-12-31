// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/SCCP.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// ipsccp: constant propagation that follows values through calls, results and variables of the module.
class IPSCCPPass : ModulePass
{
	bool mSpecialize;

	public this(bool specialize)
	{
		mSpecialize = specialize;
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let solver = scope SCCPSolver(module.mDataLayout, analyses);
		for (let func in module.mFunctions)
		{
			if (func.IsDeclaration)
				continue;
			solver.AddPredicateInfo(func, analyses.Get<DominatorTree>(func), analyses.Get<AssumptionCache>(func));
			if (SCCPSolver.CanTrackReturns(func))
				solver.AddTrackedFunction(func);
			if (SCCPSolver.CanTrackArguments(func))
			{
				solver.AddArgumentTrackedFunction(func);
				continue;
			}
			// Somebody else may call it.
			solver.MarkBlockExecutable(func.mFirst);
			for (let argument in func.mArgs)
				solver.TrackArgument(argument);
		}
		let globals = scope List<GlobalVariable>();
		for (let global in module.mGlobals)
		{
			global.RemoveDeadConstantUsers();
			if (!CalledValuePropagationPass.CanTrackGlobal(global) || global.mValueType.IsAggregate)
				continue;
			solver.TrackGlobal(global);
			globals.Add(global);
		}
		solver.Solve(module.mFunctions);
		let specializer = scope FunctionSpecializer(module, solver, analyses);
		if (mSpecialize)
			specializer.Run();

		bool changed = false;
		for (let func in module.mFunctions)
		{
			if (func.IsDeclaration)
				continue;
			// These are removed at the end.
			changed |= specializer.IsDead(func) || Rewrite(func, solver);
		}
		solver.InferReturnAttributes();
		solver.InferArgumentAttributes();
		ZapReturns(solver);
		for (let global in globals)
		{
			// No state means that it was given up.
			let state = solver.GetGlobalState(global);
			if (state.HasValue && (state.Value.IsUnknownOrUndef || state.Value.HasSingleValue))
			{
				DeleteGlobal(global);
				changed = true;
			}
		}
		specializer.RemoveDeadFunctions();
		return changed ? .None() : .All();
	}

	static bool Rewrite(IRFunction func, SCCPSolver solver)
	{
		bool changed = false;
		let isExecutable = solver.IsBlockExecutable(func.mFirst);
		if (isExecutable)
		{
			for (let argument in func.mArgs)
			{
				if (argument.HasUses && solver.TryToReplaceWithConstant(argument))
					changed |= argument.mType.IsPointer;
			}
			if (changed)
				WidenEffects(func);
		}
		let dead = scope List<BasicBlock>();
		for (let block in func.Blocks)
		{
			if (solver.IsBlockExecutable(block))
				changed |= solver.SimplifyBlock(block);
			else
			{
				changed = true;
				if (block != func.mFirst)
					dead.Add(block);
			}
		}
		for (let block in dead)
			Local.ChangeToUnreachable(block.FirstNonPhi);
		if (!isExecutable)
			Local.ChangeToUnreachable(func.mFirst.FirstNonPhi);
		BasicBlock unreachable = null;
		for (let block in func.Blocks)
			changed |= solver.RemoveNonFeasibleEdges(block, ref unreachable);
		let erase = scope List<BasicBlock>();
		for (let block in dead)
		{
			if (!block.HasAddressTaken)
				erase.Add(block);
		}
		BasicBlockUtils.DeleteDeadBlocks(erase);
		solver.RemoveCopies(func);
		return changed;
	}

	/// What was reached through an argument may be a global now, which counts as other memory.
	static void WidenEffects(IRFunction func)
	{
		void Update(AttributeList list)
		{
			let attr = list.mFn?.Get(.Memory);
			if (attr == null)
				return;
			let access = IRAttribute.MemoryAccess(attr.mInt, 0);
			let effects = attr.mInt | (access << (2 * 2)) | (access << (IRAttribute.cOtherMemory * 2));
			list.mFn = AttributeSet.With(func.Context, list.mFn, new .(.Memory, effects));
		}
		Update(func.mAttributes);
		for (let user in func.Users)
		{
			let call = user as CallBase;
			if ((call != null) && (call.CalledFunction == func))
				Update(call.mAttributes);
		}
	}

	/// If the result is known, calls do not use it any more, so any value will do.
	static void ZapReturns(SCCPSolver solver)
	{
		let returns = scope List<Instruction>();
		for (let func in solver.GetFunctionsWithKnownReturn(.. scope .()))
		{
			if (!solver.IsArgumentTracked(func) || solver.mMustPreserveReturns.Contains(func))
				continue;
			for (let block in func.Blocks)
			{
				if (block.TerminatingMustTailCall != null)
					break;
				let end = block.Terminator;
				if ((end.mOpcode == .Ret) && !(end.GetOperand(0) is UndefValue))
					returns.Add(end);
			}
		}
		let zapped = scope SetVector<IRFunction>();
		for (let ret in returns)
		{
			ret.SetOperand(0, ret.Context.GetPoison(ret.Func.ReturnType));
			zapped.Add(ret.Func);
		}
		for (let func in zapped.mItems)
		{
			void Clean(AttributeList list, int count)
			{
				for (int i < count)
					list.RemoveParam(func.Context, i, .Returned);
				list.mRet = AttributeSet.Without(func.Context, list.mRet, .NoUndef, .Dereferenceable, .DereferenceableOrNull);
			}
			Clean(func.mAttributes, func.mArgs.Count);
			for (let user in func.Users)
			{
				if (let call = user as CallBase)
					Clean(call.mAttributes, call.mNumArgs);
			}
		}
	}

	static void DeleteGlobal(GlobalVariable global)
	{
		while (global.mUseList != null)
		{
			let inst = (Instruction)global.mUseList.mUser;
			if (inst.mOpcode == .Load)
				inst.ReplaceAllUsesWith(inst.Context.GetPoison(inst.mType));
			inst.EraseFromParent();
		}
		let expressions = global.GetDebugInfo(.. scope .());
		if (expressions.Count == 1)
		{
			if (let expression = Local.GetExpressionForConstant(global.Initializer, global.mValueType))
				expressions[0].GetField("expr").mNode = expression;
		}
		global.mModule.Erase(global);
	}
}
