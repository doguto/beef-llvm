// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/SCCP.cpp, and of the parts of llvm/lib/Transforms/IPO/FunctionSpecialization.cpp that find out whether
// there is something to specialize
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
	/// Smaller functions are left to the inliner.
	const int cMinFunctionSize = 500;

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
		if (mSpecialize)
			CheckSpecialization(module, solver, analyses);

		bool changed = false;
		for (let func in module.mFunctions)
		{
			if (!func.IsDeclaration)
				changed |= Rewrite(func, solver);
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
		return changed ? .CFG() : .All();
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

	// ---- Function specialization

	/// Specialized copies of functions are not made yet. Reports functions that are large enough for these and get constants.
	static void CheckSpecialization(Module module, SCCPSolver solver, AnalysisManager analyses)
	{
		for (let func in module.mFunctions)
		{
			if (func.IsDeclaration || func.mArgs.IsEmpty || func.HasFnAttribute(.NoDuplicate) || func.HasFnAttribute(.OptimizeForSize)
				|| func.HasFnAttribute(.MinSize) || !solver.IsBlockExecutable(func.mFirst) || func.HasFnAttribute(.AlwaysInline))
				continue;
			if (!HasCandidate(func, solver))
				continue;
			let ephemerals = CodeMetrics.GetEphemeralValues(null, analyses.Get<AssumptionCache>(func), .. scope .());
			CodeMetrics metrics = default;
			for (let block in func.Blocks)
				metrics.Add(block, analyses.Get<TargetTransformInfo>(func), ephemerals);
			if (metrics.mCannotDuplicate || !metrics.mNumInsts.IsValid || (metrics.mNumInsts < cMinFunctionSize))
				continue;
			analyses.ReportUnsupported(scope $"specialization of function '{func.Name}'");
			return;
		}
	}

	/// Some call passes a constant for an argument that is not always the same.
	static bool HasCandidate(IRFunction func, SCCPSolver solver)
	{
		let interesting = scope List<int>();
		for (let argument in func.mArgs)
		{
			let type = argument.mType;
			if (!argument.HasUses || (!type.IsPointer && !type.IsInteger && !type.IsFloatingPoint && !type.IsStruct))
				continue;
			if (func.mAttributes.HasParam(argument.mIndex, .ByVal) && !func.OnlyReadsMemory)
				continue;
			if (!solver.IsArgumentTracked(func) || solver.IsOverdefined(argument))
				interesting.Add(argument.mIndex);
		}
		for (let user in func.Users)
		{
			let call = user as CallBase;
			if ((call == null) || (call.CalledFunction != func) || call.HasFnAttr(.MinSize) || !solver.IsBlockExecutable(call.mParent))
				continue;
			for (let index in interesting)
			{
				let value = call.GetOperand(index);
				if (value is PoisonValue)
					continue;
				let constant = (value as Constant) ?? solver.GetConstantOrNull(value);
				if (constant == null)
					continue;
				let global = constant.mType.IsPointer ? ValueTracking.GetUnderlyingObject(constant) as GlobalVariable : null;
				if ((global == null) || global.mIsConstant)
					return true;
			}
		}
		return false;
	}
}
