// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/DwarfEHPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.CodeGen;

/// Turns resume instructions into calls of the unwinder.
class DwarfEHPreparePass : FunctionPass
{
	CodeGenOptLevel mLevel;
	/// The function that goes on with an exception.
	String mResumeName;

	public this(CodeGenOptLevel level = .Default, ExceptionModel model = .DwarfCFI)
	{
		mLevel = level;
		mResumeName = (model == .SjLj) ? "_Unwind_SjLj_Resume" : "_Unwind_Resume";
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let resumes = scope List<Instruction>();
		let cleanups = scope List<Instruction>();
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			if (block.Terminator.mOpcode == .Resume)
				resumes.Add(block.Terminator);
			let pad = block.LandingPad;
			if ((pad != null) && pad.mCleanup)
				cleanups.Add(pad);
		}
		if (resumes.IsEmpty || EHPersonality.Classify(func.Personality).IsScoped)
			return PreservedAnalyses.All();
		if (mLevel != .None)
			PruneUnreachable(func, analyses, resumes, cleanups);
		if (resumes.IsEmpty)
			return PreservedAnalyses.None();

		let context = func.Context;
		if (resumes.Count == 1)
		{
			let block = resumes[0].mParent;
			CallResume(func, block, TakeExceptionObject(resumes[0]));
			return PreservedAnalyses.None();
		}
		let unwind = func.AddBlock("unwind_resume");
		let object = new PHINode(context.GetPointer(), resumes.Count);
		Append(unwind, object);
		object.SetName("exn.obj");
		for (let resume in resumes)
		{
			let block = resume.mParent;
			Append(block, Instruction.CreateBr(unwind));
			object.AddIncoming(TakeExceptionObject(resume), block);
		}
		CallResume(func, unwind, object);
		return PreservedAnalyses.None();
	}

	/// Removes the ones that no cleanup leads to.
	static void PruneUnreachable(IRFunction func, AnalysisManager analyses, List<Instruction> resumes, List<Instruction> cleanups)
	{
		let unreachable = scope List<Instruction>();
		for (let resume in resumes)
		{
			bool isReachable = false;
			for (let cleanup in cleanups)
				isReachable |= Reachability.Between(cleanup, resume, null, analyses.Get<DominatorTree>(func));
			if (!isReachable)
				unreachable.Add(resume);
		}
		if (unreachable.IsEmpty)
			return;
		// There are no loop headers to look after.
		var options = SimplifyCFGOptions();
		options.mNeedCanonicalLoop = false;
		let simplifier = scope SimplifyCFG(func, analyses, options, null);
		for (let resume in unreachable)
		{
			resumes.Remove(resume);
			let block = resume.mParent;
			resume.EraseFromParent();
			Append(block, Instruction.CreateUnreachable(func.Context));
			simplifier.Run(block);
		}
	}

	/// The pointer to the exception that resume gets. Erases resume, and what put the pair together if nothing else needs it.
	static Value TakeExceptionObject(Instruction resume)
	{
		let pair = resume.GetOperand(0);
		let outer = pair as ValueIndexInst;
		if ((outer != null) && (outer.mOpcode == .InsertValue) && (outer.mIndices.Count == 1) && (outer.mIndices[0] == 1))
		{
			let inner = outer.GetOperand(0) as ValueIndexInst;
			if ((inner != null) && (inner.mOpcode == .InsertValue) && (inner.GetOperand(0) is UndefValue) && (inner.mIndices.Count == 1) &&
				(inner.mIndices[0] == 0))
			{
				let object = inner.GetOperand(1);
				let selector = outer.GetOperand(1) as Instruction;
				resume.EraseFromParent();
				if (outer.HasNUses(0))
					outer.EraseFromParent();
				if (inner.HasNUses(0))
					inner.EraseFromParent();
				if ((selector != null) && (selector.mOpcode == .Load) && selector.HasNUses(0))
					selector.EraseFromParent();
				return object;
			}
		}
		let builder = scope IRBuilder(resume);
		let object = builder.ExtractValue(pair, scope uint32[](0), "exn.obj");
		object.DebugLoc = null;
		resume.EraseFromParent();
		return object;
	}

	/// Ends the block with a call that does not return.
	void CallResume(IRFunction func, BasicBlock block, Value object)
	{
		let context = func.Context;
		let type = context.GetFunction(context.VoidType, scope IRType[](context.GetPointer()));
		let callee = func.mModule.GetNamed(mResumeName) ?? func.mModule.AddFunction(mResumeName, type);
		let builder = scope IRBuilder(context);
		builder.SetInsertPoint(block);
		let call = builder.Call(type, callee, scope Value[](object));
		let target = callee as IRFunction;
		// The verifier wants a location if both functions have debug info.
		if ((target?.Subprogram != null) && (func.Subprogram != null))
			call.DebugLoc = DebugInfo.GetLocation(context, 0, 0, func.Subprogram, null, false);
		call.AddFnAttr(.NoReturn, 0);
		Append(block, Instruction.CreateUnreachable(context));
	}

	static void Append(BasicBlock block, Instruction inst)
	{
		let builder = scope IRBuilder(block.Context);
		builder.SetInsertPoint(block);
		builder.Insert(inst);
	}
}
