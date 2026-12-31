// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/EscapeEnumerator.cpp and changeToInvokeAndSplitBasicBlock of llvm/lib/Transforms/Utils/Local.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.TargetParser;

namespace BeefLLVM.Transforms.Utils;

/// Finds all places where a function is left, for code that has to run then.
static class EscapeEnumerator
{
	/// The call that must be the last thing before a return, or null.
	public static CallBase GetTerminatingMustTailCall(BasicBlock block)
	{
		let ret = block.Terminator;
		var previous = ret.mPrev;
		if ((ret.mOpcode != .Ret) || (previous == null))
			return null;
		if (ret.NumOperands > 0)
		{
			var result = ret.GetOperand(0);
			// Look through the optional bitcast.
			if ((result == previous) && (previous.mOpcode == .BitCast))
			{
				result = previous.GetOperand(0);
				previous = previous.mPrev;
				if ((previous == null) || (result != previous))
					return null;
			}
			else if ((result != previous) && !(result is UndefValue))
				return null;
		}
		let call = previous as CallBase;
		return ((call != null) && call.IsMustTailCall) ? call : null;
	}

	/// Turns a call into an invoke that ends its block. Returns the block with what followed.
	public static BasicBlock ChangeToInvokeAndSplitBasicBlock(CallBase call, BasicBlock unwind)
	{
		let block = call.mParent;
		let split = BasicBlockUtils.SplitBasicBlock(call, scope $"{call.Name}.noexc");
		// Delete the unconditional branch inserted by the split
		block.Terminator.EraseFromParent();
		let operands = scope List<Value>();
		for (int i < call.NumOperands)
			operands.Add(call.GetOperand(i));
		let invoke = call.CloneCall(operands, .Invoke);
		invoke.mTailKind = default;
		invoke.AddDestinations(split, unwind);
		block.Insert(invoke);
		invoke.DebugLoc = call.DebugLoc;
		invoke.SetMetadata((.)MDKind.Prof, call.GetMetadata((.)MDKind.Prof));
		call.ReplaceAllUsesWith(invoke);
		// The call still has the name, so this one becomes unique.
		if (!call.Name.IsEmpty)
			invoke.SetName(scope String(call.Name));
		call.EraseFromParent();
		return split;
	}

	/// Calls insert for each instruction before which the code has to go. With handleExceptions, all calls that may throw become invokes with a new block that cleans up.
	public static void Run(IRFunction func, StringView cleanupName, bool handleExceptions, delegate void(Instruction) insert)
	{
		for (let block in func.Blocks)
		{
			// Branches and invokes do not escape, only unwind, resume, and return do.
			let end = block.Terminator;
			if ((end.mOpcode == .Ret) || (end.mOpcode == .Resume))
				insert(GetTerminatingMustTailCall(block) ?? end);
		}
		if (!handleExceptions || func.HasFnAttribute(.NoUnwind))
			return;
		// Find all 'call' instructions that may throw. We cannot transform calls with musttail tag.
		let calls = scope List<CallBase>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.mOpcode != .Call)
					continue;
				let call = (CallBase)inst;
				if (!call.HasFnAttr(.NoUnwind) && !call.IsMustTailCall)
					calls.Add(call);
			}
		}
		if (calls.IsEmpty)
			return;

		// Create a cleanup block.
		let context = func.Context;
		let module = func.mModule;
		let cleanup = func.AddBlock(cleanupName);
		if (func.Personality == null)
		{
			let triple = Triple(module.mTargetTriple);
			let name = (triple.IsPS && !triple.mOS.StartsWith("ps4")) ? "__gxx_personality_v0" : "__gcc_personality_v0";
			var personality = (Constant)module.GetNamed(name);
			if (personality == null)
				personality = module.AddFunction(name, context.GetFunction(context.Int32Type, .(), true));
			func.Personality = personality;
		}
		if (EHPersonality.Classify(func.Personality).IsScoped)
			CodeGen.CodeGenError.Fatal("Scoped EH not supported");
		let pad = new LandingPadInst(context.GetStruct(scope IRType[](context.GetPointer(), context.Int32Type)));
		pad.mCleanup = true;
		let builder = scope IRBuilder(context);
		builder.SetInsertPoint(cleanup);
		builder.Insert(pad, "cleanup.lpad");
		let resume = builder.Insert(new Instruction(.Resume, context.VoidType, pad));
		// Transform the 'call' instructions into 'invoke's branching to the cleanup block. Go in reverse order to make prettier BB names.
		for (int i = calls.Count - 1; i >= 0; i--)
			ChangeToInvokeAndSplitBasicBlock(calls[i], cleanup);
		insert(resume);
	}
}
