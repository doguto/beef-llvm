// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SjLjEHPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.CodeGen;

/// Prepares functions that catch exceptions for the model in which the unwinder returns to them like longjmp. Each function with an invoke registers a
/// context with the runtime, in which it keeps the number of the current call.
class SjLjEHPreparePass : FunctionPass
{
	const int cCallSiteField = 1, cDataField = 2, cPersonalityField = 3, cLSDAField = 4, cJumpBufferField = 5;

	Module mModule;
	Context mContext;
	IRType mDataType;
	IRType mDataArrayType;
	IRType mJumpBufferType;
	IRType mContextType;
	IRType mPointerType;
	AllocaInst mFunctionContext;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mModule = func.mModule;
		mContext = func.Context;
		mPointerType = mContext.GetPointer();
		// Build the function context structure. builtin_setjmp uses a five word jbuf.
		mDataType = mContext.Int32Type;
		mDataArrayType = mContext.GetArray(mDataType, 4);
		mJumpBufferType = mContext.GetArray(mPointerType, 5);
		// The previous context, the number of the call, data, the personality function, its table, and the buffer.
		mContextType = mContext.GetStruct(scope IRType[](mPointerType, mDataType, mDataArrayType, mPointerType, mPointerType, mJumpBufferType));
		let register = GetRuntimeFunction("_Unwind_SjLj_Register"), unregister = GetRuntimeFunction("_Unwind_SjLj_Unregister");
		// Upstream declares all of them even if there is nothing to do.
		let slotPointer = mContext.GetPointer(mModule.mDataLayout.mAllocaAddressSpace);
		let frameAddress = Declare(.Frameaddress, slotPointer), stackAddress = Declare(.Stacksave, slotPointer);
		let stackRestore = Declare(.Stackrestore, slotPointer);
		let setupDispatch = Declare(.EhSjljSetupDispatch), lsda = Declare(.EhSjljLsda);
		let callSite = Declare(.EhSjljCallsite), functionContext = Declare(.EhSjljFunctioncontext);

		let returns = scope List<Instruction>();
		let invokes = scope List<CallBase>();
		let pads = scope List<LandingPadInst>();
		for (let block in func.Blocks)
		{
			let terminator = block.Terminator;
			if (terminator.mOpcode == .Ret)
				returns.Add(terminator);
			else if (terminator.mOpcode == .Invoke)
			{
				let invoke = (CallBase)terminator;
				if (invoke.IntrinsicID == .Donothing)
				{
					// Remove the NOP invoke.
					let builder = CreateBuilder(invoke, .. scope FoldingBuilder(mContext));
					builder.Insert(Instruction.CreateBr(invoke.GetSuccessor(0)));
					invoke.EraseFromParent();
					continue;
				}
				invokes.Add(invoke);
				let pad = invoke.GetSuccessor(1).LandingPad;
				if (!pads.Contains(pad))
					pads.Add(pad);
			}
		}
		if (invokes.IsEmpty)
			return PreservedAnalyses.All();

		LowerIncomingArguments(func);
		LowerAcrossUnwindEdges(func, invokes);
		SetUpFunctionContext(func, pads, lsda);

		let builder = scope FoldingBuilder(func.mFirst.Terminator);
		let jumpBuffer = Field(builder, mContextType, mFunctionContext, cJumpBufferField, "jbuf_gep");
		// Save the frame pointer.
		let framePointer = Field(builder, mJumpBufferType, jumpBuffer, 0, "jbuf_fp_gep");
		builder.CreateStore(builder.Call(frameAddress, scope Value[](builder.GetInt32((uint64)0)), "fp"), framePointer, true);
		// Save the stack pointer.
		let stackPointer = Field(builder, mJumpBufferType, jumpBuffer, 2, "jbuf_sp_gep");
		builder.CreateStore(builder.Call(stackAddress, .(), "sp"), stackPointer, true);
		// Call the setup_dispatch intrinsic. It fills in the rest of the jmpbuf.
		builder.Call(setupDispatch, .());
		// Store a pointer to the function context so that the back-end will know where to look for it.
		builder.Call(functionContext, scope Value[](mFunctionContext));
		// Register the function context and make sure it's known to not throw.
		builder.Call(register, scope Value[](mFunctionContext)).AddFnAttr(.NoUnwind, 0);

		// At this point, we are all set up, update the invoke instructions to mark their call_site values.
		for (let invoke in invokes)
		{
			let number = @invoke.Index + 1;
			StoreCallSite(invoke, number);
			// Record the call site value for the back end so it stays associated with the invoke.
			CreateBuilder(invoke, .. scope FoldingBuilder(mContext)).Call(callSite, scope Value[](builder.GetInt32((uint64)number)));
		}

		// Mark call instructions that aren't nounwind as no-action (call_site == -1). Skip the entry block, as prior to then, no function context has been
		// created for this function and any unexpected exceptions thrown will go directly to the caller's context, which is what we want anyway.
		for (var block = func.mFirst.mNext; block != null; block = block.mNext)
		{
			for (let inst in block.Instructions)
			{
				if ((inst.mOpcode != .Invoke) && inst.MayThrow)
					StoreCallSite(inst, -1);
			}
		}

		// Following any allocas not in the entry block, update the saved SP in the jmpbuf to the new value.
		for (var block = func.mFirst.mNext; block != null; block = block.mNext)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (let call = inst as CallBase)
				{
					if ((call.mOpcode != .Call) || (call.CalledFunction != stackRestore))
						continue;
				}
				else if (!(inst is AllocaInst))
					continue;
				let after = CreateBuilder(inst.mNext, .. scope FoldingBuilder(mContext), true);
				after.CreateStore(after.Call(stackAddress, .(), "sp"), stackPointer, true);
			}
		}

		// Finally, for any returns from this function, if this function contains an invoke, add a call to unregister the function context.
		for (let inst in returns)
		{
			Instruction place = inst.mParent.TerminatingMustTailCall;
			CreateBuilder(place ?? inst, .. scope FoldingBuilder(mContext)).Call(unregister, scope Value[](mFunctionContext));
		}
		return PreservedAnalyses.None();
	}

	/// Sets a builder to a place without taking over its location.
	static void CreateBuilder(Instruction before, FoldingBuilder builder, bool atHead = false)
	{
		builder.SetInsertPoint(before, atHead);
		builder.mLocation = null;
	}

	IRFunction Declare(IntrinsicID id, params Span<IRType> types) => Intrinsic.Get(id).Declare(mModule, params types);

	IRFunction GetRuntimeFunction(StringView name)
	{
		let existing = mModule.GetNamed(name);
		if (existing != null)
		{
			let func = existing as IRFunction;
			if (func == null)
				CodeGenError.Fatal(scope $"'{name}' is not a function");
			return func;
		}
		return mModule.AddFunction(name, mContext.GetFunction(mContext.VoidType, scope IRType[](mPointerType)));
	}

	static Value Field(FoldingBuilder builder, IRType type, Value pointer, int index, StringView name) =>
		builder.CreateGEP(type, pointer, scope Value[](builder.GetInt32((uint64)0), builder.GetInt32((uint64)index)), name);

	/// Insert a store of the call-site value to the function context.
	void StoreCallSite(Instruction before, int number)
	{
		let builder = scope FoldingBuilder(before);
		let field = Field(builder, mContextType, mFunctionContext, cCallSiteField, "call_site");
		builder.CreateStore(mContext.GetInt(mDataType, (uint64)(uint32)(int32)number), field, true);
	}

	/// Substitute the values returned by the landingpad instruction with those returned by the personality function.
	void SubstituteLandingPad(LandingPadInst pad, Value exception, Value selector)
	{
		let users = scope List<Instruction>();
		for (let use in pad.Uses)
			users.Add((Instruction)use.mUser);
		while (!users.IsEmpty)
		{
			let user = users.PopBack() as ValueIndexInst;
			if ((user == null) || (user.mOpcode != .ExtractValue) || (user.mIndices.Count != 1))
				continue;
			user.ReplaceAllUsesWith((user.mIndices[0] == 0) ? exception : selector);
			user.EraseFromParent();
		}
		if (!pad.HasUses)
			return;
		// There are still some uses of LPI. Construct an aggregate with the exception values and replace the LPI with that aggregate.
		let builder = scope FoldingBuilder(((Instruction)selector).mNext);
		var pair = builder.CreateInsertValue(mContext.GetPoison(pad.mType), exception, 0, "lpad.val");
		pair = builder.CreateInsertValue(pair, selector, 1, "lpad.val");
		pad.ReplaceAllUsesWith(pair);
	}

	/// Allocate the function context on the stack and fill it with all of the data that we know at this point.
	void SetUpFunctionContext(IRFunction func, List<LandingPadInst> pads, IRFunction lsda)
	{
		// This is an alloca because the value needs to be added to the global context list.
		mFunctionContext = CreateBuilder(func.mFirst.mFirst, .. scope FoldingBuilder(mContext), true)
			.CreateAlloca(mContextType, func.DataLayout.mAllocaAddressSpace, null, "fn_context");
		for (let pad in pads)
		{
			let builder = scope FoldingBuilder(pad.mParent.FirstInsertionPoint);
			builder.SetInsertPoint(pad.mParent.FirstInsertionPoint, true);
			// The exception values come back in the first two elements of __data.
			let data = Field(builder, mContextType, mFunctionContext, cDataField, "__data");
			let exceptionAddress = Field(builder, mDataArrayType, data, 0, "exception_gep");
			Value exception = builder.CreateAlignedLoad(mDataType, exceptionAddress, 0, true, "exn_val");
			exception = builder.CreateCast(.IntToPtr, exception, mPointerType);
			let selectorAddress = Field(builder, mDataArrayType, data, 1, "exn_selector_gep");
			Value selector = builder.CreateAlignedLoad(mDataType, selectorAddress, 0, true, "exn_selector_val");
			if (selector.mType != mContext.Int32Type)
				selector = builder.CreateTrunc(selector, mContext.Int32Type);
			SubstituteLandingPad(pad, exception, selector);
		}
		let builder = scope FoldingBuilder(func.mFirst.Terminator);
		builder.CreateStore(func.Personality, Field(builder, mContextType, mFunctionContext, cPersonalityField, "pers_fn_gep"), true);
		let table = builder.Call(lsda, .(), "lsda_addr");
		builder.CreateStore(table, Field(builder, mContextType, mFunctionContext, cLSDAField, "lsda_gep"), true);
	}

	/// To avoid having to handle incoming arguments specially, we lower each arg to a copy instruction in the entry block. This ensures that the argument
	/// value itself cannot be live out of the entry block.
	void LowerIncomingArguments(IRFunction func)
	{
		var place = func.mFirst.mFirst;
		while ((place as AllocaInst)?.IsStatic == true)
			place = place.mNext;
		bool isAtStart = place == func.mFirst.mFirst;
		for (let argument in func.mArgs)
		{
			// Swift error really is a register that we model as memory -- instruction selection will perform mem-to-reg for us and spill/reload
			// appropriately around calls that clobber it. There is no need to spill this value to the stack and doing so would not be allowed.
			if (argument.IsSwiftError)
				continue;
			// Use 'select i8 true, %arg, poison' to simulate a 'no-op' instruction.
			let copy = Instruction.CreateSelect(mContext.GetBool(true), argument, mContext.GetPoison(argument.mType));
			CreateBuilder(place, .. scope FoldingBuilder(mContext), isAtStart).Insert(copy, scope $"{argument.Name}.tmp");
			argument.ReplaceAllUsesWith(copy);
			// Reset the operand, because it was clobbered by the RAUW above.
			copy.SetOperand(1, argument);
		}
	}

	/// Adds a block and all that lead to it.
	static void MarkLiveIn(BasicBlock block, HashSet<BasicBlock> live)
	{
		if (!live.Add(block))
			return;
		// The value may be live around its own block, so this does not stop at what is known to be live.
		let seen = scope HashSet<BasicBlock>() { block };
		let work = scope List<BasicBlock>() { block };
		while (!work.IsEmpty)
		{
			let preds = work.PopBack().GetPredecessors(.. scope List<BasicBlock>());
			for (let pred in preds)
			{
				if (seen.Add(pred))
					work.Add(pred);
				live.Add(pred);
			}
		}
	}

	static bool NeedsSpill(Instruction inst, List<CallBase> invokes)
	{
		// Ignore obvious cases we don't have to handle. In particular, most instructions either have no uses or only have a single use inside the current
		// block. Ignore them quickly.
		let block = inst.mParent;
		if (!inst.HasUses)
			return false;
		// If this is an alloca in the entry block, it's not a real register value.
		if ((inst as AllocaInst)?.IsStatic == true)
			return false;
		// Find all of the blocks that this value is live in.
		let live = scope HashSet<BasicBlock>() { block };
		for (let use in inst.Uses)
		{
			let user = (Instruction)use.mUser;
			if (let phi = user as PHINode)
			{
				// Uses for a PHI node occur in their predecessor block.
				for (int i < phi.NumIncoming)
				{
					if (phi.GetIncomingValue(i) == inst)
						MarkLiveIn(phi.GetIncomingBlock(i), live);
				}
			}
			else if (user.mParent != block)
				MarkLiveIn(user.mParent, live);
		}
		if (live.Count == 1)
			return false;
		// Now that we know all of the blocks that this thing is live in, see if it includes any of the unwind locations.
		for (let invoke in invokes)
		{
			let unwind = invoke.GetSuccessor(1);
			if ((unwind != block) && live.Contains(unwind))
				return true;
		}
		return false;
	}

	/// Find all variables which are alive across an unwind edge and spill them.
	static void LowerAcrossUnwindEdges(IRFunction func, List<CallBase> invokes)
	{
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				// Spilling this way is overkill, as it forces all uses of the value to be reloaded from the stack slot, even those that aren't in the unwind
				// blocks.
				if (NeedsSpill(inst, invokes))
					DemoteRegToStack.Demote(inst, true);
			}
		}
		// Go through the landing pads and remove any PHIs there.
		for (let invoke in invokes)
		{
			let unwind = invoke.GetSuccessor(1);
			let pad = unwind.LandingPad;
			let phis = scope List<PHINode>();
			for (let phi in unwind.Phis)
				phis.Add(phi);
			if (phis.IsEmpty)
				continue;
			for (let phi in phis)
				DemoteRegToStack.Demote(phi);
			// Move the landingpad instruction back to the top of the landing pad block.
			pad.MoveBefore(unwind.mFirst, false, true);
		}
	}
}
