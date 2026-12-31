// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/ShadowStackGCLowering.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.CodeGen;

/// Keeps the roots of functions with the garbage collector "shadow-stack" in a list of frames that a runtime can walk without help of the code generator.
/// This eliminates the need for frame tables and uses only what every target has.
class ShadowStackGCLoweringPass : ModulePass
{
	const String cStrategy = "shadow-stack";

	/// Holds the start of the list.
	GlobalVariable mHead;
	/// The start of every frame: the next frame, and the frame map.
	IRType mStackEntryType;
	/// The start of every frame map: the number of roots, and of those with metadata.
	IRType mFrameMapType;
	List<(CallBase call, AllocaInst alloca)> mRoots = new .() ~ delete _;

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		if (!Initialize(module))
			return .All();
		for (let func in scope List<IRFunction>(module.mFunctions.GetEnumerator()))
			Run(func);
		return .None();
	}

	/// For a single function, after Initialize ran for the module.
	public static bool RunOnFunction(IRFunction func)
	{
		if ((func.mGC == null) || (func.mGC != cStrategy))
			return false;
		let pass = scope ShadowStackGCLoweringPass();
		return pass.Initialize(func.mModule) && pass.Run(func);
	}

	static IRType CreateStruct(Context context, StringView name, params Span<IRType> fields) => context.CreateStruct(name)..SetBody(fields, false);

	/// Creates what all functions share. Returns false if no function uses the strategy.
	public bool Initialize(Module module)
	{
		bool isActive = false;
		for (let func in module.mFunctions)
			isActive |= (func.mGC != null) && (func.mGC == cStrategy);
		if (!isActive)
			return false;
		let context = module.mContext;
		mFrameMapType = CreateStruct(context, "gc_map", context.Int32Type, context.Int32Type);
		mStackEntryType = CreateStruct(context, "gc_stackentry", context.GetPointer(), context.GetPointer());
		// Get the root chain if it already exists.
		mHead = module.GetNamed("llvm_gc_root_chain") as GlobalVariable;
		if (mHead == null)
			mHead = module.AddGlobal("llvm_gc_root_chain", context.GetPointer(), false, .LinkOnceAny, context.GetNull(context.GetPointer()));
		else if ((mHead.mLinkage == .External) && mHead.IsDeclaration)
		{
			mHead.Initializer = context.GetNull(context.GetPointer());
			mHead.mLinkage = .LinkOnceAny;
		}
		return true;
	}

	void CollectRoots(IRFunction func)
	{
		// Those with metadata come first, which makes the frame map smaller.
		int metaCount = 0;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call == null) || (call.IntrinsicID != .Gcroot))
					continue;
				let root = (call, (AllocaInst)((Value)call.GetOperand(0)).StripPointerCasts());
				if (((Constant)call.GetOperand(1)).IsNullValue)
					mRoots.Add(root);
				else
					mRoots.Insert(metaCount++, root);
			}
		}
	}

	Constant GetFrameMap(IRFunction func)
	{
		let context = func.Context;
		// Truncate the ShadowStackDescriptor if some metadata is null.
		int metaCount = 0;
		let metadata = scope List<Constant>();
		for (let root in mRoots)
		{
			let value = (Constant)root.call.GetOperand(1);
			metadata.Add(value);
			if (!value.IsNullValue)
				metaCount = metadata.Count;
		}
		metadata.RemoveRange(metaCount, metadata.Count - metaCount);
		let counts = context.GetAggregate(mFrameMapType, scope Constant[](context.GetInt(context.Int32Type, (uint64)mRoots.Count), context.GetInt(context.Int32Type, (uint64)metaCount)));
		let list = context.GetAggregate(context.GetArray(context.GetPointer(), (.)metaCount), metadata);
		let type = CreateStruct(context, scope $"gc_map.{metaCount}", counts.mType, list.mType);
		return func.mModule.AddGlobal(scope $"__gc_{func.Name}", type, true, .Internal, context.GetAggregate(type, scope Constant[](counts, list)));
	}

	Value CreateGEP(FoldingBuilder builder, IRType type, Value pointer, StringView name, params Span<int> indices)
	{
		let values = scope List<Value>();
		values.Add(builder.mContext.GetInt(builder.mContext.Int32Type, 0));
		for (let index in indices)
			values.Add(builder.mContext.GetInt(builder.mContext.Int32Type, (uint64)index));
		return builder.CreateGEP(type, pointer, values, name);
	}

	/// Insert code to maintain the shadow stack.
	public bool Run(IRFunction func)
	{
		// Quick exit for functions that do not use the shadow stack GC.
		if ((func.mGC == null) || (func.mGC != cStrategy) || (func.mFirst == null))
			return false;
		CollectRoots(func);
		// If there are no roots in the function, then there is no need to maintain a shadow stack for it.
		if (mRoots.IsEmpty)
			return false;
		defer mRoots.Clear();
		let context = func.Context;
		let pointerType = context.GetPointer();
		// Build the constant map and figure the type of the shadow stack entry.
		let frameMap = GetFrameMap(func);
		let fields = scope List<IRType>();
		fields.Add(mStackEntryType);
		for (let root in mRoots)
			fields.Add(root.alloca.mAllocatedType);
		let entryType = CreateStruct(context, scope $"gc_stackentry.{func.Name}", params (Span<IRType>)fields);

		// Build the shadow stack entry at the very start of the function.
		let entryBlock = func.mFirst;
		let builder = scope FoldingBuilder(context);
		builder.SetInsertPoint(entryBlock, entryBlock.mFirst);
		let frame = builder.CreateAlloca(entryType, func.mModule.mDataLayout.mAllocaAddressSpace, null, "gc_frame");
		var place = entryBlock.mFirst;
		while (place is AllocaInst)
			place = place.mNext;
		builder.SetInsertPoint(entryBlock, place);
		// Initialize the map pointer and load the current head of the shadow stack.
		let currentHead = builder.CreateLoad(pointerType, mHead, "gc_currhead");
		builder.CreateStore(frameMap, CreateGEP(builder, entryType, frame, "gc_frame.map", 0, 1));
		// After all the allocas... have the roots in the entry instead.
		for (let root in mRoots)
		{
			let slot = CreateGEP(builder, entryType, frame, "gc_root", 1 + @root.Index);
			slot.TakeName(root.alloca);
			root.alloca.ReplaceAllUsesWith(slot);
		}
		// Move past the original stores inserted by GCStrategy::InitRoots. This isn't really necessary (the collector would never see the intermediate state at
		// runtime), but it's nicer not to push the half-initialized entry onto the shadow stack.
		while (place.mOpcode == .Store)
			place = place.mNext;
		builder.SetInsertPoint(entryBlock, place);
		// Push the entry onto the shadow stack.
		let next = CreateGEP(builder, entryType, frame, "gc_frame.next", 0, 0);
		let newHead = CreateGEP(builder, entryType, frame, "gc_newhead", 0);
		builder.CreateStore(currentHead, next);
		builder.CreateStore(newHead, mHead);

		// For each instruction that escapes... pop the entry from the shadow stack. Don't reuse currentHead from above, since that would make the value live for the
		// entire function.
		let exits = scope List<Instruction>();
		EscapeEnumerator.Run(func, "gc_cleanup", true, exits);
		for (let exit in exits)
		{
			let atExit = scope FoldingBuilder(exit);
			let saved = atExit.CreateLoad(pointerType, CreateGEP(atExit, entryType, frame, "gc_frame.next", 0, 0), "gc_savedhead");
			atExit.CreateStore(saved, mHead);
		}
		// Delete the original allocas (which are no longer used) and the intrinsic calls (which are no longer valid). Doing this last avoids invalidating iterators.
		for (let (call, alloca) in mRoots)
		{
			call.EraseFromParent();
			alloca.EraseFromParent();
		}
		return true;
	}
}
