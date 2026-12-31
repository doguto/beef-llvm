// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/PreISelIntrinsicLowering.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Scalar;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.InstCast;

namespace BeefLLVM.CodeGen;

/// Implements IR lowering for the llvm.memcpy, llvm.memmove, llvm.memset, llvm.load.relative, llvm.objc.* and other
/// intrinsics that SelectionDAG does not know. Calls of memcpy, memmove and memset stay, as all targets here have these
/// functions.
class PreISelIntrinsicLoweringPass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses) =>
		Lower(module, analyses) ? PreservedAnalyses.None() : PreservedAnalyses.All();

	static void GetCalls(IRFunction func, List<CallBase> calls)
	{
		for (let user in func.Users)
		{
			let call = user as CallBase;
			// It might be used as operand in debug metadata, though.
			if ((call != null) && (call.Callee == func))
				calls.Add(call);
		}
	}

	static bool LowerLoadRelative(List<CallBase> calls)
	{
		for (let call in calls)
		{
			let builder = scope FoldingBuilder(call);
			let offsetPointer = builder.CreatePtrAdd(call.GetOperand(0), call.GetOperand(1));
			let offset = builder.CreateAlignedLoad(call.Context.Int32Type, offsetPointer, 4);
			call.ReplaceAllUsesWith(builder.CreatePtrAdd(call.GetOperand(0), offset));
			call.EraseFromParent();
		}
		return !calls.IsEmpty;
	}

	/// ObjCARC has knowledge about whether an obj-c runtime function needs to be
	/// always tail-called or never tail-called.
	static TailCallKind GetOverridingTailCallKind(IntrinsicID id)
	{
		switch (id)
		{
		case .ObjcRetain, .ObjcRetainAutoreleasedReturnValue, .ObjcUnsafeClaimAutoreleasedReturnValue, .ObjcAutoreleaseReturnValue: return .Tail;
		case .ObjcAutorelease: return .NoTail;
		default: return .None;
		}
	}

	static bool LowerObjCCall(IRFunction func)
	{
		if (!func.HasUses)
			return false;
		// llvm.objc.retain.autorelease is objc_retain_autorelease.
		let name = scope String(func.Name)..Remove(0, "llvm.".Length)..Replace('.', '_');
		let module = func.mModule;
		// If we haven't already looked up this function, check to see if the
		// program already contains a function with this name.
		var callee = module.GetNamed(name);
		if (callee == null)
			callee = module.AddFunction(name, func.mValueType);
		if (let target = callee as IRFunction)
		{
			target.mLinkage = func.mLinkage;
			if (((func.IntrinsicID == .ObjcRelease) || (func.IntrinsicID == .ObjcRetain)) && !target.mLinkage.IsWeakForLinker)
			{
				// If we have Native ARC, set nonlazybind attribute for these APIs for
				// performance.
				target.AddFnAttr(.NonLazyBind);
			}
		}
		let overriding = GetOverridingTailCallKind(func.IntrinsicID);
		let uses = scope List<Use*>();
		for (let use in func.Uses)
			uses.Add(use);
		for (let use in uses)
		{
			let call = (CallBase)use.mUser;
			if (call.Callee != func)
			{
				// The argument of the operand bundle "clang.arc.attachedcall".
				use.Set(callee);
				continue;
			}
			let builder = scope FoldingBuilder(call);
			let args = scope List<Value>();
			for (int i < call.mNumArgs)
				args.Add(call.GetOperand(i));
			let newCall = builder.CreateCall(func.mValueType, callee, args);
			if (call.mBundles != null)
			{
				for (let bundle in call.mBundles)
				{
					let inputs = scope:: List<Value>();
					for (int i < bundle.mCount)
						inputs.Add(call.GetOperand(bundle.mBegin + i));
					newCall.AddBundle(bundle.mTag, inputs);
				}
			}
			newCall.SetName(call.Name);
			// Try to set the most appropriate TailCallKind based on both the current
			// attributes and the ones that we could get from ObjCARC's special
			// knowledge of the runtime functions.
			//
			// std::max respects both requirements of notail and tail here:
			// * notail on either the call or from ObjCARC becomes notail
			// * tail on either side is stronger than none, but not notail
			newCall.mTailKind = (TailCallKind)Math.Max((int)call.mTailKind, (int)overriding);
			// Transfer the 'returned' attribute from the intrinsic to the call site.
			// By applying this only to intrinsic call sites, we avoid applying it to
			// non-ARC explicit calls to things like objc_retain which have not been
			// auto-upgraded to use the intrinsics.
			for (int i < func.mValueType.NumParams)
			{
				if (func.mAttributes.GetParam(i)?.Get(.Returned) != null)
					newCall.AddParamAttr(i, .Returned);
			}
			call.ReplaceAllUsesWith(newCall);
			call.EraseFromParent();
		}
		return true;
	}

	/// The functions with calls, in the order of the uses.
	static bool LowerConstantIntrinsics(IRFunction func, AnalysisManager analyses)
	{
		bool changed = false;
		let parents = scope HashSet<IRFunction>();
		while (true)
		{
			// Lowering all intrinsics in a function deletes multiple uses.
			IRFunction parent = null;
			for (let call in GetCalls(func, .. scope:: .()))
			{
				if (parents.Add(call.mParent.mFunc))
				{
					parent = call.mParent.mFunc;
					break;
				}
			}
			if (parent == null)
				return changed;
			// Intrinsics in unreachable code are not lowered.
			changed |= LowerConstantIntrinsicsPass.Run(parent, analyses.Get<TargetLibraryInfo>(parent));
		}
	}

	public static bool Lower(Module module, AnalysisManager analyses)
	{
		bool changed = false;
		// New declarations have no intrinsics to lower.
		for (let func in scope List<IRFunction>(module.mFunctions.GetEnumerator()))
		{
			let id = func.IntrinsicID;
			if (id == .None)
				continue;
			let calls = GetCalls(func, .. scope .());
			switch (id)
			{
			case .MemcpyInline, .MemsetInline, .ExperimentalMemsetPattern:
				for (let call in calls)
				{
					// Only expand llvm.memcpy.inline and llvm.memset.inline with non-constant length in this
					// codepath, leaving the current SelectionDAG expansion for constant
					// length intrinsics undisturbed.
					if ((id != .ExperimentalMemsetPattern) && (call.GetOperand(2) is ConstantInt))
						continue;
					if ((id == .ExperimentalMemsetPattern) && BuildLibCalls.IsLibFuncEmittable(module, analyses.Get<TargetLibraryInfo>(call.mParent.mFunc), .MemsetPattern16))
						CodeGenError.Fatal("lowering of llvm.experimental.memset.pattern to memset_pattern16");
					if (id == .MemcpyInline)
						LowerMemIntrinsics.ExpandMemCpyAsLoop(call);
					else
						LowerMemIntrinsics.ExpandMemSetAsLoop(call);
					call.EraseFromParent();
					changed = true;
				}
			case .LoadRelative:
				changed |= LowerLoadRelative(calls);
			case .IsConstant, .Objectsize:
				changed |= LowerConstantIntrinsics(func, analyses);
			case .Exp, .Exp2, .Log:
				for (let call in calls)
				{
					if (call.mType.IsScalableVector)
						CodeGenError.Fatal(scope $"lowering of {func.Name}");
				}
			case .ProtectedFieldPtr:
				if (!calls.IsEmpty)
					CodeGenError.Fatal(scope $"lowering of {func.Name}");
			default:
				let info = VPIntrinsicInfo.Get(id);
				if (info.HasValue)
				{
					for (let call in calls)
						changed |= VectorPredicationExpander.Expand(call, info.Value) != .IntrinsicUnchanged;
				}
				else if (func.Name.StartsWith("llvm.objc.") && !func.Name.StartsWith("llvm.objc.clang.") && !func.Name.StartsWith("llvm.objc.arc."))
					changed |= LowerObjCCall(func);
			}
		}
		return changed;
	}
}
