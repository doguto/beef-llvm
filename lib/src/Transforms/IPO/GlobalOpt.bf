// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/GlobalOpt.cpp: functions, aliases, constructors and the pass itself. GlobalOptVariables.bf has the variables.
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

class GlobalOptPass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses) =>
		(scope GlobalOpt(module, analyses)).Run() ? .CFG() : .All();
}

/// globalopt: simplifies globals whose address does not escape and deletes those that nothing uses.
class GlobalOpt
{
	Module mModule;
	AnalysisManager mAnalyses;
	DataLayout mLayout;
	/// Something needs one of the members.
	HashSet<Comdat> mNeededComdats = new .() ~ delete _;
	Dictionary<IRFunction, bool> mChangeableConventions = new .() ~ delete _;
	uint64? mFirstNotEvaluated;

	public this(Module module, AnalysisManager analyses)
	{
		mModule = module;
		mAnalyses = analyses;
		mLayout = module.mDataLayout;
	}

	TargetLibraryInfo LibraryOf(IRFunction func) => mAnalyses.Get<TargetLibraryInfo>(func);

	void Erase(GlobalValue global)
	{
		if (let func = global as IRFunction)
			mAnalyses.Clear(func);
		mModule.Erase(global);
	}

	bool DeleteIfDead(GlobalValue global)
	{
		global.RemoveDeadConstantUsers();
		if (!global.mLinkage.IsDiscardableIfUnused && !global.IsDeclaration)
			return false;
		let comdat = global.ObjectComdat;
		if ((comdat != null) && !global.mLinkage.IsLocal && mNeededComdats.Contains(comdat))
			return false;
		let func = global as IRFunction;
		if (global.HasUses && ((func == null) || !func.IsDefTriviallyDead))
			return false;
		mModule.mContext.SalvageDebugInfo(global);
		Erase(global);
		return true;
	}

	void FindNeededComdats()
	{
		mNeededComdats.Clear();
		for (let global in mModule.mGlobals)
		{
			if ((global.mComdat != null) && (!global.mLinkage.IsDiscardableIfUnused || global.HasUses))
				mNeededComdats.Add(global.mComdat);
		}
		for (let func in mModule.mFunctions)
		{
			if ((func.mComdat != null) && !func.IsDefTriviallyDead)
				mNeededComdats.Add(func.mComdat);
		}
		for (let alias in mModule.mAliases)
		{
			let comdat = alias.ObjectComdat;
			if ((comdat != null) && (!alias.mLinkage.IsDiscardableIfUnused || alias.HasUses))
				mNeededComdats.Add(comdat);
		}
	}

	// Functions

	static void RemoveAttribute(IRFunction func, AttrKind kind)
	{
		void Strip(AttributeList list)
		{
			if (list.HasAnyParam(kind, let index))
				list.RemoveParam(func.mModule.mContext, index, kind);
		}
		Strip(func.mAttributes);
		for (let user in func.Users)
			Strip(((CallBase)user).mAttributes);
	}

	static bool ComputeHasChangeableConvention(IRFunction func)
	{
		if (((func.mCallingConv != CallingConv.cC) && (func.mCallingConv != CallingConv.cX86ThisCall)) || func.IsVarArg)
			return false;
		for (let user in func.Users)
		{
			let call = user as CallBase;
			if ((call != null) && call.IsMustTailCall)
				return false;
		}
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call != null) && call.IsMustTailCall)
					return false;
			}
		}
		return !func.HasAddressTaken;
	}

	bool HasChangeableConvention(IRFunction func)
	{
		if (mChangeableConventions.TryAdd(func, ?, var result))
			*result = ComputeHasChangeableConvention(func);
		return *result;
	}

	static bool HasMustTailCallers(IRFunction func)
	{
		for (let user in func.Users)
		{
			if (((CallBase)user).IsMustTailCall)
				return true;
		}
		return false;
	}

	static bool HasInvokeCallers(IRFunction func)
	{
		for (let user in func.Users)
		{
			if (InstCast.IsInvokeInst(user))
				return true;
		}
		return false;
	}

	/// Calls pass their arguments in memory that the caller reserves itself, no longer in the area set up for the call.
	static void RemovePreallocated(IRFunction func)
	{
		RemoveAttribute(func, .Preallocated);
		let context = func.mModule.mContext;
		let calls = scope List<CallBase>();
		for (let user in func.Users)
			calls.Add((CallBase)user);
		for (let call in calls)
		{
			let setup = (CallBase)call.GetBundleInput(call.GetOperandBundle("preallocated").Value, 0);
			let builder = scope FoldingBuilder(call);
			let copy = builder.Insert(call.CloneWithoutBundle("preallocated"));
			copy.CopyMetadata(call);
			call.ReplaceAllUsesWith(copy);
			copy.TakeName(call);
			call.EraseFromParent();
			builder.SetInsertPoint(setup);
			let pointer = context.GetPointer(func.DataLayout.mAllocaAddressSpace);
			let stack = builder.CallIntrinsic("llvm.stacksave", scope IRType[](pointer), default);
			builder.SetInsertPoint(copy.mNext);
			builder.CallIntrinsic("llvm.stackrestore", scope IRType[](pointer), scope Value[](stack));

			let allocas = scope Dictionary<uint64, Value>();
			let args = scope List<CallBase>();
			for (let user in setup.Users)
				args.Add((CallBase)user);
			for (let arg in args)
			{
				let index = ((ConstantInt)arg.GetOperand(1)).ZExtValue;
				if (allocas.TryAdd(index, ?, var slot))
				{
					let type = arg.mAttributes.mFn.Get(.Preallocated).mType;
					builder.SetInsertPoint(setup.mNext);
					*slot = builder.Insert(new AllocaInst(context.GetPointer(arg.mType.AddressSpace), type, builder.GetInt32(1), func.DataLayout.PreferredAlign(type)), "paarg");
				}
				arg.ReplaceAllUsesWith(*slot);
				arg.EraseFromParent();
			}
			setup.EraseFromParent();
		}
	}

	bool OptimizeFunctions()
	{
		bool changed = false;
		mChangeableConventions.Clear();
		for (let func in scope List<IRFunction>(mModule.mFunctions.GetEnumerator()))
		{
			if (func.HasFnAttribute(.Naked))
				continue;
			if (!func.HasName && !func.IsDeclaration && !func.mLinkage.IsLocal)
				func.mLinkage = .Internal;
			if (DeleteIfDead(func))
			{
				changed = true;
				continue;
			}
			if (!func.IsDeclaration && Local.RemoveUnreachableBlocks(func))
			{
				changed = true;
				mAnalyses.Invalidate(func, scope PreservedAnalyses());
			}
			changed |= ProcessGlobal(func);
			if (!func.mLinkage.IsLocal)
				continue;
			let attributes = func.mAttributes;
			if (attributes.HasAnyParam(.InAlloca, ?) && !func.HasAddressTaken && !HasMustTailCallers(func) && !func.IsVarArg)
			{
				RemoveAttribute(func, .InAlloca);
				changed = true;
			}
			if (attributes.HasAnyParam(.Preallocated, ?))
			{
				if (!func.HasAddressTaken && !HasMustTailCallers(func) && !HasInvokeCallers(func))
				{
					RemovePreallocated(func);
					changed = true;
				}
				continue;
			}
			// The targets here never want coldcc for functions that are only called from cold places.
			if (HasChangeableConvention(func) && mAnalyses.Get<TargetTransformInfo>(func).UseFastCCForInternalCall(func))
			{
				func.mCallingConv = CallingConv.cFast;
				for (let user in func.Users)
				{
					let call = user as CallBase;
					if ((call != null) && (call.Callee == func))
						call.mCallingConv = CallingConv.cFast;
				}
				changed = true;
			}
			if (attributes.HasAnyParam(.Nest, ?) && !func.HasAddressTaken)
			{
				RemoveAttribute(func, .Nest);
				changed = true;
			}
		}
		return changed;
	}

	// Constructors and destructors

	bool EvaluateConstructor(IRFunction func)
	{
		if (func.IsDeclaration)
			return false;
		let evaluator = scope Evaluator(mModule, LibraryOf(func));
		if (!evaluator.Run(func, default, ?))
			return false;
		let initializers = evaluator.GetInitializers(.. scope .());
		for (let pair in initializers)
			pair.key.Initializer = pair.value;
		for (let global in evaluator.mInvariants)
			global.mIsConstant = true;
		return true;
	}

	static bool IsEmptyDestructor(IRFunction func)
	{
		if (func.IsDeclaration)
			return false;
		for (let inst in func.mFirst.Instructions)
		{
			if (!inst.IsDebugOrPseudoInst)
				return inst.mOpcode == .Ret;
		}
		return false;
	}

	/// Removes calls that register a function which does nothing.
	bool OptimizeAtExit(LibFunc libFunc)
	{
		if (mModule.mFunctions.IsEmpty)
			return false;
		let library = LibraryOf(mModule.mFunctions[0]);
		let register = library.Has(libFunc) ? mModule.GetFunction(library.GetName(libFunc)) : null;
		if (register == null)
			return false;
		if (!LibraryOf(register).GetLibFunc(register, let known) || (known != libFunc))
			return false;
		bool changed = false;
		for (let user in register.Users)
		{
			let call = InstCast.AsCallInst(user);
			if (call == null)
				continue;
			let destructor = call.GetOperand(0).StripPointerCasts() as IRFunction;
			if ((destructor == null) || !IsEmptyDestructor(destructor))
				continue;
			call.ReplaceAllUsesWith(Constant.NullValue(call.mType));
			call.EraseFromParent();
			changed = true;
		}
		return changed;
	}

	// Aliases

	/// llvm.used and llvm.compiler.used.
	class UsedLists
	{
		Module mModule;
		public HashSet<GlobalValue> mUsed = new .() ~ delete _;
		public HashSet<GlobalValue> mCompilerUsed = new .() ~ delete _;
		GlobalVariable mUsedList, mCompilerUsedList;

		public this(Module module)
		{
			mModule = module;
			let values = scope List<GlobalValue>();
			mUsedList = ModuleUtils.CollectUsed(module, values, false);
			for (let value in values)
				mUsed.Add(value);
			values.Clear();
			mCompilerUsedList = ModuleUtils.CollectUsed(module, values, true);
			for (let value in values)
			{
				if (!mUsed.Contains(value))
					mCompilerUsed.Add(value);
			}
		}

		public bool Contains(GlobalValue global) => mUsed.Contains(global) || mCompilerUsed.Contains(global);
		public bool MayHaveOtherReferences(GlobalValue global) => !global.mLinkage.IsLocal || Contains(global);

		void Update(GlobalVariable list, HashSet<GlobalValue> values)
		{
			if (list == null)
				return;
			if (values.IsEmpty)
			{
				mModule.Erase(list);
				return;
			}
			let context = mModule.mContext;
			let sorted = scope List<GlobalValue>();
			for (let value in values)
				sorted.Add(value);
			sorted.Sort(scope (a, b) => String.Compare(a.Name.Ptr, a.Name.Length, b.Name.Ptr, b.Name.Length, false));
			let pointer = context.GetPointer(list.mValueType.ElementType.AddressSpace);
			let elements = scope List<Constant>();
			for (let value in sorted)
				elements.Add(ConstantExpr.PointerBitCastOrAddrSpaceCast(value, pointer));
			let type = context.GetArray(pointer, (uint64)elements.Count);
			let replacement = mModule.InsertGlobal(null, type, false, .Appending, context.GetAggregate(type, elements), "", list.mType.AddressSpace);
			replacement.TakeName(list);
			replacement.mSection = new .("llvm.metadata");
			mModule.Erase(list);
		}

		public void Update()
		{
			Update(mUsedList, mUsed);
			Update(mCompilerUsedList, mCompilerUsed);
		}
	}

	static bool IsModuleLocal(GlobalValue global) => !global.IsInterposable && (global.mDSOLocal || global.ImpliesDSOLocal);

	static bool HasUsesToReplace(GlobalIndirect alias, GlobalValue target, UsedLists used, out bool renamesTarget)
	{
		renamesTarget = false;
		if (alias.mLinkage.IsWeakForLinker)
			return false;
		let hasUses = alias.HasUses && (!alias.HasOneUse || !used.Contains(alias));
		if (!used.MayHaveOtherReferences(alias) || used.MayHaveOtherReferences(target))
			return hasUses;
		// A local function that is only known through the alias takes its place.
		renamesTarget = true;
		return true;
	}

	bool OptimizeAliases()
	{
		bool changed = false;
		let used = scope UsedLists(mModule);
		for (let alias in scope List<GlobalIndirect>(mModule.mAliases.GetEnumerator()))
		{
			if (!alias.HasName && !alias.mLinkage.IsLocal)
				alias.mLinkage = .Internal;
			if (DeleteIfDead(alias))
			{
				changed = true;
				continue;
			}
			if (!IsModuleLocal(alias))
				continue;
			let aliasee = alias.Target;
			let target = aliasee.StripPointerCasts() as GlobalValue;
			if ((target == null) || !IsModuleLocal(target))
				continue;
			target.RemoveDeadConstantUsers();
			if (!HasUsesToReplace(alias, target, used, let renamesTarget))
				continue;
			alias.ReplaceAllUsesWith(aliasee);
			changed = true;
			if (renamesTarget)
			{
				target.TakeName(alias);
				target.mLinkage = alias.mLinkage;
				target.mDSOLocal = alias.mDSOLocal;
				target.mVisibility = alias.mVisibility;
				target.mDLLStorage = alias.mDLLStorage;
				if (used.mUsed.Remove(alias))
					used.mUsed.Add(target);
				if (used.mCompilerUsed.Remove(alias))
					used.mCompilerUsed.Add(target);
			}
			else if (used.MayHaveOtherReferences(alias))
				continue;
			mModule.Erase(alias);
		}
		used.Update();
		return changed;
	}

	// Indirect functions

	/// The function that the resolver always returns, or null.
	static IRFunction GetStaticResolution(GlobalIndirect ifunc)
	{
		if (ifunc.IsInterposable)
			return null;
		let resolver = ifunc.Target.StripPointerCastsAndAliases() as IRFunction;
		if ((resolver == null) || resolver.IsInterposable || resolver.IsDeclaration || (resolver.mFirst != resolver.mLast))
			return null;
		for (let inst in resolver.mFirst.Instructions)
		{
			if (inst.MayHaveSideEffects)
				return null;
		}
		let end = resolver.mFirst.Terminator;
		return ((end.mOpcode == .Ret) && (end.NumOperands > 0)) ? end.GetOperand(0) as IRFunction : null;
	}

	/// Calls of versions chosen by target features only exist for targets that TargetTransformInfo rejects.
	bool OptimizeIFuncs()
	{
		bool changed = false;
		for (let ifunc in mModule.mIFuncs)
		{
			if (let resolver = ifunc.Target.StripPointerCastsAndAliases() as IRFunction)
				mAnalyses.Get<TargetTransformInfo>(resolver);
			let callee = GetStaticResolution(ifunc);
			if ((callee == null) || !ifunc.HasUses)
				continue;
			bool isAliased = false;
			for (let user in ifunc.Users)
				isAliased |= (user is GlobalIndirect) && !((GlobalIndirect)user).mIsIFunc;
			if (callee.IsDeclaration && isAliased)
				continue;
			ifunc.ReplaceAllUsesWith(callee);
			changed = true;
		}
		for (let ifunc in scope List<GlobalIndirect>(mModule.mIFuncs.GetEnumerator()))
			changed |= DeleteIfDead(ifunc);
		return changed;
	}

	public bool Run()
	{
		bool changed = false;
		while (true)
		{
			FindNeededComdats();
			bool isAgain = OptimizeFunctions();
			isAgain |= ModuleUtils.OptimizeGlobalCtors(mModule, scope (priority, func) =>
				{
					// Later constructors may depend on one that has to run.
					if (mFirstNotEvaluated.HasValue && (mFirstNotEvaluated.Value != priority))
						return false;
					let isEvaluated = EvaluateConstructor(func);
					if (!isEvaluated)
						mFirstNotEvaluated = priority;
					return isEvaluated;
				});
			isAgain |= OptimizeVariables();
			isAgain |= OptimizeAliases();
			isAgain |= OptimizeAtExit(.CxaAtexit);
			isAgain |= OptimizeAtExit(.Atexit);
			isAgain |= OptimizeIFuncs();
			if (!isAgain)
				return changed;
			changed = true;
		}
	}
}
