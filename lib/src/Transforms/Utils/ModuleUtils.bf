// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/{ModuleUtils,CtorUtils}.cpp, getKCFITypeID in llvm/lib/Support/Hash.cpp,
// collectUsedGlobalVariables in llvm/lib/IR/Module.cpp and Function::createWithDefaultAttr in llvm/lib/IR/Function.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

/// The lists of constructors and of globals that have to stay.
static class ModuleUtils
{
	/// Elements of an array constant that is not simply zero.
	static ConstantAggregate GetArray(GlobalVariable global)
	{
		let array = global?.Initializer as ConstantAggregate;
		return ((array != null) && array.mType.IsArray) ? array : null;
	}

	/// Appends what llvm.used, or llvm.compiler.used, lists.
	public static GlobalVariable CollectUsed(Module module, List<GlobalValue> used, bool compilerUsed)
	{
		let global = module.GetGlobalVariable(compilerUsed ? "llvm.compiler.used" : "llvm.used");
		if (let array = GetArray(global))
		{
			for (let element in ((User)array).Operands)
			{
				if (let value = element.StripPointerCasts() as GlobalValue)
					used.Add(value);
			}
		}
		return global;
	}

	static void AppendToUsed(Module module, StringView name, Span<GlobalValue> values)
	{
		let global = module.GetGlobalVariable(name);
		let items = scope SetVector<Constant>();
		if (let array = GetArray(global))
		{
			for (let element in ((User)array).Operands)
				items.Add((Constant)element);
		}
		if (global != null)
			module.Erase(global);
		let pointer = module.mContext.GetPointer();
		for (let value in values)
			items.Add(ConstantExpr.PointerBitCastOrAddrSpaceCast(value, pointer));
		if (items.IsEmpty)
			return;
		let type = module.mContext.GetArray(pointer, (uint64)items.Count);
		let list = module.AddGlobal(name, type, false, .Appending, module.mContext.GetAggregate(type, items.mItems));
		list.mSection = new .("llvm.metadata");
	}

	public static void AppendToUsed(Module module, params Span<GlobalValue> values) => AppendToUsed(module, "llvm.used", values);
	public static void AppendToCompilerUsed(Module module, params Span<GlobalValue> values) => AppendToUsed(module, "llvm.compiler.used", values);

	public static void AppendToGlobalCtors(Module module, IRFunction func, uint32 priority)
	{
		let context = module.mContext;
		let elements = scope List<Constant>();
		var type = context.GetStruct(scope IRType[](context.Int32Type, func.mType, context.GetPointer()));
		let global = module.GetGlobalVariable("llvm.global_ctors");
		if (global != null)
		{
			type = global.mValueType.ElementType;
			if (let array = GetArray(global))
			{
				for (let element in ((User)array).Operands)
					elements.Add((Constant)element);
			}
			module.Erase(global);
		}
		let values = Constant[?](context.GetInt(context.Int32Type, priority), func, Constant.NullValue(context.GetPointer()));
		elements.Add(context.GetAggregate(type, Span<Constant>(&values, (int)type.mContained.Count)));
		let list = context.GetArray(type, (uint64)elements.Count);
		module.AddGlobal("llvm.global_ctors", list, false, .Appending, context.GetAggregate(list, elements));
	}

	/// A function that the compiler makes up, with the attributes that the flags of the module ask for
	public static IRFunction CreateWithDefaultAttributes(Module module, StringView name, IRType type, Linkage linkage)
	{
		uint64 GetFlag(StringView flag) => (module.GetModuleFlag(flag) as ConstantInt)?.ZExtValue ?? 0;

		let func = module.AddFunction(name, type, linkage);
		if (GetFlag("uwtable") != 0)
			func.AddFnAttr(.UWTable, GetFlag("uwtable"));
		let pointers = StringView[?]("", "non-leaf", "all", "reserved", "non-leaf-no-reserve");
		let pointer = GetFlag("frame-pointer");
		if ((pointer > 0) && (pointer < (uint64)pointers.Count))
			func.AddFnAttr("frame-pointer", pointers[(int)pointer]);
		if (module.GetModuleFlagMetadata("function_return_thunk_extern") != null)
			func.AddFnAttr(.FnRetThunkExtern);
		let signsAll = GetFlag("sign-return-address-all") != 0;
		if (signsAll || (GetFlag("sign-return-address") != 0))
		{
			func.AddFnAttr("sign-return-address", signsAll ? "all" : "non-leaf");
			func.AddFnAttr("sign-return-address-key", (GetFlag("sign-return-address-with-bkey") != 0) ? "b_key" : "a_key");
		}
		for (let flag in StringView[?]("branch-target-enforcement", "branch-protection-pauth-lr", "guarded-control-stack"))
		{
			if (GetFlag(flag) != 0)
				func.AddFnAttr(flag, "");
		}
		return func;
	}

	/// The type with which indirect calls check their target, if the module has such checks
	public static void SetKCFIType(Module module, IRFunction func, StringView mangledType)
	{
		if (module.GetModuleFlagMetadata("kcfi") == null)
			return;
		let text = scope String(mangledType);
		if (module.GetModuleFlagMetadata("cfi-normalize-integers") != null)
			text.Append(".normalized");
		var hash = (uint32)XXHash.XXH64(text);
		if ((module.GetModuleFlagMetadata("kcfi-hash") as MDString)?.mString == "FNV-1a")
		{
			hash = 2166136261;
			for (let char in text.RawChars)
				hash = (hash ^ (uint32)char) &* 16777619;
		}
		let context = module.mContext;
		func.SetMetadata((.)MDKind.KCFIType, context.GetTuple(context.GetValueMetadata(context.GetInt(context.Int32Type, hash))));
		if (let offset = module.GetModuleFlag("kcfi-offset") as ConstantInt)
		{
			if (offset.ZExtValue != 0)
				func.AddFnAttr("patchable-function-prefix", offset.ZExtValue.ToString(.. scope .()));
		}
	}

	/// Constructors without arguments, or null when the list is missing or not understood.
	static GlobalVariable FindGlobalCtors(Module module)
	{
		let global = module.GetGlobalVariable("llvm.global_ctors");
		if ((global == null) || !global.HasUniqueInitializer)
			return null;
		let array = GetArray(global);
		if (array == null)
			return null;
		for (let element in ((User)array).Operands)
		{
			if (element is ConstantAggregateZero)
				continue;
			let target = ((User)element).GetOperand(1);
			if (target is ConstantPointerNull)
				continue;
			let func = target as IRFunction;
			if ((func == null) || !func.mArgs.IsEmpty)
				return null;
		}
		return global;
	}

	/// Asks about each constructor, in order of priority, whether it can go. Returns whether anything changed.
	public static bool OptimizeGlobalCtors(Module module, delegate bool(uint32 priority, IRFunction func) shouldRemove)
	{
		let global = FindGlobalCtors(module);
		if (global == null)
			return false;
		let array = GetArray(global);
		let count = array.NumOperands;
		let elements = scope List<Constant>();
		let priorities = scope List<uint32>();
		let funcs = scope List<IRFunction>();
		let order = scope List<int>();
		for (int i < count)
		{
			let element = (Constant)((User)array).GetOperand(i);
			elements.Add(element);
			priorities.Add((uint32)((element.GetAggregateElement(0) as ConstantInt)?.ZExtValue ?? 0));
			funcs.Add(element.GetAggregateElement(1) as IRFunction);
			order.Add(i);
		}
		Algorithms.StableSort(order, scope (a, b) => priorities[a] < priorities[b]);
		let removed = scope HashSet<int>();
		for (let index in order)
		{
			if ((funcs[index] != null) && shouldRemove(priorities[index], funcs[index]))
				removed.Add(index);
		}
		if (removed.IsEmpty)
			return false;
		let kept = scope List<Constant>();
		for (int i < count)
		{
			if (!removed.Contains(i))
				kept.Add(elements[i]);
		}
		let type = module.mContext.GetArray(global.mValueType.ElementType, (uint64)kept.Count);
		let list = module.InsertGlobal(global, type, global.mIsConstant, global.mLinkage, module.mContext.GetAggregate(type, kept), "", global.mType.AddressSpace);
		list.mThreadLocal = global.mThreadLocal;
		list.TakeName(global);
		if (global.HasUses)
			global.ReplaceAllUsesWith(list);
		module.Erase(global);
		return true;
	}

	/// Leaves only functions that have no comdat, or of which the whole comdat is dead.
	public static void FilterDeadComdatFunctions(List<IRFunction> funcs)
	{
		if (funcs.IsEmpty)
			return;
		let maybeDead = scope HashSet<GlobalObject>();
		let comdats = scope HashSet<Comdat>();
		for (let func in funcs)
		{
			maybeDead.Add(func);
			if (func.mComdat != null)
				comdats.Add(func.mComdat);
		}
		let live = scope HashSet<Comdat>();
		let module = funcs[0].mModule;
		for (let comdat in comdats)
		{
			for (let user in module.GetComdatUsers(comdat, .. scope .()))
			{
				if (!maybeDead.Contains(user))
				{
					live.Add(comdat);
					break;
				}
			}
		}
		funcs.RemoveAll(scope (func) => (func.mComdat != null) && live.Contains(func.mComdat));
	}
}
