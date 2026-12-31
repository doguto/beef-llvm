// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/{ModuleUtils,CtorUtils}.cpp and collectUsedGlobalVariables in llvm/lib/IR/Module.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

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
