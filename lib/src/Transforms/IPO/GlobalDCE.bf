// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/GlobalDCE.cpp and parts of llvm/lib/Analysis/TypeMetadataUtils.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// globaldce: removes globals that nothing refers to from what has to stay.
class GlobalDCEPass : ModulePass
{
	bool mIsLTOPostLink;

	public this(bool isLTOPostLink)
	{
		mIsLTOPostLink = isLTOPostLink;
	}

	struct VTable : this(GlobalVariable mGlobal, uint64 mOffset), IHashable
	{
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mGlobal) * 31 + (int)mOffset;
	}

	class State
	{
		public HashSet<GlobalValue> mAlive = new .() ~ delete _;
		/// For each global those that it refers to.
		public Dictionary<GlobalValue, HashSet<GlobalValue>> mDependencies = new .() ~ DeleteDictionaryAndValues!(_);
		public Dictionary<Constant, HashSet<GlobalValue>> mConstantUsers = new .() ~ DeleteDictionaryAndValues!(_);
		public Dictionary<Comdat, List<GlobalValue>> mComdatMembers = new .() ~ DeleteDictionaryAndValues!(_);
		public Dictionary<Metadata, HashSet<VTable>> mTypeIds = new .() ~ DeleteDictionaryAndValues!(_);
		/// Variables of which it is known what functions in them can be called.
		public HashSet<GlobalValue> mSafeVTables = new .() ~ delete _;

		public void AddDependency(GlobalValue from, GlobalValue to)
		{
			if (mDependencies.TryAdd(from, ?, var set))
				*set = new .();
			(*set).Add(to);
		}

		public void AddComdatMember(Comdat comdat, GlobalValue global)
		{
			if (comdat == null)
				return;
			if (mComdatMembers.TryAdd(comdat, ?, var list))
				*list = new .();
			(*list).Add(global);
		}

		/// Collects the globals and functions that a value is used in.
		void CollectUsers(Value value, HashSet<GlobalValue> users)
		{
			if (let inst = value as Instruction)
				users.Add(inst.Func);
			else if (let global = value as GlobalValue)
				users.Add(global);
			else if (let constant = value as Constant)
			{
				if (!mConstantUsers.TryGetValue(constant, var known))
				{
					known = new .();
					mConstantUsers[constant] = known;
					for (let use in constant.Uses)
						CollectUsers(use.mUser, known);
				}
				for (let user in known)
					users.Add(user);
			}
		}

		public void UpdateDependencies(GlobalValue global)
		{
			let users = scope HashSet<GlobalValue>();
			for (let use in global.Uses)
				CollectUsers(use.mUser, users);
			users.Remove(global);
			for (let user in users)
			{
				// The virtual calls are known, and more precise than this.
				if ((global is IRFunction) && mSafeVTables.Contains(user))
					continue;
				AddDependency(user, global);
			}
		}

		public void MarkLive(GlobalValue global, List<GlobalValue> updates = null)
		{
			if (!mAlive.Add(global))
				return;
			updates?.Add(global);
			let comdat = global.ObjectComdat;
			if ((comdat != null) && mComdatMembers.TryGetValue(comdat, let members))
			{
				for (let member in members)
					MarkLive(member, updates);
			}
		}
	}

	static bool IsEmpty(IRFunction func)
	{
		if (func.IsDeclaration)
			return false;
		for (let inst in func.mFirst.Instructions)
		{
			if (inst.IsDebugOrPseudoInst)
				continue;
			return (inst.mOpcode == .Ret) && (inst.NumOperands == 0);
		}
		return false;
	}

	/// The pointer at a place in a constant, or null. Also looks into differences of addresses.
	static Constant GetPointerAtOffset(Constant start, uint64 startOffset, DataLayout layout, Constant topLevel)
	{
		var value = start;
		var offset = startOffset;
		while (true)
		{
			let wrapper = value as GlobalWrapper;
			if ((wrapper != null) && (wrapper.mKind == .DSOLocalEquivalent))
				value = (Constant)((User)wrapper).GetOperand(0);
			if (value.mType.IsPointer)
				return (offset == 0) ? value : null;
			if (value is ConstantAggregate)
			{
				if (value.mType.IsStruct)
				{
					let structLayout = layout.GetStructLayout(value.mType);
					if (offset >= structLayout.mSize)
						return null;
					let field = structLayout.FieldContaining(offset);
					offset -= structLayout.mOffsets[field];
					value = value.GetOperand(field);
					continue;
				}
				if (value.mType.IsArray)
				{
					let size = layout.AllocSize(value.mType.ElementType);
					let index = (int)(offset / size);
					if (index >= value.NumOperands)
						return null;
					offset %= size;
					value = value.GetOperand(index);
					continue;
				}
				return null;
			}
			if ((value is ConstantInt) && (offset == 0) && value.IsNullValue)
				return value;
			let expr = value as ConstantExpr;
			if (expr == null)
				return null;
			switch (expr.mOpcode)
			{
			case .Trunc, .PtrToInt:
				value = ((Constant)expr).GetOperand(0);
			case .Sub:
				var other = GetPointerAtOffset(((Constant)expr).GetOperand(1), 0, layout, null);
				if (other == null)
					return null;
				if ((other is ConstantExpr) && (((ConstantExpr)other).mOpcode == .GetElementPtr))
					other = other.GetOperand(0);
				if (other != topLevel)
					return null;
				value = ((Constant)expr).GetOperand(0);
			default:
				return null;
			}
		}
	}

	void ScanVTables(Module module, State state)
	{
		for (let global in module.mGlobals)
		{
			if (global.IsDeclaration || (global.mMetadata == null))
				continue;
			bool hasTypes = false;
			let typeKind = module.mContext.GetMDKind("type");
			for (let attachment in global.mMetadata)
			{
				if (attachment.mKind != typeKind)
					continue;
				hasTypes = true;
				let offset = ((ConstantInt)((ValueAsMetadata)attachment.mNode.mOperands[0]).Value).ZExtValue;
				if (state.mTypeIds.TryAdd(attachment.mNode.mOperands[1], ?, var set))
					*set = new .();
				(*set).Add(.(global, offset));
			}
			if (!hasTypes)
				continue;
			let visibility = global.GetMetadata(module.mContext.GetMDKind("vcall_visibility"));
			let level = (visibility == null) ? 0 : ((ConstantInt)((ValueAsMetadata)visibility.mOperands[0]).Value).ZExtValue;
			if ((level == 2) || (mIsLTOPostLink && (level == 1)))
				state.mSafeVTables.Add(global);
		}
	}

	static void ScanVTableLoad(IRFunction caller, Metadata typeId, uint64 callOffset, State state)
	{
		if (!state.mTypeIds.TryGetValue(typeId, let tables))
			return;
		for (let table in tables)
		{
			let pointer = GetPointerAtOffset(table.mGlobal.Initializer, table.mOffset + callOffset, caller.mModule.mDataLayout, table.mGlobal);
			let callee = pointer?.StripPointerCasts() as IRFunction;
			if (callee == null)
				state.mSafeVTables.Remove(table.mGlobal);
			else
				state.AddDependency(caller, callee);
		}
	}

	static void ScanTypeCheckedLoads(IRFunction func, State state)
	{
		if (func == null)
			return;
		for (let use in func.Uses)
		{
			let call = InstCast.AsCallInst(use.mUser);
			if (call == null)
				continue;
			let typeId = ((MetadataAsValue)call.GetOperand(2)).mMetadata;
			if (let offset = call.GetOperand(1) as ConstantInt)
				ScanVTableLoad(call.Func, typeId, offset.ZExtValue, state);
			else if (state.mTypeIds.TryGetValue(typeId, let tables))
			{
				for (let table in tables)
					state.mSafeVTables.Remove(table.mGlobal);
			}
		}
	}

	void AddVirtualFunctionDependencies(Module module, State state)
	{
		let flag = module.GetModuleFlag("Virtual Function Elim") as ConstantInt;
		if ((flag == null) || flag.IsNullValue)
			return;
		ScanVTables(module, state);
		if (state.mSafeVTables.IsEmpty)
			return;
		ScanTypeCheckedLoads(module.GetFunction("llvm.type.checked.load"), state);
		ScanTypeCheckedLoads(module.GetFunction("llvm.type.checked.load.relative"), state);
	}

	/// Differences of addresses in relative tables become 0, instead of keeping the other address.
	static void ReplaceRelativeUsersWithZero(Constant constant)
	{
		for (let user in constant.Users)
		{
			let wrapper = user as GlobalWrapper;
			if ((wrapper != null) && (wrapper.mKind == .DSOLocalEquivalent))
			{
				ReplaceRelativeUsersWithZero(wrapper);
				continue;
			}
			let pointer = user as ConstantExpr;
			if ((pointer == null) || (pointer.mOpcode != .PtrToInt))
				continue;
			for (let pointerUser in pointer.Users)
			{
				let difference = pointerUser as ConstantExpr;
				if ((difference == null) || (difference.mOpcode != .Sub))
					break;
				difference.ReplaceNonMetadataUsesWith(Constant.NullValue(difference.mType));
			}
		}
	}

	static void DropOperands(GlobalValue global)
	{
		if ((global is GlobalVariable) && ((GlobalVariable)global).HasInitializer)
		{
			let initializer = ((GlobalVariable)global).Initializer;
			((GlobalVariable)global).DropInitializer();
			if (Constant.IsSafeToDestroy(initializer))
				initializer.Destroy();
		}
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		bool changed = ModuleUtils.OptimizeGlobalCtors(module, scope (priority, func) => IsEmpty(func));
		let state = scope State();
		for (let func in module.mFunctions)
			state.AddComdatMember(func.mComdat, func);
		for (let global in module.mGlobals)
			state.AddComdatMember(global.mComdat, global);
		for (let alias in module.mAliases)
			state.AddComdatMember(alias.ObjectComdat, alias);
		AddVirtualFunctionDependencies(module, state);

		let globals = module.GetGlobalValues(.. scope .());
		for (let global in globals)
		{
			global.RemoveDeadConstantUsers();
			if (!global.IsDeclaration && !global.mLinkage.IsDiscardableIfUnused)
				state.MarkLive(global);
			state.UpdateDependencies(global);
		}
		let work = scope List<GlobalValue>();
		for (let global in state.mAlive)
			work.Add(global);
		while (!work.IsEmpty)
		{
			if (state.mDependencies.TryGetValue(work.PopBack(), let needed))
			{
				for (let global in needed)
					state.MarkLive(global, work);
			}
		}

		// The contents of what is dead go first, then nothing refers to it.
		let dead = scope List<GlobalValue>();
		for (let global in globals)
		{
			if (state.mAlive.Contains(global))
				continue;
			dead.Add(global);
			if (let func = global as IRFunction)
			{
				analyses.Clear(func);
				if (!func.IsDeclaration)
					func.DeleteBody();
			}
			else if (global is GlobalVariable)
				DropOperands(global);
			else
				global.DropAllReferences();
		}
		for (let global in dead)
		{
			if ((global is IRFunction) && global.HasUses)
			{
				ReplaceRelativeUsersWithZero(global);
				global.ReplaceNonMetadataUsesWith(Constant.NullValue(global.mType));
			}
			global.RemoveDeadConstantUsers();
			module.Erase(global);
			changed = true;
		}
		return changed ? .None() : .All();
	}
}
