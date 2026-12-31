// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/DeadArgumentElimination.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// deadargelim: removes arguments and results that nobody uses from functions of which all calls are known.
class DeadArgumentEliminationPass : ModulePass
{
	/// An argument, or a result or a field of it.
	struct Item : this(IRFunction mFunc, int32 mIndex, bool mIsArg), IHashable
	{
		public int GetHashCode() => ((int)Internal.UnsafeCastToPtr(mFunc) >> 3) * 31 + mIndex * 2 + (mIsArg ? 1 : 0);
	}

	/// Items that become live with the key.
	Dictionary<Item, List<Item>> mUses = new .() ~ DeleteDictionaryAndValues!(_);
	HashSet<Item> mLive = new .() ~ delete _;
	/// Functions that must stay as they are.
	HashSet<IRFunction> mFrozen = new .() ~ delete _;
	AnalysisManager mAnalyses;

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		mAnalyses = analyses;
		bool changed = false;
		for (let func in scope List<IRFunction>(module.mFunctions.GetEnumerator()))
		{
			if (func.IsVarArg)
				changed |= DeleteDeadVarargs(func);
		}
		// Everything is dead until proven otherwise, so that arguments only passed on in recursion are found.
		for (let func in module.mFunctions)
			Survey(func);
		for (let func in scope List<IRFunction>(module.mFunctions.GetEnumerator()))
			changed |= RemoveDead(func);
		for (let func in module.mFunctions)
			changed |= RemoveFromCallers(func);
		return changed ? .None() : .All();
	}

	/// A call of another function in place of one, with the attributes of the arguments given.
	public static CallBase ReplaceCall(CallBase call, IRFunction func, Span<Value> args, AttributeSet fnAttrs, AttributeSet retAttrs, Span<AttributeSet> argAttrs)
	{
		let result = call.CreateLike(func.FunctionType, func, args);
		result.CopyBundles(call);
		result.mAttributes.mFn = fnAttrs;
		result.mAttributes.mRet = retAttrs;
		for (int i < argAttrs.Length)
			result.mAttributes.SetParam(i, argAttrs[i]);
		result.SetMetadata((.)MDKind.Prof, call.GetMetadata((.)MDKind.Prof));
		result.DebugLoc = call.DebugLoc;
		// An invoke ends the block now.
		call.mParent.Insert(result, (call.mOpcode == .Invoke) ? null : call);
		call.DropAllReferences();
		return result;
	}

	/// The uses that are left are statements about the function.
	void Finish(IRFunction func, IRFunction replacement)
	{
		func.ReplaceAllUsesWith(replacement);
		replacement.RemoveDeadConstantUsers();
		mAnalyses.Clear(func);
		func.mModule.Erase(func);
	}

	/// Without llvm.va_start nothing reads the variable arguments.
	bool DeleteDeadVarargs(IRFunction func)
	{
		if (func.IsDeclaration || !func.mLinkage.IsLocal || func.HasAddressTaken || func.HasFnAttribute(.Naked))
			return false;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call != null) && (call.mOpcode == .Call) && (call.IsMustTailCall || (call.IntrinsicID == .VaStart)))
					return false;
			}
		}
		let old = func.FunctionType;
		let count = old.NumParams;
		let types = scope List<IRType>();
		for (int i < count)
			types.Add(old.GetParam(i));
		let replacement = func.CreateReplacement(func.Context.GetFunction(old.ReturnType, types), null);
		let calls = scope List<CallBase>();
		for (let user in func.Users)
		{
			if (let call = user as CallBase)
				calls.Add(call);
		}
		for (let call in calls)
		{
			let args = scope List<Value>();
			let attrs = scope List<AttributeSet>();
			for (int i < count)
			{
				args.Add(call.GetOperand(i));
				attrs.Add(call.mAttributes.GetParam(i));
			}
			let result = ReplaceCall(call, replacement, args, call.mAttributes.mFn, call.mAttributes.mRet, attrs);
			if (call.HasUses)
				call.ReplaceAllUsesWith(result);
			result.TakeName(call);
			call.EraseFromParent();
		}
		func.MoveBodyTo(replacement);
		for (int i < func.mArgs.Count)
			func.ReplaceArgument(i, replacement, i);
		Finish(func, replacement);
		return true;
	}

	/// Passes poison for arguments that the function does not use.
	bool RemoveFromCallers(IRFunction func)
	{
		// Another definition may use them.
		if (!func.HasExactDefinition)
			return false;
		if (func.mLinkage.IsLocal && !mFrozen.Contains(func) && !func.IsVarArg)
			return false;
		if (func.HasFnAttribute(.Naked) || !func.HasUses)
			return false;
		let context = func.Context;
		let unused = scope List<int>();
		bool changed = false;
		for (let argument in func.mArgs)
		{
			let index = argument.mIndex;
			let attributes = func.mAttributes;
			if (attributes.HasParam(index, .SwiftError) || argument.HasUses || attributes.HasParam(index, .ByVal) || attributes.HasParam(index, .InAlloca)
				|| attributes.HasParam(index, .Preallocated))
				continue;
			if (argument.mHasMetadata)
			{
				argument.ReplaceAllUsesWith(context.GetPoison(argument.mType));
				changed = true;
			}
			unused.Add(index);
			attributes.RemoveParam(context, index, .NoUndef, .Dereferenceable, .DereferenceableOrNull);
		}
		if (unused.IsEmpty)
			return false;
		for (let use in func.Uses)
		{
			let call = use.mUser as CallBase;
			if ((call == null) || !call.IsCallee(use) || (call.mFunctionType != func.FunctionType))
				continue;
			for (let index in unused)
			{
				call.SetOperand(index, context.GetPoison(call.GetOperand(index).mType));
				call.mAttributes.RemoveParam(context, index, .NoUndef, .Dereferenceable, .DereferenceableOrNull);
				changed = true;
			}
		}
		return changed;
	}

	static int NumResults(IRFunction func)
	{
		let type = func.ReturnType;
		return type.IsVoid ? 0 : type.IsStruct ? type.mContained.Count : type.IsArray ? (int)type.NumElements : 1;
	}

	static IRType GetResultType(IRFunction func, int index)
	{
		let type = func.ReturnType;
		return type.IsStruct ? type.mContained[index] : type.IsArray ? type.ElementType : type;
	}

	// ---- What is live

	bool IsLive(Item item) => mFrozen.Contains(item.mFunc) || mLive.Contains(item);

	/// The item is live if it was found to be. Otherwise it depends on this one, which is noted.
	bool Depend(Item item, List<Item> maybeLive)
	{
		if (IsLive(item))
			return true;
		maybeLive.Add(item);
		return false;
	}

	/// Whether the use makes a value live. Else adds what it depends on. The field is that of an aggregate the value was put in, or -1.
	bool SurveyUse(Use* use, List<Item> maybeLive, int field = -1)
	{
		let inst = use.mUser as Instruction;
		if (inst == null)
			return true;
		switch (inst.mOpcode)
		{
		case .Ret:
			let func = inst.Func;
			if (field >= 0)
				return Depend(.(func, (.)field, false), maybeLive);
			bool isLive = false;
			for (int i < NumResults(func))
				isLive |= Depend(.(func, (.)i, false), maybeLive);
			return isLive;
		case .InsertValue:
			var inner = field;
			let insert = (ValueIndexInst)inst;
			if ((use.OperandIndex != 0) && !insert.mIndices.IsEmpty)
				inner = insert.mIndices[0];
			for (let other in inst.Uses)
			{
				if (SurveyUse(other, maybeLive, inner))
					return true;
			}
			return false;
		case .Call, .Invoke, .CallBr:
			let call = (CallBase)inst;
			let func = call.CalledFunction;
			let index = use.OperandIndex;
			// Bundle operands and variable arguments are live.
			if ((func == null) || (index >= call.mNumArgs) || (index >= func.FunctionType.NumParams))
				return true;
			return Depend(.(func, (.)index, true), maybeLive);
		default: return true;
		}
	}

	bool SurveyUses(Value value, List<Item> maybeLive)
	{
		for (let use in value.Uses)
		{
			if (SurveyUse(use, maybeLive))
				return true;
		}
		return false;
	}

	void Survey(IRFunction func)
	{
		let attributes = func.mAttributes;
		if (attributes.HasAnyParam(.InAlloca, ?) || attributes.HasAnyParam(.Preallocated, ?) || func.HasFnAttribute(.Naked))
		{
			Freeze(func);
			return;
		}
		for (let block in func.Blocks)
		{
			if (block.TerminatingMustTailCall != null)
			{
				Freeze(func);
				return;
			}
		}
		if (!func.mLinkage.IsLocal)
		{
			Freeze(func);
			return;
		}
		let count = NumResults(func);
		let isLive = scope bool[count];
		let depends = scope List<List<Item>>();
		defer { ClearAndDeleteItems!(depends); }
		for (int i < count)
			depends.Add(new .());
		int numLive = 0;
		for (let use in func.Uses)
		{
			let call = use.mUser as CallBase;
			if ((call == null) || !call.IsCallee(use) || (call.mFunctionType != func.FunctionType) || call.IsMustTailCall)
			{
				Freeze(func);
				return;
			}
			if (numLive == count)
				continue;
			for (let resultUse in call.Uses)
			{
				if (let extract = resultUse.mUser as ValueIndexInst)
				{
					if (extract.mOpcode == .ExtractValue)
					{
						let index = extract.mIndices[0];
						if (!isLive[index] && SurveyUses(extract, depends[index]))
						{
							isLive[index] = true;
							numLive++;
						}
						continue;
					}
				}
				// The whole is used in some way.
				let whole = scope List<Item>();
				if (SurveyUse(resultUse, whole))
				{
					numLive = count;
					for (var item in ref isLive)
						item = true;
					break;
				}
				for (int i < count)
				{
					if (!isLive[i])
						depends[i].AddRange(whole);
				}
			}
		}
		for (int i < count)
			Mark(.(func, (.)i, false), isLive[i], depends[i]);
		for (let argument in func.mArgs)
		{
			let maybeLive = scope List<Item>();
			// How the rest of the arguments is passed may depend on these.
			let live = func.IsVarArg || SurveyUses(argument, maybeLive);
			Mark(.(func, (.)argument.mIndex, true), live, maybeLive);
		}
	}

	void Mark(Item item, bool isLive, List<Item> depends)
	{
		if (isLive)
		{
			MarkLive(item);
			return;
		}
		for (let other in depends)
		{
			if (IsLive(other))
			{
				MarkLive(item);
				break;
			}
			if (mUses.TryAdd(other, ?, var list))
				*list = new .();
			(*list).Add(item);
		}
	}

	void Freeze(IRFunction func)
	{
		mFrozen.Add(func);
		for (int i < func.mArgs.Count)
			Propagate(.(func, (.)i, true));
		for (int i < NumResults(func))
			Propagate(.(func, (.)i, false));
	}

	void MarkLive(Item item)
	{
		if (IsLive(item))
			return;
		mLive.Add(item);
		Propagate(item);
	}

	/// What depends on the item is live as well.
	void Propagate(Item item)
	{
		let work = scope List<Item>();
		work.Add(item);
		while (!work.IsEmpty)
		{
			if (!(mUses.GetAndRemove(work.PopBack()) case .Ok(let entry)))
				continue;
			for (let dependent in entry.value)
			{
				if (IsLive(dependent))
					continue;
				mLive.Add(dependent);
				work.Add(dependent);
			}
			delete entry.value;
		}
	}

	// ---- Changing the function

	bool RemoveDead(IRFunction func)
	{
		if (mFrozen.Contains(func))
			return false;
		let context = func.Context;
		let old = func.FunctionType;
		let attributes = func.mAttributes;
		let types = scope List<IRType>();
		let isAlive = scope List<bool>();
		let list = scope AttributeList();
		bool hasLiveReturned = false;
		for (int i < func.mArgs.Count)
		{
			let alive = mLive.Remove(.(func, (.)i, true));
			isAlive.Add(alive);
			if (!alive)
				continue;
			list.SetParam(types.Count, attributes.GetParam(i));
			types.Add(func.mArgs[i].mType);
			hasLiveReturned |= attributes.HasParam(i, .Returned);
		}

		let oldResult = old.ReturnType;
		var result = oldResult;
		let count = NumResults(func);
		// The new place of a field, or -1.
		let places = scope List<int>();
		let resultTypes = scope List<IRType>();
		for (int i < count)
			places.Add(-1);
		if (!oldResult.IsVoid && !hasLiveReturned)
		{
			for (int i < count)
			{
				if (!mLive.Remove(.(func, (.)i, false)))
					continue;
				places[i] = resultTypes.Count;
				resultTypes.Add(GetResultType(func, i));
			}
			if (resultTypes.Count > 1)
				result = oldResult.IsStruct ? context.GetStruct(resultTypes, oldResult.mPacked) : context.GetArray(resultTypes[0], (.)resultTypes.Count);
			else
				result = resultTypes.IsEmpty ? context.VoidType : resultTypes[0];
		}
		list.mRet = result.IsVoid ? Verifier.WithoutTypeIncompatible(attributes.mRet, result, true, context) : attributes.mRet;
		// It could refer to an argument that is gone.
		list.mFn = AttributeSet.Without(context, attributes.mFn, .AllocSize);
		let type = context.GetFunction(result, types, old.mVarArg);
		if (type == old)
			return false;

		let replacement = func.CreateReplacement(type, list);
		while (func.mUseList != null)
		{
			let call = (CallBase)func.mUseList.mUser;
			let args = scope List<Value>();
			let argAttrs = scope List<AttributeSet>();
			for (int i < call.mNumArgs)
			{
				let isFixed = i < old.NumParams;
				if (isFixed && !isAlive[i])
					continue;
				args.Add(call.GetOperand(i));
				var set = call.mAttributes.GetParam(i);
				if (isFixed && (result != oldResult))
					set = AttributeSet.Without(context, set, .Returned);
				argAttrs.Add(set);
			}
			let newCall = ReplaceCall(call, replacement, args, AttributeSet.Without(context, call.mAttributes.mFn, .AllocSize),
				Verifier.WithoutTypeIncompatible(call.mAttributes.mRet, result, true, context), argAttrs);
			if (call.HasUses || call.mHasMetadata)
				ReplaceResult(call, newCall, places, resultTypes.Count);
			call.EraseFromParent();
		}
		func.MoveBodyTo(replacement);
		int index = 0;
		for (int i < func.mArgs.Count)
		{
			let argument = func.mArgs[i];
			if (isAlive[i])
				func.ReplaceArgument(i, replacement, index++);
			else
			{
				replacement.mSymbols.SetName(argument, "");
				argument.ReplaceAllUsesWith(context.GetPoison(argument.mType));
			}
		}
		if (result != oldResult)
		{
			for (let block in replacement.Blocks)
			{
				if (block.Terminator.mOpcode == .Ret)
					ReplaceReturn(block.Terminator, result, places, resultTypes.Count);
			}
		}
		DebugInfo.MarkNoCall(replacement.Subprogram);
		mAnalyses.Clear(func);
		func.mModule.Erase(func);
		return true;
	}

	/// Makes the old result from the new one.
	static void ReplaceResult(CallBase call, CallBase newCall, List<int> places, int count)
	{
		let context = call.Context;
		if (newCall.mType == call.mType)
		{
			call.ReplaceAllUsesWith(newCall);
			newCall.TakeName(call);
			return;
		}
		if (newCall.mType.IsVoid)
		{
			call.ReplaceAllUsesWith(context.GetPoison(call.mType));
			return;
		}
		// An aggregate is put together again, with holes.
		Instruction before = call;
		if (call.mOpcode == .Invoke)
		{
			// Upstream still has the old terminator here, so the edge looks critical in any case.
			before = CriticalEdges.SplitKnown(newCall, 0, .(null, null)).FirstInsertionPoint;
		}
		Value value = context.GetPoison(call.mType);
		for (int i < places.Count)
		{
			if (places[i] < 0)
				continue;
			Value part = newCall;
			if (count > 1)
				part = Insert(ValueIndexInst.CreateExtract(newCall, (.)places[i], "newret"), before);
			value = Insert(ValueIndexInst.CreateInsert(value, part, (.)i, "oldret"), before);
		}
		call.ReplaceAllUsesWith(value);
		newCall.TakeName(call);
	}

	static Instruction Insert(Instruction inst, Instruction before)
	{
		inst.DebugLoc = before.DebugLoc;
		before.mParent.Insert(inst, before);
		return inst;
	}

	static void ReplaceReturn(Instruction ret, IRType type, List<int> places, int count)
	{
		let context = ret.Context;
		Value value = null;
		if (!type.IsVoid)
		{
			let whole = ret.GetOperand(0);
			value = context.GetPoison(type);
			for (int i < places.Count)
			{
				if (places[i] < 0)
					continue;
				let part = Insert(ValueIndexInst.CreateExtract(whole, (.)i, "oldret"), ret);
				value = (count > 1) ? Insert(ValueIndexInst.CreateInsert(value, part, (.)places[i], "newret"), ret) : part;
			}
		}
		let newRet = new Instruction(.Ret, context.VoidType);
		if (value != null)
			newRet.AddOperand(value);
		Insert(newRet, ret);
		ret.EraseFromParent();
	}
}
