// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/GlobalsModRef.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Analysis;

/// Knows which functions access private global variables whose address does not get around. It stays valid while passes change functions,
/// as they only remove accesses.
class GlobalsAA : AliasAnalysis, IValueWatcher
{
	class FunctionInfo
	{
		public ModRefInfo mAccess = .NoModRef;
		public bool mMayReadAnyGlobal;
		public Dictionary<GlobalValue, ModRefInfo> mGlobals = new .() ~ delete _;

		public ModRefInfo GetAccess(GlobalValue global)
		{
			ModRefInfo access = mMayReadAnyGlobal ? .Ref : .NoModRef;
			if (mGlobals.TryGetValue(global, let known))
				access |= known;
			return access;
		}

		public void AddAccess(GlobalValue global, ModRefInfo access)
		{
			mGlobals.TryAdd(global, .NoModRef);
			mGlobals[global] |= access;
		}

		public void Add(FunctionInfo other)
		{
			mAccess |= other.mAccess;
			mMayReadAnyGlobal |= other.mMayReadAnyGlobal;
			// It may be the same one.
			for (let (global, access) in scope Dictionary<GlobalValue, ModRefInfo>(other.mGlobals.GetEnumerator()))
				AddAccess(global, access);
		}
	}

	const int cMaxDepth = 4;

	Module mModule;
	HashSet<GlobalValue> mNotAddressTaken = new .() ~ delete _;
	/// Variables that hold nothing but pointers to allocations that only they know
	HashSet<GlobalValue> mIndirect = new .() ~ delete _;
	Dictionary<Value, GlobalValue> mAllocations = new .() ~ delete _;
	Dictionary<IRFunction, FunctionInfo> mFunctions = new .() ~ DeleteDictionaryAndValues!(_);
	bool mHasUnknownLocalFunctions;

	public this(Module module)
	{
		mModule = module;
		module.mContext.mWatchers.Add(this);
		Analyze();
		// Upstream forgets this when the result moves to where it is kept. Only recompute-globalsaa finds out.
		mHasUnknownLocalFunctions = false;
	}

	public ~this() { mModule.mContext.mWatchers.Remove(this); }

	public void Recompute()
	{
		mNotAddressTaken.Clear();
		mIndirect.Clear();
		mAllocations.Clear();
		for (let info in mFunctions.Values)
			delete info;
		mFunctions.Clear();
		mHasUnknownLocalFunctions = false;
		Analyze();
	}

	void Watch(Value value) { value.mIsWatched = true; }

	void ForgetFunction(IRFunction func)
	{
		if (mFunctions.GetAndRemove(func) case .Ok(let entry))
			delete entry.value;
	}

	public void Forget(Value value)
	{
		if (let func = value as IRFunction)
			ForgetFunction(func);
		if (let global = value as GlobalValue)
		{
			if (mNotAddressTaken.Remove(global))
			{
				if (mIndirect.Remove(global))
				{
					let gone = scope List<Value>();
					for (let (allocation, holder) in mAllocations)
					{
						if (holder == global)
							gone.Add(allocation);
					}
					for (let allocation in gone)
						mAllocations.Remove(allocation);
				}
				for (let info in mFunctions.Values)
					info.mGlobals.Remove(global);
			}
		}
		mAllocations.Remove(value);
	}

	// Analysis

	FunctionInfo GetInfo(IRFunction func)
	{
		if (mFunctions.TryAdd(func, ?, let info))
		{
			*info = new .();
			Watch(func);
		}
		return *info;
	}

	void Analyze()
	{
		for (let func in mModule.mFunctions)
		{
			if (!func.mLinkage.IsLocal)
				continue;
			if (Escapes(func))
				mHasUnknownLocalFunctions = true;
			else
			{
				mNotAddressTaken.Add(func);
				Watch(func);
			}
		}
		for (let global in mModule.mGlobals)
		{
			if (!global.mLinkage.IsLocal)
				continue;
			let readers = scope HashSet<IRFunction>(), writers = scope HashSet<IRFunction>();
			if (Escapes(global, readers, global.mIsConstant ? null : writers))
				continue;
			mNotAddressTaken.Add(global);
			Watch(global);
			for (let reader in readers)
				GetInfo(reader).AddAccess(global, .Ref);
			for (let writer in writers)
				GetInfo(writer).AddAccess(global, .Mod);
			if (global.mValueType.IsPointer)
				AnalyzeIndirect(global);
		}
		scope CallGraph(mModule).ForEachSCC(scope (nodes, hasCycle) => { AnalyzeFunctions(nodes); });
	}

	/// Whether something unknown may get to know the pointer. The functions that access the memory are added to the sets that are given.
	bool Escapes(Value pointer, HashSet<IRFunction> readers = null, HashSet<IRFunction> writers = null, GlobalValue holder = null)
	{
		if (!pointer.mType.IsPointer)
			return true;
		for (let use in pointer.Uses)
		{
			let user = use.mUser;
			if (let access = user as MemoryInst)
			{
				if (access.mOpcode == .Load)
				{
					readers?.Add(access.Func);
					continue;
				}
				if (access.mOpcode != .Store)
					return true;
				if (access.GetOperand(1) == pointer)
					writers?.Add(access.Func);
				else if (access.GetOperand(1) != holder)
					return true;
			}
			else if (GEPOperator.Match(user, ?))
			{
				if (Escapes(user, readers, writers))
					return true;
			}
			else if (InstCast.IsBitCastOperator(user) || InstCast.IsAddrSpaceCastOperator(user))
			{
				if (Escapes(user, readers, writers, holder))
					return true;
			}
			else if (let call = user as CallBase)
			{
				if ((call.IntrinsicID == .ThreadlocalAddress) && (pointer == call.GetOperand(0)))
				{
					if (Escapes(call, readers, writers))
						return true;
					continue;
				}
				let index = use.OperandIndex;
				if (!call.IsDataOperand(index))
					continue;
				let isArg = index < call.mNumArgs;
				if (isArg && (MemoryBuiltins.GetFreedOperand(call, scope TargetLibraryInfo(call.Func)) == pointer))
				{
					writers?.Add(call.Func);
					continue;
				}
				let callee = call.CalledFunction;
				if ((callee == null) || !callee.IsDeclaration)
					return true;
				// Functions elsewhere can only use it during the call.
				if (!call.HasFnAttr(.NoCallback) || !isArg || !call.DoesNotCapture(index))
					return true;
				readers?.Add(call.Func);
				writers?.Add(call.Func);
			}
			else if (let compare = user as CmpInst)
			{
				if (!(compare.GetOperand(1) is ConstantPointerNull))
					return true;
			}
			else if (let constant = user as Constant)
			{
				if ((constant is GlobalValue) || IsConstantUsed(constant))
					return true;
			}
			else
				return true;
		}
		return false;
	}

	/// Something that is not a constant itself refers to the constant.
	static bool IsConstantUsed(Constant constant)
	{
		for (let user in constant.Users)
		{
			let other = user as Constant;
			if ((other == null) || (other is GlobalValue) || IsConstantUsed(other))
				return true;
		}
		return false;
	}

	void AnalyzeIndirect(GlobalVariable global)
	{
		if ((global.Initializer != null) && !global.Initializer.IsNullValue)
			return;
		let allocations = scope List<Value>();
		for (let user in global.Users)
		{
			let access = user as MemoryInst;
			if (access?.mOpcode == .Load)
			{
				if (Escapes(access))
					return;
			}
			else if (access?.mOpcode == .Store)
			{
				let value = access.GetOperand(0);
				if (value == global)
					return;
				if (value is ConstantPointerNull)
					continue;
				let object = ValueTracking.GetUnderlyingObject(value);
				if (!AAResults.IsNoAliasCall(object) || Escapes(object, null, null, global))
					return;
				allocations.Add(object);
			}
			else
				return;
		}
		for (let allocation in allocations)
		{
			mAllocations[allocation] = global;
			Watch(allocation);
		}
		mIndirect.Add(global);
	}

	/// Collects what functions that can call each other do.
	void AnalyzeFunctions(List<CallGraph.Node> nodes)
	{
		let first = nodes[0].mFunc;
		if ((first == null) || !first.IsDefinitionExact || !Combine(nodes))
		{
			for (let node in nodes)
			{
				if (node.mFunc != null)
					ForgetFunction(node.mFunc);
			}
		}
	}

	bool Combine(List<CallGraph.Node> nodes)
	{
		let first = nodes[0].mFunc;
		let info = GetInfo(first);
		for (let node in nodes)
		{
			// Upstream looks at the attributes of the first function only, too.
			if (first.IsDeclaration || first.HasOptNone)
			{
				let mayCallBack = !first.IsDeclaration || !first.HasFnAttribute(.NoSync) || !first.HasFnAttribute(.NoCallback);
				if (first.DoesNotAccessMemory)
					continue;
				let isArgOnly = first.Effects.OnlyAccessesArgPointees;
				if (first.OnlyReadsMemory)
				{
					info.mAccess |= .Ref;
					info.mMayReadAnyGlobal |= !isArgOnly && mayCallBack;
					continue;
				}
				info.mAccess |= .ModRef;
				info.mMayReadAnyGlobal |= !isArgOnly;
				if (mayCallBack)
					return false;
				continue;
			}
			for (let called in node.mCalled)
			{
				if (called.mFunc == null)
					return false;
				if (mFunctions.TryGetValue(called.mFunc, let calledInfo))
					info.Add(calledInfo);
				else if (!nodes.Contains(called))
					return false;
			}
		}
		for (let node in nodes)
		{
			if (node.mFunc.HasOptNone)
				continue;
			for (let block in node.mFunc.Blocks)
			{
				for (let inst in block.Instructions)
				{
					if (inst is CallBase)
						continue;
					if (inst.MayReadMemory)
						info.mAccess |= .Ref;
					if (inst.MayWriteMemory)
						info.mAccess |= .Mod;
				}
			}
		}
		for (int i = 1; i < nodes.Count; i++)
		{
			let func = nodes[i].mFunc;
			ForgetFunction(func);
			let copy = GetInfo(func);
			copy.Add(info);
		}
		return true;
	}

	// Queries

	public override ModRefEffects GetEffects(IRFunction func) => mFunctions.TryGetValue(func, let info) ? .Uniform(info.mAccess) : .Unknown;

	static bool AddOnce(Value value, HashSet<Value> visited, List<Value> inputs)
	{
		if (!visited.Add(value))
			return false;
		inputs.Add(value);
		return true;
	}

	/// Follows a value to where it comes from. False if that is something else than a load, select or phi.
	static bool AddSources(Value value, HashSet<Value> visited, List<Value> inputs)
	{
		let inst = value as Instruction;
		if (inst?.mOpcode == .Select)
		{
			AddOnce(ValueTracking.GetUnderlyingObject(inst.GetOperand(1)), visited, inputs);
			AddOnce(ValueTracking.GetUnderlyingObject(inst.GetOperand(2)), visited, inputs);
			return true;
		}
		if (let phi = value as PHINode)
		{
			for (int i < phi.NumIncoming)
				AddOnce(ValueTracking.GetUnderlyingObject(phi.GetOperand(i)), visited, inputs);
			return true;
		}
		return false;
	}

	/// What is loaded from a pointer of this kind cannot be the address of a variable that does not escape.
	static bool IsNoAliasWithLoad(Value pointer, ref int depth)
	{
		let visited = scope HashSet<Value>();
		let inputs = scope List<Value>();
		AddOnce(pointer, visited, inputs);
		while (!inputs.IsEmpty)
		{
			let input = inputs.PopBack();
			if ((input is GlobalValue) || (input is Argument) || ((input is CallBase) && (((CallBase)input).mOpcode != .CallBr)))
				continue;
			if (++depth > cMaxDepth)
				return false;
			let load = input as MemoryInst;
			if (load?.mOpcode == .Load)
				inputs.Add(ValueTracking.GetUnderlyingObject(load.Pointer));
			else if (!AddSources(input, visited, inputs))
				return false;
		}
		return true;
	}

	bool IsSizedObject(GlobalVariable global)
	{
		if ((global == null) || global.IsDeclaration || global.IsInterposable)
			return false;
		let type = global.Initializer.mType;
		return type.IsSized && (mModule.mDataLayout.AllocSize(type) > 0);
	}

	/// Whether a pointer can be the address of a variable that does not escape.
	bool IsNoAlias(GlobalValue global, Value pointer, Instruction context)
	{
		if (!pointer.mType.IsPointer)
			return true;
		let visited = scope HashSet<Value>();
		let inputs = scope List<Value>();
		AddOnce(pointer, visited, inputs);
		int depth = 0;
		while (!inputs.IsEmpty)
		{
			let input = inputs.PopBack();
			if (let other = input as GlobalValue)
			{
				if ((other != global) && IsSizedObject(global as GlobalVariable) && IsSizedObject(other as GlobalVariable))
					continue;
				return false;
			}
			if ((input is Argument) || ((input is CallBase) && (((CallBase)input).mOpcode != .CallBr)))
				continue;
			if ((context != null) && (input is ConstantPointerNull) && !IRFunction.IsNullPointerDefined(context.Func, input.mType.AddressSpace))
				continue;
			if (++depth > cMaxDepth)
				return false;
			let load = input as MemoryInst;
			if (load?.mOpcode == .Load)
			{
				if (!IsNoAliasWithLoad(ValueTracking.GetUnderlyingObject(load.Pointer), ref depth))
					return false;
			}
			else if (!AddSources(input, visited, inputs))
				return false;
		}
		return true;
	}

	/// The variable that a pointer was loaded from, or that holds the only pointer to an allocation
	GlobalValue GetHolder(Value object)
	{
		let load = object as MemoryInst;
		if ((load?.mOpcode == .Load) && (let global = load.GetOperand(0) as GlobalVariable) && mIndirect.Contains(global))
			return global;
		return mAllocations.TryGetValue(object, let holder) ? holder : null;
	}

	public override AliasResult Alias(MemoryLocation a, MemoryLocation b, AAQuery query, Instruction context)
	{
		let objectA = ValueTracking.GetUnderlyingObject(a.mPtr.StripPointerCastsForAliasAnalysis());
		let objectB = ValueTracking.GetUnderlyingObject(b.mPtr.StripPointerCastsForAliasAnalysis());
		var globalA = objectA as GlobalValue, globalB = objectB as GlobalValue;
		if ((globalA != null) && !mNotAddressTaken.Contains(globalA))
			globalA = null;
		if ((globalB != null) && !mNotAddressTaken.Contains(globalB))
			globalB = null;
		if (globalA != globalB)
		{
			if ((globalA != null) && (globalB != null))
				return .NoAlias;
			if ((globalA != null) ? IsNoAlias(globalA, objectB, context) : IsNoAlias(globalB, objectA, context))
				return .NoAlias;
		}
		let holderA = GetHolder(objectA), holderB = GetHolder(objectB);
		return ((holderA != null) && (holderB != null) && (holderA != holderB)) ? .NoAlias : .MayAlias;
	}

	ModRefInfo GetArgumentAccess(CallBase call, GlobalValue global, AAQuery query)
	{
		if (call.DoesNotAccessMemory)
			return .NoModRef;
		let access = call.OnlyReadsMemory() ? ModRefInfo.Ref : ModRefInfo.ModRef;
		for (let arg in call.Args)
		{
			let objects = scope List<Value>();
			ValueTracking.GetUnderlyingObjects(arg, objects);
			bool isIdentified = true, isNoAlias = true;
			for (let object in objects)
			{
				if (object == global)
					return access;
				isIdentified &= AAResults.IsIdentifiedObject(object);
			}
			if (isIdentified)
				continue;
			for (let object in objects)
				isNoAlias &= Alias(.GetBeforeOrAfter(object), .GetBeforeOrAfter(global), query, call) == .NoAlias;
			if (!isNoAlias)
				return access;
		}
		return .NoModRef;
	}

	public override ModRefInfo GetModRefInfo(CallBase call, MemoryLocation location, AAQuery query)
	{
		let global = ValueTracking.GetUnderlyingObject(location.mPtr) as GlobalValue;
		if ((global == null) || !global.mLinkage.IsLocal || mHasUnknownLocalFunctions || !mNotAddressTaken.Contains(global))
			return .ModRef;
		let callee = call.CalledFunction;
		FunctionInfo info = null;
		if ((callee == null) || !mFunctions.TryGetValue(callee, out info))
			return .ModRef;
		return info.GetAccess(global) | GetArgumentAccess(call, global, query);
	}
}

/// Lets several AAResults use the GlobalsAA of the module.
class GlobalsAAReference : AliasAnalysis
{
	GlobalsAA mGlobals;

	public this(GlobalsAA globals) { mGlobals = globals; }

	public override AliasResult Alias(MemoryLocation a, MemoryLocation b, AAQuery query, Instruction context) => mGlobals.Alias(a, b, query, context);
	public override ModRefEffects GetEffects(IRFunction func) => mGlobals.GetEffects(func);
	public override ModRefInfo GetModRefInfo(CallBase call, MemoryLocation location, AAQuery query) => mGlobals.GetModRefInfo(call, location, query);
}

/// require<globals-aa> and recompute-globalsaa
class GlobalsAAPass : ModulePass
{
	bool mOnlyRecompute;

	public this(bool onlyRecompute) { mOnlyRecompute = onlyRecompute; }

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		if (analyses.mGlobalsAA == null)
		{
			if (!mOnlyRecompute)
				analyses.mGlobalsAA = new .(module);
		}
		else if (mOnlyRecompute)
			analyses.mGlobalsAA.Recompute();
		return .All();
	}
}
