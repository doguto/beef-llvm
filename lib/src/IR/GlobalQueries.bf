// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of parts of llvm/lib/IR/{Constants,Globals,Function,Attributes,Module,Metadata}.cpp that passes on whole modules need
using System;
using System.Collections;
using BeefLLVM.Analysis;

namespace BeefLLVM.IR;

extension Linkage
{
	/// Without uses, the definition need not be kept.
	public bool IsDiscardableIfUnused => IsLinkOnce || IsLocal || (this == .AvailableExternally);
	public bool IsLinkOnce => (this == .LinkOnceAny) || (this == .LinkOnceODR);
}

extension GlobalValue
{
	/// The comdat, for aliases that of what they stand for.
	public Comdat ObjectComdat => (this is GlobalIndirect) ? (((GlobalIndirect)this).mIsIFunc ? null : AliaseeObject?.mComdat) : ((GlobalObject)this).mComdat;
	public bool IsThreadLocal => mThreadLocal != .None;
	public bool IsDeclarationForLinker => (mLinkage == .AvailableExternally) || IsDeclaration;
}

extension GlobalObject
{
	public MDNode GetMetadata(int kind)
	{
		if (mMetadata != null)
		{
			for (let attachment in mMetadata)
			{
				if (attachment.mKind == kind)
					return attachment.mNode;
			}
		}
		return null;
	}

	public void SetMetadata(int kind, MDNode node)
	{
		EraseMetadata(kind);
		if (node != null)
			AddMetadata(kind, node);
	}

	public void EraseMetadata(int kind) => mMetadata?.RemoveAll(scope (attachment) => attachment.mKind == kind);
}

extension Constant
{
	/// Nothing but unused constants refers to this one. With remove set, these and the constant go away.
	static bool IsDead(Constant constant, bool remove)
	{
		if (constant is GlobalValue)
			return false;
		var use = constant.mUseList;
		while (use != null)
		{
			let user = use.mUser as Constant;
			if ((user == null) || !IsDead(user, remove))
				return false;
			use = remove ? constant.mUseList : use.mNext;
		}
		if (remove)
			constant.Destroy();
		return true;
	}

	/// Removes constants that refer to this one but are not used themselves.
	public void RemoveDeadConstantUsers()
	{
		var use = mUseList;
		Use* lastLive = null;
		while (use != null)
		{
			let user = use.mUser as Constant;
			if ((user == null) || !IsDead(user, true))
			{
				lastLive = use;
				use = use.mNext;
				continue;
			}
			use = (lastLive == null) ? mUseList : lastLive.mNext;
		}
	}

	bool HasNLiveUses(int count)
	{
		int found = 0;
		for (let use in Uses)
		{
			let user = use.mUser as Constant;
			if (((user == null) || !IsDead(user, false)) && (++found > count))
				return false;
		}
		return found == count;
	}

	public bool HasOneLiveUse => HasNLiveUses(1);
	public bool HasZeroLiveUses => HasNLiveUses(0);

	/// Takes a constant that is only used by constants out of the context, with its users. Its memory stays.
	public void Destroy()
	{
		while (mUseList != null)
			((Constant)mUseList.mUser).Destroy();
		if (mHasMetadata)
			Context.ReplaceValueMetadata(this, null);
		Context.ForgetConstant(this);
		DropAllReferences();
	}

	/// Whether all users, directly or not, are constants other than globals.
	public static bool IsSafeToDestroy(Constant constant)
	{
		let work = scope List<Constant>();
		let visited = scope HashSet<Constant>();
		work.Add(constant);
		while (!work.IsEmpty)
		{
			let current = work.PopBack();
			if (!visited.Add(current))
				continue;
			if ((current is GlobalValue) || (current is ConstantData))
				return false;
			for (let use in current.Uses)
			{
				let user = use.mUser as Constant;
				if (user == null)
					return false;
				work.Add(user);
			}
		}
		return true;
	}

	/// Refers to a thread-local variable.
	public bool IsThreadDependent => Any(scope (constant) => (constant is GlobalVariable) && ((GlobalVariable)constant).IsThreadLocal);
	public bool IsDLLImportDependent => Any(scope (constant) => (constant is GlobalValue) && (((GlobalValue)constant).mDLLStorage == .Import));

	/// The test holds for this constant or one that it is made of. Does not look into globals.
	public bool Any(delegate bool(Constant) test)
	{
		let work = scope List<Constant>()..Add(this);
		let visited = scope HashSet<Constant>()..Add(this);
		while (!work.IsEmpty)
		{
			let current = work.PopBack();
			if (test(current))
				return true;
			if (current is GlobalValue)
				continue;
			for (int i < current.NumOperands)
			{
				let operand = ((User)current).GetOperand(i) as Constant;
				if ((operand != null) && visited.Add(operand))
					work.Add(operand);
			}
		}
		return false;
	}

	/// Moves all uses other than those by metadata.
	public void ReplaceNonMetadataUsesWith(Constant value)
	{
		while (mUseList != null)
		{
			let user = mUseList.mUser as Constant;
			if ((user != null) && !(user is GlobalValue))
				user.HandleOperandChange(this, value);
			else
				mUseList.Set(value);
		}
	}
}

extension GlobalVariable
{
	public void CopyAttributesFrom(GlobalVariable from)
	{
		mVisibility = from.mVisibility;
		mUnnamedAddr = from.mUnnamedAddr;
		mThreadLocal = from.mThreadLocal;
		mDLLStorage = from.mDLLStorage;
		mDSOLocal = from.mDSOLocal;
		mAlign = from.mAlign;
		mExternallyInitialized = from.mExternallyInitialized;
		mAttributes = from.mAttributes;
		void Copy(ref String target, String source)
		{
			delete target;
			target = (source != null) ? new .(source) : null;
		}
		Copy(ref mPartition, from.mPartition);
		Copy(ref mSection, from.mSection);
		Copy(ref mCodeModel, from.mCodeModel);
		mNoSanitizeAddress = from.mNoSanitizeAddress;
		mNoSanitizeHWAddress = from.mNoSanitizeHWAddress;
		mSanitizeMemtag = from.mSanitizeMemtag;
		mSanitizeAddressDynInit = from.mSanitizeAddressDynInit;
	}

	/// The !dbg attachments, which are DIGlobalVariableExpression nodes.
	public void GetDebugInfo(List<MDNode> expressions)
	{
		if (mMetadata != null)
		{
			for (let attachment in mMetadata)
			{
				if (attachment.mKind == (.)MDKind.Dbg)
					expressions.Add(attachment.mNode);
			}
		}
	}

	public void DropInitializer()
	{
		if (NumOperands > 0)
			RemoveOperand(0);
	}
}

extension BasicBlock
{
	/// The musttail call right in front of the return at the end, or null.
	public CallBase TerminatingMustTailCall
	{
		get
		{
			let ret = Terminator;
			if ((ret == null) || (ret.mOpcode != .Ret) || (ret.mPrev == null))
				return null;
			var last = ret.mPrev;
			if (ret.NumOperands > 0)
			{
				Value value = ret.GetOperand(0);
				if ((value == last) && (last.mOpcode == .BitCast))
				{
					value = last.GetOperand(0);
					last = last.mPrev;
				}
				if ((last == null) || (value != last))
					return null;
			}
			let call = last as CallBase;
			return ((call != null) && (call.mOpcode == .Call) && call.IsMustTailCall) ? call : null;
		}
	}
}

extension IRFunction
{
	/// Nothing refers to the function, which need not be kept without uses.
	public bool IsDefTriviallyDead
	{
		get
		{
			if (!mLinkage.IsDiscardableIfUnused)
				return false;
			return !HasUses;
		}
	}

	/// Something other than direct calls and statements about the function uses it.
	public bool HasAddressTaken
	{
		get
		{
			for (let use in Uses)
			{
				let call = use.mUser as CallBase;
				if (call == null)
				{
					if (!InstCast.IsBitCastOperator(use.mUser) && !InstCast.IsAddrSpaceCastOperator(use.mUser))
						return true;
					for (let user in use.mUser.Users)
					{
						if (!((user is CallBase) && ((CallBase)user).IsAssumeLike))
							return true;
					}
				}
				else if (!call.IsAssumeLike && ((call.mFunctionType != FunctionType) || !call.IsCallee(use)))
					return true;
			}
			return false;
		}
	}

	public ModRefEffects Effects
	{
		get => .(mAttributes.mFn?.Get(.Memory)?.mInt ?? ModRefEffects.Unknown.mBits);
		set => AddFnAttr(.Memory, value.mBits);
	}
	public bool DoesNotAccessMemory => Effects.DoesNotAccessMemory;
	public bool OnlyReadsMemory => Effects.OnlyReadsMemory;
	public bool OnlyWritesMemory => Effects.OnlyWritesMemory;
	public bool IsConvergent => HasFnAttribute(.Convergent);
	public bool WillReturn => HasFnAttribute(.WillReturn);
	public bool HasOptNone => HasFnAttribute(.OptimizeNone);
	public bool IsVarArg => FunctionType.mVarArg;

	public void RemoveFnAttr(AttrKind kind) => mAttributes.mFn = AttributeSet.Without(mModule.mContext, mAttributes.mFn, kind);
	public void RemoveRetAttr(AttrKind kind) => mAttributes.mRet = AttributeSet.Without(mModule.mContext, mAttributes.mRet, kind);
	public void RemoveParamAttr(int index, AttrKind kind) => mAttributes.RemoveParam(mModule.mContext, index, kind);

	/// Leaves a declaration, without metadata.
	public void DeleteBody()
	{
		mLinkage = .External;
		for (let block in Blocks)
		{
			for (let inst in block.Instructions)
			{
				inst.DropAllReferences();
				inst.DropDbgRecords();
			}
		}
		while (mFirst != null)
		{
			let block = mFirst;
			// Addresses of the block become 1, and other uses are gone.
			while (block.mUseList != null)
			{
				let address = block.mUseList.mUser as BlockAddress;
				Runtime.Assert(address != null);
				address.ReplaceAllUsesWith(ConstantExpr.IntToPtr(ConstantInt.Get(mModule.mContext.Int32Type, 1), address.mType));
				address.Destroy();
			}
			block.EraseFromParent();
		}
		DropAllReferences();
		while (NumOperands > 0)
			RemoveOperand(NumOperands - 1);
		mMetadata?.Clear();
	}
}

extension IRFunction
{
	/// Everything but type, name, linkage, comdat, body and metadata.
	public void CopyAttributesFrom(IRFunction from)
	{
		void Copy(ref String target, String source)
		{
			delete target;
			target = (source != null) ? new .(source) : null;
		}
		mVisibility = from.mVisibility;
		mUnnamedAddr = from.mUnnamedAddr;
		mThreadLocal = from.mThreadLocal;
		mDLLStorage = from.mDLLStorage;
		mDSOLocal = from.mDSOLocal;
		mAlign = from.mAlign;
		Copy(ref mPartition, from.mPartition);
		Copy(ref mSection, from.mSection);
		Copy(ref mGC, from.mGC);
		mCallingConv = from.mCallingConv;
		mAttributes.CopyFrom(from.mAttributes);
		if (from.NumOperands > 0)
		{
			PrefixData = from.PrefixData;
			PrologueData = from.PrologueData;
			Personality = from.Personality;
		}
	}

	/// Adds a function of another type in front of this one that is like it, takes its name and gets its blocks and metadata. The uses and the
	/// arguments stay, except that the names of blocks and instructions move along.
	public IRFunction CreateReplacement(IRType type, AttributeList attributes)
	{
		let func = new IRFunction(mType, type);
		func.mModule = mModule;
		func.mLinkage = mLinkage;
		func.CopyAttributesFrom(this);
		if (attributes != null)
			func.mAttributes.CopyFrom(attributes);
		func.mComdat = mComdat;
		mModule.mFunctions.Insert(mModule.mFunctions.IndexOf(this), func);
		func.TakeName(this);
		return func;
	}

	/// Gives the blocks and metadata to another function that has none.
	public void MoveBodyTo(IRFunction func)
	{
		func.mFirst = mFirst;
		func.mLast = mLast;
		func.mNextBlockNumber = mNextBlockNumber;
		mFirst = null;
		mLast = null;
		for (let block in func.Blocks)
			block.mFunc = func;
		Swap!(mSymbols, func.mSymbols);
		func.mSymbols.ResetSuffix();
		Swap!(mMetadata, func.mMetadata);
	}

	/// After MoveBodyTo: the argument stands for one of another function from now on.
	public void ReplaceArgument(int index, IRFunction func, int newIndex)
	{
		let from = mArgs[index], to = func.mArgs[newIndex];
		func.mSymbols.Rebind(from, to);
		from.ReplaceAllUsesWith(to);
	}
}

extension AttributeSet
{
	/// The set without some attributes. Null stands for the empty set.
	public static AttributeSet Without(Context context, AttributeSet set, params Span<AttrKind> kinds)
	{
		bool isChanged = false;
		for (let kind in kinds)
			isChanged |= set?.Get(kind) != null;
		if (!isChanged)
			return set;
		let builder = scope AttrBuilder();
		builder.AddAll(set);
		for (let kind in kinds)
			builder.Remove(kind);
		return builder.IsEmpty ? null : builder.Build(context);
	}

	/// The set with an attribute, of which it takes ownership, in place of any of the same kind.
	public static AttributeSet With(Context context, AttributeSet set, IRAttribute attr)
	{
		let builder = scope AttrBuilder();
		if (set != null)
			builder.AddAll(set);
		if (attr.mKind == .String)
			builder.Remove(attr.mKey);
		else
			builder.Remove(attr.mKind);
		builder.Add(attr);
		return builder.Build(context);
	}
}

extension AttributeList
{
	public void AddParam(Context context, int index, IRAttribute attr) => SetParam(index, AttributeSet.With(context, GetParam(index), attr));

	public void RemoveParam(Context context, int index, params Span<AttrKind> kinds)
	{
		let set = GetParam(index);
		let changed = AttributeSet.Without(context, set, params kinds);
		if (changed != set)
			SetParam(index, changed);
	}

	/// The attribute is on some parameter. Sets the index.
	public bool HasAnyParam(AttrKind kind, out int index)
	{
		for (let set in mParams)
		{
			if (set?.Get(kind) != null)
			{
				index = @set.Index;
				return true;
			}
		}
		index = -1;
		return false;
	}
}

extension Module
{
	/// The variable of that name, or null.
	public GlobalVariable GetGlobalVariable(StringView name) => GetNamed(name) as GlobalVariable;
	public IRFunction GetFunction(StringView name) => GetNamed(name) as IRFunction;

	/// Adds a variable in front of another one, or behind all if that is null.
	public GlobalVariable InsertGlobal(GlobalVariable next, IRType valueType, bool isConstant, Linkage linkage, Constant initializer, StringView name = "", int addressSpace = 0)
	{
		let global = new GlobalVariable(mContext.GetPointer(addressSpace), valueType, isConstant);
		global.mModule = this;
		global.mLinkage = linkage;
		if (initializer != null)
			global.Initializer = initializer;
		if (next != null)
			mGlobals.Insert(mGlobals.IndexOf(next), global);
		else
			mGlobals.Add(global);
		mSymbols.SetName(global, name);
		return global;
	}

	/// Changes the contents of the module flag, which has to exist.
	public void SetModuleFlag(StringView name, Metadata value)
	{
		for (let named in mNamedMetadata)
		{
			if (named.mName != "llvm.module.flags")
				continue;
			for (var flag in ref named.mOperands)
			{
				if ((flag.mOperands.Count >= 3) && (let key = flag.mOperands[1] as MDString) && (key.mString == name))
				{
					flag = mContext.GetTuple(flag.mOperands[0], key, value);
					return;
				}
			}
		}
	}

	/// All that is in the comdat.
	public void GetComdatUsers(Comdat comdat, List<GlobalObject> users)
	{
		for (let func in mFunctions)
		{
			if (func.mComdat == comdat)
				users.Add(func);
		}
		for (let global in mGlobals)
		{
			if (global.mComdat == comdat)
				users.Add(global);
		}
	}

	/// Functions, variables, aliases and ifuncs.
	public void GetGlobalValues(List<GlobalValue> values)
	{
		for (let func in mFunctions)
			values.Add(func);
		for (let global in mGlobals)
			values.Add(global);
		for (let alias in mAliases)
			values.Add(alias);
		for (let ifunc in mIFuncs)
			values.Add(ifunc);
	}
}

extension Context
{
	/// A constant goes away: nodes hold null in its place, and are no longer uniqued.
	void ForgetInNodes(Value global)
	{
		for (let item in mMetadata)
		{
			let node = item as MDNode;
			if (node == null)
				continue;
			if (node.mFields != null)
			{
				for (let field in node.mFields)
				{
					if ((field.mNode as ValueAsMetadata)?.Value == global)
						field.mNode = null;
				}
			}
			for (var operand in ref node.mOperands)
			{
				if ((operand as ValueAsMetadata)?.Value != global)
					continue;
				if (!node.mDistinct)
				{
					Begin(.Node, (node.mKind != null) ? InternText(node.mKind.mName) : 0, node.mOperands.Count);
					for (let other in node.mOperands)
						mKey.Add((other != null) ? other.mId : 0);
					let key = UniqueKey(mKey);
					if ((node.mKind == null) && mUnique.TryGetValue(key, let object) && (object == node))
						mUnique.Remove(key);
					node.mDistinct = true;
				}
				operand = null;
			}
		}
	}

	/// Debug info that refers to a constant which goes away refers to poison instead.
	public void SalvageDebugInfo(Constant constant)
	{
		if (!mValueMetadata.ContainsKey(constant))
			return;
		let poison = GetValueMetadata(GetPoison(constant.mType));
		for (int i < mMetadata.Count)
		{
			let node = mMetadata[i] as MDNode;
			if (node?.mFields == null)
				continue;
			for (let field in node.mFields)
			{
				if ((field.mNode as ValueAsMetadata)?.Value == constant)
					field.mNode = poison;
			}
		}
	}

	public void ClearTypeName(IRType type)
	{
		if (type.mName == null)
			return;
		mNamedStructs.Remove(type.mName);
		DeleteAndNullify!(type.mName);
	}

	/// Structs that have a name.
	public void GetNamedStructs(List<IRType> structs)
	{
		for (let type in mNamedStructs.Values)
			structs.Add(type);
	}
}
