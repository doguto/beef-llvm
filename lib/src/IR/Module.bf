// Port of llvm/include/llvm/IR/Module.h and llvm/lib/IR/Module.cpp
using System;
using System.Collections;

namespace BeefLLVM.IR;

/// One translation unit. Owned by its context.
class Module
{
	public readonly Context mContext;
	public String mIdentifier = new .() ~ delete _;
	public String mSourceFileName = new .() ~ delete _;
	public String mTargetTriple = new .() ~ delete _;
	/// Ends in a newline unless empty.
	public String mInlineAsm = new .() ~ delete _;
	public DataLayout mDataLayout = new .() ~ delete _;

	public List<GlobalVariable> mGlobals = new .() ~ DeleteContainerAndItems!(_);
	public List<GlobalIndirect> mAliases = new .() ~ DeleteContainerAndItems!(_);
	public List<GlobalIndirect> mIFuncs = new .() ~ DeleteContainerAndItems!(_);
	public List<IRFunction> mFunctions = new .() ~ DeleteContainerAndItems!(_);
	/// In order of name.
	public List<Comdat> mComdats = new .() ~ DeleteContainerAndItems!(_);
	public List<NamedMDNode> mNamedMetadata = new .() ~ DeleteContainerAndItems!(_);
	public SymbolTable mSymbols = new .() ~ delete _;

	public this(Context context, StringView identifier)
	{
		mContext = context;
		mIdentifier.Set(identifier);
		mSourceFileName.Set(identifier);
		context.AddModule(this);
	}

	public GlobalValue GetNamed(StringView name) => (GlobalValue)mSymbols.Lookup(name);

	public IRFunction AddFunction(StringView name, IRType functionType, Linkage linkage = .External, int addressSpace = -1)
	{
		let space = (addressSpace >= 0) ? addressSpace : mDataLayout.mProgramAddressSpace;
		let func = new IRFunction(mContext.GetPointer(space), functionType);
		func.mModule = this;
		func.mLinkage = linkage;
		mFunctions.Add(func);
		mSymbols.SetName(func, name);
		return func;
	}

	public GlobalVariable AddGlobal(StringView name, IRType valueType, bool isConstant, Linkage linkage, Constant initializer, int addressSpace = 0)
	{
		let global = new GlobalVariable(mContext.GetPointer(addressSpace), valueType, isConstant);
		global.mModule = this;
		global.mLinkage = linkage;
		if (initializer != null)
			global.Initializer = initializer;
		mGlobals.Add(global);
		mSymbols.SetName(global, name);
		return global;
	}

	public GlobalIndirect AddIndirect(StringView name, bool isIFunc, IRType valueType, Linkage linkage, Constant target)
	{
		let global = new GlobalIndirect(target.mType, valueType, isIFunc, target);
		global.mModule = this;
		global.mLinkage = linkage;
		(isIFunc ? mIFuncs : mAliases).Add(global);
		mSymbols.SetName(global, name);
		return global;
	}

	/// Removes and frees a global that has no users left.
	public void Erase(GlobalValue global)
	{
		if (let func = global as IRFunction)
		{
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
					inst.DropAllReferences();
			}
			mFunctions.Remove(func);
		}
		else if (let variable = global as GlobalVariable)
			mGlobals.Remove(variable);
		else
		{
			mAliases.Remove((GlobalIndirect)global);
			mIFuncs.Remove((GlobalIndirect)global);
		}
		global.DropAllReferences();
		mSymbols.Remove(global);
		if (global.mHasMetadata)
			mContext.ReplaceValueMetadata(global, null);
		delete global;
	}

	public Comdat GetOrAddComdat(StringView name)
	{
		int index = 0;
		while ((index < mComdats.Count) && (StringView(mComdats[index].mName) <=> name < 0))
			index++;
		if ((index < mComdats.Count) && (mComdats[index].mName == name))
			return mComdats[index];
		let comdat = new Comdat();
		comdat.mName = new .(name);
		mComdats.Insert(index, comdat);
		return comdat;
	}

	public NamedMDNode GetOrAddNamedMetadata(StringView name)
	{
		for (let node in mNamedMetadata)
		{
			if (node.mName == name)
				return node;
		}
		let node = new NamedMDNode();
		node.mName = new .(name);
		mNamedMetadata.Add(node);
		return node;
	}

	/// Appends the module as IR text.
	public override void ToString(String strBuffer) => scope AsmWriter(this, strBuffer).PrintModule();
}
