// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/{MCSymbol,MCSymbolELF}.cpp
using System;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.MC;

/// A label, an undefined name, a common symbol or the name of an expression. Owned by its MCContext.
class MCSymbol
{
	enum Kind : uint8
	{
		case Regular, Common, Equated;
	}

	/// The fragment of absolute symbols.
	public static MCFragment sAbsoluteFragment = new MCFragment() ~ delete _;

	/// Empty for unnamed temporary symbols.
	public StringView mName;
	Kind mSymbolKind;
	/// Not in the symbol table unless a relocation needs it.
	public bool mIsTemporary;
	/// In the list of symbols of the assembler.
	public bool mIsRegistered;
	public bool mIsUsedInReloc;
	public bool mIsResolving;
	/// Names a section group.
	public bool mIsSignature;
	public bool mIsWeakref;
	/// Set by an assignment that later ones may replace.
	public bool mIsRedefinable;
	bool mIsBindingSet;
	ELF.Binding mBinding;
	public ELF.SymbolType mType;
	public ELF.Visibility mVisibility;

	// Of COFF files
	public bool mIsExternal;
	/// 0 if nothing chose one.
	public uint16 mCOFFClass;
	public uint16 mCOFFType;
	/// A COFF.IMAGE_WEAK_EXTERN_ constant, or 0.
	public uint8 mWeakCharacteristics;
	/// An alias that other files may replace, so nothing may look through it.
	public bool mIsWeakExternal;
	public bool mIsSafeSEH;

	/// Where the symbol is defined, null if it is not; for equated symbols use Fragment.
	public MCFragment mFragment;
	/// In mFragment. The size for common symbols.
	public uint64 mOffset;
	uint64 mCommonAlignment;
	/// For equated symbols.
	public MCExpr mValue;
	/// The value of .size, or null.
	public MCExpr mSize;
	/// In the symbol table that was written last.
	public uint32 mIndex;

	public this(StringView name, bool isTemporary)
	{
		mName = name;
		mIsTemporary = isTemporary;
	}

	/// Takes over everything but the name.
	public void CopyFrom(MCSymbol other)
	{
		mSymbolKind = other.mSymbolKind;
		mIsTemporary = other.mIsTemporary;
		mIsUsedInReloc = other.mIsUsedInReloc;
		mIsWeakref = other.mIsWeakref;
		mIsRedefinable = other.mIsRedefinable;
		mIsBindingSet = other.mIsBindingSet;
		mBinding = other.mBinding;
		mType = other.mType;
		mVisibility = other.mVisibility;
		mIsExternal = other.mIsExternal;
		mCOFFClass = other.mCOFFClass;
		mCOFFType = other.mCOFFType;
		mWeakCharacteristics = other.mWeakCharacteristics;
		mIsWeakExternal = other.mIsWeakExternal;
		mIsSafeSEH = other.mIsSafeSEH;
		mFragment = other.mFragment;
		mOffset = other.mOffset;
		mCommonAlignment = other.mCommonAlignment;
		mValue = other.mValue;
		mSize = other.mSize;
	}

	public MCFragment Fragment
	{
		get
		{
			if ((mFragment == null) && (mSymbolKind == .Equated) && !mIsWeakExternal)
				mFragment = mValue.FindAssociatedFragment();
			return mFragment;
		}
	}

	public bool IsVariable => mSymbolKind == .Equated;
	public bool IsCommon => mSymbolKind == .Common;
	public bool IsUndefined => Fragment == null;
	public bool IsDefined => Fragment != null;
	public bool IsAbsolute => Fragment == sAbsoluteFragment;
	public bool IsInSection => (Fragment != null) && (Fragment != sAbsoluteFragment);
	public MCSection Section => Fragment.mParent;
	public uint64 CommonSize => mOffset;
	public uint64 CommonAlignment => mCommonAlignment;

	/// Makes the symbol a name for value.
	public void SetVariableValue(MCExpr value)
	{
		if (mSymbolKind == .Common)
			Runtime.FatalError(scope $"cannot equate the common symbol {mName}");
		mValue = value;
		mSymbolKind = .Equated;
		mFragment = null;
	}

	/// Forgets the value if another definition may replace it.
	public void RedefineIfPossible()
	{
		if (!mIsRedefinable)
			return;
		if (mSymbolKind == .Equated)
		{
			mValue = null;
			mSymbolKind = .Regular;
			mFragment = null;
		}
		mIsRedefinable = false;
	}

	/// Makes the symbol a common one, or fails if it is one with other properties.
	public bool DeclareCommon(uint64 size, uint64 alignment)
	{
		if (mSymbolKind == .Common)
			return (mOffset == size) && (mCommonAlignment == alignment);
		mSymbolKind = .Common;
		mOffset = size;
		mCommonAlignment = alignment;
		return true;
	}

	public bool IsBindingSet => mIsBindingSet;

	public ELF.Binding Binding
	{
		get
		{
			if (mIsBindingSet)
				return mBinding;
			if (IsDefined)
				return .Local;
			if (mIsUsedInReloc)
				return .Global;
			return mIsSignature ? .Local : .Global;
		}

		set
		{
			mIsBindingSet = true;
			mBinding = value;
		}
	}
}
