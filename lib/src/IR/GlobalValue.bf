// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/{GlobalValue,GlobalObject,GlobalVariable,GlobalAlias,GlobalIFunc,Comdat}.h
using System;
using System.Collections;

namespace BeefLLVM.IR;

enum Linkage
{
	case External, AvailableExternally, LinkOnceAny, LinkOnceODR, WeakAny, WeakODR, Appending, Internal, Private, ExternalWeak, Common;

	const StringView[?] cNames = .("external", "available_externally", "linkonce", "linkonce_odr", "weak", "weak_odr", "appending", "internal",
		"private", "extern_weak", "common");
	public StringView Name => cNames[(int)this];
	public bool IsLocal => (this == .Internal) || (this == .Private);

	public static bool FromName(StringView name, out Linkage linkage)
	{
		for (int i < cNames.Count)
		{
			if (cNames[i] == name)
			{
				linkage = (.)i;
				return true;
			}
		}
		linkage = .External;
		return false;
	}
}

enum Visibility
{
	Default,
	Hidden,
	Protected
}

enum DLLStorage
{
	Default,
	Import,
	Export
}

enum ThreadLocalMode
{
	None,
	GeneralDynamic,
	LocalDynamic,
	InitialExec,
	LocalExec
}

enum UnnamedAddr
{
	None,
	Local,
	Global
}

class Comdat
{
	public String mName ~ delete _;
	/// any, exactmatch, largest, nodeduplicate or samesize.
	public String mSelection = new .("any") ~ delete _;
}

struct MDAttachment
{
	public int mKind;
	public MDNode mNode;
}

/// A named entity of a module. Its type is always a pointer.
abstract class GlobalValue : Constant
{
	public Module mModule;
	public IRType mValueType;
	public Linkage mLinkage;
	public Visibility mVisibility;
	public DLLStorage mDLLStorage;
	public ThreadLocalMode mThreadLocal;
	public UnnamedAddr mUnnamedAddr;
	public bool mDSOLocal;
	public String mPartition ~ delete _;

	public this(IRType pointerType, IRType valueType) : base(pointerType)
	{
		mValueType = valueType;
	}

	public abstract bool IsDeclaration { get; }
	/// The linker may pick a different definition with other contents.
	/// The definition is certain to be the one that is used, with exactly this behavior.
	/// The function or variable behind aliases, or null.
	public GlobalObject AliaseeObject => Verifier.FindBaseObject(this, scope .());
	public virtual bool IsNoBuiltinDefinition => false;
	public bool HasExactDefinition => !IsDeclaration && IsDefinitionExact;
	/// Every definition does the same as this one, if it is one. True for most declarations.
	public bool IsDefinitionExact => !IsInterposable && !IsNoBuiltinDefinition && (mLinkage != .WeakODR) && (mLinkage != .LinkOnceODR) && (mLinkage != .AvailableExternally);
	/// Another definition may take the place of this one when the program is linked or loaded.
	public bool IsInterposable => (mLinkage == .WeakAny) || (mLinkage == .LinkOnceAny) || (mLinkage == .Common) || (mLinkage == .ExternalWeak) ||
		(!mDSOLocal && !ImpliesDSOLocal && (mModule != null) && mModule.HasSemanticInterposition);

	/// dso_local follows from local linkage or a non-default visibility, and is not written then.
	public bool ImpliesDSOLocal => mLinkage.IsLocal || ((mVisibility != .Default) && (mLinkage != .ExternalWeak));
}

abstract class GlobalObject : GlobalValue
{
	public String mSection ~ delete _;
	public Comdat mComdat;
	/// In bytes; 0 when unspecified.
	public uint64 mAlign;
	public List<MDAttachment> mMetadata ~ delete _;

	public this(IRType pointerType, IRType valueType) : base(pointerType, valueType)
	{
	}

	public void AddMetadata(int kind, MDNode node)
	{
		if (mMetadata == null)
			mMetadata = new .();
		mMetadata.Add(.() { mKind = kind, mNode = node });
	}

	/// The first attachment of the kind, or null.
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

	/// Takes the place of what there was of this kind. Null only removes it.
	public void SetMetadata(int kind, MDNode node)
	{
		mMetadata?.RemoveAll(scope (attachment) => attachment.mKind == kind);
		if (node != null)
			AddMetadata(kind, node);
	}
}

class GlobalVariable : GlobalObject
{
	public bool mIsConstant;
	public bool mExternallyInitialized;
	public AttributeSet mAttributes;
	/// tiny, small, kernel, medium or large; null when unspecified.
	public String mCodeModel ~ delete _;
	public bool mNoSanitizeAddress, mNoSanitizeHWAddress, mSanitizeMemtag, mSanitizeAddressDynInit;

	public this(IRType pointerType, IRType valueType, bool isConstant) : base(pointerType, valueType)
	{
		mIsConstant = isConstant;
	}

	public Constant Initializer
	{
		get => (NumOperands > 0) ? (Constant)GetOperand(0) : null;
		set
		{
			if (NumOperands == 0)
				AddOperand(value);
			else
				SetOperand(0, value);
		}
	}

	public override bool IsDeclaration => NumOperands == 0;
}

/// An alias or ifunc; operand 0 is the aliasee or resolver.
class GlobalIndirect : GlobalObject
{
	public readonly bool mIsIFunc;

	public this(IRType pointerType, IRType valueType, bool isIFunc, Constant target) : base(pointerType, valueType)
	{
		mIsIFunc = isIFunc;
		AddOperand(target);
	}

	public Constant Target => (Constant)GetOperand(0);
	public override bool IsDeclaration => false;
}
