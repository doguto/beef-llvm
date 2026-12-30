// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/PseudoSourceValue.h and llvm/lib/CodeGen/PseudoSourceValue.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Memory that machine code accesses and that no value in IR stands for.
class PseudoSourceValue
{
	public enum Kind : uint8
	{
		case Stack, GOT, JumpTable, ConstantPool, FixedStack, GlobalValueCallEntry, ExternalSymbolCallEntry;

		public bool IsCallEntry => (this == .GlobalValueCallEntry) || (this == .ExternalSymbolCallEntry);
	}

	public readonly Kind mKind;
	public readonly int mAddressSpace;
	/// Of FixedStack.
	public int mFrameIndex;
	/// Of GlobalValueCallEntry.
	public GlobalValue mGlobal;
	/// Of ExternalSymbolCallEntry.
	public StringView mSymbol;

	public this(Kind kind, int addressSpace = 0)
	{
		mKind = kind;
		mAddressSpace = addressSpace;
	}

	/// Whether the memory never changes.
	public bool IsConstant(MachineFunction func)
	{
		switch (mKind)
		{
		case .Stack, .GlobalValueCallEntry, .ExternalSymbolCallEntry: return false;
		case .GOT, .ConstantPool, .JumpTable: return true;
		case .FixedStack: return (func != null) && func.IsImmutableObject(mFrameIndex);
		}
	}

	/// Whether IR may have a pointer to the memory.
	public bool IsAliased(MachineFunction func) => (mKind == .FixedStack) && ((func == null) || func.IsAliasedObject(mFrameIndex));

	/// Whether the memory may overlap that of a value in IR.
	public bool MayAlias(MachineFunction func)
	{
		switch (mKind)
		{
		case .Stack: return true;
		case .GOT, .ConstantPool, .JumpTable, .GlobalValueCallEntry, .ExternalSymbolCallEntry: return false;
		case .FixedStack: return (func == null) || !func.IsSpillSlotObject(mFrameIndex);
		}
	}
}

/// Makes each pseudo source value of a function once.
class PseudoSourceValueManager
{
	PseudoSourceValue[4] mSingle ~ { for (let value in _) delete value; };
	Dictionary<int, PseudoSourceValue> mFixedStack = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<GlobalValue, PseudoSourceValue> mGlobals = new .() ~ DeleteDictionaryAndValues!(_);
	/// The keys belong to the caller.
	Dictionary<StringView, PseudoSourceValue> mSymbols = new .() ~ DeleteDictionaryAndValues!(_);

	PseudoSourceValue GetSingle(PseudoSourceValue.Kind kind)
	{
		if (mSingle[(int)kind] == null)
			mSingle[(int)kind] = new PseudoSourceValue(kind);
		return mSingle[(int)kind];
	}

	public PseudoSourceValue Stack => GetSingle(.Stack);
	public PseudoSourceValue GOT => GetSingle(.GOT);
	public PseudoSourceValue JumpTable => GetSingle(.JumpTable);
	public PseudoSourceValue ConstantPool => GetSingle(.ConstantPool);

	public PseudoSourceValue GetFixedStack(int frameIndex)
	{
		if (mFixedStack.TryAdd(frameIndex, ?, let value))
			*value = new PseudoSourceValue(.FixedStack) { mFrameIndex = frameIndex };
		return *value;
	}

	public PseudoSourceValue GetGlobalCallEntry(GlobalValue global)
	{
		if (mGlobals.TryAdd(global, ?, let value))
			*value = new PseudoSourceValue(.GlobalValueCallEntry) { mGlobal = global };
		return *value;
	}

	/// The symbol must live as long as the function.
	public PseudoSourceValue GetSymbolCallEntry(StringView symbol)
	{
		if (mSymbols.TryAdd(symbol, ?, let value))
			*value = new PseudoSourceValue(.ExternalSymbolCallEntry) { mSymbol = symbol };
		return *value;
	}
}
