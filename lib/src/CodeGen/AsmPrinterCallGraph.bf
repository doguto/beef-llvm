// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/AsmPrinter.cpp, for the call graph section
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Writes what each function calls, and by which type indirect calls may reach it.
extension AsmPrinter
{
	/// Both without duplicates, in the order of the calls.
	List<MCSymbol> mDirectCallees = new .() ~ delete _;
	List<uint64> mIndirectCalleeTypes = new .() ~ delete _;

	void AddCallGraphEntry(MachineInstr call)
	{
		let callee = ref call.mOperands[0];
		if (callee.IsGlobal || callee.IsExternalSymbol)
		{
			let symbol = callee.IsGlobal ? GetSymbol(callee.Global) : mContext.GetOrCreateSymbol(Mangler.AppendName(.. scope .(), callee.SymbolName, mLayout));
			if (!mDirectCallees.Contains(symbol))
				mDirectCallees.Add(symbol);
			return;
		}
		// Only indirect calls have type identifiers.
		if (!mFunc.mCallSites.TryGetValue(call, let site))
			return;
		for (let type in site.mCalleeTypeIDs)
		{
			if (!mIndirectCalleeTypes.Contains(type))
				mIndirectCalleeTypes.Add(type);
		}
	}

	/// The number of the generalized type in the type metadata of a function, 0 if there is none.
	static uint64 GetCallGraphTypeID(IRFunction func)
	{
		if (func.mMetadata == null)
			return 0;
		for (let attachment in func.mMetadata)
		{
			if (attachment.mKind != (.)MDKind.Type)
				continue;
			let name = (attachment.mNode.mOperands.Count >= 2) ? attachment.mNode.mOperands[1] as MDString : null;
			if ((name != null) && name.mString.EndsWith(".generalized"))
				return MCPseudoProbe.GetGUID(name.mString);
		}
		return 0;
	}

	void EmitCallGraphSection()
	{
		if (!mMachine.mOptions.mEmitCallGraphSection)
			return;
		let text = mStreamer.mCurrentSection;
		uint32 flags = ELF.SHF_LINK_ORDER;
		StringView group = "";
		if (text.mGroup != null)
		{
			group = text.mGroup.mName;
			flags |= ELF.SHF_GROUP;
		}
		mStreamer.PushSection();
		mStreamer.SwitchSection(mContext.GetELFSection(".llvm.callgraph", ELF.SHT_LLVM_CALL_GRAPH, flags, 0, group, true, text.mUniqueID, text.mBegin));

		// If this function has external linkage or has its address taken and it is not a callback, then anything could call it.
		let func = mFunc.mSource;
		let isIndirectTarget = !func.mLinkage.IsLocal || CallGraph.IsAddressTaken(func);
		uint8 contents = 0;
		if (isIndirectTarget)
			contents |= 1;
		if (!mDirectCallees.IsEmpty)
			contents |= 2;
		if (!mIndirectCalleeTypes.IsEmpty)
			contents |= 4;
		let pointerSize = mContext.mAsmInfo.mCodePointerSize;
		// The version of the format
		mStreamer.EmitInt8(0);
		mStreamer.EmitInt8(contents);
		mStreamer.EmitSymbolValue(GetSymbol(func), pointerSize);
		mStreamer.EmitIntValue(isIndirectTarget ? GetCallGraphTypeID(func) : 0, 8);
		if (!mDirectCallees.IsEmpty)
		{
			mStreamer.EmitULEB128IntValue((.)mDirectCallees.Count);
			for (let callee in mDirectCallees)
				mStreamer.EmitSymbolValue(callee, pointerSize);
		}
		if (!mIndirectCalleeTypes.IsEmpty)
		{
			mStreamer.EmitULEB128IntValue((.)mIndirectCalleeTypes.Count);
			for (let type in mIndirectCalleeTypes)
				mStreamer.EmitIntValue(type, 8);
		}
		mDirectCallees.Clear();
		mIndirectCalleeTypes.Clear();
		mStreamer.PopSection();
	}
}
