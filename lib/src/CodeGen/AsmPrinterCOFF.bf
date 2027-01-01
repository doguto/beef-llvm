// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts for COFF of llvm/lib/CodeGen/AsmPrinter/AsmPrinter.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.TargetParser;

namespace BeefLLVM.CodeGen;

extension AsmPrinter
{
	protected bool IsCOFF => mContext.IsCOFF;
	/// The lists for Control Flow Guard, if the module wants them.
	WinCFGuard mControlFlowGuard ~ delete _;

	/// Tells the linker which checks the object is ready for.
	protected void EmitCOFFFeatureSymbol()
	{
		// Emit an absolute @feat.00 symbol.
		let symbol = mContext.GetOrCreateSymbol("@feat.00");
		mStreamer.EmitCOFFSymbolDef(symbol, COFF.IMAGE_SYM_CLASS_STATIC, COFF.IMAGE_SYM_DTYPE_NULL);
		uint32 features = 0;
		// According to the PE-COFF spec, the LSB of this value marks the object for "registered SEH". This means that all SEH handler entry points must be
		// registered in .sxdata. Use of any unregistered handlers will cause the process to terminate immediately. LLVM does not know how to register any
		// SEH handlers, so its object files should be safe.
		if (Triple(mMachine.mTriple).IsX86_32)
			features |= COFF.SafeSEH;
		if (mModule.GetModuleFlag("cfguard") != null)
			features |= COFF.GuardCF;
		if (mModule.GetModuleFlag("ehcontguard") != null)
			features |= COFF.GuardEHCont;
		if (mModule.GetModuleFlag("ms-kernel") != null)
			features |= COFF.Kernel;
		mStreamer.EmitSymbolAttribute(symbol, .Global);
		mStreamer.EmitAssignment(symbol, MCConstantExpr.Create(features, mContext));
	}

	/// For functions that the loader of Windows may replace.
	protected void EmitCOFFReplaceableFunctionData()
	{
		let defaults = scope List<MCSymbol>();
		for (let func in mModule.mFunctions)
		{
			if (!func.HasFnAttribute("loader-replaceable"))
				continue;
			if (defaults.IsEmpty)
				mStreamer.SwitchSection(mContext.ObjectFileInfo.DrectveSection);
			let symbol = mContext.GetOrCreateSymbol(scope $"{func.Name}_$fo$");
			let other = mContext.GetOrCreateSymbol(scope $"{func.Name}_$fo_default$");
			mStreamer.EmitCOFFSymbolDef(symbol, COFF.IMAGE_SYM_CLASS_EXTERNAL, COFF.IMAGE_SYM_DTYPE_NULL);
			mStreamer.EmitCOFFSymbolDef(other, COFF.IMAGE_SYM_CLASS_EXTERNAL, COFF.IMAGE_SYM_DTYPE_NULL);
			defaults.Add(other);
			mStreamer.EmitBytes(scope $" /ALTERNATENAME:{symbol.mName}={other.mName}");
		}
		if (defaults.IsEmpty)
			return;
		// MSVC emits the symbols for the default variables pointing at the start of the .data section, but doesn't actually allocate any space for them. LLVM
		// can't do this, so have all of the variables pointing at a single byte instead.
		mStreamer.SwitchSection(mContext.ObjectFileInfo.DataSection);
		for (let symbol in defaults)
			mStreamer.EmitLabel(symbol);
		mStreamer.EmitZeros(1);
	}

	/// The pointers to variables that may be in other modules. Each has a section that the linker merges with those of other files.
	List<(MCSymbol mStub, MCSymbol mTarget)> mCOFFStubs = new .() ~ delete _;

	/// The symbol of the pointer to a global.
	public MCSymbol GetCOFFStub(GlobalValue global)
	{
		let target = GetSymbol(global);
		let stub = mContext.GetOrCreateSymbol(scope $".refptr.{target.mName}");
		for (let entry in mCOFFStubs)
		{
			if (entry.mStub == stub)
				return stub;
		}
		mCOFFStubs.Add((stub, target));
		return stub;
	}

	void EmitCOFFStubs()
	{
		mCOFFStubs.Sort(scope (a, b) => StringView(a.mStub.mName) <=> StringView(b.mStub.mName));
		let size = mLayout.PointerBits() / 8;
		for (let (stub, target) in mCOFFStubs)
		{
			mStreamer.SwitchSection(mContext.GetCOFFSection(scope $".rdata${stub.mName}",
				COFF.IMAGE_SCN_CNT_INITIALIZED_DATA | COFF.IMAGE_SCN_MEM_READ | COFF.IMAGE_SCN_LNK_COMDAT, stub.mName, COFF.IMAGE_COMDAT_SELECT_ANY));
			EmitAlignment((.)size);
			mStreamer.EmitSymbolAttribute(stub, .Global);
			mStreamer.EmitLabel(stub);
			mStreamer.EmitSymbolValue(target, size);
		}
	}
}
