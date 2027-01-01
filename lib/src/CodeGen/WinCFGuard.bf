// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/WinCFGuard.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Lists the places that indirect calls and longjmp may go to. Windows checks them (Control Flow Guard).
class WinCFGuard
{
	AsmPrinter mPrinter;
	List<MCSymbol> mLongjmpTargets = new .() ~ delete _;

	public this(AsmPrinter printer)
	{
		mPrinter = printer;
	}

	public void EndFunction(MachineFunction func) => mLongjmpTargets.AddRange(func.mLongjmpTargets);

	static bool HasExitThunk(CallBase call) => call.CalledFunction?.Name.EndsWith("$exit_thunk") ?? false;

	/// Returns true if this function's address is escaped in a way that might make it an indirect call target. Function::hasAddressTaken gives different
	/// results when a function is called directly with a function prototype mismatch, which requires a cast.
	static bool IsPossibleIndirectCallTarget(IRFunction func)
	{
		let users = scope List<Value>();
		users.Add(func);
		while (!users.IsEmpty)
		{
			let value = users.PopBack();
			for (let use in value.Uses)
			{
				let user = use.mUser;
				if (let call = user as CallBase)
				{
					// Passing a function pointer to a call may lead to an indirect call. As an exception, ignore ARM64EC exit thunks.
					if ((!call.IsCallee(use) || (value != func)) && !HasExitThunk(call))
						return true;
				}
				// Consider any other instruction to be an escape. This has some weird consequences like no-op intrinsics being an escape or a store *to* a
				// function address being an escape.
				else if (user is Instruction)
					return true;
				else if (let global = user as GlobalValue)
				{
					// Ignore llvm.arm64ec.symbolmap; it doesn't lower to an actual address.
					if (global.Name == "llvm.arm64ec.symbolmap")
						continue;
					// Globals (for example, vtables) are escapes.
					return true;
				}
				// Constants which aren't a global are intermediate values; recursively analyze the users to see if they actually escape.
				else if (user is Constant)
					users.Add(user);
			}
		}
		return false;
	}

	public void EndModule()
	{
		let functions = scope List<MCSymbol>();
		let imports = scope List<MCSymbol>();
		for (let func in mPrinter.mModule.mFunctions)
		{
			if (!IsPossibleIndirectCallTarget(func))
				continue;
			let symbol = mPrinter.GetSymbol(func);
			// If F is a dllimport and has an "__imp_" symbol already defined, add the "__imp_" symbol to the .giats section.
			if ((func.mDLLStorage == .Import) && !symbol.mName.StartsWith("__imp_"))
			{
				if (let imported = mPrinter.mContext.LookupSymbol(scope $"__imp_{symbol.mName}"))
					imports.Add(imported);
			}
			// Add the function's symbol to the .gfids section. Note: For dllimport functions, MSVC sometimes does not add this symbol to the .gfids section,
			// but only adds the corresponding "__imp_" symbol to the .giats section. Here we always add the symbol to the .gfids section, since this does
			// not introduce security risks.
			functions.Add(symbol);
		}
		if (functions.IsEmpty && imports.IsEmpty && mLongjmpTargets.IsEmpty)
			return;
		let info = mPrinter.mContext.ObjectFileInfo;
		Emit(info.GFIDsSection, functions);
		Emit(info.GIATsSection, imports);
		Emit(info.GLJMPSection, mLongjmpTargets);
	}

	void Emit(MCSection section, List<MCSymbol> symbols)
	{
		mPrinter.mStreamer.SwitchSection(section);
		for (let symbol in symbols)
			mPrinter.mStreamer.EmitCOFFSymbolIndex(symbol);
	}
}
