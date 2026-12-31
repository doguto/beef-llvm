// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLoweringCall.cpp (the guard of the stack protector)
using System;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.TargetParser;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	/// These systems keep the guard at a fixed place in thread-local storage.
	bool HasStackGuardSlotTLS
	{
		get
		{
			let triple = Triple(mSubtarget.mTriple);
			return triple.IsOSGlibc || triple.IsMusl || triple.IsAndroid || triple.mOS.StartsWith("fuchsia");
		}
	}

	public override Value GetIRStackGuard(Module module)
	{
		if (!HasStackGuardSlotTLS)
			return null;
		let context = module.mContext;
		let is64Bit = Triple(mSubtarget.mTriple).IsX86_64;
		var space = (!is64Bit || (mTM.mCodeModel == .Kernel)) ? X86AS.GS : X86AS.FS;
		Value At(int64 offset, int space) =>
			ConstantFold.GetCast(.IntToPtr, context.GetInt(context.Int32Type, (uint64)offset), context.GetPointer(space));
		if (Triple(mSubtarget.mTriple).mOS.StartsWith("fuchsia"))
			return At(0x10, space);

		// Options may change the place.
		let offset = (module.GetModuleFlag("stack-protector-guard-offset") as ConstantInt)?.mValue.SExtValue ?? (is64Bit ? 0x28 : 0x14);
		let register = StackProtector.GetStringFlag(module, "stack-protector-guard-reg");
		if (register == "fs")
			space = X86AS.FS;
		else if (register == "gs")
			space = X86AS.GS;
		let symbol = StackProtector.GetStringFlag(module, "stack-protector-guard-symbol");
		if (symbol.IsEmpty)
			return At(offset, space);
		if (let known = module.GetNamed(symbol) as GlobalVariable)
			return known;
		let guard = module.AddGlobal(symbol, context.Int64Type, false, .External, null, space);
		guard.mDSOLocal = StackProtector.HasDirectAccessToExternalData(module);
		return guard;
	}

	public override Value GetSafeStackPointerLocation(FoldingBuilder builder)
	{
		let triple = Triple(mSubtarget.mTriple);
		int64 offset;
		if (triple.IsAndroid)
			offset = triple.IsX86_64 ? 0x48 : 0x24;
		else if (triple.mOS.StartsWith("fuchsia"))
			offset = 0x18;
		else
			return base.GetSafeStackPointerLocation(builder);
		// Kernels keep their data in the other segment, and so do 32-bit programs.
		let space = (!triple.IsX86_64 || (mTM.mCodeModel == .Kernel)) ? X86AS.GS : X86AS.FS;
		let context = builder.mContext;
		return ConstantFold.GetCast(.IntToPtr, context.GetInt(context.Int32Type, (uint64)offset), context.GetPointer(space));
	}

	public override void InsertSSPDeclarations(Module module)
	{
		let mode = StackProtector.GetStringFlag(module, "stack-protector-guard");
		if ((mode.IsEmpty || (mode == "tls")) && HasStackGuardSlotTLS)
			return;
		base.InsertSSPDeclarations(module);
	}
}
