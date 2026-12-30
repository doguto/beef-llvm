// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/Transforms/Utils/BuildLibCalls.cpp for calloc
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// Calls of library functions that the module may not have declared yet.
static class LibCalls
{
	/// A call of calloc(1, size) in front of a call of malloc(size), or null if there is no usable calloc.
	public static CallBase EmitCalloc(CallBase malloc, TargetLibraryInfo library)
	{
		let module = malloc.Module;
		// With arguments in registers, the declaration would need attributes that are not ported.
		if (!library.Has(.Calloc) || (module.GetModuleFlag("NumRegisterParameters") != null))
			return null;
		let name = library.GetName(.Calloc);
		let context = module.mContext;
		let sizeType = context.GetInt(library.GetSizeTSize(module));
		let type = context.GetFunction(context.GetPointer(malloc.mType.AddressSpace), scope IRType[](sizeType, sizeType), false);
		let existing = module.GetNamed(name);
		var func = existing as IRFunction;
		if ((existing != null) && ((func == null) || !library.IsValidPrototype(func.mValueType, .Calloc, module) || (func.mValueType != type)))
			return null;
		if (func == null)
			func = module.AddFunction(name, type);
		AddCallocAttributes(func);
		let size = malloc.GetOperand(0);
		if (size.mType != sizeType)
			return null;
		let call = scope FoldingBuilder(malloc).CreateCall(func, scope Value[](ConstantInt.Get(sizeType, 1), size), name);
		call.mCallingConv = func.mCallingConv;
		return call;
	}

	static void AddCallocAttributes(IRFunction func)
	{
		let context = func.Context;
		let attrs = scope AttrBuilder();
		attrs.AddAll(func.mAttributes.mFn);
		void AddMissing(AttrKind kind, uint64 value = 0)
		{
			if (!func.HasFnAttribute(kind))
				attrs.Add(new .(kind, value));
		}
		if (func.mModule.GetModuleFlag("RtLibUseGOT") != null)
			AddMissing(.NonLazyBind);
		if (!func.HasFnAttribute("alloc-family"))
			attrs.Add(new .(.String) { mKey = new .("alloc-family"), mString = new .("malloc") });
		AddMissing(.AllocKind, (.)(MemoryBuiltins.AllocFnKind.Alloc | .Zeroed));
		// Size and count are arguments 0 and 1.
		AddMissing(.AllocSize, 1);
		// Reads and writes inaccessible memory, which is location 1 with two bits for each.
		const uint64 cInaccessible = 3 << 2;
		let effects = func.GetFnAttribute(.Memory);
		attrs.Remove(.Memory);
		attrs.Add(new .(.Memory, (effects != null) ? effects.mInt & cInaccessible : cInaccessible));
		AddMissing(.NoUnwind);
		AddMissing(.WillReturn);
		AddMissing(.NoFree);
		func.mAttributes.mFn = attrs.Build(context);

		AttributeSet With(AttributeSet set, params Span<AttrKind> kinds)
		{
			let result = scope AttrBuilder();
			result.AddAll(set);
			for (let kind in kinds)
				result.Add(new .(kind));
			return result.Build(context);
		}
		func.mAttributes.mRet = With(func.mAttributes.mRet, .NoUndef, .NoAlias);
		for (int i < 2)
			func.mAttributes.SetParam(i, With(func.mAttributes.GetParam(i), .NoUndef));
	}
}
