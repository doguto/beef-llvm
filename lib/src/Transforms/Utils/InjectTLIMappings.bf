// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/InjectTLIMappings.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms.Utils;

/// Names the vector variants that the vector library has in attributes of calls, and declares them.
class InjectTLIMappingsPass : FunctionPass
{
	static void AddVariantDeclaration(CallBase call, VecDesc description, StringView mangledName)
	{
		let module = call.Module;
		let info = VFInfo.Demangle(mangledName, call.mFunctionType);
		defer delete info;
		let func = module.AddFunction(description.mVectorName, info.CreateFunctionType(call.mFunctionType));
		func.CopyAttributesFrom(call.CalledFunction);
		// Make function declaration (without a body) "sticky" in the IR by listing it in the @llvm.compiler.used intrinsic.
		ModuleUtils.AppendToCompilerUsed(module, func);
	}

	static void AddMappings(TargetLibraryInfo library, CallBase call)
	{
		// This is needed to make sure we don't query the TLI for calls to bitcast of function pointers.
		if (call.IsNoBuiltin || (call.CalledFunction == null))
			return;
		let scalarName = call.CalledFunction.Name;
		// Nothing to be done if the TLI thinks the function is not vectorizable.
		if (!library.IsFunctionVectorizable(scalarName))
			return;
		let mappings = scope String(), known = VFDatabase.GetVariantNames(call, .. scope .());
		for (let name in known)
			mappings..Append(name).Append(',');
		// All VFs in the TLI are powers of 2.
		let widest = library.GetWidestLanes(scalarName);
		for (let isMasked in bool[?](false, true))
		{
			for (int lanes = 2; lanes <= widest; lanes *= 2)
			{
				let found = library.GetVectorMapping(scalarName, lanes, isMasked);
				if (!found.HasValue || found.Value.mVectorName.IsEmpty)
					continue;
				let mangledName = scope String();
				found.Value.GetMangledName(mangledName);
				if (!known.Contains(mangledName))
					mappings..Append(mangledName).Append(',');
				if (call.Module.GetFunction(found.Value.mVectorName) == null)
					AddVariantDeclaration(call, found.Value, mangledName);
			}
		}
		if (mappings.IsEmpty)
			return;
		mappings.RemoveFromEnd(1);
		call.AddFnAttr(VFDatabase.cAttribute, mappings);
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let library = analyses.Get<TargetLibraryInfo>(func);
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			for (let inst in block.Instructions)
			{
				if (inst.mOpcode == .Call)
					AddMappings(library, (CallBase)inst);
			}
		}
		// Even if the pass adds IR attributes, the analyses are preserved.
		return .All();
	}
}
