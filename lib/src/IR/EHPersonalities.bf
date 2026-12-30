// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/EHPersonalities.cpp and llvm/include/llvm/IR/EHPersonalities.h
using System;
using BeefLLVM.IR;

namespace BeefLLVM.IR;

/// The runtime functions that decide where exceptions are caught.
enum EHPersonality
{
	case Unknown, GNU_Ada, GNU_C, GNU_C_SjLj, GNU_CXX, GNU_CXX_SjLj, GNU_ObjC, MSVC_X86SEH, MSVC_TableSEH, MSVC_CXX, CoreCLR, Rust, Wasm_CXX,
		XL_CXX, ZOS_CXX;

	public static Self Classify(Value personality)
	{
		let func = personality?.StripPointerCasts() as GlobalValue;
		if ((func == null) || (func.mValueType == null) || !func.mValueType.IsFunction)
			return .Unknown;
		var name = func.Name;
		// ARM64EC function symbols have a prefix.
		if (func.mModule.mTargetTriple.StartsWith("arm64ec") && name.StartsWith('#'))
			name.RemoveFromStart(1);
		switch (name)
		{
		case "__gnat_eh_personality": return .GNU_Ada;
		case "__gxx_personality_v0", "__gxx_personality_seh0": return .GNU_CXX;
		case "__gxx_personality_sj0": return .GNU_CXX_SjLj;
		case "__gcc_personality_v0", "__gcc_personality_seh0": return .GNU_C;
		case "__gcc_personality_sj0": return .GNU_C_SjLj;
		case "__objc_personality_v0": return .GNU_ObjC;
		case "_except_handler3", "_except_handler4": return .MSVC_X86SEH;
		case "__C_specific_handler": return .MSVC_TableSEH;
		case "__CxxFrameHandler3": return .MSVC_CXX;
		case "ProcessCLRException": return .CoreCLR;
		case "__gxx_wasm_personality_v0": return .Wasm_CXX;
		case "__xlcxx_personality_v1": return .XL_CXX;
		case "__zos_cxx_personality_v2": return .ZOS_CXX;
		// Rust mangles the name.
		default: return name.EndsWith("rust_eh_personality") ? .Rust : .Unknown;
		}
	}

	/// Catches exceptions that no call throws. Unknown personalities are assumed not to.
	public bool IsAsynchronous => (this == .MSVC_X86SEH) || (this == .MSVC_TableSEH);
	/// Handlers are funclets.
	public bool IsFunclet => (this == .MSVC_CXX) || (this == .MSVC_X86SEH) || (this == .MSVC_TableSEH) || (this == .CoreCLR);
	/// Uses scoped instructions such as catchpad.
	public bool IsScoped => IsFunclet || (this == .Wasm_CXX);
	/// Does nothing in functions without invoke.
	public bool IsNoOpWithoutInvoke => this != .Unknown;

	/// An invoke of a function that does not throw can become a call.
	public static bool CanSimplifyInvokeNoUnwind(IRFunction func) =>
		(func.mModule.GetModuleFlag("eh-asynch") == null) && !Classify(func.Personality).IsAsynchronous;
}
