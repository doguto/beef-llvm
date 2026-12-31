// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/Attributes.cpp (the rules for inlining, with those of llvm/include/llvm/IR/Attributes.td)
using System;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

static class InlineAttributes
{
	static bool AreDenormalModesCompatible(DenormalMode caller, DenormalMode callee) =>
		(caller == callee) || (callee == DenormalMode.Dynamic()) || ((callee.mInput == caller.mInput) && (callee.mOutput == .Dynamic)) ||
		((callee.mOutput == caller.mOutput) && (callee.mInput == .Dynamic));

	/// Whether code of one function may become part of the other.
	public static bool AreCompatible(IRFunction caller, IRFunction callee)
	{
		for (let kind in AttrKind[?](.SanitizeAddress, .SanitizeThread, .SanitizeType, .SanitizeMemory, .SanitizeHWAddress, .SanitizeMemTag,
			.SanitizeNumericalStability, .SanitizeRealtime, .SanitizeRealtimeBlocking, .SafeStack, .ShadowCallStack, .NoProfile))
		{
			if (caller.HasFnAttribute(kind) != callee.HasFnAttribute(kind))
				return false;
		}
		if (!AreDenormalModesCompatible(caller.GetDenormalMode(.Double), callee.GetDenormalMode(.Double)) ||
			!AreDenormalModesCompatible(caller.GetDenormalMode(.Single), callee.GetDenormalMode(.Single)))
			return false;
		if (callee.HasFnAttribute(.StrictFP) && !caller.HasFnAttribute(.StrictFP))
			return false;
		for (let key in StringView[?]("use-sample-profile", "sign-return-address", "sign-return-address-key", "branch-protection-pauth-lr"))
		{
			let a = caller.GetFnAttribute(key), b = callee.GetFnAttribute(key);
			if (((a == null) != (b == null)) || ((a != null) && (StringView(a.mString ?? "") != StringView(b.mString ?? ""))))
				return false;
		}
		return true;
	}

	static bool IsSet(IRFunction func, StringView key)
	{
		let attr = func.GetFnAttribute(key);
		return (attr != null) && (attr.mString != null) && (attr.mString == "true");
	}

	static void CopyAttribute(IRFunction caller, IRAttribute attr) => caller.AddFnAttr(attr.mKey, attr.mString ?? "");

	/// Makes the attributes of a function fit after code of the other one was put into it.
	public static void Merge(IRFunction caller, IRFunction callee)
	{
		for (let key in StringView[?]("less-precise-fpmad", "no-infs-fp-math", "no-nans-fp-math", "no-signed-zeros-fp-math"))
		{
			if (IsSet(caller, key) && !IsSet(callee, key))
				caller.AddFnAttr(key, "false");
		}
		if (callee.HasFnAttribute(.NoImplicitFloat) && !caller.HasFnAttribute(.NoImplicitFloat))
			caller.AddFnAttr(.NoImplicitFloat);
		for (let key in StringView[?]("no-jump-tables", "profile-sample-accurate"))
		{
			if (!IsSet(caller, key) && IsSet(callee, key))
				caller.AddFnAttr(key, "true");
		}
		if (callee.HasFnAttribute(.SpeculativeLoadHardening) && !caller.HasFnAttribute(.SpeculativeLoadHardening))
			caller.AddFnAttr(.SpeculativeLoadHardening);
		MergeStackProtector(caller, callee);

		let probe = callee.GetFnAttribute("probe-stack");
		if ((probe != null) && !caller.HasFnAttribute("probe-stack"))
			CopyAttribute(caller, probe);
		let probeSize = callee.GetFnAttribute("stack-probe-size");
		if (probeSize != null)
		{
			let own = caller.GetFnAttribute("stack-probe-size");
			if ((own == null) || (GetNumber(own) > GetNumber(probeSize)))
				CopyAttribute(caller, probeSize);
		}
		if (let own = caller.GetFnAttribute("min-legal-vector-width"))
		{
			let width = callee.GetFnAttribute("min-legal-vector-width");
			if (width == null)
				caller.RemoveFnAttr("min-legal-vector-width");
			else if (GetNumber(own) < GetNumber(width))
				CopyAttribute(caller, width);
		}
		if (callee.HasFnAttribute(.NullPointerIsValid) && !caller.HasFnAttribute(.NullPointerIsValid))
			caller.AddFnAttr(.NullPointerIsValid);
		if (caller.HasFnAttribute(.MustProgress) && !callee.HasFnAttribute(.MustProgress))
			caller.RemoveFnAttr(.MustProgress);
	}

	static uint64 GetNumber(IRAttribute attr) => uint64.Parse(attr.mString ?? "") case .Ok(let value) ? value : 0;

	/// The stronger protection wins if the caller has any.
	static void MergeStackProtector(IRFunction caller, IRFunction callee)
	{
		let kinds = AttrKind[?](.StackProtect, .StackProtectStrong, .StackProtectReq);
		int own = -1, other = -1;
		for (int i < kinds.Count)
		{
			if (caller.HasFnAttribute(kinds[i]))
				own = i;
			if (callee.HasFnAttribute(kinds[i]))
				other = i;
		}
		if ((own < 0) || (other <= own))
			return;
		for (let kind in kinds)
			caller.RemoveFnAttr(kind);
		caller.AddFnAttr(kinds[other]);
	}
}
