// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/Verifier.cpp: attributes
using System;
using System.Collections;

namespace BeefLLVM.IR;

extension Verifier
{
	typealias ExclusivePair = (AttrKind mFirst, AttrKind mSecond, StringView mText);
	typealias SizeArgument = (StringView mName, uint32 mIndex);

	const StringView[?] cBooleanAttributes = .("marked_for_windows_hot_patching", "allow_direct_access_in_hot_patch_function", "less-precise-fpmad",
		"no-infs-fp-math", "no-nans-fp-math", "no-signed-zeros-fp-math", "no-jump-tables", "no-inline-line-tables", "profile-sample-accurate",
		"use-sample-profile", "loader-replaceable");

	static bool Has(AttributeSet attrs, AttrKind kind) => (attrs != null) && (attrs.Get(kind) != null);
	static bool Has(AttributeSet attrs, StringView key) => (attrs != null) && (attrs.Get(key) != null);

	static bool HasAnywhere(AttributeList attrs, AttrKind kind)
	{
		if (attrs.HasFn(kind) || attrs.HasRet(kind))
			return true;
		for (int i < attrs.mParams.Count)
		{
			if (attrs.HasParam(i, kind))
				return true;
		}
		return false;
	}

	/// Reports a problem with an attribute, whose text goes between the two parts of the message.
	void FailAttribute(StringView before, IRAttribute attr, StringView after, Value subject)
	{
		let message = scope String(before);
		attr.Print(message, false, scope TypePrinter());
		message.Append(after);
		Fail(message, subject);
	}

	void VerifyBooleanAttributes(AttributeSet attrs)
	{
		for (let attr in attrs.mAttrs)
		{
			if ((attr.mKind != .String) || attr.mString.IsEmpty || (attr.mString == "true") || (attr.mString == "false"))
				continue;
			for (let name in cBooleanAttributes)
			{
				if (name == attr.mKey)
					Fail(scope $"invalid value for '{name}' attribute: {attr.mString}");
			}
		}
	}

	/// An attribute that cannot be used on values of a type.
	public static bool IsIncompatible(AttrKind kind, IRAttribute attr, IRType type)
	{
		switch (kind)
		{
		case .AllocAlign, .SExt, .ZExt: return !type.IsInteger;
		case .Range: return !type.IsIntOrIntVector || (attr.mBounds[0].Width != type.ScalarType.BitWidth);
		case .NoAlias, .NonNull, .ReadNone, .ReadOnly, .Dereferenceable, .DereferenceableOrNull, .Writable, .DeadOnUnwind, .Initializes, .Captures,
			.DeadOnReturn, .Nest, .SwiftError, .Preallocated, .InAlloca, .ByVal, .StructRet, .ByRef, .ElementType, .AllocatedPointer:
			return !type.IsPointer;
		case .Alignment: return !type.IsPtrOrPtrVector;
		case .NoFPClass: return !IsFloatingPointResult(type);
		case .NoUndef: return type.IsVoid;
		default: return false;
		}
	}

	/// Floating point, or an array or struct of equal floating point types.
	static bool IsFloatingPointResult(IRType type)
	{
		var element = type;
		if (type.IsStruct)
		{
			if (!type.mLiteral || type.mPacked || type.mContained.IsEmpty)
				return false;
			element = type.mContained[0];
			for (let field in type.mContained)
			{
				if (field != element)
					return false;
			}
		}
		else
		{
			while (element.IsArray)
				element = element.ElementType;
		}
		return element.IsFPOrFPVector;
	}

	void VerifyParameterAttributes(AttributeSet attrs, IRType type, Value subject)
	{
		if (attrs == null)
			return;
		VerifyBooleanAttributes(attrs);
		for (let attr in attrs.mAttrs)
		{
			if ((attr.mKind != .String) && !attr.mKind.AppliesToParam)
			{
				FailAttribute("Attribute '", attr, "' does not apply to parameters", subject);
				return;
			}
		}
		if (Has(attrs, .ImmArg))
			Check!(attrs.mAttrs.Count - (Has(attrs, .Range) ? 1 : 0) == 1,
				"Attribute 'immarg' is incompatible with other attributes except the 'range' attribute", subject);
		int count = Has(attrs, .StructRet) || Has(attrs, .InReg) ? 1 : 0;
		for (let kind in AttrKind[?](.ByVal, .InAlloca, .Preallocated, .Nest, .ByRef))
			count += Has(attrs, kind) ? 1 : 0;
		Check!(count <= 1, "Attributes 'byval', 'inalloca', 'preallocated', 'inreg', 'nest', 'byref', and 'sret' are incompatible!", subject);
		for (let (first, second, text) in ExclusivePair[?]((.InAlloca, .ReadOnly, "'inalloca and readonly'"),
			(.StructRet, .Returned, "'sret and returned'"), (.ZExt, .SExt, "'zeroext and signext'"), (.ReadNone, .ReadOnly, "'readnone and readonly'"),
			(.ReadNone, .WriteOnly, "'readnone and writeonly'"), (.ReadOnly, .WriteOnly, "'readonly and writeonly'"),
			(.NoInline, .AlwaysInline, "'noinline and alwaysinline'"), (.Writable, .ReadNone, "writable and readnone"),
			(.Writable, .ReadOnly, "writable and readonly")))
		{
			if (Has(attrs, first) && Has(attrs, second))
			{
				Fail(scope $"Attributes {text} are incompatible!", subject);
				return;
			}
		}
		for (let attr in attrs.mAttrs)
		{
			if ((attr.mKind != .String) && IsIncompatible(attr.mKind, attr, type))
			{
				FailAttribute("Attribute '", attr, "' applied to incompatible type!", subject);
				return;
			}
		}
		if (type.IsPointer)
		{
			let align = attrs.Get(.Alignment);
			Check!((align == null) || (align.mInt <= cMaxAlign), "huge alignment values are unsupported", subject);
			for (let kind in AttrKind[?](.ByVal, .ByRef, .InAlloca, .Preallocated))
			{
				let attr = attrs.Get(kind);
				if (attr == null)
					continue;
				if (!attr.mType.IsSized)
				{
					Fail(scope $"Attribute '{kind.Name}' does not support unsized types!", subject);
					return;
				}
				if (kind == .ByVal)
					Check!(!ContainsTargetExt(attr.mType, scope (target) => !CanBeLocal(target), scope .()),
						"'byval' argument has illegal target extension type", subject);
				if (mLayout.AllocSize(attr.mType) >= (uint64)1 << 32)
				{
					Fail(scope $"huge '{kind.Name}' arguments are unsupported", subject);
					return;
				}
			}
		}
		if (let initializes = attrs.Get(.Initializes))
		{
			let bounds = initializes.mBounds;
			Check!(!bounds.IsEmpty, "Attribute 'initializes' does not support empty list", subject);
			bool isOrdered = true;
			for (int i = 0; i < bounds.Count; i += 2)
				isOrdered &= bounds[i].SLt(bounds[i + 1]) && ((i == 0) || bounds[i - 1].SLt(bounds[i]));
			Check!(isOrdered, "Attribute 'initializes' does not support unordered ranges", subject);
		}
		if (let classes = attrs.Get(.NoFPClass))
		{
			Check!(classes.mInt != 0, "Attribute 'nofpclass' must have at least one test bit set", subject);
			Check!((classes.mInt & ~(uint64)0x3FF) == 0, "Invalid value for 'nofpclass' test mask", subject);
		}
	}

	void VerifyUnsignedAttribute(AttributeSet attrs, StringView key, Value subject)
	{
		let attr = attrs.Get(key);
		if (attr == null)
			return;
		bool isNumber = !attr.mString.IsEmpty;
		uint64 number = 0;
		for (let c in attr.mString.RawChars)
		{
			isNumber &= c.IsDigit;
			number = Math.Min(number * 10 + (uint64)(c - '0'), (uint64)uint32.MaxValue + 1);
		}
		if (!isNumber || (number > uint32.MaxValue))
			Fail(scope $"\"{key}\" takes an unsigned integer: {attr.mString}", subject);
	}

	/// Checks that a string attribute, if present, has one of a few values.
	void VerifyChoice(AttributeSet attrs, StringView key, Value subject, params Span<StringView> choices)
	{
		let attr = attrs.Get(key);
		if (attr == null)
			return;
		for (let choice in choices)
		{
			if (attr.mString == choice)
				return;
		}
		Fail(scope $"invalid value for '{key}' attribute: {attr.mString}", subject);
	}

	void VerifyDenormalMode(AttributeSet attrs, StringView key, Value subject)
	{
		let attr = attrs.Get(key);
		if (attr == null)
			return;
		bool IsMode(StringView text)
		{
			switch (text)
			{
			case "", "ieee", "preserve-sign", "positive-zero", "dynamic": return true;
			default: return false;
			}
		}
		let comma = attr.mString.IndexOf(',');
		let output = (comma >= 0) ? attr.mString.Substring(0, comma) : attr.mString;
		let input = (comma >= 0) ? attr.mString.Substring(comma + 1) : "";
		if (!IsMode(output) || !IsMode(input))
			Fail(scope $"invalid value for '{key}' attribute: {attr.mString}", subject);
	}

	void VerifyFunctionAttributes(IRType functionType, AttributeList attributes, Value subject, bool isIntrinsic, bool isInlineAsm)
	{
		if (attributes.mRet != null)
		{
			for (let attr in attributes.mRet.mAttrs)
			{
				if ((attr.mKind != .String) && !attr.mKind.AppliesToReturn)
				{
					FailAttribute("Attribute '", attr, "' does not apply to function return values", subject);
					return;
				}
			}
			VerifyParameterAttributes(attributes.mRet, functionType.ReturnType, subject);
		}
		let seen = scope HashSet<AttrKind>();
		for (int i < functionType.NumParams)
		{
			let attrs = attributes.GetParam(i);
			if (attrs == null)
				continue;
			let type = functionType.GetParam(i);
			if (!isIntrinsic)
			{
				Check!(!Has(attrs, .ImmArg), "immarg attribute only applies to intrinsics", subject);
				Check!(isInlineAsm || !Has(attrs, .ElementType), "Attribute 'elementtype' can only be applied to intrinsics and inline asm.", subject);
			}
			VerifyParameterAttributes(attrs, type, subject);
			if (Has(attrs, .Nest))
				Check!(seen.Add(.Nest), "More than one parameter has attribute nest!", subject);
			if (Has(attrs, .Returned))
			{
				Check!(seen.Add(.Returned), "More than one parameter has attribute returned!", subject);
				Check!(CanLosslesslyBitCast(type, functionType.ReturnType), "Incompatible argument and return types for 'returned' attribute", subject);
			}
			if (Has(attrs, .StructRet))
			{
				Check!(seen.Add(.StructRet), "Cannot have multiple 'sret' parameters!", subject);
				Check!(i <= 1, "Attribute 'sret' is not on first or second parameter!", subject);
			}
			if (Has(attrs, .SwiftSelf))
				Check!(seen.Add(.SwiftSelf), "Cannot have multiple 'swiftself' parameters!", subject);
			if (Has(attrs, .SwiftAsync))
				Check!(seen.Add(.SwiftAsync), "Cannot have multiple 'swiftasync' parameters!", subject);
			if (Has(attrs, .SwiftError))
				Check!(seen.Add(.SwiftError), "Cannot have multiple 'swifterror' parameters!", subject);
			if (Has(attrs, .InAlloca))
				Check!(i == functionType.NumParams - 1, "inalloca isn't on the last parameter!", subject);
		}

		let attrs = attributes.mFn;
		if (attrs == null)
			return;
		VerifyBooleanAttributes(attrs);
		for (let attr in attrs.mAttrs)
		{
			if ((attr.mKind != .String) && !attr.mKind.AppliesToFunction)
			{
				FailAttribute("Attribute '", attr, "' does not apply to functions!", subject);
				return;
			}
		}
		Check!(!(Has(attrs, .NoInline) && Has(attrs, .AlwaysInline)), "Attributes 'noinline and alwaysinline' are incompatible!", subject);
		if (Has(attrs, .OptimizeNone))
		{
			Check!(Has(attrs, .NoInline), "Attribute 'optnone' requires 'noinline'!", subject);
			Check!(!Has(attrs, .OptimizeForSize), "Attributes 'optsize and optnone' are incompatible!", subject);
			Check!(!Has(attrs, .MinSize), "Attributes 'minsize and optnone' are incompatible!", subject);
			Check!(!Has(attrs, .OptimizeForDebugging), "Attributes 'optdebug and optnone' are incompatible!", subject);
		}
		Check!(!(Has(attrs, .SanitizeRealtime) && Has(attrs, .SanitizeRealtimeBlocking)),
			"Attributes 'sanitize_realtime and sanitize_realtime_blocking' are incompatible!", subject);
		if (Has(attrs, .OptimizeForDebugging))
		{
			Check!(!Has(attrs, .OptimizeForSize), "Attributes 'optsize and optdebug' are incompatible!", subject);
			Check!(!Has(attrs, .MinSize), "Attributes 'minsize and optdebug' are incompatible!", subject);
		}
		let memory = attrs.Get(.Memory);
		Check!(!HasAnywhere(attributes, .Writable) || (memory == null) || ((memory.mInt & 2) != 0),
			"Attribute writable and memory without argmem: write are incompatible!", subject);
		Check!(!(Has(attrs, "aarch64_pstate_sm_enabled") && Has(attrs, "aarch64_pstate_sm_compatible")),
			"Attributes 'aarch64_pstate_sm_enabled and aarch64_pstate_sm_compatible' are incompatible!", subject);
		int CountOf(params Span<StringView> keys)
		{
			int count = 0;
			for (let key in keys)
				count += Has(attrs, key) ? 1 : 0;
			return count;
		}
		Check!(CountOf("aarch64_new_za", "aarch64_in_za", "aarch64_inout_za", "aarch64_out_za", "aarch64_preserves_za", "aarch64_za_state_agnostic") <= 1,
			"Attributes 'aarch64_new_za', 'aarch64_in_za', 'aarch64_out_za', 'aarch64_inout_za', 'aarch64_preserves_za' and 'aarch64_za_state_agnostic' are mutually exclusive", subject);
		Check!(CountOf("aarch64_new_zt0", "aarch64_in_zt0", "aarch64_inout_zt0", "aarch64_out_zt0", "aarch64_preserves_zt0", "aarch64_za_state_agnostic") <= 1,
			"Attributes 'aarch64_new_zt0', 'aarch64_in_zt0', 'aarch64_out_zt0', 'aarch64_inout_zt0', 'aarch64_preserves_zt0' and 'aarch64_za_state_agnostic' are mutually exclusive", subject);
		if (Has(attrs, .JumpTable))
		{
			let global = subject as GlobalValue;
			Check!((global != null) && (global.mUnnamedAddr == .Global), "Attribute 'jumptable' requires 'unnamed_addr'", subject);
		}
		if (let sizes = attrs.Get(.AllocSize))
		{
			for (let (name, index) in SizeArgument[?](("element size", (uint32)(sizes.mInt >> 32)), ("number of elements", (uint32)sizes.mInt)))
			{
				if ((name == "number of elements") && (index == IRAttribute.cAbsent))
					break;
				if (index >= functionType.NumParams)
				{
					Fail(scope $"'allocsize' {name} argument is out of bounds", subject);
					return;
				}
				if (!functionType.GetParam(index).IsInteger)
				{
					Fail(scope $"'allocsize' {name} argument must refer to an integer parameter", subject);
					return;
				}
			}
		}
		const uint64 cAlloc = 1;
		const uint64 cRealloc = 2;
		const uint64 cFree = 4;
		const uint64 cUninitialized = 8;
		const uint64 cZeroed = 16;
		const uint64 cAligned = 32;
		if (let kind = attrs.Get(.AllocKind))
		{
			let type = kind.mInt & (cAlloc | cRealloc | cFree);
			if ((type != cAlloc) && (type != cRealloc) && (type != cFree))
				Fail("'allockind()' requires exactly one of alloc, realloc, and free");
			if ((type == cFree) && ((kind.mInt & (cUninitialized | cZeroed | cAligned)) != 0))
				Fail("'allockind(\"free\")' doesn't allow uninitialized, zeroed, or aligned modifiers.");
			if ((kind.mInt & (cUninitialized | cZeroed)) == (cUninitialized | cZeroed))
				Fail("'allockind()' can't be both zeroed and uninitialized");
		}
		if (let zeroed = attrs.Get("alloc-variant-zeroed"))
		{
			Check!(!zeroed.mString.IsEmpty, "'alloc-variant-zeroed' must not be empty");
			if (let variant = mModule.GetNamed(zeroed.mString) as IRFunction)
			{
				let family = attrs.Get("alloc-family");
				let variantAttrs = variant.mAttributes.mFn;
				let variantFamily = variantAttrs?.Get("alloc-family");
				Check!((family == null) || ((variantFamily != null) && (variantFamily.mString == family.mString)),
					"'alloc-variant-zeroed' must name a function belonging to the same 'alloc-family'");
				let variantKind = variantAttrs?.Get(.AllocKind);
				Check!((variantKind != null) && ((variantKind.mInt & cZeroed) != 0),
					"'alloc-variant-zeroed' must name a function with 'allockind(\"zeroed\")'");
				Check!(functionType == variant.FunctionType, "'alloc-variant-zeroed' must name a function with the same signature");
			}
		}
		if (let vscale = attrs.Get(.VScaleRange))
		{
			let min = (uint32)(vscale.mInt >> 32);
			let max = (uint32)vscale.mInt;
			let hasMax = (max != IRAttribute.cAbsent) && (max != 0);
			if (min == 0)
				Fail("'vscale_range' minimum must be greater than 0", subject);
			else if ((min & (min - 1)) != 0)
				Fail("'vscale_range' minimum must be power-of-two value", subject);
			if (hasMax && (min > max))
				Fail("'vscale_range' minimum cannot be greater than maximum", subject);
			else if (hasMax && ((max & (max - 1)) != 0))
				Fail("'vscale_range' maximum must be power-of-two value", subject);
		}
		VerifyChoice(attrs, "frame-pointer", subject, "all", "non-leaf", "none", "reserved", "non-leaf-no-reserve");
		VerifyUnsignedAttribute(attrs, "patchable-function-prefix", subject);
		VerifyUnsignedAttribute(attrs, "patchable-function-entry", subject);
		if (let section = attrs.Get("patchable-function-entry-section"))
			Check!(!section.mString.IsEmpty, "\"patchable-function-entry-section\" must not be empty");
		VerifyUnsignedAttribute(attrs, "warn-stack-size", subject);
		VerifyChoice(attrs, "sign-return-address", subject, "none", "all", "non-leaf");
		VerifyChoice(attrs, "sign-return-address-key", subject, "a_key", "b_key");
		if (Has(attrs, "sign-return-address-key") && !Has(attrs, "sign-return-address"))
			Fail("'sign-return-address-key' present without `sign-return-address`");
		VerifyChoice(attrs, "branch-target-enforcement", subject, "", "true", "false");
		VerifyChoice(attrs, "branch-protection-pauth-lr", subject, "", "true", "false");
		VerifyChoice(attrs, "guarded-control-stack", subject, "", "true", "false");
		if (let variant = attrs.Get("vector-function-abi-variant"))
		{
			let info = VFInfo.Demangle(variant.mString, functionType);
			if (info == null)
				Fail(scope $"invalid name for a VFABI variant: {variant.mString}", subject);
			delete info;
		}
		VerifyDenormalMode(attrs, "denormal-fp-math", subject);
		VerifyDenormalMode(attrs, "denormal-fp-math-f32", subject);
		if (let format = attrs.Get("modular-format"))
		{
			let parts = scope List<StringView>(format.mString.Split(','));
			Check!(parts.Count >= 5, "modular-format attribute requires at least 5 arguments", subject);
			Check!(uint32.Parse(parts[2]) case .Ok(let first), "modular-format attribute first arg index is not an integer", subject);
			let index = uint32.Parse(parts[2]).Value;
			Check!((index > 0) && (index <= functionType.NumParams + (functionType.mVarArg ? 1 : 0)),
				"modular-format attribute first arg index is out of bounds", subject);
		}
		if (let features = attrs.Get("target-features"))
		{
			if (!features.mString.IsEmpty)
			{
				for (let feature in features.mString.Split(','))
				{
					if (feature.IsEmpty)
						Fail("target-features attribute should not contain an empty string");
					else if (!feature.StartsWith('+') && !feature.StartsWith('-'))
					{
						Fail(scope $"target feature '{feature}' must start with a '+' or '-'", subject);
						return;
					}
				}
			}
		}
	}

	public static bool CanLosslesslyBitCast(IRType from, IRType to)
	{
		if (from == to)
			return true;
		if (!from.IsFirstClass || !to.IsFirstClass)
			return false;
		if (from.IsVector && to.IsVector)
			return (from.PrimitiveSizeInBits == to.PrimitiveSizeInBits) && (from.IsScalableVector == to.IsScalableVector);
		return ((from.mKind == .FixedVector) && (to.mKind == .X86AMX) && (from.PrimitiveSizeInBits == 8192)) ||
			((from.mKind == .X86AMX) && (to.mKind == .FixedVector) && (to.PrimitiveSizeInBits == 8192));
	}

	/// Whether the attribute cannot be used on a value of the type. There are attributes that are safe to drop then and others
	/// that are not.
	public static bool IsTypeIncompatible(IRAttribute attr, IRType type, bool safeToDrop, bool unsafeToDrop)
	{
		if (!Verifier.IsIncompatible(attr.mKind, attr, type))
			return false;
		switch (attr.mKind)
		{
		case .SExt, .ZExt, .Nest, .SwiftError, .Preallocated, .InAlloca, .ByVal, .StructRet, .ByRef, .ElementType, .AllocatedPointer:
			return unsafeToDrop;
		case .Range:
			// Always reported for an integer of a different size.
			return safeToDrop || type.IsIntOrIntVector;
		default:
			return safeToDrop;
		}
	}

	public static AttributeSet WithoutTypeIncompatible(AttributeSet set, IRType type, bool unsafeToDrop, Context context)
	{
		if (set == null)
			return null;
		let builder = scope AttrBuilder();
		for (let attr in set.mAttrs)
		{
			if (!IsTypeIncompatible(attr, type, true, unsafeToDrop))
				builder.AddCopy(attr);
		}
		return builder.IsEmpty ? null : builder.Build(context);
	}
}
