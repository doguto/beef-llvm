// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of AttributeSet::intersectWith and AttributeList::intersectWith in llvm/lib/IR/Attributes.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

extension AttrKind
{
	/// Whether an attribute that only one of two calls has may be dropped.
	public bool CanDropInIntersection
	{
		get
		{
			switch (this)
			{
			case .AllocAlign, .AllocatedPointer, .NoUndef, .Cold, .Hot, .InlineHint, .NoAlias, .NoCallback, .NoCreateUndefOrPoison, .NoDivergenceSource,
				.NoFree, .DeadOnUnwind, .DeadOnReturn, .NonNull, .NoRecurse, .NoReturn, .NoSync, .NoUnwind, .ReadNone, .ReadOnly, .Returned,
				.Speculatable, .WillReturn, .Writable, .WriteOnly, .MustProgress,
				.Dereferenceable, .DereferenceableOrNull, .Alignment, .Memory, .Captures, .NoFPClass, .Range:
				return true;
			default: return false;
			}
		}
	}
}

extension AttributeSet
{
	/// Puts what holds for both sets into result. Fails when a difference changes the meaning of a call.
	public static bool Intersect(Context context, AttributeSet a, AttributeSet b, out AttributeSet result)
	{
		result = a;
		if (a == b)
			return true;
		let attrs = scope AttrBuilder();
		for (let pair in AttributeSet[?](a, b))
		{
			if (pair == null)
				continue;
			let other = (pair == a) ? b : a;
			for (let attr in pair.mAttrs)
			{
				IRAttribute match = null;
				if (other != null)
					match = (attr.mKind == .String) ? other.Get(attr.mKey) : other.Get(attr.mKind);
				if (match == null)
				{
					if ((attr.mKind == .String) || !attr.mKind.CanDropInIntersection)
						return false;
					continue;
				}
				// Attributes that both have are handled once.
				if (pair == b)
					continue;
				switch (attr.mKind)
				{
				case .Dereferenceable, .DereferenceableOrNull, .Alignment:
					attrs.Add(new IRAttribute(attr.mKind, Math.Min(attr.mInt, match.mInt)));
				case .Memory, .Captures: attrs.Add(new IRAttribute(attr.mKind, attr.mInt | match.mInt));
				case .NoFPClass:
					let classes = attr.mInt & match.mInt;
					if (classes != 0)
						attrs.Add(new IRAttribute(attr.mKind, classes));
				case .Range:
					let both = ConstantRange(attr.mBounds[0], attr.mBounds[1]).UnionWith(ConstantRange(match.mBounds[0], match.mBounds[1]));
					if (!both.IsFullSet)
					{
						let range = new IRAttribute(.Range) { mType = attr.mType, mBounds = new .() };
						range.mBounds.Add(both.Lower);
						range.mBounds.Add(both.Upper);
						attrs.Add(range);
					}
				default:
					if (!IsSame(attr, match))
						return false;
					attrs.AddCopy(attr);
				}
			}
		}
		if ((a?.Get(.ByVal) != null) && ((a.Get(.Alignment)?.mInt ?? 0) != (b.Get(.Alignment)?.mInt ?? 0)))
			return false;
		result = attrs.Build(context);
		return true;
	}

	static bool IsSame(IRAttribute a, IRAttribute b)
	{
		if ((a.mInt != b.mInt) || (a.mType != b.mType) || !(a.mString ?? "").Equals(b.mString ?? ""))
			return false;
		if ((a.mBounds?.Count ?? 0) != (b.mBounds?.Count ?? 0))
			return false;
		for (int i < (a.mBounds?.Count ?? 0))
		{
			if (a.mBounds[i] != b.mBounds[i])
				return false;
		}
		return true;
	}
}

extension CallBase
{
	/// Keeps the attributes that hold for both calls. Changes nothing if that is not possible.
	public bool TryIntersectAttributes(CallBase other)
	{
		let context = Context;
		if (!AttributeSet.Intersect(context, mAttributes.mFn, other.mAttributes.mFn, let fn))
			return false;
		if (!AttributeSet.Intersect(context, mAttributes.mRet, other.mAttributes.mRet, let ret))
			return false;
		let sets = scope List<AttributeSet>();
		for (int i < Math.Max(mAttributes.mParams.Count, other.mAttributes.mParams.Count))
		{
			if (!AttributeSet.Intersect(context, mAttributes.GetParam(i), other.mAttributes.GetParam(i), let set))
				return false;
			sets.Add(set);
		}
		mAttributes.mFn = fn;
		mAttributes.mRet = ret;
		mAttributes.mParams.Clear();
		mAttributes.mParams.AddRange(sets);
		return true;
	}
}
