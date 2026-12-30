// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/DAGISelMatcherOpt.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Makes the matchers shorter, and lets patterns share the checks they have in common.
class MatcherOptimizer
{
	CodeGenDAGPatterns mPatterns;
	ValueTypes mTypes;

	public this(CodeGenDAGPatterns patterns)
	{
		mPatterns = patterns;
		mTypes = patterns.mTypes;
	}

	public void Run(ref Matcher matcher)
	{
		Contract(ref matcher);
		Factor(ref matcher);
	}

	Matcher Create(Matcher.Kind kind, Matcher next)
	{
		let matcher = new:(mPatterns.mAlloc) Matcher(kind);
		matcher.mNext = next;
		return matcher;
	}

	Matcher CreateScope(Span<Matcher> children)
	{
		let matcher = Create(.Scope, null);
		matcher.mChildren = mPatterns.Copy(children);
		return matcher;
	}

	// Merging matchers that follow each other

	/// Creates the form of a matcher that works on a child of the current node. Null if there is none.
	Matcher ToChildForm(int32 index, Matcher matcher)
	{
		Matcher.Kind kind;
		switch (matcher.mKind)
		{
		case .RecordNode:
			if (index >= 8)
				return null;
			kind = .RecordChild;
		case .CheckType:
			if ((index >= 8) || (matcher.mIndex != 0))
				return null;
			kind = .CheckChildType;
		case .CheckSame:
			if (index >= 4)
				return null;
			kind = .CheckChildSame;
		case .CheckInteger:
			if (index >= 5)
				return null;
			kind = .CheckChildInteger;
		case .CheckCondCode:
			if (index != 2)
				return null;
			kind = .CheckChild2CondCode;
		default:
			return null;
		}
		let form = Create(kind, null);
		form.mIndex = (kind == .CheckChild2CondCode) ? 0 : index;
		form.mSlot = matcher.mSlot;
		form.mResult = matcher.mResult;
		form.mType = matcher.mType;
		form.mValue = matcher.mValue;
		form.mText = matcher.mText;
		form.mComment = matcher.mComment;
		return form;
	}

	/// If only one or two things are done with a sibling, returns matchers that do them from the parent, or else null.
	Matcher LeaveSiblingOut(Matcher sibling)
	{
		let first = sibling.mNext;
		if (first.mKind == .MoveParent)
			return first;
		let firstForm = ToChildForm(sibling.mIndex, first);
		if (firstForm == null)
			return null;
		let second = first.mNext;
		if (second.mKind == .MoveParent)
			firstForm.mNext = second.mNext;
		else
		{
			if ((second.mKind != .CheckType) || (second.mNext.mKind != .MoveParent) ||
				((first.mKind != .RecordNode) && (first.mKind != .CheckInteger) && (first.mKind != .CheckSame)))
				return null;
			let secondForm = ToChildForm(sibling.mIndex, second);
			if (secondForm == null)
				return null;
			firstForm.mNext = secondForm;
			secondForm.mNext = second.mNext.mNext;
		}
		return Create(.MoveParent, firstForm);
	}

	/// Whether an EmitNode with the CompleteMatch behind it can replace the matched node in place.
	bool CanMorph(Matcher node)
	{
		let complete = node.mNext;
		if (complete.mKind != .CompleteMatch)
			return false;
		for (let slot in complete.mSlots)
		{
			if (slot != node.mResult + @slot.Index)
				return false;
		}
		let source = complete.mPattern.mSource;
		return (node.mFlags.HasFlag(.HasChain) || !source.HasProperty(.HasChain, mPatterns)) &&
			(node.mFlags.HasFlag(.HasOutGlue) || !source.HasProperty(.OutGlue, mPatterns));
	}

	void Contract(ref Matcher first)
	{
		Matcher* place = &first;
		while (*place != null)
		{
			let matcher = *place;
			let next = matcher.mNext;
			switch (matcher.mKind)
			{
			case .Scope:
				for (int i < matcher.mChildren.Length)
					Contract(ref matcher.mChildren[i]);
				return;
			case .MoveChild:
				if (let form = ToChildForm(matcher.mIndex, next))
				{
					form.mNext = matcher;
					matcher.mNext = next.mNext;
					*place = form;
					continue;
				}
				if (next.mKind == .MoveParent)
				{
					*place = next.mNext;
					continue;
				}
			case .MoveParent:
				if ((next != null) && (next.mKind == .MoveChild))
				{
					let sibling = Create(.MoveSibling, next.mNext);
					sibling.mIndex = next.mIndex;
					*place = sibling;
					continue;
				}
			case .MoveSibling:
				if (let shorter = LeaveSiblingOut(matcher))
				{
					*place = shorter;
					continue;
				}
			case .EmitNode:
				if (CanMorph(matcher))
				{
					matcher.mKind = .MorphNodeTo;
					matcher.mPattern = next.mPattern;
					matcher.mNext = null;
					return;
				}
			case .RecordNode:
				// With the opcode first, more patterns can be told apart by a switch.
				if (next.mKind == .CheckOpcode)
				{
					matcher.mNext = next.mNext;
					next.mNext = matcher;
					*place = next;
					continue;
				}
			default:
			}
			place = &matcher.mNext;
		}
	}

	// Sharing

	/// Finds a scope in a list, which is always the last matcher, and lets its children share their checks.
	void Factor(ref Matcher first)
	{
		Matcher* place = &first;
		while (*place != null)
		{
			if ((*place).mKind == .Scope)
			{
				FactorScope(ref *place);
				return;
			}
			place = &(*place).mNext;
		}
	}

	/// Collects options from a position on that start with the same matcher as the first one. Those between them that can't
	/// succeed at the same time stay, and the others move up. Checks can also move to the front of an option for this.
	void TakeEqual(List<Matcher> options, int position, List<Matcher> equal)
	{
		let first = options[position];
		equal.Add(first);
		int kept = position + 1, i = position + 1;
		while (i < options.Count)
		{
			let option = options[i];
			if (first.IsEqual(option))
			{
				equal.Add(option);
				i++;
				continue;
			}
			if (first.IsContradictory(option, mTypes))
			{
				options[kept++] = option;
				i++;
				continue;
			}
			if (first.IsSimplePredicateOrRecord)
			{
				let check = option.Find(first.mKind);
				if ((check != null) && (check != option) && check.CanMoveBefore(option) && (check.IsEqual(first) || check.IsContradictory(first, mTypes)))
				{
					let rest = option.Unlink(check);
					check.mNext = rest;
					options[i] = check;
					continue;
				}
			}
			break;
		}
		options.RemoveRange(kept, i - kept);
	}

	void FactorScope(ref Matcher scopePlace)
	{
		let matcher = scopePlace;
		let options = scope List<Matcher>();
		for (int i < matcher.mChildren.Length)
		{
			Factor(ref matcher.mChildren[i]);
			let child = matcher.mChildren[i];
			if ((child != null) && (child.mKind == .Scope))
				options.AddRange(child.mChildren);
			else
				options.Add(child);
		}

		let equal = scope List<Matcher>();
		for (int i = 0; i + 1 < options.Count; i++)
		{
			equal.Clear();
			TakeEqual(options, i, equal);
			if (equal.Count == 1)
				continue;
			// The first matcher is for all of them, and then come the rests.
			let shared = equal[0];
			for (ref Matcher option in ref equal)
				option = option.mNext;
			shared.mNext = null;
			if (equal[0] != null)
			{
				shared.mNext = CreateScope(equal);
				FactorScope(ref shared.mNext);
			}
		}

		if (options.Count <= 1)
		{
			scopePlace = options.IsEmpty ? null : options[0];
			return;
		}
		if (let opcodes = CreateOpcodeSwitch(options))
			scopePlace = opcodes;
		else if (let types = CreateTypeSwitch(options))
			scopePlace = types;
		else
			matcher.mChildren = mPatterns.Copy<Matcher>(options);
	}

	/// Creates a switch if all options start with checks for the opcode. Otherwise returns null.
	Matcher CreateOpcodeSwitch(List<Matcher> options)
	{
		for (let option in options)
		{
			if (option.mKind != .CheckOpcode)
				return null;
		}
		let matcher = CreateScope(options);
		matcher.mKind = .SwitchOpcode;
		matcher.mOpcodes = mPatterns.Allocate<StringView>(options.Count);
		for (int i < options.Count)
		{
			matcher.mOpcodes[i] = options[i].mText;
			matcher.mChildren[i] = options[i].mNext;
		}
		return matcher;
	}

	/// Creates a switch if all options have a check for the type that can go to the front. Otherwise returns null.
	Matcher CreateTypeSwitch(List<Matcher> options)
	{
		for (let option in options)
		{
			let check = option.Find(.CheckType);
			// Pointer types can be the same as other types.
			if ((check == null) || (check.mType == mTypes.mPointer) || (check.mType == mTypes.mCapabilityPointer) || (check.mIndex != 0) ||
				!check.CanMoveBefore(option))
				return null;
		}
		let types = scope List<int32>();
		let children = scope List<Matcher>();
		for (let option in options)
		{
			let check = option.Find(.CheckType);
			let rest = option.Unlink(check);
			let known = types.IndexOf(check.mType);
			if (known < 0)
			{
				types.Add(check.mType);
				children.Add(rest);
				continue;
			}
			let child = children[known];
			if (child.mKind == .Scope)
				child.mChildren = mPatterns.Append(child.mChildren, rest);
			else
				children[known] = CreateScope(Matcher[?](child, rest));
		}
		for (ref Matcher child in ref children)
		{
			if (child.mKind == .Scope)
				FactorScope(ref child);
		}
		if (types.Count == 1)
		{
			let check = Create(.CheckType, children[0]);
			check.mType = types[0];
			return check;
		}
		let matcher = CreateScope(children);
		matcher.mKind = .SwitchType;
		matcher.mTypes = mPatterns.Copy<int32>(types);
		return matcher;
	}
}
