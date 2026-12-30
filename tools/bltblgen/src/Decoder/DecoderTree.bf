// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/DecoderTree.h and of FilterChooser and DecoderTreeBuilder of
// llvm/utils/TableGen/DecoderEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A step of the decoder.
class DecoderNode
{
	public enum Kind
	{
		/// Tries the children until one decodes the instruction.
		CheckAny,
		/// Fails if one of the children does.
		CheckAll,
		/// Compares a field with mValue.
		CheckField,
		/// Continues with the child for the value of a field.
		SwitchField,
		CheckPredicate,
		SoftFail,
		Decode
	}

	public Kind mKind;
	/// The field to check or switch on.
	public int mStart;
	public int mCount;
	/// The value of the field, the number of the predicate or instruction, or the bits that should be zero.
	public uint64 mValue;
	/// The number of the decoder, or the bits that should be one.
	public uint64 mSecondValue;
	public StringView mName;
	public Span<DecoderNode> mChildren;
	/// The value for each child of SwitchField, ascending.
	public Span<uint64> mCases;
	/// The size in the table, or -1 if it is not known yet.
	public int mSize = -1;

	public this(Kind kind)
	{
		mKind = kind;
	}
}

/// Strings with numbers in the order in which they were added.
class NumberedStrings
{
	Dictionary<String, int> mNumbers = new .() ~ delete _;
	public List<String> mStrings = new .() ~ DeleteContainerAndItems!(_);

	public int Get(StringView str)
	{
		if (mNumbers.TryGetValueAlt(str, let known))
			return known;
		let copy = new String(str);
		mNumbers.Add(copy, mStrings.Count);
		mStrings.Add(copy);
		return mStrings.Count - 1;
	}

	public void Clear()
	{
		mNumbers.Clear();
		ClearAndDeleteItems!(mStrings);
	}
}

/// A step in telling encodings apart: looks at the field that splits the remaining ones best.
class FilterChooser
{
	/// The remaining encodings, by their numbers and in the order of their widths.
	Span<int32> mEncodings;
	/// The bits that the steps above have looked at.
	public EncodingBits mFilter;
	FilterChooser mParent;
	/// The field to look at.
	public int mStart;
	public int mCount;
	/// The only encoding, or -1.
	public int mSingleton = -1;
	/// Continues with the encodings that do not know the whole field.
	public FilterChooser mVariable;
	/// Continues with the encodings for each value of the field.
	public Span<Case> mCases;
	public bool mHasConflict;

	public struct Case : this(uint64 value, FilterChooser chooser);

	/// Starts with all encodings of a table.
	public this(BumpAllocator alloc, List<InstructionEncoding> all, Span<int32> encodings)
	{
		mEncodings = encodings;
		mFilter = .(alloc, all[encodings[0]].Width);
		Choose(alloc, all);
	}

	this(BumpAllocator alloc, List<InstructionEncoding> all, Span<int32> encodings, FilterChooser parent, uint64? value)
	{
		mEncodings = encodings;
		mParent = parent;
		mFilter = .(alloc, all[encodings[0]].Width);
		parent.mFilter.mZero.CopyTo(mFilter.mZero);
		parent.mFilter.mOne.CopyTo(mFilter.mOne);
		if (value.HasValue)
		{
			for (int i < parent.mCount)
				mFilter.Set(parent.mStart + i, (i < 64) && ((value.Value >> i) & 1 != 0));
		}
		Choose(alloc, all);
	}

	/// Adds the fields of known bits in an encoding that have not been looked at.
	public static void GetIslands(EncodingBits bits, EncodingBits filter, List<(int start, int count, uint64 value)> islands)
	{
		int start = -1;
		uint64 value = 0;
		for (int i < filter.mWidth)
		{
			if (filter.IsKnown(i) || !bits.IsKnown(i))
			{
				if (start >= 0)
					islands.Add((start, i - start, value));
				start = -1;
				continue;
			}
			if (start < 0)
			{
				start = i;
				value = 0;
			}
			if (!bits.IsOne(i))
				continue;
			if (i - start >= 64)
				Runtime.FatalError("a field of an encoding with a value of more than 64 bits is not supported");
			value |= 1UL << (i - start);
		}
		if (start >= 0)
			islands.Add((start, filter.mWidth - start, value));
	}

	/// How many ways a field splits the encodings into.
	int GetUsefulness(List<InstructionEncoding> all, int start, int count, HashSet<uint64> values)
	{
		values.Clear();
		bool hasVariable = false;
		for (let encoding in mEncodings)
		{
			if (all[encoding].mMandatory.TryGetField(start, count, let value))
				values.Add(value);
			else
				hasVariable = true;
		}
		return values.Count + (hasVariable ? 0 : 1);
	}

	/// Chooses the field to look at. Whether there is one.
	bool FindField(List<InstructionEncoding> all)
	{
		// Which bits all encodings or at least one of them know.
		let count = mFilter.mZero.Length;
		let known = scope uint64[count], partlyKnown = scope uint64[count];
		known.SetAll(uint64.MaxValue);
		for (let encoding in mEncodings)
		{
			let bits = all[encoding].mMandatory;
			for (int i < count)
			{
				let word = bits.mZero[i] | bits.mOne[i];
				known[i] &= word;
				partlyKnown[i] |= word;
			}
		}
		let values = scope HashSet<uint64>();
		// Prefer bits that all encodings know to those that only some know.
		for (let isMixed in bool[?](false, true))
		{
			int best = 0, start = -1;
			for (int i <= mFilter.mWidth)
			{
				bool isWanted = false;
				if ((i < mFilter.mWidth) && !mFilter.IsKnown(i))
				{
					let isKnown = ((known[i / 64] >> (i % 64)) & 1) != 0;
					isWanted = isMixed ? (!isKnown && (((partlyKnown[i / 64] >> (i % 64)) & 1) != 0)) : isKnown;
				}
				if (isWanted)
				{
					if (start < 0)
						start = i;
					continue;
				}
				if (start < 0)
					continue;
				let usefulness = GetUsefulness(all, start, i - start, values);
				if (usefulness > best)
				{
					best = usefulness;
					mStart = start;
					mCount = i - start;
				}
				start = -1;
			}
			if (best > 0)
				return true;
		}
		// No instruction may know all bits of the largest field, as with t2CMPrs, t2SUBSrr and t2SUBSrs. Take the first
		// field that one of them knows.
		if (mEncodings.Length == 3)
		{
			let islands = scope List<(int start, int count, uint64 value)>();
			for (let encoding in mEncodings)
			{
				GetIslands(all[encoding].mMandatory, mFilter, islands);
				if (islands.IsEmpty)
					continue;
				mStart = islands[0].start;
				mCount = islands[0].count;
				return true;
			}
		}
		return false;
	}

	void Choose(BumpAllocator alloc, List<InstructionEncoding> all)
	{
		if (mEncodings.Length == 1)
		{
			mSingleton = mEncodings[0];
			return;
		}
		if (!FindField(all))
		{
			ReportConflict(all);
			mHasConflict = true;
			return;
		}

		let keyed = scope List<(uint64 value, int32 encoding)>();
		let variable = scope List<int32>();
		for (let encoding in mEncodings)
		{
			if (all[encoding].mMandatory.TryGetField(mStart, mCount, let value))
				keyed.Add((value, encoding));
			else
				variable.Add(encoding);
		}
		Span<int32> Copy(List<int32> items)
		{
			let copy = Span<int32>(new:alloc int32[items.Count]* (?), items.Count);
			items.CopyTo(copy);
			return copy;
		}
		if (!variable.IsEmpty)
		{
			mVariable = new:alloc .(alloc, all, Copy(variable), this, null);
			mHasConflict |= mVariable.mHasConflict;
		}
		StableSort.Sort(keyed, scope (a, b) => a.value <=> b.value);
		let cases = scope List<Case>();
		let group = scope List<int32>();
		for (int i < keyed.Count)
		{
			group.Add(keyed[i].encoding);
			if ((i + 1 < keyed.Count) && (keyed[i + 1].value == keyed[i].value))
				continue;
			let chooser = new:alloc FilterChooser(alloc, all, Copy(group), this, keyed[i].value);
			mHasConflict |= chooser.mHasConflict;
			cases.Add(.(keyed[i].value, chooser));
			group.Clear();
		}
		mCases = .(new:alloc Case[cases.Count]* (?), cases.Count);
		cases.CopyTo(mCases);
	}

	void ReportConflict(List<InstructionEncoding> all)
	{
		let text = scope String("Decoding Conflict:\n");
		let width = all[mEncodings[mEncodings.Length - 1]].Width;
		void AppendFilters(FilterChooser chooser)
		{
			if (chooser.mParent != null)
				AppendFilters(chooser.mParent);
			text.Append(' ', 4 + width - chooser.mFilter.mWidth);
			chooser.mFilter.AppendTo(text, '.');
			text.Append('\n');
		}
		AppendFilters(this);
		for (let number in mEncodings)
		{
			let encoding = all[number];
			text.Append(' ', 4 + width - encoding.Width);
			encoding.mMandatory.AppendTo(text, '_');
			text.AppendF($"  {encoding.mName}\n");
		}
		Console.Error.Write(text);
	}
}

/// Turns encodings into the steps of a decoder. Steps in several trees can share predicates and decoders.
class DecoderTreeBuilder
{
	StringView mTargetName;
	List<InstructionEncoding> mEncodings;
	public NumberedStrings mPredicates = new .() ~ delete _;
	public NumberedStrings mDecoders = new .() ~ delete _;
	/// Owns the nodes of the current tree.
	BumpAllocator mAlloc;

	public this(StringView targetName, List<InstructionEncoding> encodings)
	{
		mTargetName = targetName;
		mEncodings = encodings;
	}

	/// Returns null if encodings are in conflict, which has been reported.
	public DecoderNode Build(BumpAllocator alloc, List<int32> encodings)
	{
		mAlloc = alloc;
		let sorted = scope List<int32>();
		sorted.AddRange(encodings);
		StableSort.Sort(sorted, scope (a, b) => mEncodings[a].Width <=> mEncodings[b].Width);
		let chooser = scope FilterChooser(alloc, mEncodings, sorted);
		return chooser.mHasConflict ? null : Convert(chooser);
	}

	void SetChildren(DecoderNode node, List<DecoderNode> children)
	{
		node.mChildren = .(new:mAlloc DecoderNode[children.Count]* (?), children.Count);
		children.CopyTo(node.mChildren);
	}

	DecoderNode NewCheckField(int start, int count, uint64 value)
	{
		return new:mAlloc DecoderNode(.CheckField) { mStart = start, mCount = count, mValue = value };
	}

	DecoderNode Convert(FilterChooser start)
	{
		let node = new:mAlloc DecoderNode(.CheckAny);
		let children = scope List<DecoderNode>();
		for (var chooser = start; chooser != null; chooser = chooser.mVariable)
			children.Add((chooser.mSingleton >= 0) ? ConvertSingleton(mEncodings[chooser.mSingleton], chooser.mFilter) : ConvertCases(chooser));
		SetChildren(node, children);
		return node;
	}

	DecoderNode ConvertCases(FilterChooser chooser)
	{
		let children = scope List<DecoderNode>();
		if (chooser.mCases.Length == 1)
		{
			let node = new:mAlloc DecoderNode(.CheckAll);
			children.Add(NewCheckField(chooser.mStart, chooser.mCount, chooser.mCases[0].value));
			children.Add(Convert(chooser.mCases[0].chooser));
			SetChildren(node, children);
			return node;
		}
		let node = new:mAlloc DecoderNode(.SwitchField) { mStart = chooser.mStart, mCount = chooser.mCount };
		node.mCases = .(new:mAlloc uint64[chooser.mCases.Length]* (?), chooser.mCases.Length);
		for (int i < chooser.mCases.Length)
		{
			node.mCases[i] = chooser.mCases[i].value;
			children.Add(Convert(chooser.mCases[i].chooser));
		}
		SetChildren(node, children);
		return node;
	}

	DecoderNode ConvertSingleton(InstructionEncoding encoding, EncodingBits filter)
	{
		let node = new:mAlloc DecoderNode(.CheckAll);
		let children = scope List<DecoderNode>();
		let predicates = encoding.mDef.GetListOfDefs("Predicates", .. scope .());
		for (let predicate in predicates)
		{
			if (!predicate.GetBit("AssemblerMatcherPredicate"))
				continue;
			let condition = SubtargetFeatureInfo.EmitMCPredicateCheck(.. scope .(), mTargetName, predicates);
			children.Add(new:mAlloc DecoderNode(.CheckPredicate) { mValue = (.)mPredicates.Get(condition) });
			break;
		}

		let islands = FilterChooser.GetIslands(encoding.mMandatory, filter, .. scope .());
		for (int i = islands.Count - 1; i >= 0; i--)
			children.Add(NewCheckField(islands[i].start, islands[i].count, islands[i].value));

		if (!encoding.mSoftFail.IsEmpty)
		{
			for (let word in encoding.mSoftFail)
			{
				if ((@word.Index > 0) && (word != 0))
					encoding.mDef.mRecords.mDiag.Fatal(encoding.mDef, scope $"{encoding.mName}: SoftFail beyond bit 63 is not supported");
			}
			children.Add(new:mAlloc DecoderNode(.SoftFail)
				{
					mValue = encoding.mBits.mZero[0] & encoding.mSoftFail[0],
					mSecondValue = encoding.mBits.mOne[0] & encoding.mSoftFail[0]
				});
		}
		children.Add(new:mAlloc DecoderNode(.Decode)
			{
				mName = encoding.mName,
				mValue = (.)encoding.mInstruction.mEnumValue,
				mSecondValue = (.)mDecoders.Get(DecoderEmitter.AppendDecoder(.. scope .(), encoding))
			});
		SetChildren(node, children);
		return node;
	}
}
