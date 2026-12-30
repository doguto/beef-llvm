// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Bitstream/BitstreamReader.h and llvm/lib/Bitstream/Reader/BitstreamReader.cpp
using System;
using System.Collections;

namespace BeefLLVM.Bitstream;

/// What comes next in a block.
enum BitstreamEntry
{
	/// The stream is broken; the reader's mError says how.
	case Error;
	case EndBlock;
	/// The block's id. It has to be entered or skipped.
	case SubBlock(uint32 id);
	/// The abbreviation, for ReadRecord.
	case Record(uint32 abbrev);
}

/// Reads blocks, records and abbreviations. After the first error every read fails, so that loops over a block end.
class BitstreamReader
{
	Span<uint8> mData;
	/// The next bit.
	int mPosition;
	int mAbbrevWidth = 2;
	/// The abbreviations of the current block, then those of the ones around it.
	List<BitCodeAbbrev> mAbbrevs = new .() ~ delete _;
	struct Scope
	{
		public int mAbbrevWidth;
		public int mFirstAbbrev;
	}
	List<Scope> mScopes = new .() ~ delete _;
	int mFirstAbbrev;
	/// Where definitions go instead of the current block, if not null.
	List<BitCodeAbbrev> mDefinitions;
	/// Abbreviations every block with an id starts with.
	Dictionary<uint32, List<BitCodeAbbrev>> mBlockInfo = new .() ~ DeleteDictionaryAndValues!(_);
	List<BitCodeAbbrev> mOwned = new .() ~ DeleteContainerAndItems!(_);
	/// Empty until something goes wrong. Users may add errors of their own.
	public String mError = new .() ~ delete _;

	public this(Span<uint8> data)
	{
		mData = data;
	}

	public bool Failed => !mError.IsEmpty;
	public int Position => mPosition;
	public int BitCount => mData.Length * 8;
	public bool AtEnd => mPosition >= BitCount;

	/// Keeps the first error.
	public void Fail(StringView message)
	{
		if (mError.IsEmpty)
			mError.Set(message);
	}

	/// Goes back to a block that was skipped, to enter it.
	public void JumpTo(int position)
	{
		if ((position < 0) || (position > BitCount))
			Fail("position outside of the file");
		else
			mPosition = position;
	}

	/// Up to 32 bits.
	public uint32 Read(int width)
	{
		if (Failed)
			return 0;
		if (mPosition + width > BitCount)
		{
			Fail("Unexpected end of file");
			return 0;
		}
		uint64 bits = 0;
		int index = mPosition / 8;
		let shift = mPosition % 8;
		for (int read = 0; read < shift + width; read += 8)
			bits |= (uint64)mData[index++] << read;
		mPosition += width;
		return (uint32)((bits >> shift) & (((uint64)1 << width) - 1));
	}

	public uint64 ReadVBR(int width)
	{
		let more = (uint32)1 << (width - 1);
		uint64 result = 0;
		int shift = 0;
		while (true)
		{
			let piece = Read(width);
			if (shift < 64)
				result |= (uint64)(piece & (more - 1)) << shift;
			if ((piece & more) == 0)
				return result;
			shift += width - 1;
			if (shift >= 64)
			{
				Fail("Unterminated VBR");
				return 0;
			}
		}
	}

	uint32 ReadVBR32(int width)
	{
		let value = ReadVBR(width);
		if (value > uint32.MaxValue)
			Fail("Unterminated VBR");
		return (uint32)value;
	}

	void AlignTo32()
	{
		let position = (mPosition + 31) & ~31;
		if (position > BitCount)
			Fail("Unexpected end of file");
		else
			mPosition = position;
	}

	/// Elements take a bit at least, so more than this many cannot be there.
	bool IsPlausible(uint64 count) => count <= (uint64)(BitCount - mPosition);

	/// Goes to the next record or block, and reads definitions of abbreviations on the way.
	public BitstreamEntry Advance(bool skipBlocks = false)
	{
		while (true)
		{
			if (Failed)
				return .Error;
			if (AtEnd)
			{
				Fail("Unexpected end of file");
				return .Error;
			}
			let code = Read(mAbbrevWidth);
			switch (code)
			{
			case BitCodes.cEndBlock:
				if (Failed)
					return .Error;
				LeaveBlock();
				return Failed ? .Error : .EndBlock;
			case BitCodes.cEnterSubblock:
				let id = ReadVBR32(BitCodes.cBlockIdWidth);
				if (Failed)
					return .Error;
				if (!skipBlocks)
					return .SubBlock(id);
				SkipBlock();
			case BitCodes.cDefineAbbrev:
				let abbrev = ReadAbbrev();
				if (abbrev != null)
					(mDefinitions ?? mAbbrevs).Add(abbrev);
			default:
				return Failed ? .Error : .Record(code);
			}
		}
	}

	void LeaveBlock()
	{
		AlignTo32();
		if (mScopes.IsEmpty)
		{
			Fail("End of a block outside of any");
			return;
		}
		mAbbrevs.Count = mFirstAbbrev;
		let outer = mScopes.PopBack();
		mAbbrevWidth = outer.mAbbrevWidth;
		mFirstAbbrev = outer.mFirstAbbrev;
	}

	/// After a SubBlock entry.
	public bool EnterBlock(uint32 id)
	{
		mScopes.Add(.() { mAbbrevWidth = mAbbrevWidth, mFirstAbbrev = mFirstAbbrev });
		mFirstAbbrev = mAbbrevs.Count;
		if (mBlockInfo.TryGetValue(id, let abbrevs))
			mAbbrevs.AddRange(abbrevs);
		mAbbrevWidth = (int)ReadVBR32(BitCodes.cCodeLengthWidth);
		AlignTo32();
		Read(BitCodes.cBlockSizeWidth);
		if ((mAbbrevWidth < 2) || (mAbbrevWidth > 32))
			Fail("can't enter sub-block: bad width of abbreviation ids");
		return !Failed;
	}

	/// After a SubBlock entry.
	public void SkipBlock()
	{
		ReadVBR32(BitCodes.cCodeLengthWidth);
		AlignTo32();
		let size = (int)Read(BitCodes.cBlockSizeWidth) * 32;
		if (Failed)
			return;
		if (mPosition + size > BitCount)
			Fail("can't skip to the end of a block: it ends outside of the file");
		else
			mPosition += size;
	}

	/// Null after an error.
	BitCodeAbbrev ReadAbbrev()
	{
		let abbrev = new BitCodeAbbrev();
		mOwned.Add(abbrev);
		let count = (int)ReadVBR32(5);
		for (int i < count)
		{
			if (Failed)
				return null;
			if (Read(1) != 0)
			{
				abbrev.mOps.Add(.Literal(ReadVBR(8)));
				continue;
			}
			let encoding = Read(3);
			switch (encoding)
			{
			case 1, 2:
				let width = ReadVBR(5);
				// A number without bits is always zero.
				if (width == 0)
					abbrev.mOps.Add(.Literal(0));
				else if (width > 32)
					Fail("Fixed or VBR abbrev record with size > MaxChunkData");
				else if (encoding == 1)
					abbrev.mOps.Add(.Fixed(width));
				else if (width == 1)
					Fail("VBR abbrev record of one bit");
				else
					abbrev.mOps.Add(.VBR(width));
			case 3: abbrev.mOps.Add(.Array);
			case 4: abbrev.mOps.Add(.Char6);
			case 5: abbrev.mOps.Add(.Blob);
			default: Fail("Invalid encoding");
			}
		}
		if (count == 0)
			Fail("Abbrev record with no operands");
		return Failed ? null : abbrev;
	}

	/// The abbreviations of other blocks. After a SubBlock entry for BitCodes.cBlockInfoBlock.
	public void ReadBlockInfo()
	{
		if (!EnterBlock(BitCodes.cBlockInfoBlock))
			return;
		let early = scope List<BitCodeAbbrev>();
		mDefinitions = early;
		defer { mDefinitions = null; }
		let record = scope List<uint64>();
		while (Advance(true) case .Record(let abbrev))
		{
			record.Clear();
			if (ReadRecord(abbrev, record) != BitCodes.cSetBlockId)
				continue;
			if (record.IsEmpty || !early.IsEmpty)
			{
				Fail("block info without a block it is for");
				return;
			}
			let id = (uint32)record[0];
			if (!mBlockInfo.TryGetValue(id, var abbrevs))
			{
				abbrevs = new .();
				mBlockInfo[id] = abbrevs;
			}
			mDefinitions = abbrevs;
		}
	}

	uint64 ReadScalar(AbbrevOp op)
	{
		switch (op)
		{
		case .Fixed(let width): return Read((int)width);
		case .VBR(let width): return ReadVBR((int)width);
		case .Char6: return (uint8)BitCodes.DecodeChar6(Read(6));
		default:
			Fail("Abbreviation starts with an Array or a Blob");
			return 0;
		}
	}

	/// Appends the operands and returns the record's code. A blob stays in the file's memory; without a place for it,
	/// its bytes become operands.
	public uint32 ReadRecord(uint32 abbrevId, List<uint64> values, Span<uint8>* blob = null)
	{
		if (abbrevId == BitCodes.cUnabbrevRecord)
		{
			let code = ReadVBR32(6);
			let count = ReadVBR32(6);
			if (!IsPlausible(count))
				Fail("Size is not plausible");
			for (uint32 i = 0; (i < count) && !Failed; i++)
				values.Add(ReadVBR(6));
			return code;
		}
		let index = mFirstAbbrev + (int)abbrevId - BitCodes.cFirstApplicationAbbrev;
		if ((abbrevId < BitCodes.cFirstApplicationAbbrev) || (index >= mAbbrevs.Count))
		{
			Fail("Invalid abbrev number");
			return 0;
		}
		let ops = mAbbrevs[index].mOps;
		uint32 code = 0;
		if (ops[0] case .Literal(let value))
			code = (uint32)value;
		else
			code = (uint32)ReadScalar(ops[0]);
		for (int i = 1; (i < ops.Count) && !Failed; i++)
		{
			switch (ops[i])
			{
			case .Literal(let value): values.Add(value);
			case .Array:
				let count = ReadVBR32(6);
				if (i + 2 != ops.Count)
				{
					Fail("Array op not second to last");
					break;
				}
				if (!IsPlausible(count))
					Fail("Size is not plausible");
				let element = ops[++i];
				if (element case .Literal)
					Fail("Array element type has to be an encoding of a type");
				for (uint32 k = 0; (k < count) && !Failed; k++)
					values.Add(ReadScalar(element));
			case .Blob:
				let length = (int)ReadVBR32(6);
				AlignTo32();
				if (Failed)
					break;
				let start = mPosition / 8;
				if (mPosition + ((length + 3) & ~3) * 8 > BitCount)
				{
					Fail("Blob ends too soon");
					break;
				}
				mPosition += ((length + 3) & ~3) * 8;
				let bytes = mData.Slice(start, length);
				if (blob != null)
					*blob = bytes;
				else
				{
					for (let byte in bytes)
						values.Add(byte);
				}
			default: values.Add(ReadScalar(ops[i]));
			}
		}
		return code;
	}
}
