// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Bitstream/BitstreamWriter.h
using System;
using System.Collections;
using System.Diagnostics;

namespace BeefLLVM.Bitstream;

/// Appends nested blocks of records to a buffer, bit by bit.
class BitstreamWriter
{
	struct Block
	{
		public int mCodeSize;
		public int mStart;
		public List<BitCodeAbbrev> mAbbrevs;
	}

	List<uint8> mBuffer;
	int mCurBit;
	uint32 mCurValue;
	int mCodeSize = 2;
	List<BitCodeAbbrev> mAbbrevs = new .() ~ delete _;
	List<BitCodeAbbrev> mOwnedAbbrevs = new .() ~ DeleteContainerAndItems!(_);
	List<Block> mBlocks = new .() ~ delete _;
	Dictionary<uint32, List<BitCodeAbbrev>> mBlockInfo = new .() ~ DeleteDictionaryAndValues!(_);
	uint32 mInfoBlock;

	/// Does not own the buffer, which must hold a multiple of four bytes.
	public this(List<uint8> buffer)
	{
		mBuffer = buffer;
	}

	public ~this()
	{
		FlushToWord();
		Debug.Assert(mBlocks.IsEmpty);
	}

	/// Position in bits.
	public uint64 Position => (uint64)mBuffer.Count * 8 + (uint64)mCurBit;

	void WriteWord(uint32 value)
	{
		for (int i < 4)
			mBuffer.Add((uint8)(value >> (i * 8)));
	}

	/// Overwrites 32 zero bits.
	public void Backpatch(uint64 position, uint32 value)
	{
		let shift = (int)(position & 7);
		var bits = (uint64)value << shift;
		for (var index = (int)(position / 8); bits != 0; index++)
		{
			mBuffer[index] |= (uint8)bits;
			bits >>= 8;
		}
	}

	public void Backpatch64(uint64 position, uint64 value)
	{
		Backpatch(position, (uint32)value);
		Backpatch(position + 32, (uint32)(value >> 32));
	}

	public void Emit(uint32 value, int width)
	{
		Debug.Assert((width == 32) || ((width > 0) && (value >> width == 0)));
		mCurValue |= value << mCurBit;
		if (mCurBit + width < 32)
		{
			mCurBit += width;
			return;
		}
		WriteWord(mCurValue);
		mCurValue = (mCurBit != 0) ? value >> (32 - mCurBit) : 0;
		mCurBit = (mCurBit + width) & 31;
	}

	public void FlushToWord()
	{
		if (mCurBit == 0)
			return;
		WriteWord(mCurValue);
		mCurBit = 0;
		mCurValue = 0;
	}

	/// Chunks of width - 1 bits, lowest first. The top bit of a chunk says that another one follows.
	public void EmitVBR(uint64 value, int width)
	{
		var rest = value;
		let more = (uint64)1 << (width - 1);
		while (rest >= more)
		{
			Emit((uint32)((rest & (more - 1)) | more), width);
			rest >>= width - 1;
		}
		Emit((uint32)rest, width);
	}

	void EmitCode(uint32 code) => Emit(code, mCodeSize);

	public void EnterBlock(uint32 block, int codeSize)
	{
		EmitCode(BitCodes.cEnterSubblock);
		EmitVBR(block, BitCodes.cBlockIdWidth);
		EmitVBR((uint32)codeSize, BitCodes.cCodeLengthWidth);
		FlushToWord();
		mBlocks.Add(.() { mCodeSize = mCodeSize, mStart = mBuffer.Count, mAbbrevs = mAbbrevs });
		// The size is filled in at the end of the block.
		Emit(0, BitCodes.cBlockSizeWidth);
		mCodeSize = codeSize;
		mAbbrevs = new .();
		if (mBlockInfo.TryGetValue(block, let abbrevs))
			mAbbrevs.AddRange(abbrevs);
	}

	public void ExitBlock()
	{
		let block = mBlocks.PopBack();
		EmitCode(BitCodes.cEndBlock);
		FlushToWord();
		Backpatch((uint64)block.mStart * 8, (uint32)((mBuffer.Count - block.mStart) / 4 - 1));
		mCodeSize = block.mCodeSize;
		delete mAbbrevs;
		mAbbrevs = block.mAbbrevs;
	}

	void EmitField(AbbrevOp op, uint64 value)
	{
		switch (op)
		{
		case .Literal(let expected): Debug.Assert(value == expected);
		case .Fixed(let width):
			if (width != 0)
				Emit((uint32)value, (int)width);
		case .VBR(let width):
			if (width != 0)
				EmitVBR(value, (int)width);
		case .Char6: Emit(BitCodes.EncodeChar6((char8)value), 6);
		default: Runtime.FatalError("not a scalar encoding");
		}
	}

	void EmitBlob(Span<uint8> bytes)
	{
		EmitVBR((uint32)bytes.Length, 6);
		FlushToWord();
		mBuffer.AddRange(bytes);
		while ((mBuffer.Count & 3) != 0)
			mBuffer.Add(0);
	}

	/// An abbreviation of 0 writes the general form.
	public void EmitRecord(uint32 code, Span<uint64> values, int abbrev = 0, Span<uint8> blob = default)
	{
		if (abbrev == 0)
		{
			EmitCode(BitCodes.cUnabbrevRecord);
			EmitVBR(code, 6);
			EmitVBR((uint32)values.Length, 6);
			for (let value in values)
				EmitVBR(value, 6);
			return;
		}
		EmitCode((uint32)abbrev);
		let ops = mAbbrevs[abbrev - (int)BitCodes.cFirstApplicationAbbrev].mOps;
		EmitField(ops[0], code);
		int next = 0;
		for (int i = 1; i < ops.Count; i++)
		{
			switch (ops[i])
			{
			case .Array:
				let element = ops[++i];
				EmitVBR((uint32)(values.Length - next), 6);
				while (next < values.Length)
					EmitField(element, values[next++]);
			case .Blob: EmitBlob(blob);
			default: EmitField(ops[i], values[next++]);
			}
		}
		Debug.Assert(next == values.Length);
	}

	void EncodeAbbrev(BitCodeAbbrev abbrev)
	{
		EmitCode(BitCodes.cDefineAbbrev);
		EmitVBR((uint32)abbrev.mOps.Count, 5);
		void Encoding(uint32 encoding)
		{
			Emit(0, 1);
			Emit(encoding, 3);
		}
		for (let op in abbrev.mOps)
		{
			switch (op)
			{
			case .Literal(let value):
				Emit(1, 1);
				EmitVBR(value, 8);
			case .Fixed(let width):
				Encoding(1);
				EmitVBR(width, 5);
			case .VBR(let width):
				Encoding(2);
				EmitVBR(width, 5);
			case .Array: Encoding(3);
			case .Char6: Encoding(4);
			case .Blob: Encoding(5);
			}
		}
	}

	/// Defines an abbreviation for the current block and returns its number. Takes ownership.
	public int AddAbbrev(BitCodeAbbrev abbrev)
	{
		EncodeAbbrev(abbrev);
		mOwnedAbbrevs.Add(abbrev);
		mAbbrevs.Add(abbrev);
		return mAbbrevs.Count - 1 + (int)BitCodes.cFirstApplicationAbbrev;
	}

	public void EnterBlockInfoBlock()
	{
		EnterBlock(BitCodes.cBlockInfoBlock, 2);
		mInfoBlock = uint32.MaxValue;
	}

	/// Defines an abbreviation for all blocks with this id that follow. Takes ownership.
	public int AddBlockInfoAbbrev(uint32 block, BitCodeAbbrev abbrev)
	{
		if (mInfoBlock != block)
		{
			EmitRecord(BitCodes.cSetBlockId, scope uint64[](block));
			mInfoBlock = block;
		}
		EncodeAbbrev(abbrev);
		mOwnedAbbrevs.Add(abbrev);
		if (!mBlockInfo.TryGetValue(block, var abbrevs))
		{
			abbrevs = new .();
			mBlockInfo[block] = abbrevs;
		}
		abbrevs.Add(abbrev);
		return abbrevs.Count - 1 + (int)BitCodes.cFirstApplicationAbbrev;
	}
}
