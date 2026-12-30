// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/InstructionEncoding.cpp
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Bits of an encoding, of which some are known.
struct EncodingBits
{
	public int mWidth;
	public Span<uint64> mZero;
	public Span<uint64> mOne;

	public this(BumpAllocator alloc, int width)
	{
		mWidth = width;
		let count = (width + 63) / 64;
		mZero = .(new:alloc uint64[count]* (?), count);
		mOne = .(new:alloc uint64[count]* (?), count);
		Internal.MemSet(mZero.Ptr, 0, count * 8);
		Internal.MemSet(mOne.Ptr, 0, count * 8);
	}

	public void Set(int bit, bool value)
	{
		(value ? mOne : mZero)[bit / 64] |= 1UL << (bit % 64);
	}

	public bool IsOne(int bit) => ((mOne[bit / 64] >> (bit % 64)) & 1) != 0;
	public bool IsZero(int bit) => ((mZero[bit / 64] >> (bit % 64)) & 1) != 0;
	public bool IsKnown(int bit) => IsOne(bit) || IsZero(bit);

	/// Sets the bits that a constant field of an encoding has.
	public void Set(Span<Init> bits, int start = 0)
	{
		for (int i < bits.Length)
		{
			if (let bit = bits[i] as BitInit)
				Set(start + i, bit.mValue);
		}
	}

	/// The value of up to 64 bits from a start on.
	static uint64 Extract(Span<uint64> words, int start, int count)
	{
		let index = start / 64, shift = start % 64;
		var value = words[index] >> shift;
		if ((shift > 0) && (index + 1 < words.Length))
			value |= words[index + 1] << (64 - shift);
		return value & (uint64.MaxValue >> (64 - count));
	}

	/// Reads a field if all of its bits are known.
	public bool TryGetField(int start, int count, out uint64 value)
	{
		value = 0;
		for (int i = 0; i < count; i += 64)
		{
			let part = Math.Min(count - i, 64);
			let one = Extract(mOne, start + i, part);
			if ((one | Extract(mZero, start + i, part)) != uint64.MaxValue >> (64 - part))
				return false;
			if (i == 0)
				value = one;
			else if (one != 0)
				Runtime.FatalError("a field of an encoding with a value of more than 64 bits is not supported");
		}
		return true;
	}

	/// Appends the bits from the highest to the lowest.
	public void AppendTo(String strBuffer, char8 unknown)
	{
		for (int i = mWidth - 1; i >= 0; i--)
			strBuffer.Append(IsZero(i) ? '0' : (IsOne(i) ? '1' : unknown));
	}
}

/// Bits of an operand that stand next to each other in the encoding.
struct EncodingField : this(int mBase, int mWidth, int mOffset);

/// How to decode an operand of the machine instruction.
class OperandEncoding
{
	public StringView mName;
	public bool mHasNoEncoding;
	public List<EncodingField> mFields = new .() ~ delete _;
	/// The function that decodes the operand, or empty for an immediate.
	public String mDecoder = new .() ~ delete _;
	public bool mIsDecoderComplete = true;
	/// The bits that are constant.
	public uint64? mInitValue;

	public this(Record type)
	{
		InstructionEncoding.FindDecoderMethod(type, mDecoder);
		if (let field = type.GetValue("hasCompleteDecoder"))
		{
			if (let bit = field.mValue as BitInit)
				mIsDecoderComplete = bit.mValue;
		}
	}
}

/// One way to encode an instruction.
class InstructionEncoding
{
	public Record mDef;
	public CodeGenInstruction mInstruction;
	/// The name of the instruction, after that of the encoding if it is another record.
	public String mName = new .() ~ delete _;
	public StringView mNamespace;
	/// The constant bits.
	public EncodingBits mBits;
	/// The constant bits that have to match.
	public EncodingBits mMandatory;
	/// The ones in mOne should match, but the instruction can be decoded if they do not.
	public Span<uint64> mSoftFail;
	/// The function that decodes the whole instruction, or empty.
	public StringView mDecoderMethod;
	/// Whether decoding cannot fail once the bits match.
	public bool mIsComplete;
	public List<OperandEncoding> mOperands = new .() ~ DeleteContainerAndItems!(_);

	Diagnostics Diag => mDef.mRecords.mDiag;
	public int Width => mBits.mWidth;

	public this(BumpAllocator alloc, Record def, CodeGenInstruction instruction)
	{
		mDef = def;
		mInstruction = instruction;
		if (def != instruction.mDef)
			mName.AppendF($"{def.Name}:");
		mName.Append(instruction.Name);
		mNamespace = def.GetString("DecoderNamespace");
		mDecoderMethod = def.GetString("DecoderMethod");

		// Operands do not matter if the target decodes the instruction itself.
		let field = def.GetValue("Inst");
		if (field.mValue is DagInit)
		{
			let encoding = scope VarLenInst(def);
			ReadBits(alloc, encoding);
			if (mDecoderMethod.IsEmpty)
				ReadOperands(encoding);
		}
		else
		{
			let bits = (BitsInit)field.mValue;
			ReadBits(alloc, bits);
			if (mDecoderMethod.IsEmpty)
				ReadOperands(bits);
		}
		if (!mDecoderMethod.IsEmpty)
		{
			mIsComplete = def.GetBit("hasCompleteDecoder");
			return;
		}
		mIsComplete = true;
		for (let operand in mOperands)
			mIsComplete &= operand.mDecoder.IsEmpty || operand.mIsDecoderComplete;
	}

	/// Appends the function that decodes operands of a type. Whether its name is a default one.
	public static bool FindDecoderMethod(Record type, String strBuffer)
	{
		if (let field = type.GetValue("DecoderMethod"))
		{
			let name = field.mValue as StringInit;
			if ((name != null) && !name.mValue.IsEmpty)
			{
				strBuffer.Append(name.mValue);
				return false;
			}
		}
		if (type.IsSubClassOf("RegisterOperand"))
			return FindDecoderMethod(type.GetDef("RegClass"), strBuffer);
		if (type.IsSubClassOf("RegisterClass"))
			strBuffer.AppendF($"Decode{type.Name}RegisterClass");
		else if (type.IsSubClassOf("RegClassByHwMode"))
			strBuffer.AppendF($"Decode{type.Name}RegClassByHwMode");
		return true;
	}

	void ReadBits(BumpAllocator alloc, VarLenInst encoding)
	{
		mBits = .(alloc, encoding.mWidth);
		mMandatory = mBits;
		int position = 0;
		for (let segment in encoding.mSegments)
		{
			if (let bits = segment.mFixed as BitsInit)
				mBits.Set(bits.Bits, position);
			else if (let bit = segment.mFixed as BitInit)
				mBits.Set(position, bit.mValue);
			position += segment.mWidth;
		}
	}

	/// Reports bits beyond the size of the instruction that are set.
	void CheckUpperBits(RecordVal* field, Span<Init> bits, int width)
	{
		for (let bit in bits.Slice(width))
		{
			let known = bit as BitInit;
			if ((known != null) ? !known.mValue : (bit is UnsetInit))
				continue;
			Console.Error.Write(scope $"note: {*field};\n");
			Diag.Fatal(mDef, scope $"{mName}: Size is {width} bits, but {field.Name} bits beyond that are    not zero/unset");
		}
	}

	void ReadBits(BumpAllocator alloc, BitsInit init)
	{
		let bits = init.Bits;
		let width = mDef.GetInt("Size") * 8;
		if (bits.Length < width)
			Diag.Fatal(mDef, scope $"{mName}: Size is {width} bits, but Inst specifies only {bits.Length} bits");
		CheckUpperBits(mDef.GetValue("Inst"), bits, width);
		mBits = .(alloc, width);
		mBits.Set(bits.Slice(0, width));
		mMandatory = mBits;

		let softFail = mDef.GetValue("SoftFail");
		if (softFail == null)
			return;
		let softBits = softFail.mValue as BitsInit;
		if ((softBits == null) || (softBits.Count != bits.Length))
		{
			Diag.Note(mDef.mLocs, "in record");
			SMLoc[1] locs = .(softFail.mLoc);
			Diag.Fatal(locs, scope $"SoftFail field, if defined, must be of the same type as Inst, which is bits<{bits.Length}>");
		}
		CheckUpperBits(softFail, softBits.Bits, width);
		for (int i < width)
		{
			let bit = softBits.Bits[i] as BitInit;
			if ((bit == null) || !bit.mValue)
				continue;
			if (!mBits.IsKnown(i))
			{
				Diag.Note(mDef.mLocs, "in record");
				Diag.Error(softFail.mLoc, scope $"SoftFail{{{i}}} = 1 requires Inst{{{i}}} to be fully defined (0 or 1, not '?')");
			}
			if (mSoftFail.IsEmpty)
			{
				mMandatory = .(alloc, width);
				mBits.mZero.CopyTo(mMandatory.mZero);
				mBits.mOne.CopyTo(mMandatory.mOne);
				let count = (width + 63) / 64;
				mSoftFail = .(new:alloc uint64[count]* (?), count);
				Internal.MemSet(mSoftFail.Ptr, 0, count * 8);
			}
			let mask = 1UL << (i % 64);
			mSoftFail[i / 64] |= mask;
			mMandatory.mZero[i / 64] &= ~mask;
			mMandatory.mOne[i / 64] &= ~mask;
		}
	}

	void ReadOperands(VarLenInst encoding)
	{
		let operands = mInstruction.mOperands;
		let tiedTo = scope List<int>();
		for (let operand in operands.mItems)
		{
			if ((operand.mMIOperandInfo != null) && (operand.mMIOperandInfo.Count > 0))
			{
				for (let part in operand.mMIOperandInfo.Args)
					mOperands.Add(new .(((DefInit)part).mDef));
			}
			else
				mOperands.Add(new .(operand.mDef));
			tiedTo.Add(-1);
			let tied = operand.TiedOperand;
			if (tied < 0)
				continue;
			if (tied >= tiedTo.Count)
				Diag.Fatal(mDef, scope $"{mName}: '{operand.mName}' is tied to a later operand, which is not supported");
			tiedTo.Back = tied;
			tiedTo[tied] = @operand.Index;
		}

		int position = 0;
		for (let segment in encoding.mSegments)
		{
			if ((segment.mFixed == null) && !segment.mOperand.IsEmpty)
			{
				let place = operands.Parse(segment.mOperand);
				let field = EncodingField(position, segment.mWidth, segment.mLowBit);
				let operand = mOperands[operands.Flatten(place)];
				operand.mFields.Add(field);
				if (!segment.mDecoder.IsEmpty)
					operand.mDecoder.Set(segment.mDecoder);
				let tied = tiedTo[place.mOperand];
				if (tied >= 0)
					mOperands[operands.Flatten(.(tied, place.mPart))].mFields.Add(field);
			}
			position += segment.mWidth;
		}
	}

	/// Finds the field of the encoding for an operand, and its constant and variable bits.
	void ReadFields(Span<Init> bits, Dictionary<StringView, StringView> tiedNames, Record type, StringView name, OperandEncoding operand)
	{
		operand.mName = name;
		let tiedName = tiedNames.TryGetValue(name, let other) ? other : "";
		var field = mDef.GetValue(name);
		if ((field == null) && !tiedName.IsEmpty)
			field = mDef.GetValue(tiedName);
		if (field == null)
		{
			operand.mHasNoEncoding = true;
			return;
		}
		if (let bit = field.mValue as BitInit)
		{
			operand.mInitValue = bit.mValue ? 1 : 0;
			return;
		}
		if (let fieldBits = field.mValue as BitsInit)
		{
			if (fieldBits.Count == 0)
			{
				if (operand.mDecoder.IsEmpty)
					Diag.Error(mDef.mLocs, scope $"operand '{name}' of type '{type.Name}' must have a decoder method");
				return;
			}
			for (int i < fieldBits.Count)
			{
				if (let bit = fieldBits.Bits[i] as BitInit)
					operand.mInitValue = operand.mInitValue.GetValueOrDefault() | ((bit.mValue ? 1UL : 0) << (i & 63));
			}
		}

		// The variable bits can be in several places and in any order.
		int start = 0;
		while (start < bits.Length)
		{
			int end = start, offset = 0;
			for (; end < bits.Length; end++)
			{
				var variable = bits[end] as VarInit;
				if (let part = bits[end] as VarBitInit)
				{
					variable = part.mVar as VarInit;
					if (start == end)
						offset = part.mBit;
					else if (part.mBit != offset + end - start)
						break;
				}
				if ((variable == null) || ((variable.Name != name) && (variable.Name != tiedName)))
					break;
			}
			if (start == end)
				end++;
			else
				operand.mFields.Add(.(start, end - start, offset));
			start = end;
		}
		if (!operand.mInitValue.HasValue && operand.mFields.IsEmpty)
			operand.mHasNoEncoding = true;
	}

	void ReadOperands(BitsInit init)
	{
		let operands = mInstruction.mOperands;
		// Operands that the encoding leaves out can be tied to others.
		let tiedNames = scope Dictionary<StringView, StringView>();
		for (let operand in operands.mItems)
		{
			for (int i < operand.mConstraints.Count)
			{
				if (!(operand.mConstraints[i] case .Tied(let number)))
					continue;
				StringView GetName(OperandInfo info, int part) => info.mPartNames[part].IsEmpty ? info.mName : info.mPartNames[part];
				let place = operands.Unflatten(number);
				let tiedName = GetName(operands[place.mOperand], place.mPart), name = GetName(operand, i);
				tiedNames[name] = tiedName;
				tiedNames[tiedName] = name;
			}
		}

		for (let operand in operands.mItems)
		{
			let info = operand.mMIOperandInfo;
			let result = new OperandEncoding(operand.mDef);
			if ((info != null) && !operand.mPartNames[0].IsEmpty)
			{
				if (!result.mDecoder.IsEmpty)
					Diag.Error(mDef.mLocs, scope $"DecoderEmitter: operand \"{operand.mName}\" has type \"{operand.mDef.Name}\" with a custom DecoderMethod, but also named sub-operands.");
				else
				{
					for (int i < info.Count)
					{
						let type = ((DefInit)info.Args[i]).mDef;
						let part = new OperandEncoding(type);
						ReadFields(init.Bits, tiedNames, type, operand.mPartNames[i], part);
						mOperands.Add(part);
					}
				}
				delete result;
				continue;
			}
			if ((info != null) && (info.Count > 0) && result.mDecoder.IsEmpty)
			{
				Diag.Error(mDef.mLocs, scope $"DecoderEmitter: operand \"{operand.mName}\" has non-empty MIOperandInfo, but doesn't have a custom decoder!");
				Console.Error.Write(scope $"note: Dumping record for previous error:\n{mDef}");
				delete result;
				continue;
			}
			ReadFields(init.Bits, tiedNames, operand.mDef, operand.mName, result);
			mOperands.Add(result);
		}
	}
}
