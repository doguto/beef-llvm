// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of VarLenInst of llvm/utils/TableGen/Common/VarLenCodeEmitterGen.cpp
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A part of an encoding, which is either fixed or taken from an operand.
struct EncodingSegment
{
	public int mWidth;
	/// The fixed bits: a BitInit or BitsInit. Null for an operand.
	public Init mFixed;
	/// The operand with a dollar sign before its name.
	public StringView mOperand;
	/// The first bit of the operand.
	public int mLowBit;
	/// Functions to use in place of those of the operand, or empty.
	public StringView mEncoder;
	public StringView mDecoder;
}

/// An encoding of variable length, which its instruction gives as a DAG.
class VarLenInst
{
	RecordKeeper mRecords;
	SMLoc[1] mLocs;
	/// From the lowest bits to the highest.
	public List<EncodingSegment> mSegments = new .() ~ delete _;
	public int mWidth;
	public bool mHasOperands;

	/// Reads the field Inst.
	public this(Record def)
	{
		mRecords = def.mRecords;
		let value = def.GetValue("Inst");
		mLocs[0] = value.mLoc;
		let dag = value.mValue as DagInit;
		if (dag == null)
			Fail(scope $"Inst of '{def.Name}' is not a dag");
		Add(dag);
		for (let segment in mSegments)
			mWidth += segment.mWidth;
	}

	[NoReturn]
	void Fail(StringView message)
	{
		mRecords.mDiag.Fatal(mLocs, message);
	}

	/// Finds (encoder "name") and (decoder "name").
	void ReadCoders(Span<Init> args, ref EncodingSegment segment)
	{
		for (let arg in args)
		{
			let dag = arg as DagInit;
			let op = dag?.Operator as DefInit;
			if (op == null)
				continue;
			let name = op.mDef.Name;
			if ((name != "encoder") && (name != "decoder"))
				continue;
			let functionName = dag.Args.IsEmpty ? null : dag.Args[0] as StringInit;
			if (functionName == null)
				mRecords.mDiag.Fatal(scope $"expected '{name}' directive to be followed by a custom function name.");
			if (name == "encoder")
				segment.mEncoder = functionName.mValue;
			else
				segment.mDecoder = functionName.mValue;
		}
	}

	void Add(DagInit dag)
	{
		let op = dag.Operator.ToString(.. scope .());
		let args = dag.Args;
		switch (op)
		{
		case "ascend":
			for (let arg in args)
				AddArgument(arg, op);
		case "descend":
			for (int i = args.Length - 1; i >= 0; i--)
				AddArgument(args[i], op);
		case "operand":
			if (args.Length < 2)
				Fail("Expecting at least 2 arguments for `operand`");
			let name = args[0] as StringInit;
			let width = args[1] as IntInit;
			if ((name == null) || (width == null))
				Fail("Invalid argument types for `operand`");
			if (width.mValue <= 0)
				Fail("Invalid number of bits for `operand`");
			AddOperand(name.mValue, width.mValue, 0, args.Slice(2));
		case "slice":
			if (args.Length < 3)
				Fail("Expecting at least 3 arguments for `slice`");
			let name = args[0] as StringInit;
			let first = args[1] as IntInit, last = args[2] as IntInit;
			if ((name == null) || (first == null) || (last == null))
				Fail("Invalid argument types for `slice`");
			if ((first.mValue < 0) || (last.mValue < 0))
				Fail("Invalid bit range for `slice`");
			// The highest bit can be the first or the last one.
			AddOperand(name.mValue, Math.Abs(first.mValue - last.mValue) + 1, Math.Min(first.mValue, last.mValue), args.Slice(3));
		}
	}

	void AddOperand(StringView name, int width, int lowBit, Span<Init> coders)
	{
		EncodingSegment segment = .() { mWidth = width, mOperand = name, mLowBit = lowBit };
		ReadCoders(coders, ref segment);
		mSegments.Add(segment);
		mHasOperands = true;
	}

	void AddArgument(Init arg, StringView op)
	{
		if (let bits = arg as BitsInit)
		{
			if (!bits.IsComplete)
				Fail(scope $"Expecting complete bits init in `{op}`");
			mSegments.Add(.() { mWidth = bits.Count, mFixed = bits });
		}
		else if (arg is BitInit)
			mSegments.Add(.() { mWidth = 1, mFixed = arg });
		else if (let dag = arg as DagInit)
			Add(dag);
		else
			Fail(scope $"Unrecognized type of argument in `{op}`: {arg}");
	}
}
