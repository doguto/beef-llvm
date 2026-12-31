// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of BitcodeReader::parseConstants and BitcodeReader::materializeValue in llvm/lib/Bitcode/Reader/BitcodeReader.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Bitcode;

extension BitcodeReader
{
	/// A constant with operands, which may be numbered later in the same block.
	class PendingConstant
	{
		public uint32 mCode;
		public IRType mType;
		public List<uint64> mRecord = new .() ~ delete _;
		/// Its operands are being resolved.
		public bool mIsActive;
	}
	/// By number; null for the constants that are known already.
	List<PendingConstant> mPendingConstants = new .() ~ DeleteContainerAndItems!(_);
	/// Number of the first constant in mPendingConstants.
	int mFirstPending;

	/// The blocks of functions whose address was taken or whose body was read. Those of a function without a body yet stand in
	/// for the ones to come, and may be null.
	Dictionary<IRFunction, List<BasicBlock>> mFunctionBlocks = new .() ~ DeleteDictionaryAndValues!(_);

	/// More elements than this are no plausible constant, and would only use up the memory.
	const uint64 cMaxElements = 1 << 24;

	bool CheckElements(IRType type)
	{
		if (!type.IsVector || (type.NumElements <= cMaxElements))
			return true;
		Unsupported("constant of a vector type with that many elements is");
		return false;
	}

	void ReadConstants()
	{
		mStream.EnterBlock(BlockId.cConstants);
		IRType type = mContext.Int32Type;
		mFirstPending = mValues.Count;
		while (NextRecord(let code))
		{
			if (code == ConstantCode.cSettype)
			{
				type = TakeType();
				if ((type != null) && (type.IsVoid || type.IsFunction || type.IsLabel || type.IsMetadata))
					Fail("Invalid constant type");
				continue;
			}
			Value value = null;
			if (IsSimpleConstant(code))
			{
				value = CheckElements(type) ? MakeSimpleConstant(code, type) : null;
				if ((value == null) && !Failed)
					Fail("Invalid record");
			}
			PendingConstant pending = null;
			if (value == null)
			{
				pending = new .();
				pending.mCode = code;
				pending.mType = type;
				pending.mRecord.AddRange(mRecord);
			}
			mPendingConstants.Add(pending);
			mValues.Add(value);
		}
		for (int i = 0; (i < mPendingConstants.Count) && !Failed; i++)
			ResolveConstant(i);
		ClearAndDeleteItems!(mPendingConstants);
	}

	static bool IsSimpleConstant(uint32 code)
	{
		switch (code)
		{
		case ConstantCode.cNull, ConstantCode.cUndef, ConstantCode.cPoison, ConstantCode.cInteger, ConstantCode.cWideInteger,
			ConstantCode.cFloat, ConstantCode.cString, ConstantCode.cCstring, ConstantCode.cData, ConstantCode.cInlineasm: return true;
		default: return false;
		}
	}

	APFloat MakeFloat(FloatKind kind, Span<uint64> words)
	{
		let width = kind.SizeInBits;
		if ((width == 80) && (words.Length >= 2))
			return .(kind, .(width, scope uint64[]((words[1] & 0xFFFF) | (words[0] << 16), words[0] >> 48)));
		return .(kind, .(width, words));
	}

	/// Null when the type does not suit.
	Value MakeSimpleConstant(uint32 code, IRType type)
	{
		switch (code)
		{
		case ConstantCode.cNull:
			if (type.IsStruct && type.mOpaque)
				return null;
			if ((type.mKind == .X86AMX) || type.IsTargetExt || type.IsToken || type.IsFirstClass)
				return mContext.GetNull(type);
			return null;
		case ConstantCode.cUndef: return mContext.GetUndef(type);
		case ConstantCode.cPoison: return mContext.GetPoison(type);
		case ConstantCode.cInteger:
			let number = DecodeSigned(Take());
			return type.IsIntOrIntVector ? mContext.GetInt(type, number, true) : null;
		case ConstantCode.cWideInteger:
			return type.IsIntOrIntVector ? mContext.GetInt(type, TakeWide((uint64)mRecord.Count, type.ScalarType.BitWidth)) : null;
		case ConstantCode.cFloat:
			if (!type.IsFPOrFPVector || mRecord.IsEmpty)
				return null;
			return mContext.GetFP(type, MakeFloat(type.ScalarType.FloatKind, mRecord));
		case ConstantCode.cString, ConstantCode.cCstring:
			let text = TakeText(.. scope .());
			if (code == ConstantCode.cCstring)
				text.Append('\0');
			let isVector = type.IsVector;
			if ((!type.IsArray && !isVector) || !type.ElementType.IsIntegerOf(8) || (type.NumElements != (uint64)text.Length) || type.IsScalableVector)
				return null;
			if (!isVector)
				return mContext.GetString(text);
			let elements = scope List<Constant>();
			for (let c in text.RawChars)
				elements.Add(mContext.GetInt(mContext.Int8Type, (uint8)c));
			return mContext.GetAggregate(type, elements);
		case ConstantCode.cData:
			if ((!type.IsArray && !type.IsVector) || type.IsScalableVector || (type.NumElements != (uint64)mRecord.Count) || mRecord.IsEmpty)
				return null;
			let elementType = type.ElementType;
			let width = elementType.IsInteger ? elementType.BitWidth : elementType.IsFloatingPoint ? elementType.FloatKind.SizeInBits : 0;
			if ((width != 8) && (width != 16) && (width != 32) && (width != 64))
				return null;
			let elements = scope List<Constant>();
			for (var word in mRecord)
				elements.Add(elementType.IsInteger ? mContext.GetInt(elementType, word) : mContext.GetFP(elementType, .(elementType.FloatKind, .(width, word))));
			return mContext.GetAggregate(type, elements);
		case ConstantCode.cInlineasm:
			let functionType = TakeType();
			let flags = Take();
			let assembly = scope String(), constraints = scope String();
			for (let text in String[?](assembly, constraints))
			{
				let length = Take();
				if (length > (uint64)(mRecord.Count - mNext))
					return null;
				for (uint64 i < length)
					text.Append((char8)Take());
			}
			if (Failed || !functionType.IsFunction || !type.IsPointer)
				return null;
			let inlineAsm = new InlineAsm(mContext.GetPointer(0));
			inlineAsm.mFunctionType = functionType;
			inlineAsm.mAsm = new .(assembly);
			AutoUpgrade.UpgradeInlineAsm(inlineAsm.mAsm);
			inlineAsm.mConstraints = new .(constraints);
			inlineAsm.mSideEffect = (flags & 1) != 0;
			inlineAsm.mAlignStack = (flags & 2) != 0;
			inlineAsm.mIntelDialect = (flags & 4) != 0;
			inlineAsm.mCanThrow = (flags & 8) != 0;
			return mContext.OwnInlineAsm(inlineAsm);
		default: return null;
		}
	}

	/// The constant with this number, or null with an error.
	Constant GetConstant(uint64 id)
	{
		if (id < (uint64)mValues.Count)
		{
			if (let constant = mValues[(int)id] as Constant)
				return constant;
		}
		Fail("Invalid constant reference");
		return null;
	}

	/// Which elements of the record are numbers of constants.
	void GetOperandIds(PendingConstant pending, List<uint64> ids)
	{
		let record = pending.mRecord;
		void Add(int index)
		{
			if (index < record.Count)
				ids.Add(record[index]);
		}
		switch (pending.mCode)
		{
		case ConstantCode.cAggregate, ConstantCode.cPtrauth, ConstantCode.cPtrauth2: ids.AddRange(record);
		case ConstantCode.cCeBinop:
			Add(1);
			Add(2);
		case ConstantCode.cCeCast: Add(2);
		case ConstantCode.cCeExtractelt:
			Add(1);
			Add(3);
		case ConstantCode.cCeInsertelt:
			Add(0);
			Add(1);
			Add(3);
		case ConstantCode.cCeShufflevec, ConstantCode.cCeShufvecEx:
			let first = (pending.mCode == ConstantCode.cCeShufvecEx) ? 1 : 0;
			for (int i < 3)
				Add(first + i);
		case ConstantCode.cCeGep, ConstantCode.cCeGepWithInrange:
			for (int i = SkipRange(pending) + 1; i < record.Count; i += 2)
				ids.Add(record[i]);
		case ConstantCode.cDsoLocalEquivalent, ConstantCode.cNoCfiValue, ConstantCode.cBlockaddress: Add(1);
		default:
		}
	}

	/// Index of the first operand of a getelementptr expression.
	static int SkipRange(PendingConstant pending)
	{
		if (pending.mCode == ConstantCode.cCeGep)
			return 2;
		// The width, then either two numbers or the sizes of two numbers and their words.
		let record = pending.mRecord;
		if ((record.Count < 4) || (record[2] <= 64))
			return 5;
		let words = (record[3] & uint32.MaxValue) + (record[3] >> 32);
		return (words < (uint64)record.Count) ? 4 + (int)words : record.Count;
	}

	/// Makes a pending constant and, before it, those it refers to. Without recursion, as expressions can nest deeply.
	void ResolveConstant(int index)
	{
		if (mPendingConstants[index] == null)
			return;
		let stack = scope List<int>();
		stack.Add(index);
		let ids = scope List<uint64>();
		while (!stack.IsEmpty && !Failed)
		{
			let current = stack.Back;
			let pending = mPendingConstants[current];
			if (pending == null)
			{
				stack.PopBack();
				continue;
			}
			ids.Clear();
			GetOperandIds(pending, ids);
			let count = stack.Count;
			for (let id in ids)
			{
				let other = id - (uint64)mFirstPending;
				if ((id >= (uint64)mFirstPending) && (other < (uint64)mPendingConstants.Count) && (mPendingConstants[(int)other] != null))
				{
					if (mPendingConstants[(int)other].mIsActive || ((int)other == current))
					{
						Fail("Invalid constant reference");
						return;
					}
					stack.Add((int)other);
				}
			}
			pending.mIsActive = true;
			if (stack.Count > count)
				continue;
			stack.PopBack();
			mRecord.Clear();
			mRecord.AddRange(pending.mRecord);
			mNext = 0;
			let value = MakeConstant(pending.mCode, pending.mType);
			if ((value == null) || Failed)
			{
				Fail("Invalid constant");
				return;
			}
			if (value.mType != pending.mType)
			{
				Fail("Invalid type for a constant");
				return;
			}
			mValues[mFirstPending + current] = value;
			delete pending;
			mPendingConstants[current] = null;
		}
	}

	/// All constants referred to are known. Null when the operands do not suit.
	Constant MakeConstant(uint32 code, IRType type)
	{
		switch (code)
		{
		case ConstantCode.cAggregate:
			if ((!type.IsAggregate && !type.IsVector) || type.mOpaque || type.IsScalableVector || mRecord.IsEmpty)
				return null;
			if ((uint64)mRecord.Count != (type.IsStruct ? (uint64)type.mContained.Count : type.NumElements))
				return null;
			let elements = scope List<Constant>();
			for (let id in mRecord)
			{
				let element = GetConstant(id);
				if ((element == null) || (element.mType != type.GetTypeAtIndex((uint64)elements.Count)))
					return null;
				elements.Add(element);
			}
			return mContext.GetAggregate(type, elements);
		case ConstantCode.cCeBinop:
			let operation = Take();
			let a = GetConstant(Take());
			let b = GetConstant(Take());
			let flags = TakeOptional();
			if (Failed || (a.mType != b.mType))
				return null;
			let opcode = DecodeBinaryOp(operation, a.mType);
			if (!opcode.HasValue)
				return null;
			if ((opcode.Value != .Add) && (opcode.Value != .Sub) && (opcode.Value != .Xor))
			{
				Unsupported(scope $"constant expression {opcode.Value.Name} is");
				return null;
			}
			return ConstantFold.GetBinary(opcode.Value, a, b, DecodeFlags(opcode.Value, flags, false));
		case ConstantCode.cCeCast:
			let opcode = DecodeCast(Take());
			TakeType();
			let value = GetConstant(Take());
			if (!Failed && opcode.HasValue && AutoUpgrade.IsOldBitCast(opcode.Value, value.mType, type))
				return ConstantFold.GetCast(.IntToPtr, ConstantFold.GetCast(.PtrToInt, value, mContext.Int64Type), type);
			if (Failed || !opcode.HasValue || !ConstantFold.CastIsValid(opcode.Value, value.mType, type))
				return null;
			switch (opcode.Value)
			{
			case .Trunc, .PtrToInt, .PtrToAddr, .IntToPtr, .BitCast, .AddrSpaceCast: return ConstantFold.GetCast(opcode.Value, value, type);
			default:
				Unsupported(scope $"constant expression {opcode.Value.Name} is");
				return null;
			}
		case ConstantCode.cCeExtractelt:
			TakeType();
			let vector = GetConstant(Take());
			TakeType();
			let index = GetConstant(Take());
			if (Failed || !vector.mType.IsVector || !index.mType.IsInteger || !CheckElements(vector.mType))
				return null;
			return ConstantFold.GetExtractElement(vector, index);
		case ConstantCode.cCeInsertelt:
			let vector = GetConstant(Take());
			let element = GetConstant(Take());
			TakeType();
			let index = GetConstant(Take());
			if (Failed || !vector.mType.IsVector || (element.mType != vector.mType.ElementType) || !index.mType.IsInteger || !CheckElements(vector.mType))
				return null;
			return ConstantFold.GetInsertElement(vector, element, index);
		case ConstantCode.cCeShufflevec, ConstantCode.cCeShufvecEx:
			if (code == ConstantCode.cCeShufvecEx)
				TakeType();
			let a = GetConstant(Take());
			let b = GetConstant(Take());
			let maskValue = GetConstant(Take());
			let mask = scope List<int32>();
			if (Failed || !GetShuffleMask(a, b, maskValue, mask))
				return null;
			return MakeSplat(a, mask) ?? ConstantFold.GetShuffleVector(a, b, mask);
		case ConstantCode.cCeGep, ConstantCode.cCeGepWithInrange: return MakeGEP(code == ConstantCode.cCeGepWithInrange);
		case ConstantCode.cBlockaddress:
			TakeType();
			let func = GetConstant(Take()) as IRFunction;
			let number = Take();
			if (Failed || (func == null))
				return null;
			let block = GetAddressedBlock(func, number);
			return (block != null) ? mContext.GetBlockAddress(func, block) : null;
		case ConstantCode.cDsoLocalEquivalent, ConstantCode.cNoCfiValue:
			TakeType();
			let global = GetConstant(Take()) as GlobalValue;
			return (Failed || (global == null)) ? null : mContext.GetGlobalWrapper((code == ConstantCode.cNoCfiValue) ? .NoCFI : .DSOLocalEquivalent, global);
		case ConstantCode.cPtrauth, ConstantCode.cPtrauth2:
			let operands = scope List<Constant>();
			for (int i < (code == ConstantCode.cPtrauth) ? 4 : 5)
				operands.Add(GetConstant(Take()));
			// Older files have no deactivation symbol.
			if (operands.Count == 4)
				operands.Add(mContext.GetNull(mContext.GetPointer()));
			if (Failed || !operands[0].mType.IsPointer || !(operands[1] is ConstantInt) || !operands[1].mType.IsIntegerOf(32) ||
				!(operands[2] is ConstantInt) || !operands[2].mType.IsIntegerOf(64) || !operands[3].mType.IsPointer || !operands[4].mType.IsPointer)
				return null;
			return mContext.GetPtrAuth(operands);
		case ConstantCode.cCeGepOld, ConstantCode.cCeInboundsGep, ConstantCode.cCeGepWithInrangeIndexOld:
			Unsupported("old form of a getelementptr expression is");
			return null;
		case ConstantCode.cInlineasmOld, ConstantCode.cInlineasmOld2, ConstantCode.cInlineasmOld3:
			Unsupported("old form of inline assembly is");
			return null;
		case ConstantCode.cCeSelect, ConstantCode.cCeCmp, ConstantCode.cCeUnop:
			Unsupported(scope $"constant expression {(code == ConstantCode.cCeSelect) ? "select" : (code == ConstantCode.cCeCmp) ? "comparison" : "fneg"} is");
			return null;
		default:
			Unsupported(scope $"constant record {code} is");
			return null;
		}
	}

	/// A splat of a scalable type is written as a shuffle of a vector with one element inserted.
	Constant MakeSplat(Constant vector, List<int32> mask)
	{
		let insert = vector as ConstantExpr;
		if ((insert == null) || (insert.mOpcode != .InsertElement) || !vector.mType.IsScalableVector || !(insert.GetOperand(0) is PoisonValue) ||
			!((Constant)insert.GetOperand(2)).IsNullValue)
			return null;
		for (let lane in mask)
		{
			if (lane != 0)
				return null;
		}
		return mContext.GetSplat(mContext.GetVector(vector.mType.ElementType, (uint64)mask.Count, true), (Constant)insert.GetOperand(1));
	}

	Constant MakeGEP(bool hasRange)
	{
		let source = TakeType();
		let flags = DecodeFlags(.GetElementPtr, Take(), false);
		let bounds = scope List<APInt>();
		if (hasRange)
			TakeRange(TakeWidth(), bounds);
		let operands = scope List<Constant>();
		let values = scope List<Value>();
		while (HasMore && !Failed)
		{
			TakeType();
			let operand = GetConstant(Take());
			operands.Add(operand);
			values.Add(operand);
		}
		if (Failed || operands.IsEmpty || !CheckGEP(source, values) || source.IsScalableVector)
			return null;
		for (let operand in operands)
		{
			if (!CheckElements(operand.mType))
				return null;
		}
		if (!hasRange)
			return ConstantFold.GetGEP(source, operands, flags);
		if ((bounds[0].Width != mModule.mDataLayout.IndexBits(operands[0].mType.AddressSpace)) || !bounds[0].SLt(bounds[1]))
			return null;
		return ConstantFold.GetGEP(source, operands, flags, true, bounds[0], bounds[1]);
	}

	/// Whether operands[1...] can index into type, starting from the pointer in operands[0].
	bool CheckGEP(IRType type, List<Value> operands)
	{
		if (!operands[0].mType.IsPtrOrPtrVector || ((operands.Count > 1) && !type.IsSized))
			return false;
		IRType shape = null;
		for (let operand in operands)
		{
			if ((@operand.Index > 0) && !operand.mType.IsIntOrIntVector)
				return false;
			if (!operand.mType.IsVector)
				continue;
			let operandShape = operand.mType.WithScalarType(mContext.Int1Type);
			if ((shape != null) && (shape != operandShape))
				return false;
			shape = operandShape;
		}
		return GetElementPtrInst.GetIndexedType(type, operands) != null;
	}

	/// Checks the operands of a shuffle and reads its mask.
	bool GetShuffleMask(Value a, Value b, Value maskValue, List<int32> mask)
	{
		let type = maskValue.mType;
		let constant = maskValue as Constant;
		if (!a.mType.IsVector || (a.mType != b.mType) || !type.IsVector || !type.ElementType.IsIntegerOf(32) || (constant == null) ||
			(type.IsScalableVector != a.mType.IsScalableVector) || !CheckElements(type) || !CheckElements(a.mType))
			return false;
		let isUndef = constant is UndefValue;
		if (type.IsScalableVector && !isUndef && !constant.IsNullValue)
			return false;
		for (int i < (int)type.NumElements)
		{
			let element = (isUndef || type.IsScalableVector) ? null : constant.GetElement(i);
			if (let index = element as ConstantInt)
			{
				if (index.ZExtValue >= a.mType.NumElements * 2)
					return false;
				mask.Add((int32)index.ZExtValue);
			}
			else if (type.IsScalableVector && !isUndef)
				mask.Add(0);
			else if (isUndef || (element is UndefValue))
				mask.Add(ShuffleVectorInst.cPoison);
			else
				return false;
		}
		return true;
	}

	/// The block a blockaddress refers to, which may be one that is yet to come. Null after an error.
	BasicBlock GetAddressedBlock(IRFunction func, uint64 number)
	{
		// The address of the entry block cannot be taken.
		if ((number == 0) || (number > (uint64)mStream.BitCount))
		{
			Fail("Invalid ID");
			return null;
		}
		if (!mFunctionBlocks.TryGetValue(func, var blocks))
		{
			blocks = new .();
			mFunctionBlocks[func] = blocks;
		}
		while (func.IsDeclaration && ((uint64)blocks.Count <= number))
			blocks.Add(null);
		if (number >= (uint64)blocks.Count)
		{
			Fail("Invalid ID");
			return null;
		}
		var block = ref blocks[(int)number];
		if (block == null)
			block = new .(mContext);
		return block;
	}

	/// All functions have been read.
	void CheckBlockAddresses()
	{
		for (let func in mFunctionBlocks.Keys)
		{
			if (func.IsDeclaration)
				Fail("Never resolved function from blockaddress");
		}
	}
}
