// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/AsmPrinter.cpp, for ELF
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using static BeefLLVM.IR.InstCast;

namespace BeefLLVM.CodeGen;

extension AsmPrinter
{
	/// Whether upstream stores a constant as an array of plain numbers. (ConstantDataSequential)
	protected static bool IsData(Constant constant)
	{
		if (constant is ConstantString)
			return true;
		if (let aggregate = constant as ConstantAggregate)
			return !aggregate.TracksUses;
		return (constant is ConstantSplat) && ConstantAggregate.IsDataElement(constant.mType.ElementType) && !constant.IsNullValue &&
			((((ConstantSplat)constant).Element is ConstantInt) || (((ConstantSplat)constant).Element is ConstantFP));
	}

	/// The byte that a constant repeats all over, or -1.
	int GetRepeatedByte(Constant constant)
	{
		int Repeated(APInt value)
		{
			let first = (int)(value.GetWord(0) & 0xFF);
			for (int i = 8; i < value.Width; i += 8)
			{
				if ((int)((value.GetWord(i / 64) >> (i % 64)) & 0xFF) != first)
					return -1;
			}
			return first;
		}
		if (let number = constant as ConstantInt)
			return number.mType.IsVector ? -1 : Repeated(number.mValue.ZExt((.)mLayout.AllocSize(number.mType) * 8));
		if (let text = constant as ConstantString)
		{
			for (let char in text.mBytes.RawChars)
			{
				if (char != text.mBytes[0])
					return -1;
			}
			return (uint8)text.mBytes[0];
		}
		if (IsData(constant))
		{
			int result = -1;
			for (int i < (int)constant.mType.NumElements)
			{
				let element = constant.GetElement(i);
				let value = (element is ConstantInt) ? Repeated(((ConstantInt)element).mValue) : Repeated(((ConstantFP)element).mValue.mBits);
				if ((value < 0) || ((i > 0) && (value != result)))
					return -1;
				result = value;
			}
			return result;
		}
		if (constant.mType.IsArray && (constant is ConstantAggregate))
		{
			// All operands of the array have to be the same.
			let first = constant.GetElement(0);
			let result = GetRepeatedByte(first);
			for (int i = 1; (result >= 0) && (i < constant.NumOperands); i++)
			{
				if (constant.GetElement(i) != first)
					return -1;
			}
			return result;
		}
		return -1;
	}

	/// Emits a constant with the padding of its type.
	public void EmitConstant(Constant constant)
	{
		if (mLayout.AllocSize(constant.mType) != 0)
			EmitConstant(constant, null, 0);
	}

	/// user is the global that has the constant at offset, if known.
	void EmitConstant(Constant constant, Constant user, uint64 offset)
	{
		let type = constant.mType;
		let size = mLayout.AllocSize(type);
		var user;
		// Globals with sub-elements such as combinations of arrays and structs are handled recursively. Keep track of the constant symbol base.
		if ((user == null) && constant.TracksUses)
		{
			int count = 0;
			for (let use in constant.Uses)
			{
				user = use.mUser as Constant;
				if (++count > 1)
				{
					user = null;
					break;
				}
			}
		}
		if ((constant is ConstantAggregateZero) || (constant is UndefValue))
		{
			EmitZeros(size);
			return;
		}
		if (IsData(constant))
		{
			EmitData(constant, size);
			return;
		}
		if (type.IsVector && !(constant is ConstantExpr))
		{
			EmitVector(constant, size);
			return;
		}
		if (let number = constant as ConstantInt)
		{
			let storeSize = mLayout.StoreSize(type);
			// 8 bytes is the most that a directive holds.
			if (storeSize <= 8)
			{
				CommentHex(number.ZExtValue);
				mStreamer.EmitIntValue(number.ZExtValue, (.)storeSize);
			}
			else
				EmitLargeInt(number.mValue, storeSize);
			EmitZeros(size - storeSize);
			return;
		}
		if (let number = constant as ConstantFP)
		{
			EmitFloat(number);
			return;
		}
		if (type.IsPointer && constant.IsNullValue)
		{
			mStreamer.EmitIntValue(0, (.)size);
			return;
		}
		if (type.IsArray)
		{
			let repeated = GetRepeatedByte(constant);
			if (repeated >= 0)
			{
				mStreamer.EmitFill(size, (.)repeated);
				return;
			}
			let stride = mLayout.AllocSize(type.ElementType);
			for (int i < (int)type.NumElements)
				EmitConstant(constant.GetElement(i), user, offset + (.)i * stride);
			return;
		}
		if (type.IsStruct)
		{
			let layout = mLayout.GetStructLayout(type);
			let count = type.mContained.Count;
			for (int i < count)
			{
				let start = layout.mOffsets[i];
				EmitConstant(constant.GetElement(i), user, offset + start);
				// Insert padding - this may include padding to increase the size of the current field up to the ABI size (if the struct is not
				// packed) as well as padding to ensure that the next field starts at the right offset.
				EmitZeros(((i + 1 < count) ? layout.mOffsets[i + 1] : size) - start - mLayout.AllocSize(type.mContained[i]));
			}
			return;
		}
		if (let expr = constant as ConstantExpr)
		{
			// Look through bitcasts, which might not be able to be MCExpr'ized (e.g. of vectors).
			if (expr.mOpcode == .BitCast)
			{
				EmitConstant((Constant)expr.GetOperand(0), null, 0);
				return;
			}
			if (size > 8)
			{
				// If the constant expression's size is greater than 64-bits, then we have to emit the value in chunks. Try to constant fold the value
				// and emit it that way.
				let folded = ConstantFolding.ConstantFoldConstant(expr, mLayout);
				if (folded != expr)
				{
					EmitConstant(folded, null, 0);
					return;
				}
			}
		}
		// Otherwise, it must be a ConstantExpr. Lower it to an MCExpr, then emit it thread the streamer with EmitValue.
		mStreamer.EmitValue(UseGOTEntry(LowerConstant(constant), user, offset), (.)size);
	}

	void EmitZeros(uint64 size)
	{
		if (size > 0)
			mStreamer.EmitZeros(size);
	}

	void CommentHex(uint64 value)
	{
		if (mIsVerbose)
			Comment(scope String("0x")..Append(value.ToString(.. scope .(), "x", null)));
	}

	/// Emits an array or a vector of plain numbers.
	void EmitData(Constant constant, uint64 size)
	{
		let repeated = GetRepeatedByte(constant);
		if ((repeated >= 0) && (size > 1))
		{
			mStreamer.EmitFill(size, (.)repeated);
			return;
		}
		let type = constant.mType, element = type.ElementType;
		let count = (int)type.NumElements;
		if (type.IsArray && element.IsIntegerOf(8))
		{
			if (let text = constant as ConstantString)
				mStreamer.EmitBytes(text.mBytes);
			else
			{
				let bytes = scope String();
				for (int i < count)
					bytes.Append((char8)((ConstantInt)constant.GetElement(i)).ZExtValue);
				mStreamer.EmitBytes(bytes);
			}
			return;
		}
		let stride = mLayout.AllocSize(element);
		if (let text = constant as ConstantString)
		{
			for (let char in text.mBytes.RawChars)
			{
				CommentHex((uint8)char);
				mStreamer.EmitIntValue((uint8)char, 1);
			}
		}
		else
		{
			for (int i < count)
			{
				let value = constant.GetElement(i);
				if (let number = value as ConstantInt)
				{
					CommentHex(number.ZExtValue);
					mStreamer.EmitIntValue(number.ZExtValue, (.)stride);
				}
				else
					EmitFloat((ConstantFP)value);
			}
		}
		EmitZeros(size - stride * (.)count);
	}

	void EmitFloat(ConstantFP number)
	{
		if (mIsVerbose)
		{
			let text = scope String();
			number.mType.ToString(text);
			number.mValue.ToDecimalString(text..Append(' '));
			Comment(text);
		}
		let bits = number.mValue.mBits;
		// PPC's long double has odd notions of endianness compared to how LLVM handles it: p[0] goes first for *big* endian on PPC.
		var left = bits.Width / 8;
		for (int i = 0; left > 0; i++)
		{
			mStreamer.EmitIntValueInHexWithPadding(bits.GetWord(i), (.)Math.Min(left, 8));
			left -= 8;
		}
		EmitZeros(mLayout.AllocSize(number.mType) - mLayout.StoreSize(number.mType));
	}

	/// The words of a number, and then the rest of up to 63 bits in one piece.
	void EmitLargeInt(APInt value, uint64 storeSize)
	{
		let numWords = value.Width / 64;
		for (int i < numWords)
			mStreamer.EmitIntValue(value.GetWord(i), 8);
		if (value.Width % 64 != 0)
			mStreamer.EmitIntValue(value.GetWord(numWords), (.)storeSize - numWords * 8);
	}

	/// Vectors have no padding between their elements.
	void EmitVector(Constant constant, uint64 size)
	{
		let type = constant.mType, element = type.ElementType;
		uint64 emitted;
		if (mLayout.SizeInBits(element) != mLayout.AllocSize(element) * 8)
		{
			// If the allocation size of an element is different from the size in bits, printing each element separately will insert incorrect padding.
			//
			// The general algorithm here is complicated; instead of writing it out here, just use the existing code in ConstantFolding.
			let whole = mModule.mContext.GetInt((.)mLayout.SizeInBits(type));
			let number = ConstantFolding.ConstantFoldConstant(ConstantFolding.ConstantFoldCastOperand(.BitCast, constant, whole, mLayout) ?? constant, mLayout) as ConstantInt;
			if ((number == null) || number.mType.IsVector)
				CodeGenError.Fatal("Cannot lower vector global with unusual element type");
			emitted = mLayout.StoreSize(type);
			EmitLargeInt(number.mValue, emitted);
		}
		else
		{
			let count = (int)type.NumElements;
			for (int i < count)
				EmitConstant(constant.GetElement(i), null, 0);
			emitted = mLayout.AllocSize(element) * (.)count;
		}
		EmitZeros(size - emitted);
	}

	static bool IsDSOLocalEquivalent(Value value)
	{
		var value;
		while (value is ConstantExpr)
			value = ((ConstantExpr)value).GetOperand(0);
		let wrapper = value as GlobalWrapper;
		return (wrapper != null) && (wrapper.mKind == .DSOLocalEquivalent);
	}

	/// An expression for the value of a constant of up to 64 bits.
	public MCExpr LowerConstant(Constant constant)
	{
		if (constant.IsNullValue || (constant is UndefValue))
			return MCConstantExpr.Create(0, mContext);
		if (let number = constant as ConstantInt)
			return MCConstantExpr.Create((.)number.ZExtValue, mContext);
		if (let global = constant as GlobalValue)
			return MCSymbolRefExpr.Create(GetSymbol(global), mContext);
		if (let address = constant as BlockAddress)
			return MCSymbolRefExpr.Create(GetBlockAddressSymbol(address.Block), mContext);
		if (let wrapper = constant as GlobalWrapper)
			return MCSymbolRefExpr.Create(GetSymbol((GlobalValue)wrapper.GetOperand(0)), mContext, (wrapper.mKind == .DSOLocalEquivalent) ? PLTSpecifier : 0);
		if (constant is ConstantPtrAuth)
			CodeGenError.Fatal("ptrauth constants are not supported for this target");
		let expr = constant as ConstantExpr;
		if (expr == null)
			return FailToLower(constant);
		let first = (Constant)expr.GetOperand(0);
		switch (expr.mOpcode)
		{
		case .AddrSpaceCast:
			if (mMachine.IsNoopAddrSpaceCast(first.mType.AddressSpace, expr.mType.AddressSpace))
				return LowerConstant(first);
			return FailToLower(constant);
		case .GetElementPtr:
			var offset = APInt(mLayout.IndexBits(expr.mType.AddressSpace), 0);
			AsGEPOperator(expr).AccumulateConstantOffset(mLayout, ref offset);
			let start = LowerConstant(first);
			return offset.IsZero ? start : MCBinaryExpr.CreateAdd(start, MCConstantExpr.Create(offset.SExtValue, mContext), mContext);
		// We emit the value and depend on the assembler to truncate the generated expression properly. This is important for differences between
		// blockaddress labels. Since the two labels are in the same function, it is reasonable to treat their delta as a 32-bit value.
		case .Trunc, .BitCast: return LowerConstant(first);
		case .IntToPtr:
			// Handle casts to pointers by changing them into casts to the appropriate integer type. This promotes constant folding and simplifies this
			// code.
			if (let number = ConstantFolding.ConstantFoldIntegerCast(first, mLayout.GetIntPtrType(expr.mType), false, mLayout))
				return LowerConstant(number);
			return FailToLower(constant);
		case .PtrToInt, .PtrToAddr:
			// We can emit the pointer value into this slot if the slot is an integer slot equal to the size of the pointer. If the pointer is larger than
			// the resultant integer, then as with Trunc just depend on the assembler to truncate it.
			if (mLayout.AllocSize(expr.mType) <= mLayout.AllocSize(first.mType))
				return LowerConstant(first);
			return FailToLower(constant);
		case .Sub:
			let second = (Constant)expr.GetOperand(1);
			GlobalValue left = null, right = null;
			APInt leftOffset = .(64, 0), rightOffset = .(64, 0);
			if (ConstantFolding.IsConstantOffsetFromGlobal(first, ref left, ref leftOffset, mLayout) &&
				ConstantFolding.IsConstantOffsetFromGlobal(second, ref right, ref rightOffset, mLayout))
			{
				let addend = leftOffset.SExtValue &- rightOffset.SExtValue;
				// Try the generic symbol difference first.
				let reference = mObjectFile.LowerRelativeReference(left, right, addend);
				if (reference != null)
					return reference;
				let specifier = IsDSOLocalEquivalent(first) ? PLTSpecifier : 0;
				let difference = MCBinaryExpr.CreateSub(MCSymbolRefExpr.Create(GetSymbol(left), mContext, specifier),
					MCSymbolRefExpr.Create(GetSymbol(right), mContext), mContext);
				return (addend == 0) ? difference : MCBinaryExpr.CreateAdd(difference, MCConstantExpr.Create(addend, mContext), mContext);
			}
			return MCBinaryExpr.CreateSub(LowerConstant(first), LowerConstant(second), mContext);
		case .Add: return MCBinaryExpr.CreateAdd(LowerConstant(first), LowerConstant((Constant)expr.GetOperand(1)), mContext);
		default: return FailToLower(constant);
		}
	}

	MCExpr FailToLower(Constant constant)
	{
		// If the code isn't optimized, there may be outstanding folding opportunities. Attempt to fold the expression using DataLayout as a last resort
		// before giving up.
		let folded = ConstantFolding.ConstantFoldConstant(constant, mLayout);
		if (folded != constant)
			return LowerConstant(folded);
		ReportError(scope $"unsupported expression in static initializer: {AsmWriter.PrintOperand(constant, .. scope .(), false)}");
		return MCConstantExpr.Create(0, mContext);
	}
}
