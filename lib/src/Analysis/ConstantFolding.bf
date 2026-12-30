// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ConstantFolding.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Analysis;
using static BeefLLVM.IR.GepTypes;
using static BeefLLVM.Analysis.VectorUtils;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.IR.Algorithms;
namespace BeefLLVM.Analysis;

/// Flags that a cast may get back when its operand is found by undoing it.
struct PreservedCastFlags
{
	public bool mNNeg;
	public bool mNUW;
	public bool mNSW;
}

static class ConstantFolding
{
	typealias ConstantPair = (Constant, Constant);

	static IRType IndexedType(IRType source, Span<Constant> indices) => GetElementPtrInst.GetTypeAtIndices(source, ToValues(indices, .. scope .()));

	static void ToValues(Span<Constant> constants, List<Value> values)
	{
		for (let constant in constants)
			values.Add(constant);
	}


	// Constant Folding internal helper functions
	static Constant FoldConstVectorToAPInt(ref APInt result, IRType destTy, Constant c, IRType srcEltTy, int numSrcElts, DataLayout dl)
	{
		// Now that we know that the input value is a vector of integers, just shift
		// and insert them into our result.
		int bitShift = (int)dl.TypeSizeInBits(srcEltTy);
		for (int i = 0; i != numSrcElts; i++)
		{
			Constant element = null;
			if (!dl.mBigEndian)
				element = c.GetAggregateElement((numSrcElts - i) - 1);
			else
				element = c.GetAggregateElement(i);

			if (element is UndefValue)
			{
				result = result.Shl(bitShift);
				continue;
			}

			let elementCI = element as ConstantInt;
			if (elementCI == null)
				return ConstantExpr.BitCast(c, destTy);

			result = result.Shl(bitShift);
			result |= elementCI.mValue.ZExt(result.Width);
		}

		return null;
	}

	/// Constant fold bitcast, symbolically evaluating it with DataLayout.
	/// This always returns a non-null constant, but it may be a
	/// ConstantExpr if unfoldable.
	public static Constant FoldBitCast(Constant c, IRType destTy, DataLayout dl)
	{
		var c;

		// Catch the obvious splat cases.
		if (let res = ConstantFolding.ConstantFoldLoadFromUniformValue(c, destTy, dl))
			return res;

		if (let vTy = c.mType.AsVector)
		{
			// Handle a vector->scalar integer/fp cast.
			if (destTy.IsInteger || destTy.IsFloatingPoint)
			{
				int numSrcElts = (int)vTy.NumElements;
				let srcEltTy = vTy.ElementType;

				// If the vector is a vector of floating point, convert it to vector of int
				// to simplify things.
				if (srcEltTy.IsFloatingPoint)
				{
					int fpWidth = (int)((uint64)srcEltTy.PrimitiveSizeInBits);
					let srcIVTy = c.Context.GetInt(fpWidth).mContext.GetVector(c.Context.GetInt(fpWidth), (uint64)(numSrcElts));
					// Ask IR to do the conversion now that #elts line up.
					c = ConstantExpr.BitCast(c, srcIVTy);
				}

				var result = APInt((int)dl.TypeSizeInBits(destTy), 0);
				if (let ce = FoldConstVectorToAPInt(ref result, destTy, c, srcEltTy, numSrcElts, dl))
					return ce;

				if (destTy.IsInteger)
					return ConstantInt.Get(destTy, result);

				let fp = APFloat(destTy.FloatKind, result);
				return ConstantFP.Get(destTy, fp);
			}
		}

		// The code below only handles casts to vectors currently.
		let destVTy = destTy.AsVector;
		if (destVTy == null)
			return ConstantExpr.BitCast(c, destTy);

		// If this is a scalar -> vector cast, convert the input into a <1 x scalar>
		// vector so the code below can handle it uniformly.
		if ((!c.mType.IsVector) && ((c is ConstantFP) || (c is ConstantInt)))
		{
			let ops = c;
			// don't take the address of C!
			return FoldBitCast(ConstantAggregate.Get(scope Constant[](ops)), destTy, dl);
		}

		// Some of what follows may extend to cover scalable vectors but the current
		// implementation is fixed length specific.
		if (!c.mType.IsFixedVector)
			return ConstantExpr.BitCast(c, destTy);

		// If this is a bitcast from constant vector -> vector, fold it.
		if ((!IsConstantDataVector(c)) && (!IsConstantVector(c)) && (!(c is ConstantInt)) && (!(c is ConstantFP)))
			return ConstantExpr.BitCast(c, destTy);

		// If the element types match, IR can fold it.
		int numDstElt = (int)destVTy.NumElements;
		int numSrcElt = (int)c.mType.NumElements;
		if (numDstElt == numSrcElt)
			return ConstantExpr.BitCast(c, destTy);

		let srcEltTy = c.mType.ElementType;
		let dstEltTy = destVTy.ElementType;

		// Otherwise, we're changing the number of elements in a vector, which
		// requires endianness information to do the right thing.  For example,
		//    bitcast (<2 x i64> <i64 0, i64 1> to <4 x i32>)
		// folds to (little endian):
		//    <4 x i32> <i32 0, i32 0, i32 1, i32 0>
		// and to (big endian):
		//    <4 x i32> <i32 0, i32 0, i32 0, i32 1>
		// First thing is first.  We only want to think about integer here, so if
		// we have something in FP form, recast it as integer.
		if (dstEltTy.IsFloatingPoint)
		{
			// Fold to an vector of integers with same size as our FP type.
			int fpWidth = (int)((uint64)dstEltTy.PrimitiveSizeInBits);
			let destIVTy = c.Context.GetInt(fpWidth).mContext.GetVector(c.Context.GetInt(fpWidth), (uint64)(numDstElt));
			// Recursively handle this integer conversion, if possible.
			c = FoldBitCast(c, destIVTy, dl);

			// Finally, IR can handle this now that #elts line up.
			return ConstantExpr.BitCast(c, destTy);
		}

		// Okay, we know the destination is integer, if the input is FP, convert
		// it to integer first.
		if (srcEltTy.IsFloatingPoint)
		{
			int fpWidth = (int)((uint64)srcEltTy.PrimitiveSizeInBits);
			let srcIVTy = c.Context.GetInt(fpWidth).mContext.GetVector(c.Context.GetInt(fpWidth), (uint64)(numSrcElt));
			// Ask IR to do the conversion now that #elts line up.
			c = ConstantExpr.BitCast(c, srcIVTy);
		}

		// Now we know that the input and output vectors are both integer vectors
		// of the same size, and that their #elements is not the same.  Do the
		// conversion here, which depends on whether the input or output has
		// more elements.
		bool isLittleEndian = !dl.mBigEndian;

		let result = scope List<Constant>();
		if (numDstElt < numSrcElt)
		{
			// Handle: bitcast (<4 x i32> <i32 0, i32 1, i32 2, i32 3> to <2 x i64>)
			let zero = Constant.NullValue(dstEltTy);
			int ratio = numSrcElt / numDstElt;
			int srcBitSize = (int)((uint64)srcEltTy.PrimitiveSizeInBits);
			int srcElt = 0;
			for (int i = 0; i != numDstElt; i++)
			{
				// Build each element of the result.
				var elt = zero;
				int shiftAmt = isLittleEndian ? 0 : srcBitSize * (ratio - 1);
				for (int j = 0; j != ratio; j++)
				{
					var src = c.GetAggregateElement(srcElt++);
					if (src is UndefValue)
						src = Constant.NullValue(c.mType.ElementType);
					else
						src = src as ConstantInt;
					if (src == null)
					{
						// Reject constantexpr elements.
						return ConstantExpr.BitCast(c, destTy);
					}

					// Zero extend the element to the right size.
					src = ConstantFolding.ConstantFoldCastOperand(.ZExt, src, elt.mType, dl);

					// Shift it to the right place, depending on endianness.
					src = ConstantFolding.ConstantFoldBinaryOpOperands(.Shl, src, ConstantInt.Get(src.mType, (uint64)shiftAmt), dl);

					shiftAmt += isLittleEndian ? srcBitSize : -srcBitSize;

					// Mix it in.
					elt = ConstantFolding.ConstantFoldBinaryOpOperands(.Or, elt, src, dl);
				}
				result.Add(elt);
			}
			return ConstantAggregate.Get(result);
		}

		// Handle: bitcast (<2 x i64> <i64 0, i64 1> to <4 x i32>)
		int ratio = numDstElt / numSrcElt;
		int dstBitSize = (int)dl.TypeSizeInBits(dstEltTy);

		// Loop over each source value, expanding into multiple results.
		for (int i = 0; i != numSrcElt; i++)
		{
			let element = c.GetAggregateElement(i);

			if (element == null)
			{
				// Reject constantexpr elements.
				return ConstantExpr.BitCast(c, destTy);
			}

			if (element is UndefValue)
			{
				// Correctly Propagate undef values.
				result.AddRepeated(ratio, UndefValue.Get(dstEltTy));
				continue;
			}

			let src = element as ConstantInt;
			if (src == null)
				return ConstantExpr.BitCast(c, destTy);

			int shiftAmt = isLittleEndian ? 0 : dstBitSize * (ratio - 1);
			for (int j = 0; j != ratio; j++)
			{
				// Shift the piece of the value into the right place, depending on
				// endianness.
				let elt = src.mValue.LShr(shiftAmt);
				shiftAmt += isLittleEndian ? dstBitSize : -dstBitSize;

				// Truncate and remember this piece.
				result.Add(ConstantInt.Get(dstEltTy, elt.Trunc(dstBitSize)));
			}
		}

		return ConstantAggregate.Get(result);
	}

	// end anonymous namespace
	/// If this constant is a constant offset from a global, return the global and
	/// the constant. Because of constantexprs, this function is recursive.
	public static bool IsConstantOffsetFromGlobal(Constant c, ref GlobalValue gv, ref APInt offset, DataLayout dl)
	{
		var global = c as GlobalValue;
		if (let wrapper = c as GlobalWrapper)
		{
			if (wrapper.mKind == .DSOLocalEquivalent)
				global = (GlobalValue)wrapper.GetOperand(0);
		}
		if (global != null)
		{
			gv = global;
			offset = APInt(dl.IndexBits(gv.mType.AddressSpace), 0);
			return true;
		}
		let ce = c as ConstantExpr;
		if (ce == null)
			return false;
		if ((ce.mOpcode == .PtrToInt) || (ce.mOpcode == .PtrToAddr) || (ce.mOpcode == .BitCast))
			return IsConstantOffsetFromGlobal(ce.GetOperand(0), ref gv, ref offset, dl);
		let gep = AsGEPOperator(ce);
		if (gep == null)
			return false;
		var total = APInt(dl.IndexBits(gep.mType.AddressSpace), 0);
		if (!IsConstantOffsetFromGlobal(ce.GetOperand(0), ref gv, ref total, dl) || !gep.AccumulateConstantOffset(dl, ref total))
			return false;
		offset = total;
		return true;
	}

	/// ConstantFoldLoadThroughBitcast - try to cast constant to destination type
	/// returning null if unsuccessful. Can cast pointer to pointer or pointer to
	/// integer and vice versa if their sizes are equal.
	public static Constant ConstantFoldLoadThroughBitcast(Constant c, IRType destTy, DataLayout dl)
	{
		var c;
		repeat
		{
			let srcTy = c.mType;
			if (srcTy == destTy)
				return c;

			let destSize = dl.TypeSizeInBits(destTy);
			let srcSize = dl.TypeSizeInBits(srcTy);
			if (!TypeSize.IsKnownGE(srcSize, destSize))
				return null;

			// Catch the obvious splat cases (since all-zeros can coerce non-integral
			// pointers legally).
			if (let res = ConstantFolding.ConstantFoldLoadFromUniformValue(c, destTy, dl))
				return res;

			// If the type sizes are the same and a cast is legal, just directly
			// cast the constant.
			// But be careful not to coerce non-integral pointers illegally.
			if ((srcSize == destSize) && (dl.IsNonIntegralPointerType(srcTy.ScalarType) == dl.IsNonIntegralPointerType(destTy.ScalarType)))
			{
				Opcode cast = Opcode.BitCast;
				// If we are going from a pointer to int or vice versa, we spell the cast
				// differently.
				if (srcTy.IsInteger && destTy.IsPointer)
					cast = .IntToPtr;
				else if (srcTy.IsPointer && destTy.IsInteger)
					cast = .PtrToInt;

				if (ConstantFold.CastIsValid(cast, c.mType, destTy))
					return ConstantFolding.ConstantFoldCastOperand(cast, c, destTy, dl);
			}

			// If this isn't an aggregate type, there is nothing we can do to drill down
			// and find a bitcastable constant.
			if ((!srcTy.IsAggregate) && (!srcTy.IsVector))
				return null;

			// We're simulating a load through a pointer that was bitcast to point to
			// a different type, so we can try to walk down through the initial
			// elements of an aggregate to see if some part of the aggregate is
			// castable to implement the "load" semantic model.
			if (srcTy.IsStruct)
			{
				// Struct types might have leading zero-length elements like [0 x i32],
				// which are certainly not what we are looking for, so skip them.
				int elem = 0;
				Constant elemC = null;
				repeat
					elemC = c.GetAggregateElement(elem++);
				while ((elemC != null) && dl.TypeSizeInBits(elemC.mType).IsZero);
				c = elemC;
			}
			else
			{
				// For non-byte-sized vector elements, the first element is not
				// necessarily located at the vector base address.
				if (let vt = srcTy.AsVector)
				{
					if (!dl.TypeSizeEqualsStoreSize(vt.ElementType))
						return null;
					// Upstream has splats of scalable vectors as constant expressions, which it does not look into.
					if (vt.IsScalableVector && !(c is ConstantAggregateZero) && !(c is UndefValue))
						return null;
				}

				c = c.GetAggregateElement(0);
			}
		}
		while (c != null);

		return null;
	}

	/// Recursive helper to read bits out of global. C is the constant being copied
	/// out of. ByteOffset is an offset into C. CurPtr is the pointer to copy
	/// results into and BytesLeft is the number of bytes left in
	/// the CurPtr buffer. DL is the DataLayout.
	public static bool ReadDataFromGlobal(Constant c, uint64 byteOffset, uint8* curPtr, int bytesLeft, DataLayout dl)
	{
		var c;
		var byteOffset;
		var curPtr;
		var bytesLeft;

		// Reading type padding, return zero.
		if (byteOffset >= dl.TypeStoreSize(c.mType))
			return true;

		// If this element is zero or undefined, we can just return since *CurPtr is
		// zero initialized.
		if ((c is ConstantAggregateZero) || (c is UndefValue))
			return true;

		if (let ci = c as ConstantInt)
		{
			if ((ci.mValue.Width & 7) != 0)
				return false;
			let val = ci.mValue;
			int intBytes = (int)(ci.mValue.Width / 8);

			for (int i = 0; (i != bytesLeft) && (byteOffset != ((uint64)intBytes)); i++)
			{
				int n = (int)byteOffset;
				if (dl.mBigEndian)
					n = (intBytes - n) - 1;
				curPtr[i] = (uint8)val.Extract(8, n * 8).ZExtValue;
				++byteOffset;
			}
			return true;
		}

		if (let cfp = c as ConstantFP)
		{
			if ((cfp.mType.mKind == .Double))
			{
				c = FoldBitCast(c, c.Context.Int64Type, dl);
				return ReadDataFromGlobal(c, byteOffset, curPtr, bytesLeft, dl);
			}
			if ((cfp.mType.mKind == .Float))
			{
				c = FoldBitCast(c, c.Context.Int32Type, dl);
				return ReadDataFromGlobal(c, byteOffset, curPtr, bytesLeft, dl);
			}
			if ((cfp.mType.mKind == .Half))
			{
				c = FoldBitCast(c, c.Context.GetInt(16), dl);
				return ReadDataFromGlobal(c, byteOffset, curPtr, bytesLeft, dl);
			}
			return false;
		}

		if (let cs = c.mType.IsStruct ? c as ConstantAggregate : null)
		{
			let sl = dl.GetStructLayout(cs.mType);
			int index = sl.FieldContaining(byteOffset);
			uint64 curEltOffset = sl.mOffsets[index];
			byteOffset -= curEltOffset;

			while (true)
			{
				// If the element access is to the element itself and not to tail padding,
				// read the bytes from the element.
				uint64 eltSize = dl.TypeAllocSize(cs.GetOperand(index).mType);

				if ((byteOffset < eltSize) && (!ReadDataFromGlobal(cs.GetOperand(index), byteOffset, curPtr, bytesLeft, dl)))
					return false;

				++index;

				// Check to see if we read from the last struct element, if so we're done.
				if (index == cs.mType.mContained.Count)
					return true;

				// If we read all of the bytes we needed from this element we're done.
				uint64 nextEltOffset = sl.mOffsets[index];

				if (((uint64)bytesLeft) <= ((nextEltOffset - curEltOffset) - byteOffset))
					return true;

				// Move to the next element of the struct.
				curPtr += (nextEltOffset - curEltOffset) - byteOffset;
				bytesLeft -= (int)((nextEltOffset - curEltOffset) - byteOffset);
				byteOffset = 0;
				curEltOffset = nextEltOffset;
			}
			// not reached.
		}

		// Upstream has splats of scalable vectors as constant expressions, which cannot be read.
		if (!(c is ConstantExpr) && (c.mType.IsArray || (c.mType.IsVector && !c.mType.IsScalableVector)))
		{
			uint64 numElts = 0;
			uint64 eltSize = 0;
			IRType eltTy = null;
			if (let at = c.mType.AsArray)
			{
				numElts = (uint64)at.NumElements;
				eltTy = at.ElementType;
				eltSize = dl.TypeAllocSize(eltTy);
			}
			else
			{
				numElts = (uint64)((int)c.mType.NumElements);
				eltTy = c.mType.ElementType;
				// TODO: For non-byte-sized vectors, current implementation assumes there is
				// padding to the next byte boundary between elements.
				if (!dl.TypeSizeEqualsStoreSize(eltTy))
					return false;

				eltSize = dl.TypeStoreSize(eltTy);
			}
			uint64 index = byteOffset / eltSize;
			uint64 offset = byteOffset - (index * eltSize);

			for (; index != numElts; index++)
			{
				if (!ReadDataFromGlobal(c.GetAggregateElement((int)index), offset, curPtr, bytesLeft, dl))
					return false;

				uint64 bytesWritten = eltSize - offset;
				if (bytesWritten >= ((uint64)bytesLeft))
					return true;

				offset = 0;
				bytesLeft -= (int)bytesWritten;
				curPtr += bytesWritten;
			}
			return true;
		}

		if (let ce = c as ConstantExpr)
		{
			if ((ce.mOpcode == .IntToPtr) && (ce.GetOperand(0).mType == dl.GetIntPtrType(ce.mType)))
				return ReadDataFromGlobal(ce.GetOperand(0), byteOffset, curPtr, bytesLeft, dl);
		}

		// Otherwise, unknown initializer type.
		return false;
	}

	public static Constant FoldReinterpretLoadFromConst(Constant c, IRType loadTy, int64 offset, DataLayout dl)
	{
		var offset;
		// Bail out early. Not expect to load from scalable global variable.
		if (loadTy.IsScalableVector)
			return null;

		let intType = loadTy.AsInteger;

		// If this isn't an integer load we can't fold it directly.
		if (intType == null)
		{
			// If this is a non-integer load, we can try folding it as an int load and
			// then bitcast the result.  This can be useful for union cases.  Note
			// that address spaces don't matter here since we're not going to result in
			// an actual new load.
			if ((!loadTy.IsFloatingPoint) && (!loadTy.IsPointer) && (!loadTy.IsVector))
				return null;

			let mapTy = c.Context.GetInt((int)dl.TypeSizeInBits(loadTy));
			if (var res = FoldReinterpretLoadFromConst(c, mapTy, offset, dl))
			{
				if (res.IsNullValue && (!(loadTy.mKind == .X86AMX)))
				{
					// Materializing a zero can be done trivially without a bitcast
					return Constant.NullValue(loadTy);
				}
				let castTy = loadTy.IsPtrOrPtrVector ? dl.GetIntPtrType(loadTy) : loadTy;
				res = FoldBitCast(res, castTy, dl);
				if (loadTy.IsPtrOrPtrVector)
				{
					// For vector of pointer, we needed to first convert to a vector of integer, then do vector inttoptr
					if (res.IsNullValue && (!(loadTy.mKind == .X86AMX)))
						return Constant.NullValue(loadTy);
					if (dl.IsNonIntegralPointerType(loadTy.ScalarType))
					{
						// Be careful not to replace a load of an addrspace value with an inttoptr here
						return null;
					}
					res = ConstantExpr.IntToPtr(res, loadTy);
				}
				return res;
			}
			return null;
		}

		int bytesLoaded = (intType.BitWidth + 7) / 8;
		if ((bytesLoaded > 32) || (bytesLoaded == 0))
			return null;

		// If we're not accessing anything in this constant, the result is undefined.
		if (offset <= ((-1) * ((int64)bytesLoaded)))
			return PoisonValue.Get(intType);

		// TODO: We should be able to support scalable types.
		let initializerSize = dl.TypeAllocSize(c.mType);
		if (initializerSize.IsScalable)
			return null;

		// If we're not accessing anything in this constant, the result is undefined.
		if (offset >= ((int64)initializerSize))
			return PoisonValue.Get(intType);

		uint8[32] rawBytes = default;

		var curPtr = &rawBytes[0];
		int bytesLeft = bytesLoaded;

		// If we're loading off the beginning of the global, some bytes may be valid.
		if (offset < 0)
		{
			curPtr += -offset;
			bytesLeft += offset;
			offset = 0;
		}

		if (!ReadDataFromGlobal(c, (uint64)offset, curPtr, bytesLeft, dl))
			return null;

		var resultVal = APInt(intType.BitWidth, 0);
		if (!dl.mBigEndian)
		{
			resultVal = APInt(intType.BitWidth, rawBytes[bytesLoaded - 1]);
			for (int i = 1; i != bytesLoaded; i++)
			{
				resultVal = resultVal.Shl(8);
				resultVal |= APInt(intType.BitWidth, rawBytes[(bytesLoaded - 1) - i]);
			}
		}
		else
		{
			resultVal = APInt(intType.BitWidth, rawBytes[0]);
			for (int i = 1; i != bytesLoaded; i++)
			{
				resultVal = resultVal.Shl(8);
				resultVal |= APInt(intType.BitWidth, rawBytes[i]);
			}
		}

		return ConstantInt.Get(intType.mContext, resultVal);
	}

	// anonymous namespace
	// If GV is a constant with an initializer read its representation starting
	// at Offset and return it as a constant array of unsigned char.  Otherwise
	// return null.
	public static Constant ReadByteArrayFromGlobal(GlobalVariable gv, uint64 offset)
	{
		if ((!gv.mIsConstant) || (!gv.HasDefinitiveInitializer))
			return null;

		let dl = gv.DataLayout;
		let init = (Constant)gv.Initializer;
		let initSize = dl.TypeAllocSize(init.mType);
		if (initSize < offset)
			return null;

		uint64 nBytes = initSize - offset;
		if (nBytes > uint16.MaxValue)
		{
			// Bail for large initializers in excess of 64K to avoid allocating
			// too much memory.
			// Offset is assumed to be less than or equal than InitSize (this
			// is enforced in ReadDataFromGlobal).
			return null;
		}

		let rawBytes = scope List<uint8>()..AddRepeated((int)nBytes, default);
		let curPtr = rawBytes.Ptr;

		if (!ReadDataFromGlobal(init, offset, curPtr, (int)nBytes, dl))
			return null;

		return gv.Context.GetString(StringView((char8*)rawBytes.Ptr, rawBytes.Count));
	}

	/// If this Offset points exactly to the start of an aggregate element, return
	/// that element, otherwise return nullptr.
	public static Constant GetConstantAtOffset(Constant baseValue, APInt offset, DataLayout dl)
	{
		var offset;
		if (offset.IsZero)
			return baseValue;

		if ((!(baseValue is ConstantAggregate)) && (!IsConstantDataSequential(baseValue)))
			return null;

		var elemTy = baseValue.mType;
		let indices = scope List<APInt>();
		dl.GetGEPIndicesForOffset(ref elemTy, ref offset, indices);
		if ((!offset.IsZero) || (!indices[0].IsZero))
			return null;

		var c = baseValue;
		for (let index in ((Span<APInt>)indices).Slice(1))
		{
			if (index.IsNegative || (index.ActiveBits >= 32))
				return null;

			c = c.GetAggregateElement((int)index.ZExtValue);
			if (c == null)
				return null;
		}

		return c;
	}

	/// Extract value of C at the given Offset reinterpreted as Ty. If bits past
	/// the end of C are accessed, they are assumed to be poison.
	public static Constant ConstantFoldLoadFromConst(Constant c, IRType ty, APInt offset, DataLayout dl)
	{
		if (let atOffset = GetConstantAtOffset(c, offset, dl))
		{
			if (let result = ConstantFolding.ConstantFoldLoadThroughBitcast(atOffset, ty, dl))
				return result;
		}

		// Explicitly check for out-of-bounds access, so we return poison even if the
		// constant is a uniform value.
		let size = dl.TypeAllocSize(c.mType);
		if ((!size.IsScalable) && offset.SGe((int64)size))
			return PoisonValue.Get(ty);

		// Try an offset-independent fold of a uniform value.
		if (let result = ConstantFolding.ConstantFoldLoadFromUniformValue(c, ty, dl))
			return result;

		// Try hard to fold loads from bitcasted strange and non-type-safe things.
		if (offset.SignificantBits <= 64)
		{
			if (let result = FoldReinterpretLoadFromConst(c, ty, offset.SExtValue, dl))
				return result;
		}

		return null;
	}

	/// Extract value of C reinterpreted as Ty. Same as previous API with zero
	/// offset.
	public static Constant ConstantFoldLoadFromConst(Constant c, IRType ty, DataLayout dl)
	{
		return ConstantFolding.ConstantFoldLoadFromConst(c, ty, APInt(64, 0), dl);
	}

	/// Return the value that a load from C with offset Offset would produce if it
	/// is constant and determinable. If this is not determinable, return null.
	public static Constant ConstantFoldLoadFromConstPtr(Constant c, IRType ty, APInt offset, DataLayout dl)
	{
		var c;
		var offset;
		// We can only fold loads from constant globals with a definitive initializer.
		// Check this upfront, to skip expensive offset calculations.
		var gv = ValueTracking.GetUnderlyingObject(c) as GlobalVariable;
		if ((gv == null) || (!gv.mIsConstant) || (!gv.HasDefinitiveInitializer))
			return null;

		c = (Constant)c.StripAndAccumulateConstantOffsets(dl, ref offset, true);

		if (c == gv)
		{
			if (let result = ConstantFolding.ConstantFoldLoadFromConst(gv.Initializer, ty, offset, dl))
				return result;
		}

		// If this load comes from anywhere in a uniform constant global, the value
		// is always the same, regardless of the loaded offset.
		return ConstantFolding.ConstantFoldLoadFromUniformValue(gv.Initializer, ty, dl);
	}

	/// Return the value that a load from C would produce if it is constant and
	/// determinable. If this is not determinable, return null.
	public static Constant ConstantFoldLoadFromConstPtr(Constant c, IRType ty, DataLayout dl)
	{
		var offset = APInt(dl.IndexBits(c.mType.AddressSpace), 0);
		return ConstantFolding.ConstantFoldLoadFromConstPtr(c, ty, offset, dl);
	}

	/// If C is a uniform value where all bits are the same (either all zero, all
	/// ones, all undef or all poison), return the corresponding uniform value in
	/// the new type. If the value is not uniform or the result cannot be
	/// represented, return null.
	public static Constant ConstantFoldLoadFromUniformValue(Constant c, IRType ty, DataLayout dl)
	{
		if (c is PoisonValue)
			return PoisonValue.Get(ty);
		if (c is UndefValue)
			return UndefValue.Get(ty);
		// If padding is needed when storing C to memory, then it isn't considered as
		// uniform.
		if (!dl.TypeSizeEqualsStoreSize(c.mType))
			return null;
		if (c.IsNullValue && (!(ty.mKind == .X86AMX)))
			return Constant.NullValue(ty);
		if (c.IsAllOnesValue && (ty.IsIntOrIntVector || ty.IsFPOrFPVector))
			return Constant.AllOnesValue(ty);
		return null;
	}

	/// One of Op0/Op1 is a constant expression.
	/// Attempt to symbolically evaluate the result of a binary operator merging
	/// these together.  If target data info is available, it is provided as DL,
	/// otherwise DL is null.
	public static Constant SymbolicallyEvaluateBinop(Opcode opc, Constant op0, Constant op1, DataLayout dl)
	{
		// SROA
		// Fold (and 0xffffffff00000000, (shl x, 32)) -> shl.
		// Fold (lshr (or X, Y), 32) -> (lshr [X/Y], 32) if one doesn't contribute
		// bits.
		if (opc == .And)
		{
			var known0 = ValueTracking.ComputeKnownBits(op0, dl);
			let known1 = ValueTracking.ComputeKnownBits(op1, dl);
			if ((known1.mOne | known0.mZero).IsAllOnes)
			{
				// All the bits of Op0 that the 'and' could be masking are already zero.
				return op0;
			}
			if ((known0.mOne | known1.mZero).IsAllOnes)
			{
				// All the bits of Op1 that the 'and' could be masking are already zero.
				return op1;
			}

			known0 &= known1;
			if (known0.IsConstant)
				return ConstantInt.Get(op0.mType, known0.Constant);
		}

		// If the constant expr is something like &A[123] - &A[4].f, fold this into a
		// constant.  This happens frequently when iterating over a global array.
		if (opc == .Sub)
		{
			GlobalValue gv1 = null;
			GlobalValue gv2 = null;
			APInt offs1 = default;
			APInt offs2 = default;

			if (ConstantFolding.IsConstantOffsetFromGlobal(op0, ref gv1, ref offs1, dl))
			{
				if (ConstantFolding.IsConstantOffsetFromGlobal(op1, ref gv2, ref offs2, dl) && (gv1 == gv2))
				{
					int opSize = (int)dl.TypeSizeInBits(op0.mType);

					// (&GV+C1) - (&GV+C2) -> C1-C2, pointer arithmetic cannot overflow.
					// PtrToInt may change the bitwidth so we have convert to the right size
					// first.
					return ConstantInt.Get(op0.mType, offs1.ZExtOrTrunc(opSize) - offs2.ZExtOrTrunc(opSize));
				}
			}
		}

		return null;
	}

	/// If array indices are not pointer-sized integers, explicitly cast them so
	/// that they aren't implicitly casted by the getelementptr.
	public static Constant CastGEPIndices(IRType srcElemTy, Span<Constant> ops, IRType resultTy, GEPNoWrapFlags nw, ConstantRange? inRange,
		DataLayout dl, TargetLibraryInfo tli)
	{
		let intIdxTy = dl.GetIndexType(resultTy);
		let intIdxScalarTy = intIdxTy.ScalarType;

		bool any = false;
		let newIdxs = scope List<Constant>();
		for (int i = 1, int e = ops.Length; i != e; i++)
		{
			// The type that the index selects from; structs keep their constant field numbers.
			if (((i == 1) || (!IndexedType(srcElemTy, ops.Slice(1, i - 1)).IsStruct)) &&
				(ops[i].mType.ScalarType != intIdxScalarTy))
			{
				any = true;
				let newType = ops[i].mType.IsVector ? intIdxTy : intIdxScalarTy;
				let newIdx = ConstantFolding.ConstantFoldCastOperand(Instruction.GetCastOpcode(ops[i], true, newType, true), ops[i], newType, dl);
				if (newIdx == null)
					return null;
				newIdxs.Add(newIdx);
			}
			else
				newIdxs.Add(ops[i]);
		}

		if (!any)
			return null;

		let c = ConstantExpr.GetElementPtr(srcElemTy, ops[0], newIdxs, nw, inRange);
		return ConstantFolding.ConstantFoldConstant(c, dl, tli);
	}

	/// If we can symbolically evaluate the GEP constant expression, do so.
	public static Constant SymbolicallyEvaluateGEP(User gep, Span<Constant> ops, DataLayout dl, TargetLibraryInfo tli)
	{
		var gep;
		var srcElemTy = gep.GEPSourceType;
		let resTy = gep.mType;
		if ((!srcElemTy.IsSized) || srcElemTy.IsScalableVector)
			return null;

		if (let c = CastGEPIndices(srcElemTy, ops, resTy, gep.GEPFlags, gep.GEPInRange, dl, tli))
			return c;

		var ptr = ops[0];
		if (!ptr.mType.IsPointer)
			return null;

		let intIdxTy = dl.GetIndexType(ptr.mType);

		for (int i = 1, int e = ops.Length; i != e; i++)
		{
			if ((!(ops[i] is ConstantInt)) || (!ops[i].mType.IsInteger))
				return null;
		}

		int bitWidth = (int)dl.TypeSizeInBits(intIdxTy);
		var offset = APInt(bitWidth, (uint64)dl.GetIndexedOffsetInType(srcElemTy, ToValues(ops.Slice(1), .. scope .())), true);

		ConstantRange? inRange = gep.GEPInRange;
		if (inRange.HasValue)
			inRange = inRange.Value.SExtOrTrunc(bitWidth);

		// If this is a GEP of a GEP, fold it all into a single GEP.
		var nw = gep.GEPFlags;
		bool overflow = false;
		while (true)
		{
			gep = AsGEPOperator(ptr);
			if (gep == null)
				break;
			nw &= gep.GEPFlags;

			let nestedOps = scope List<Value>();
			for (int i = 1; i < gep.NumOperands; i++)
				nestedOps.Add(gep.GetOperand(i));

			// Do not try the incorporate the sub-GEP if some index is not a number.
			bool allConstantInt = true;
			for (let nestedOp in nestedOps)
			{
				if (!(nestedOp is ConstantInt))
				{
					allConstantInt = false;
					break;
				}
			}
			if (!allConstantInt)
				break;

			// Adjust inrange offset and intersect inrange attributes
			if (let gepRange = gep.GEPInRange)
			{
				let adjustedGEPRange = gepRange.SExtOrTrunc(bitWidth).Subtract(offset);
				inRange = inRange.HasValue ? inRange.Value.IntersectWith(adjustedGEPRange) : adjustedGEPRange;
			}

			ptr = (Constant)gep.GetOperand(0);
			srcElemTy = gep.GEPSourceType;
			offset = offset.SAddOv(APInt(bitWidth, (uint64)dl.GetIndexedOffsetInType(srcElemTy, nestedOps), true), out overflow);
		}

		// Preserving nusw (without inbounds) also requires that the offset
		// additions did not overflow.
		if (nw.HasNoUnsignedSignedWrap && (!nw.IsInBounds) && overflow)
			nw = nw.WithoutNoUnsignedSignedWrap();

		// If the base value for this address is a literal integer value, fold the
		// getelementptr to the resulting integer value casted to the pointer type.
		var baseIntVal = APInt(dl.PointerBits(ptr.mType.AddressSpace), 0);
		if (let ce = ptr as ConstantExpr)
		{
			if (ce.mOpcode == .IntToPtr)
			{
				if (let baseValue = ce.GetOperand(0) as ConstantInt)
					baseIntVal = baseValue.mValue.ZExtOrTrunc(baseIntVal.Width);
			}
		}

		if ((ptr.IsNullValue || (!baseIntVal.IsValue(0))) && (!dl.MustNotIntroduceIntToPtr(ptr.mType)))
		{
			// If the index size is smaller than the pointer size, add to the low
			// bits only.
			baseIntVal.InsertBits(baseIntVal.Trunc(bitWidth) + offset, 0);
			let c = ConstantInt.Get(ptr.Context, baseIntVal);
			return ConstantExpr.IntToPtr(c, resTy);
		}

		// Try to infer inbounds for GEPs of globals.
		if ((!nw.IsInBounds) && (!offset.IsNegative))
		{
			uint64 derefBytes = ptr.GetDereferenceableBytes(dl, let canBeNull);
			if ((derefBytes != 0) && (!canBeNull) && offset.SLe(APInt(offset.Width, derefBytes)))
				nw |= GEPNoWrapFlags.InBounds();
		}

		// nusw + nneg -> nuw
		if (nw.HasNoUnsignedSignedWrap && (!offset.IsNegative))
			nw |= GEPNoWrapFlags.NoUnsignedWrap();

		// Otherwise canonicalize this to a single ptradd.
		var ctx = ptr.Context;
		return ConstantExpr.GetElementPtr(ctx.Int8Type, ptr, ConstantInt.Get(ctx, offset), nw, inRange);
	}

	/// Attempt to constant fold an instruction with the
	/// specified opcode and operands.  If successful, the constant result is
	/// returned, if not, null is returned.  Note that this function can fail when
	/// attempting to fold instructions like loads and stores, which have no
	/// constant expression form.
	public static Constant ConstantFoldInstOperandsImpl(Value instOrCE, Opcode opcode, Span<Constant> ops, DataLayout dl, TargetLibraryInfo tli,
		bool allowNonDeterministic)
	{
		let destTy = instOrCE.mType;

		if (opcode.IsUnaryOp)
			return ConstantFolding.ConstantFoldUnaryOpOperand(opcode, ops[0], dl);

		if (opcode.IsBinaryOp)
		{
			switch (opcode)
			{
			case .FAdd, .FSub, .FMul, .FDiv, .FRem:
				// Handle floating point instructions separately to account for denormals
				// TODO: If a constant expression is being folded rather than an
				// instruction, denormals will not be flushed/treated as zero
				if (let inst = instOrCE as Instruction)
					return ConstantFolding.ConstantFoldFPInstOperands(opcode, ops[0], ops[1], dl, inst, allowNonDeterministic);
				fallthrough;
			default:
				break;
			}
			return ConstantFolding.ConstantFoldBinaryOpOperands(opcode, ops[0], ops[1], dl);
		}

		if (opcode.IsCast)
			return ConstantFolding.ConstantFoldCastOperand(opcode, ops[0], destTy, dl);

		if (let gep = AsGEPOperator(instOrCE))
		{
			let srcElemTy = gep.GEPSourceType;
			if (!ConstantExpr.IsSupportedGetElementPtr(srcElemTy))
				return null;

			if (let c = SymbolicallyEvaluateGEP(gep, ops, dl, tli))
				return c;

			return ConstantExpr.GetElementPtr(srcElemTy, ops[0], ops.Slice(1), gep.GEPFlags, gep.GEPInRange);
		}

		if (let ce = instOrCE as ConstantExpr)
		{
			switch (opcode)
			{
			case .ExtractElement: return ConstantExpr.ExtractElement(ops[0], ops[1]);
			case .InsertElement: return ConstantExpr.InsertElement(ops[0], ops[1], ops[2]);
			case .ShuffleVector: return ConstantExpr.ShuffleVector(ops[0], ops[1], ce.mMask);
			default: return ce.WithOperands(ops);
			}
		}

		switch (opcode)
		{
		case .ICmp, .FCmp:
			let c = (CmpInst)instOrCE;
			return ConstantFolding.ConstantFoldCompareInstOperands(c.mPredicate, ops[0], ops[1], dl, tli, c);
		case .Freeze:
			return ValueTracking.IsGuaranteedNotToBeUndefOrPoison(ops[0]) ? ops[0] : null;
		case .Call:
			if (let f = ops.Back as IRFunction)
			{
				let call = (CallBase)instOrCE;
				if (ConstantFolding.CanConstantFoldCallTo(call, f))
					return ConstantFolding.ConstantFoldCall(call, f, ops.Slice(0, ops.Length - 1), tli, allowNonDeterministic);
			}
			return null;
		case .Select:
			return ConstantFold.FoldSelect(ops[0], ops[1], ops[2]);
		case .ExtractElement:
			return ConstantExpr.ExtractElement(ops[0], ops[1]);
		case .ExtractValue:
			return ConstantFold.FoldExtractValue(ops[0], ((ValueIndexInst)instOrCE).mIndices);
		case .InsertElement:
			return ConstantExpr.InsertElement(ops[0], ops[1], ops[2]);
		case .InsertValue:
			return ConstantFold.FoldInsertValue(ops[0], ops[1], ((ValueIndexInst)instOrCE).mIndices);
		case .ShuffleVector:
			return ConstantExpr.ShuffleVector(ops[0], ops[1], ((ShuffleVectorInst)instOrCE).mMask);
		case .Load:
			let li = AsLoadInst(instOrCE);
			if (li.IsVolatile)
				return null;
			return ConstantFolding.ConstantFoldLoadFromConstPtr(ops[0], li.mType, dl);
		default:
			return null;
		}
	}

	// end anonymous namespace
	// Constant Folding public APIs
	public static Constant ConstantFoldConstantImpl(Constant c, DataLayout dl, TargetLibraryInfo tli, Dictionary<Constant, Constant> foldedOps)
	{
		if ((!IsConstantVector(c)) && (!(c is ConstantExpr)))
			return (Constant)c;

		let ops = scope List<Constant>();
		for (var oldU in c.OperandUses)
		{
			let oldC = (Constant)oldU.mValue;
			var newC = oldC;
			// Recursively fold the ConstantExpr's operands. If we have already folded
			// a ConstantExpr, we don't have to process it again.
			if (IsConstantVector(oldC) || (oldC is ConstantExpr))
			{
				if (!foldedOps.TryGetValue(oldC, out newC))
				{
					newC = ConstantFoldConstantImpl(oldC, dl, tli, foldedOps);
					foldedOps[oldC] = newC;
				}
			}
			ops.Add(newC);
		}

		if (let ce = c as ConstantExpr)
		{
			if (let res = ConstantFoldInstOperandsImpl(ce, ce.mOpcode, ops, dl, tli, true))
				return res;
			return (Constant)c;
		}

		return ConstantAggregate.Get(ops);
	}

	// end anonymous namespace
	public static Constant ConstantFoldInstruction(Instruction inst, DataLayout dl, TargetLibraryInfo tli = null)
	{
		// Handle PHI nodes quickly here...
		if (let pn = inst as PHINode)
		{
			Constant commonValue = null;

			var foldedOps = scope Dictionary<Constant, Constant>();
			for (let incoming in pn.IncomingValues)
			{
				// If the incoming value is undef then skip it.  Note that while we could
				// skip the value if it is equal to the phi node itself we choose not to
				// because that would break the rule that constant folding only applies if
				// all operands are constants.
				if (incoming is UndefValue)
					continue;
				// If the incoming value is not a constant, then give up.
				var c = incoming as Constant;
				if (c == null)
					return null;
				// Fold the PHI's operands.
				c = ConstantFoldConstantImpl(c, dl, tli, foldedOps);
				// If the incoming value is a different constant to
				// the one we saw previously, then give up.
				if ((commonValue != null) && (c != commonValue))
					return null;
				commonValue = c;
			}

			// If we reach here, all incoming values are the same constant or undef.
			return (commonValue != null) ? commonValue : UndefValue.Get(pn.mType);
		}

		// Scan the operand list, checking to see if they are all constants, if so,
		// hand off to ConstantFoldInstOperandsImpl.
		if (!AllOf(inst.OperandUses, scope (u) => u.mValue is Constant))
			return null;

		var foldedOps = scope Dictionary<Constant, Constant>();
		let ops = scope List<Constant>();
		for (var opU in inst.OperandUses)
		{
			var op = (Constant)opU.mValue;
			// Fold the Instruction's operands.
			op = ConstantFoldConstantImpl(op, dl, tli, foldedOps);
			ops.Add(op);
		}

		return ConstantFolding.ConstantFoldInstOperands(inst, ops, dl, tli);
	}

	/// ConstantFoldConstant - Fold the constant using the specified DataLayout.
	/// This function always returns a non-null constant: Either the folding result,
	/// or the original constant if further folding is not possible.
	public static Constant ConstantFoldConstant(Constant c, DataLayout dl, TargetLibraryInfo tli = null)
	{
		var foldedOps = scope Dictionary<Constant, Constant>();
		return ConstantFoldConstantImpl(c, dl, tli, foldedOps);
	}

	/// ConstantFoldInstOperands - Attempt to constant fold an instruction with the
	/// specified operands.  If successful, the constant result is returned, if not,
	/// null is returned.  Note that this function can fail when attempting to
	/// fold instructions like loads and stores, which have no constant expression
	/// form.
	///
	/// In some cases, constant folding may return one value chosen from a set of
	/// multiple legal return values. For example, the exact bit pattern of NaN
	/// results is not guaranteed. Using such a result is usually only valid if
	/// all uses of the original operation are replaced by the constant-folded
	/// result. The \p AllowNonDeterministic parameter controls whether this is
	/// allowed.
	public static Constant ConstantFoldInstOperands(Instruction inst, Span<Constant> ops, DataLayout dl, TargetLibraryInfo tli = null,
		bool allowNonDeterministic = true)
	{
		return ConstantFoldInstOperandsImpl(inst, inst.mOpcode, ops, dl, tli, allowNonDeterministic);
	}

	/// Attempt to constant fold a compare instruction (icmp/fcmp) with the
	/// specified operands. Returns null or a constant expression of the specified
	/// operands on failure.
	/// Denormal inputs may be flushed based on the denormal handling mode.
	public static Constant ConstantFoldCompareInstOperands(CmpPredicate predicate, Constant ops0, Constant ops1, DataLayout dl,
		TargetLibraryInfo tli = null, Instruction inst = null)
	{
		var ops0;
		var ops1;
		var predicate;
		// fold: icmp (inttoptr x), null         -> icmp x, 0
		// fold: icmp null, (inttoptr x)         -> icmp 0, x
		// fold: icmp (ptrtoint x), 0            -> icmp x, null
		// fold: icmp 0, (ptrtoint x)            -> icmp null, x
		// fold: icmp (inttoptr x), (inttoptr y) -> icmp trunc/zext x, trunc/zext y
		// fold: icmp (ptrtoint x), (ptrtoint y) -> icmp x, y
		//
		// FIXME: The following comment is out of data and the DataLayout is here now.
		// ConstantExpr::getCompare cannot do this, because it doesn't have DL
		// around to know if bit truncation is happening.
		if (let ce0 = ops0 as ConstantExpr)
		{
			if (ops1.IsNullValue)
			{
				if (ce0.mOpcode == .IntToPtr)
				{
					let intPtrTy = dl.GetIntPtrType(ce0.mType);
					// Convert the integer value to the right size to ensure we get the
					// proper extension or truncation.
					if (let c = ConstantFolding.ConstantFoldIntegerCast(ce0.GetOperand(0), intPtrTy, false, dl))
					{
						let null_ = Constant.NullValue(c.mType);
						return ConstantFolding.ConstantFoldCompareInstOperands(predicate, c, null_, dl, tli);
					}
				}

				// icmp only compares the address part of the pointer, so only do this
				// transform if the integer size matches the address size.
				if ((ce0.mOpcode == .PtrToInt) || (ce0.mOpcode == .PtrToAddr))
				{
					let addrTy = dl.GetAddressType(ce0.GetOperand(0).mType);
					if (ce0.mType == addrTy)
					{
						let c = ce0.GetOperand(0);
						let null_ = Constant.NullValue(c.mType);
						return ConstantFolding.ConstantFoldCompareInstOperands(predicate, c, null_, dl, tli);
					}
				}
			}

			if (let ce1 = ops1 as ConstantExpr)
			{
				if (ce0.mOpcode == ce1.mOpcode)
				{
					if (ce0.mOpcode == .IntToPtr)
					{
						let intPtrTy = dl.GetIntPtrType(ce0.mType);

						// Convert the integer value to the right size to ensure we get the
						// proper extension or truncation.
						let c0 = ConstantFolding.ConstantFoldIntegerCast(ce0.GetOperand(0), intPtrTy, false, dl);
						let c1 = ConstantFolding.ConstantFoldIntegerCast(ce1.GetOperand(0), intPtrTy, false, dl);
						if ((c0 != null) && (c1 != null))
							return ConstantFolding.ConstantFoldCompareInstOperands(predicate, c0, c1, dl, tli);
					}

					// icmp only compares the address part of the pointer, so only do this
					// transform if the integer size matches the address size.
					if ((ce0.mOpcode == .PtrToInt) || (ce0.mOpcode == .PtrToAddr))
					{
						let addrTy = dl.GetAddressType(ce0.GetOperand(0).mType);
						if ((ce0.mType == addrTy) && (ce0.GetOperand(0).mType == ce1.GetOperand(0).mType))
							return ConstantFolding.ConstantFoldCompareInstOperands(predicate, ce0.GetOperand(0), ce1.GetOperand(0), dl, tli);
					}
				}
			}

			// Convert pointer comparison (base+offset1) pred (base+offset2) into
			// offset1 pred offset2, for the case where the offset is inbounds. This
			// only works for equality and unsigned comparison, as inbounds permits
			// crossing the sign boundary. However, the offset comparison itself is
			// signed.
			if (ops0.mType.IsPointer && (!predicate.IsSigned))
			{
				int indexWidth = dl.IndexBits(ops0.mType.AddressSpace);
				var offset0 = APInt(indexWidth, 0);
				bool isEqPred = predicate.IsEquality;
				let stripped0 = ops0.StripAndAccumulateConstantOffsets(dl, ref offset0, isEqPred, false, isEqPred);
				var offset1 = APInt(indexWidth, 0);
				let stripped1 = ops1.StripAndAccumulateConstantOffsets(dl, ref offset1, isEqPred, false, isEqPred);
				if (stripped0 == stripped1)
					return ConstantInt.Bool(ops0.Context, CmpInst.Compare(offset0, offset1, predicate.Signed));
			}
		}
		else if (ops1 is ConstantExpr)
		{
			// If RHS is a constant expression, but the left side isn't, swap the
			// operands and try again.
			predicate = predicate.Swapped;
			return ConstantFolding.ConstantFoldCompareInstOperands(predicate, ops1, ops0, dl, tli);
		}

		if (!predicate.IsInt)
		{
			// Flush any denormal constant float input according to denormal handling
			// mode.
			ops0 = ConstantFolding.FlushFPConstant(ops0, inst, false);
			if (ops0 == null)
				return null;
			ops1 = ConstantFolding.FlushFPConstant(ops1, inst, false);
			if (ops1 == null)
				return null;
		}

		return ConstantFold.FoldCompare(predicate, ops0, ops1);
	}

	/// Attempt to constant fold a unary operation with the specified operand.
	/// Returns null on failure.
	public static Constant ConstantFoldUnaryOpOperand(Opcode opcode, Constant op, DataLayout dl)
	{
		return ConstantFold.FoldUnary(opcode, op);
	}

	/// Attempt to constant fold a binary operation with the specified operands.
	/// Returns null or a constant expression of the specified operands on failure.
	public static Constant ConstantFoldBinaryOpOperands(Opcode opcode, Constant lhs, Constant rhs, DataLayout dl)
	{
		if ((lhs is ConstantExpr) || (rhs is ConstantExpr))
		{
			if (let c = SymbolicallyEvaluateBinop(opcode, lhs, rhs, dl))
				return c;
		}

		if (ConstantExpr.IsDesirableBinOp(opcode))
			return ConstantExpr.Get(opcode, lhs, rhs);
		return ConstantFold.FoldBinary(opcode, lhs, rhs);
	}

	static Constant FlushDenormalConstant(IRType ty, APFloat apf, DenormalModeKind mode)
	{
		switch (mode)
		{
		case .Dynamic:
			return null;
		case .IEEE:
			return ConstantFP.Get(ty, apf);
		case .PreserveSign:
			return ConstantFP.Get(ty, APFloat.Zero(apf.mKind, apf.IsNegative));
		case .PositiveZero:
			return ConstantFP.Get(ty, APFloat.Zero(apf.mKind, false));
		default:
			break;
		}

		Runtime.FatalError("unknown denormal mode");
	}

	/// Return the denormal mode that can be assumed when executing a floating point
	/// operation at CtxI.
	static DenormalMode GetInstrDenormalMode(Instruction ctxI, IRType ty)
	{
		if ((ctxI == null) || (ctxI.mParent == null) || (ctxI.Func == null))
			return DenormalMode.Dynamic();
		return ctxI.Func.GetDenormalMode(ty.FloatKind);
	}

	static Constant FlushDenormalConstantFP(ConstantFP cfp, Instruction inst, bool isOutput)
	{
		let apf = cfp.mValue;
		if (!apf.IsDenormal)
			return cfp;

		let mode = GetInstrDenormalMode(inst, cfp.mType);
		return FlushDenormalConstant(cfp.mType, apf, isOutput ? mode.mOutput : mode.mInput);
	}

	/// Attempt to flush float point constant according to denormal mode set in the
	/// instruction's parent function attributes. If so, return a zero with the
	/// correct sign, otherwise return the original constant. Inputs and outputs to
	/// floating point instructions can have their mode set separately, so the
	/// direction is also needed.
	///
	/// If the calling function's "denormal-fp-math" input mode is "dynamic" for the
	/// floating-point type, returns nullptr for denormal inputs.
	public static Constant FlushFPConstant(Constant operand, Instruction inst, bool isOutput)
	{
		if (let cfp = operand as ConstantFP)
			return FlushDenormalConstantFP(cfp, inst, isOutput);

		if (((operand is ConstantAggregateZero) || (operand is UndefValue)))
			return operand;

		var ty = operand.mType;
		let vecTy = ty.AsVector;
		if (vecTy != null)
		{
			if (let splat = operand.GetSplatValue() as ConstantFP)
			{
				let folded = FlushDenormalConstantFP(splat, inst, isOutput);
				if (folded == null)
					return null;
				return ConstantAggregate.Splat(vecTy.ElementCount, folded);
			}

			ty = vecTy.ElementType;
		}

		if (operand is ConstantExpr)
			return operand;

		if (let cv = AsConstantVector(operand))
		{
			let newElts = scope List<Constant>();
			for (int i = 0, int e = cv.NumOperands; i != e; i++)
			{
				let element = cv.GetAggregateElement(i);
				if (element is UndefValue)
				{
					newElts.Add(element);
					continue;
				}

				let cfp = element as ConstantFP;
				if (cfp == null)
					return null;

				let folded = FlushDenormalConstantFP(cfp, inst, isOutput);
				if (folded == null)
					return null;
				newElts.Add(folded);
			}

			return ConstantAggregate.Get(newElts);
		}

		if (let cdv = AsConstantDataVector(operand))
		{
			let newElts = scope List<Constant>();
			for (int i2 = 0, int end = (int)cdv.mType.NumElements; i2 < end; i2++)
			{
				let elt = cdv.GetElementAsAPFloat(i2);
				if (!elt.IsDenormal)
					newElts.Add(ConstantFP.Get(ty, elt));
				else
				{
					let mode = GetInstrDenormalMode(inst, ty);
					let folded = FlushDenormalConstant(ty, elt, isOutput ? mode.mOutput : mode.mInput);
					if (folded == null)
						return null;
					newElts.Add(folded);
				}
			}

			return ConstantAggregate.Get(newElts);
		}

		return null;
	}

	/// Attempt to constant fold a floating point binary operation with the
	/// specified operands, applying the denormal handling mod to the operands.
	/// Returns null or a constant expression of the specified operands on failure.
	public static Constant ConstantFoldFPInstOperands(Opcode opcode, Constant lhs, Constant rhs, DataLayout dl, Instruction inst,
		bool allowNonDeterministic = true)
	{
		if (opcode.IsBinaryOp)
		{
			// Flush denormal inputs if needed.
			let op0 = ConstantFolding.FlushFPConstant(lhs, inst, false);
			if (op0 == null)
				return null;
			let op1 = ConstantFolding.FlushFPConstant(rhs, inst, false);
			if (op1 == null)
				return null;

			// If nsz or an algebraic FMF flag is set, the result of the FP operation
			// may change due to future optimization. Don't constant fold them if
			// non-deterministic results are not allowed.
			if (!allowNonDeterministic)
			{
				if (let fp = AsFPMathOperator(inst))
				{
					if (fp.HasNoSignedZeros || fp.HasAllowReassoc || fp.HasAllowContract || fp.HasAllowReciprocal)
						return null;
				}
			}

			// Calculate constant result.
			var c = ConstantFolding.ConstantFoldBinaryOpOperands(opcode, op0, op1, dl);
			if (c == null)
				return null;

			// Flush denormal output if needed.
			c = ConstantFolding.FlushFPConstant(c, inst, true);
			if (c == null)
				return null;

			// The precise NaN value is non-deterministic.
			if ((!allowNonDeterministic) && c.IsNaN)
				return null;

			return c;
		}
		// If instruction lacks a parent/function and the denormal mode cannot be
		// determined, use the default (IEEE).
		return ConstantFolding.ConstantFoldBinaryOpOperands(opcode, lhs, rhs, dl);
	}

	/// Attempt to constant fold a cast with the specified operand.  If it
	/// fails, it returns a constant expression of the specified operand.
	public static Constant ConstantFoldCastOperand(Opcode opcode, Constant c, IRType destTy, DataLayout dl)
	{
		var dl;

		if (let ce = c as ConstantExpr)
		{
			if (ce.mOpcode.IsCast)
			{
				{
					if (ConstantFold.CombineCasts(ce.mOpcode, opcode, ce.GetOperand(0).mType, c.mType, destTy, let newOp, dl))
						return ConstantFolding.ConstantFoldCastOperand(newOp, ce.GetOperand(0), destTy, dl);
				}
			}
		}

		switch (opcode)
		{
		case .PtrToAddr, .PtrToInt:
			if (let ce = c as ConstantExpr)
			{
				Constant foldedValue = null;
				// If the input is an inttoptr, eliminate the pair.  This requires knowing
				// the width of a pointer, so it can't be done in ConstantExpr::getCast.
				if (ce.mOpcode == .IntToPtr)
				{
					// zext/trunc the inttoptr to pointer/address size.
					let midTy = (opcode == .PtrToInt) ? dl.GetAddressType(ce.mType) : dl.GetIntPtrType(ce.mType);
					foldedValue = ConstantFolding.ConstantFoldIntegerCast(ce.GetOperand(0), midTy, false, dl);
				}
				else if (var gep = AsGEPOperator(ce))
				{
					// If we have GEP, we can perform the following folds:
					// (ptrtoint/ptrtoaddr (gep null, x)) -> x
					// (ptrtoint/ptrtoaddr (gep (gep null, x), y) -> x + y, etc.
					int bitWidth = dl.IndexBits(gep.mType.AddressSpace);
					var baseOffset = APInt(bitWidth, 0);
					let baseValue = (Constant)gep.StripAndAccumulateConstantOffsets(dl, ref baseOffset, true);
					if (baseValue.IsNullValue)
						foldedValue = ConstantInt.Get(ce.Context, baseOffset);
					else
					{
						// ptrtoint/ptrtoaddr (gep i8, Ptr, (sub 0, V))
						//   -> sub (ptrtoint/ptrtoaddr Ptr), V
						if (((gep.NumOperands - 1) == 1) && gep.GEPSourceType.IsIntegerOf(8))
						{
							let ptr = (Constant)gep.GetOperand(0);
							let sub = gep.GetOperand(1) as ConstantExpr;
							let intIdxTy = dl.GetIndexType(ptr.mType);
							if ((sub != null) && (sub.mType == intIdxTy) && (sub.mOpcode == .Sub) && sub.GetOperand(0).IsNullValue)
								foldedValue = ConstantExpr.Sub(ConstantExpr.Cast(opcode, ptr, intIdxTy), sub.GetOperand(1));
						}
					}
				}
				if (foldedValue != null)
				{
					// Do a zext or trunc to get to the ptrtoint/ptrtoaddr dest size.
					return ConstantFolding.ConstantFoldIntegerCast(foldedValue, destTy, false, dl);
				}
			}
		case .IntToPtr:
			// If the input is a ptrtoint, turn the pair into a ptr to ptr bitcast if
			// the int size is >= the ptr size and the address spaces are the same.
			// This requires knowing the width of a pointer, so it can't be done in
			// ConstantExpr::getCast.
			if (let ce = c as ConstantExpr)
			{
				if (ce.mOpcode == .PtrToInt)
				{
					let srcPtr = ce.GetOperand(0);
					int srcPtrSize = dl.PointerBits(srcPtr.mType.AddressSpace);
					int midIntSize = ce.mType.ScalarSizeInBits;

					if (midIntSize >= srcPtrSize)
					{
						int srcAS = srcPtr.mType.AddressSpace;
						if (srcAS == destTy.AddressSpace)
							return FoldBitCast(ce.GetOperand(0), destTy, dl);
					}
				}
			}
		case .Trunc, .ZExt, .SExt, .FPTrunc, .FPExt, .UIToFP, .SIToFP, .FPToUI, .FPToSI, .AddrSpaceCast:
			break;
		case .BitCast:
			return FoldBitCast(c, destTy, dl);
		default:
			Runtime.FatalError("Missing case");
		}

		if (ConstantExpr.IsDesirableCastOp(opcode))
			return ConstantExpr.Cast(opcode, c, destTy);
		return ConstantFold.FoldCast(opcode, c, destTy);
	}

	/// Constant fold a zext, sext or trunc, depending on IsSigned and whether the
	/// DestTy is wider or narrower than C. Returns nullptr on failure.
	public static Constant ConstantFoldIntegerCast(Constant c, IRType destTy, bool isSigned, DataLayout dl)
	{
		let srcTy = c.mType;
		if (srcTy == destTy)
			return c;
		if (srcTy.ScalarSizeInBits > destTy.ScalarSizeInBits)
			return ConstantFolding.ConstantFoldCastOperand(.Trunc, c, destTy, dl);
		if (isSigned)
			return ConstantFolding.ConstantFoldCastOperand(.SExt, c, destTy, dl);
		return ConstantFolding.ConstantFoldCastOperand(.ZExt, c, destTy, dl);
	}

	//  Constant Folding for Calls
	//
	public static bool CanConstantFoldCallTo(CallBase call, IRFunction f)
	{
		if (call.IsNoBuiltin)
			return false;
		if (call.mFunctionType != f.FunctionType)
			return false;

		switch (f.IntrinsicID)
		{
		// Operations that do not operate floating-point numbers and do not depend on
		// FP environment can be folded even in strictfp functions.
		case .Bswap, .Ctpop, .Ctlz, .Cttz, .Fshl, .Fshr, .LaunderInvariantGroup, .StripInvariantGroup, .MaskedLoad, .GetActiveLaneMask, .Abs, .Smax,
			.Smin, .Umax, .Umin, .Scmp, .Ucmp, .SaddWithOverflow, .UaddWithOverflow, .SsubWithOverflow, .UsubWithOverflow, .SmulWithOverflow,
			.UmulWithOverflow, .SaddSat, .UaddSat, .SsubSat, .UsubSat, .SmulFix, .SmulFixSat, .Bitreverse, .IsConstant, .VectorReduceAdd,
			.VectorReduceMul, .VectorReduceAnd, .VectorReduceOr, .VectorReduceXor, .VectorReduceSmin, .VectorReduceSmax, .VectorReduceUmin,
			.VectorReduceUmax, .VectorExtract, .VectorInsert, .VectorInterleave2, .VectorInterleave3, .VectorInterleave4, .VectorInterleave5,
			.VectorInterleave6, .VectorInterleave7, .VectorInterleave8, .VectorDeinterleave2, .VectorDeinterleave3, .VectorDeinterleave4,
			.VectorDeinterleave5, .VectorDeinterleave6, .VectorDeinterleave7, .VectorDeinterleave8:
			// Target intrinsics
			// WebAssembly float semantics are always known
			return true;
		// Floating point operations cannot be folded in strictfp functions in
		// general case. They can be folded if FP environment is known to compiler.
		case .Minnum, .Maxnum, .Minimum, .Maximum, .Minimumnum, .Maximumnum, .Log, .Log2, .Log10, .Exp, .Exp2, .Exp10, .Sqrt, .Sin, .Cos, .Sincos,
			.Sinh, .Cosh, .Atan, .Pow, .Powi, .Ldexp, .Fma, .Fmuladd, .Frexp, .FptouiSat, .FptosiSat, .ConvertFromFp16, .ConvertToFp16,
			.X86SseCvtss2si, .X86SseCvtss2si64, .X86SseCvttss2si, .X86SseCvttss2si64, .X86Sse2Cvtsd2si, .X86Sse2Cvtsd2si64, .X86Sse2Cvttsd2si,
			.X86Sse2Cvttsd2si64, .X86Avx512Vcvtss2si32, .X86Avx512Vcvtss2si64, .X86Avx512Cvttss2si, .X86Avx512Cvttss2si64, .X86Avx512Vcvtsd2si32,
			.X86Avx512Vcvtsd2si64, .X86Avx512Cvttsd2si, .X86Avx512Cvttsd2si64, .X86Avx512Vcvtss2usi32, .X86Avx512Vcvtss2usi64, .X86Avx512Cvttss2usi,
			.X86Avx512Cvttss2usi64, .X86Avx512Vcvtsd2usi32, .X86Avx512Vcvtsd2usi64, .X86Avx512Cvttsd2usi, .X86Avx512Cvttsd2usi64:

			// The intrinsics below depend on rounding mode in MXCSR.
			// NVVM FMax intrinsics
			// NVVM FMin intrinsics
			// NVVM float/double to int32/uint32 conversion intrinsics
			// NVVM float/double to int64/uint64 conversion intrinsics
			// NVVM math intrinsics:
			return !call.IsStrictFP;
		// NVVM add intrinsics with explicit rounding modes
		// NVVM div intrinsics with explicit rounding modes
		// NVVM mul intrinsics with explicit rounding modes
		// NVVM fma intrinsics with explicit rounding modes
		// Sign operations are actually bitwise operations, they do not raise
		// exceptions even for SNANs.
		case .Fabs, .Copysign, .IsFpclass, .Ceil, .Floor, .Round, .Roundeven, .Trunc, .Nearbyint, .Rint, .Canonicalize, .ExperimentalConstrainedFma,
			.ExperimentalConstrainedFmuladd, .ExperimentalConstrainedFadd, .ExperimentalConstrainedFsub, .ExperimentalConstrainedFmul,
			.ExperimentalConstrainedFdiv, .ExperimentalConstrainedFrem, .ExperimentalConstrainedCeil, .ExperimentalConstrainedFloor,
			.ExperimentalConstrainedRound, .ExperimentalConstrainedRoundeven, .ExperimentalConstrainedTrunc, .ExperimentalConstrainedNearbyint,
			.ExperimentalConstrainedRint, .ExperimentalConstrainedFcmp, .ExperimentalConstrainedFcmps:
			// Non-constrained variants of rounding operations means default FP
			// environment, they can be folded in any case.
			// Constrained intrinsics can be folded if FP environment is known
			// to compiler.
			return true;
		case .None:
			break;
		default:
			return false;
		}

		if ((!f.HasName) || call.IsStrictFP)
			return false;

		// In these cases, the check of the length is required.  We don't want to
		// return true for a name like "cos\0blah" which strcmp would return equal to
		// "cos", but has length 8.
		let name = f.Name;
		switch (name[0])
		{
		case 'a':
			return (name == "acos") || (name == "acosf") || (name == "asin") || (name == "asinf") || (name == "atan") || (name == "atanf") ||
				(name == "atan2") || (name == "atan2f");
		case 'c':
			return (name == "ceil") || (name == "ceilf") || (name == "cos") || (name == "cosf") || (name == "cosh") || (name == "coshf");
		case 'e':
			return (name == "exp") || (name == "expf") || (name == "exp2") || (name == "exp2f") || (name == "erf") || (name == "erff");
		case 'f':
			return (name == "fabs") || (name == "fabsf") || (name == "floor") || (name == "floorf") || (name == "fmod") || (name == "fmodf");
		case 'i':
			return (name == "ilogb") || (name == "ilogbf");
		case 'l':
			return (name == "log") || (name == "logf") || (name == "logl") || (name == "log2") || (name == "log2f") || (name == "log10") ||
				(name == "log10f") || (name == "logb") || (name == "logbf") || (name == "log1p") || (name == "log1pf");
		case 'n':
			return (name == "nearbyint") || (name == "nearbyintf");
		case 'p':
			return (name == "pow") || (name == "powf");
		case 'r':
			return (name == "remainder") || (name == "remainderf") || (name == "rint") || (name == "rintf") || (name == "round") ||
				(name == "roundf") || (name == "roundeven") || (name == "roundevenf");
		case 's':
			return (name == "sin") || (name == "sinf") || (name == "sinh") || (name == "sinhf") || (name == "sqrt") || (name == "sqrtf");
		case 't':
			return (name == "tan") || (name == "tanf") || (name == "tanh") || (name == "tanhf") || (name == "trunc") || (name == "truncf");
		case '_':
			// Check for various function names that get used for the math functions
			// when the header files are preprocessed with the macro
			// __FINITE_MATH_ONLY__ enabled.
			// The '12' here is the length of the shortest name that can match.
			// We need to check the size before looking at Name[1] and Name[2]
			// so we may as well check a limit that will eliminate mismatches.
			if ((name.Length < 12) || (name[1] != '_'))
				return false;
			switch (name[2])
			{
			case 'a':
				return (name == "__acos_finite") || (name == "__acosf_finite") || (name == "__asin_finite") || (name == "__asinf_finite") ||
					(name == "__atan2_finite") || (name == "__atan2f_finite");
			case 'c':
				return (name == "__cosh_finite") || (name == "__coshf_finite");
			case 'e':
				return (name == "__exp_finite") || (name == "__expf_finite") || (name == "__exp2_finite") || (name == "__exp2f_finite");
			case 'l':
				return (name == "__log_finite") || (name == "__logf_finite") || (name == "__log10_finite") || (name == "__log10f_finite");
			case 'p':
				return (name == "__pow_finite") || (name == "__powf_finite");
			case 's':
				return (name == "__sinh_finite") || (name == "__sinhf_finite");
			default:
				return false;
			}
		default:
			return false;
		}
	}

	public static Constant GetConstantFoldFPValue(double v, IRType ty)
	{
		if ((ty.mKind == .Half) || (ty.mKind == .Float))
		{
			var apf = APFloat(v);
			apf = apf.Convert(ty.FloatKind);
			return ConstantFP.Get(ty, apf);
		}
		if ((ty.mKind == .Double))
			return ConstantFP.Get(ty, APFloat(v));
		Runtime.FatalError("Can only constant fold half/float/double");
	}

	static APFloat FTZPreserveSign(APFloat v)
	{
		if (v.IsDenormal)
			return APFloat.Zero(v.mKind, v.IsNegative);
		return v;
	}

	static APFloat FlushToPositiveZero(APFloat v)
	{
		if (v.IsDenormal)
			return APFloat.Zero(v.mKind, false);
		return v;
	}

	static APFloat FlushWithDenormKind(APFloat v, DenormalModeKind denormKind)
	{
		switch (denormKind)
		{
		case .IEEE:
			return v;
		case .PreserveSign:
			return FTZPreserveSign(v);
		case .PositiveZero:
			return FlushToPositiveZero(v);
		default:
			Runtime.FatalError("Invalid denormal mode!");
		}
	}

	public static Constant ConstantFoldFP(function double(double) nativeFP, APFloat v, IRType ty, DenormalMode denormMode = DenormalMode.IEEE())
	{
		if ((!denormMode.IsValid) || (denormMode.mInput == .Dynamic) || (denormMode.mOutput == .Dynamic))
			return null;

		LibM.ClearExceptions();
		let input = FlushWithDenormKind(v, denormMode.mInput);
		double result = nativeFP(input.ToDouble());
		if (LibM.HasException)
		{
			LibM.ClearExceptions();
			return null;
		}

		let output = GetConstantFoldFPValue(result, ty);
		if (denormMode.mOutput == .IEEE)
			return output;
		let cfp = (ConstantFP)output;
		let res = FlushWithDenormKind(cfp.mValue, denormMode.mOutput);
		return ConstantFP.Get(ty, res);
	}

	public static Constant ConstantFoldBinaryFP(function double(double, double) nativeFP, APFloat v, APFloat w, IRType ty)
	{
		LibM.ClearExceptions();
		double result = nativeFP(v.ToDouble(), w.ToDouble());
		if (LibM.HasException)
		{
			LibM.ClearExceptions();
			return null;
		}

		return GetConstantFoldFPValue(result, ty);
	}

	public static Constant ConstantFoldVectorReduce(IntrinsicID iid, Constant op)
	{
		let opVT = op.mType;

		// This is the same as the underlying binops - poison propagates.
		if (op.ContainsPoisonElement)
			return PoisonValue.Get(opVT.ElementType);

		// Shortcut non-accumulating reductions.
		if (let splatVal = op.GetSplatValue())
		{
			switch (iid)
			{
			case .VectorReduceAnd, .VectorReduceOr, .VectorReduceSmin, .VectorReduceSmax, .VectorReduceUmin, .VectorReduceUmax:
				return splatVal;
			case .VectorReduceAdd:
				if (splatVal.IsNullValue)
					return splatVal;
			case .VectorReduceMul:
				if (splatVal.IsNullValue || splatVal.IsOneValue)
					return splatVal;
			case .VectorReduceXor:
				if (splatVal.IsNullValue)
					return splatVal;
				if (opVT.ElementCount.IsKnownEven)
					return Constant.NullValue(opVT.ElementType);
			default:
			}
		}

		let vt = opVT.AsFixedVector;
		if (vt == null)
			return null;

		// TODO: Handle undef.
		var eltC = op.GetAggregateElement(0) as ConstantInt;
		if (eltC == null)
			return null;

		var acc = eltC.mValue;
		for (int i = 1, int end = (int)vt.NumElements; i != end; i++)
		{
			eltC = op.GetAggregateElement(i) as ConstantInt;
			if (eltC == null)
				return null;
			let x = eltC.mValue;
			switch (iid)
			{
			case .VectorReduceAdd:
				acc = acc + x;
			case .VectorReduceMul:
				acc = acc * x;
			case .VectorReduceAnd:
				acc = acc & x;
			case .VectorReduceOr:
				acc = acc | x;
			case .VectorReduceXor:
				acc = acc ^ x;
			case .VectorReduceSmin:
				acc = APInt.SMin(acc, x);
			case .VectorReduceSmax:
				acc = APInt.SMax(acc, x);
			case .VectorReduceUmin:
				acc = APInt.UMin(acc, x);
			case .VectorReduceUmax:
				acc = APInt.UMax(acc, x);
			default:
			}
		}

		return ConstantInt.Get(op.Context, acc);
	}

	/// Attempt to fold an SSE floating point to integer conversion of a constant
	/// floating point. If roundTowardZero is false, the default IEEE rounding is
	/// used (toward nearest, ties to even). This matches the behavior of the
	/// non-truncating SSE instructions in the default rounding mode. The desired
	/// integer type Ty is used to select how many bits are available for the
	/// result. Returns null if the conversion cannot be performed, otherwise
	/// returns the Constant value resulting from the conversion.
	public static Constant ConstantFoldSSEConvertToInt(APFloat val, bool roundTowardZero, IRType ty, bool isSigned)
	{
		var rounded = val;
		let status = rounded.RoundToIntegralStatus(roundTowardZero ? .TowardZero : .NearestTiesToEven);
		if (!roundTowardZero && (status != .OK))
			return null;
		if (rounded.ToInt(ty.BitWidth, isSigned) case .Ok(let result))
			return ConstantInt.Get(ty, result);
		return null;
	}

	public static double GetValueAsDouble(ConstantFP op)
	{
		let ty = op.mType;

		if ((ty.mKind == .BFloat) || (ty.mKind == .Half) || (ty.mKind == .Float) || (ty.mKind == .Double))
			return op.mValue.ToDouble();

		var apf = op.mValue;
		apf = apf.Convert(FloatKind.Double);
		return apf.ToDouble();
	}

	static bool GetConstIntOrUndef(Value op, ref APInt c)
	{
		if (let ci = op as ConstantInt)
		{
			c = ci.mValue;
			return true;
		}
		if (op is UndefValue)
		{
			// Undefined, marked by a width of 0.
			c = default;
			return true;
		}
		return false;
	}

	/// Checks if the given intrinsic call, which evaluates to constant, is allowed
	/// to be folded.
	///
	/// aram CI Constrained intrinsic call.
	/// aram St Exception flags raised during constant evaluation.
	static bool MayFoldConstrained(CallBase ci, FloatStatus st)
	{
		RoundingMode? orm = ci.RoundingMode;
		ExceptionBehavior? eb = ci.ExceptionBehavior;

		// If the operation does not change exception status flags, it is safe
		// to fold.
		if (st == .OK)
			return true;

		// If evaluation raised FP exception, the result can depend on rounding
		// mode. If the latter is unknown, folding is not possible.
		if (orm == .Dynamic)
			return false;

		// If FP exceptions are ignored, fold the call, even if such exception is
		// raised.
		if (eb.HasValue && (eb.Value != .Strict))
			return true;

		// Leave the calculation for runtime so that exception flags be correctly set
		// in hardware.
		return false;
	}

	/// Returns the rounding mode that should be used for constant evaluation.
	static RoundingMode GetEvaluationRoundingMode(CallBase ci)
	{
		RoundingMode? orm = ci.RoundingMode;
		if ((!orm.HasValue) || (orm.Value == .Dynamic))
		{
			// Even if the rounding mode is unknown, try evaluating the operation.
			// If it does not raise inexact exception, rounding was not applied,
			// so the result is exact and does not depend on rounding mode. Whether
			// other FP exceptions are raised, it does not depend on rounding mode.
			return .NearestTiesToEven;
		}
		return orm.Value;
	}

	/// Try to constant fold llvm.canonicalize for the given caller and value.
	static Constant ConstantFoldCanonicalize(IRType ty, CallBase ci, APFloat src)
	{
		// Zero, positive and negative, is always OK to fold.
		if (src.IsZero)
		{
			// Get a fresh 0, since ppc_fp128 does have non-canonical zeros.
			return ConstantFP.Get(ty, APFloat.Zero(src.mKind, src.IsNegative));
		}

		if (!ty.IsIEEELikeFPTy)
			return null;

		// Zero is always canonical and the sign must be preserved.
		//
		// Denorms and nans may have special encodings, but it should be OK to fold a
		// totally average number.
		if (src.IsNormal || src.IsInfinity)
			return ConstantFP.Get(ty, src);

		if (src.IsDenormal && (ci.mParent != null) && (ci.Func != null))
		{
			let denormMode = ci.Func.GetDenormalMode(src.mKind);

			if (denormMode == DenormalMode.IEEE())
				return ConstantFP.Get(ty, src);

			if (denormMode.mInput == .Dynamic)
				return null;

			// If we know if either input or output is flushed, we can fold.
			if (((denormMode.mInput == .Dynamic) && (denormMode.mOutput == .IEEE)) ||
				((denormMode.mInput == .IEEE) && (denormMode.mOutput == .Dynamic)))
				return null;

			bool isPositive = (!src.IsNegative) || (denormMode.mInput == .PositiveZero) ||
				((denormMode.mOutput == .PositiveZero) && (denormMode.mInput == .IEEE));

			return ConstantFP.Get(ty, APFloat.Zero(src.mKind, !isPositive));
		}

		return null;
	}

	static Constant ConstantFoldScalarCall1(StringView name, IntrinsicID intrinsicID, IRType ty, Span<Constant> operands, TargetLibraryInfo tli,
		CallBase call)
	{
		if (intrinsicID == .IsConstant)
		{
			// We know we have a "Constant" argument. But we want to only
			// return true for manifest constants, not those that depend on
			// constants with unknowable values, e.g. GlobalValue or BlockAddress.
			if (operands[0].IsManifestConstant)
				return ConstantInt.True(ty.mContext);
			return null;
		}

		if (operands[0] is UndefValue)
		{
			// cosine(arg) is between -1 and 1. cosine(invalid arg) is NaN.
			// ctpop() is between 0 and bitwidth, pick 0 for undef.
			// fptoui.sat and fptosi.sat can always fold to zero (for a zero input).
			if ((intrinsicID == .Cos) || (intrinsicID == .Ctpop) || (intrinsicID == .FptouiSat) || (intrinsicID == .FptosiSat) ||
				(intrinsicID == .Canonicalize))
				return Constant.NullValue(ty);
			if ((intrinsicID == .Bswap) || (intrinsicID == .Bitreverse) || (intrinsicID == .LaunderInvariantGroup) ||
				(intrinsicID == .StripInvariantGroup))
				return operands[0];
		}

		if (operands[0] is ConstantPointerNull)
		{
			// launder(null) == null == strip(null) iff in addrspace 0
			if ((intrinsicID == .LaunderInvariantGroup) || (intrinsicID == .StripInvariantGroup))
			{
				// If instruction is not yet put in a basic block (e.g. when cloning
				// a function during inlining), Call's caller may not be available.
				// So check Call's BB first before querying Call->getCaller.
				let caller = (call.mParent != null) ? call.Caller : null;
				if ((caller != null) && (!IRFunction.IsNullPointerDefined(caller, operands[0].mType.AddressSpace)))
					return operands[0];
				return null;
			}
		}

		if (let op = operands[0] as ConstantFP)
		{
			if (intrinsicID == .ConvertToFp16)
			{
				var val = op.mValue;

				val = val.Convert(FloatKind.Half);

				return ConstantInt.Get(ty.mContext, val.mBits);
			}

			var u = op.mValue;

			if ((intrinsicID == .FptouiSat) || (intrinsicID == .FptosiSat))
			{
								return ConstantInt.Get(ty, u.ToIntSaturating(ty.BitWidth, intrinsicID == .FptosiSat));
			}

			if (intrinsicID == .Canonicalize)
				return ConstantFoldCanonicalize(ty, call, u);

			if ((!(ty.mKind == .Half)) && (!(ty.mKind == .Float)) && (!(ty.mKind == .Double)) && (!ty.IsInteger))
				return null;

			// Use internal versions of these intrinsics.
			if ((intrinsicID == .Nearbyint) || (intrinsicID == .Rint) || (intrinsicID == .Roundeven))
			{
				u.RoundToIntegralStatus(RoundingMode.NearestTiesToEven);
				return ConstantFP.Get(ty, u);
			}

			if (intrinsicID == .Round)
			{
				u.RoundToIntegralStatus(RoundingMode.NearestTiesToAway);
				return ConstantFP.Get(ty, u);
			}

			if (intrinsicID == .Roundeven)
			{
				u.RoundToIntegralStatus(RoundingMode.NearestTiesToEven);
				return ConstantFP.Get(ty, u);
			}

			if (intrinsicID == .Ceil)
			{
				u.RoundToIntegralStatus(RoundingMode.TowardPositive);
				return ConstantFP.Get(ty, u);
			}

			if (intrinsicID == .Floor)
			{
				u.RoundToIntegralStatus(RoundingMode.TowardNegative);
				return ConstantFP.Get(ty, u);
			}

			if (intrinsicID == .Trunc)
			{
				u.RoundToIntegralStatus(RoundingMode.TowardZero);
				return ConstantFP.Get(ty, u);
			}

			if (intrinsicID == .Fabs)
			{
				u = u.Abs();
				return ConstantFP.Get(ty, u);
			}

			// Rounding operations (floor, trunc, ceil, round and nearbyint) do not
			// raise FP exceptions, unless the argument is signaling NaN.
			RoundingMode? rm = null;
			switch (intrinsicID)
			{
			case .ExperimentalConstrainedNearbyint, .ExperimentalConstrainedRint:
				let ci = (CallBase)call;
				rm = ci.RoundingMode;
				if ((!rm.HasValue) || (rm.Value == .Dynamic))
					return null;
			case .ExperimentalConstrainedRound:
				rm = RoundingMode.NearestTiesToAway;
			case .ExperimentalConstrainedCeil:
				rm = RoundingMode.TowardPositive;
			case .ExperimentalConstrainedFloor:
				rm = RoundingMode.TowardNegative;
			case .ExperimentalConstrainedTrunc:
				rm = RoundingMode.TowardZero;
			default:
				break;
			}
			if (rm.HasValue)
			{
				let ci = (CallBase)call;
				if (u.IsFinite)
				{
					FloatStatus st = u.RoundToIntegralStatus(rm.Value);
					if ((intrinsicID == .ExperimentalConstrainedRint) && (st == .Inexact))
					{
						ExceptionBehavior? eb = ci.ExceptionBehavior;
						if (eb == .Strict)
							return null;
					}
				}
				else if (u.IsSignaling)
				{
					ExceptionBehavior? eb = ci.ExceptionBehavior;
					if (eb.HasValue && (eb.Value != .Ignore))
						return null;
					u = APFloat.QuietNaN(u.mKind);
				}
				return ConstantFP.Get(ty, u);
			}

			// NVVM float/double to signed/unsigned int32/int64 conversions:
			switch (intrinsicID)
			{
			// f2i
			default:
			}

			// We only fold functions with finite arguments. Folding NaN and inf is
			// likely to be aborted with an exception anyway, and some host libms
			// have known errors raising exceptions.
			if (!u.IsFinite)
				return null;

			// Currently APFloat versions of these functions do not exist, so we use
			// the host native double versions.  Float versions are not called
			// directly but for all these it is true (float)(f((double)arg)) ==
			// f(arg).  Long double not supported yet.
			let apf = op.mValue;

			switch (intrinsicID)
			{
			case .Log:
				if (u.IsZero)
					return ConstantFP.Infinity(ty, true);
				if (u.IsNegative)
					return ConstantFP.NaN(ty);
				if (u.IsExactlyValue(1.0))
					return ConstantFP.Zero(ty);
				return ConstantFoldFP(=> LibM.Log, apf, ty);
			case .Log2:
				if (u.IsZero)
					return ConstantFP.Infinity(ty, true);
				if (u.IsNegative)
					return ConstantFP.NaN(ty);
				if (u.IsExactlyValue(1.0))
					return ConstantFP.Zero(ty);
				// TODO: What about hosts that lack a C99 library?
				return ConstantFoldFP(=> LibM.Log2, apf, ty);
			case .Log10:
				if (u.IsZero)
					return ConstantFP.Infinity(ty, true);
				if (u.IsNegative)
					return ConstantFP.NaN(ty);
				if (u.IsExactlyValue(1.0))
					return ConstantFP.Zero(ty);
				// TODO: What about hosts that lack a C99 library?
				return ConstantFoldFP(=> LibM.Log10, apf, ty);
			case .Exp:
				return ConstantFoldFP(=> LibM.Exp, apf, ty);
			case .Exp2:
				// Fold exp2(x) as pow(2, x), in case the host lacks a C99 library.
				return ConstantFoldBinaryFP(=> LibM.Pow, APFloat(2.0), apf, ty);
			case .Exp10:
				// Fold exp10(x) as pow(10, x), in case the host lacks a C99 library.
				return ConstantFoldBinaryFP(=> LibM.Pow, APFloat(10.0), apf, ty);
			case .Sin:
				return ConstantFoldFP(=> LibM.Sin, apf, ty);
			case .Cos:
				return ConstantFoldFP(=> LibM.Cos, apf, ty);
			case .Sinh:
				return ConstantFoldFP(=> LibM.Sinh, apf, ty);
			case .Cosh:
				return ConstantFoldFP(=> LibM.Cosh, apf, ty);
			case .Atan:
				// Implement optional behavior from C's Annex F for +/-0.0.
				if (u.IsZero)
					return ConstantFP.Get(ty, u);
				return ConstantFoldFP(=> LibM.Atan, apf, ty);
			case .Sqrt:
				return ConstantFoldFP(=> LibM.Sqrt, apf, ty);
			default:
				break;
			// NVVM Intrinsics:
			}

			if (tli == null)
				return null;

			LibFunc func;
			if (!TargetLibraryInfo.GetLibFunc(name, out func))
				return null;

			switch (func)
			{
			case .Acos, .Acosf, .AcosFinite, .AcosfFinite:
				if (tli.Has(func))
					return ConstantFoldFP(=> LibM.Acos, apf, ty);
			case .Asin, .Asinf, .AsinFinite, .AsinfFinite:
				if (tli.Has(func))
					return ConstantFoldFP(=> LibM.Asin, apf, ty);
			case .Atan, .Atanf:
				// Implement optional behavior from C's Annex F for +/-0.0.
				if (u.IsZero)
					return ConstantFP.Get(ty, u);
				if (tli.Has(func))
					return ConstantFoldFP(=> LibM.Atan, apf, ty);
			case .Ceil, .Ceilf:
				if (tli.Has(func))
				{
					u.RoundToIntegralStatus(RoundingMode.TowardPositive);
					return ConstantFP.Get(ty, u);
				}
			case .Cos, .Cosf:
				if (tli.Has(func))
					return ConstantFoldFP(=> LibM.Cos, apf, ty);
			case .Cosh, .Coshf, .CoshFinite, .CoshfFinite:
				if (tli.Has(func))
					return ConstantFoldFP(=> LibM.Cosh, apf, ty);
			case .Exp, .Expf, .ExpFinite, .ExpfFinite:
				if (tli.Has(func))
					return ConstantFoldFP(=> LibM.Exp, apf, ty);
			case .Exp2, .Exp2f, .Exp2Finite, .Exp2fFinite:
				if (tli.Has(func))
				{
					// Fold exp2(x) as pow(2, x), in case the host lacks a C99 library.
					return ConstantFoldBinaryFP(=> LibM.Pow, APFloat(2.0), apf, ty);
				}
			case .Fabs, .Fabsf:
				if (tli.Has(func))
				{
					u = u.Abs();
					return ConstantFP.Get(ty, u);
				}
			case .Floor, .Floorf:
				if (tli.Has(func))
				{
					u.RoundToIntegralStatus(RoundingMode.TowardNegative);
					return ConstantFP.Get(ty, u);
				}
			case .Log, .Logf, .LogFinite, .LogfFinite:
				if ((!apf.IsNegative) && (!apf.IsZero) && tli.Has(func))
					return ConstantFoldFP(=> LibM.Log, apf, ty);
			case .Log2, .Log2f, .Log2Finite, .Log2fFinite:
				if ((!apf.IsNegative) && (!apf.IsZero) && tli.Has(func))
				{
					// TODO: What about hosts that lack a C99 library?
					return ConstantFoldFP(=> LibM.Log2, apf, ty);
				}
			case .Log10, .Log10f, .Log10Finite, .Log10fFinite:
				if ((!apf.IsNegative) && (!apf.IsZero) && tli.Has(func))
				{
					// TODO: What about hosts that lack a C99 library?
					return ConstantFoldFP(=> LibM.Log10, apf, ty);
				}
			case .Ilogb, .Ilogbf:
				if ((!apf.IsZero) && tli.Has(func))
					return ConstantInt.Get(ty, (uint64)apf.Ilogb(), true);
			case .Logb, .Logbf:
				if ((!apf.IsZero) && tli.Has(func))
					return ConstantFoldFP(=> LibM.Logb, apf, ty);
			case .Log1p, .Log1pf:
				// Implement optional behavior from C's Annex F for +/-0.0.
				if (u.IsZero)
					return ConstantFP.Get(ty, u);
				if ((apf > -APFloat.One(apf.mKind)) && tli.Has(func))
					return ConstantFoldFP(=> LibM.Log1p, apf, ty);
			case .Logl:
				return null;
			case .Erf, .Erff:
				if (tli.Has(func))
					return ConstantFoldFP(=> LibM.Erf, apf, ty);
			case .Nearbyint, .Nearbyintf, .Rint, .Rintf, .Roundeven, .Roundevenf:
				if (tli.Has(func))
				{
					u.RoundToIntegralStatus(RoundingMode.NearestTiesToEven);
					return ConstantFP.Get(ty, u);
				}
			case .Round, .Roundf:
				if (tli.Has(func))
				{
					u.RoundToIntegralStatus(RoundingMode.NearestTiesToAway);
					return ConstantFP.Get(ty, u);
				}
			case .Sin, .Sinf:
				if (tli.Has(func))
					return ConstantFoldFP(=> LibM.Sin, apf, ty);
			case .Sinh, .Sinhf, .SinhFinite, .SinhfFinite:
				if (tli.Has(func))
					return ConstantFoldFP(=> LibM.Sinh, apf, ty);
			case .Sqrt, .Sqrtf:
				if ((!apf.IsNegative) && tli.Has(func))
					return ConstantFoldFP(=> LibM.Sqrt, apf, ty);
			case .Tan, .Tanf:
				if (tli.Has(func))
					return ConstantFoldFP(=> LibM.Tan, apf, ty);
			case .Tanh, .Tanhf:
				if (tli.Has(func))
					return ConstantFoldFP(=> LibM.Tanh, apf, ty);
			case .Trunc, .Truncf:
				if (tli.Has(func))
				{
					u.RoundToIntegralStatus(RoundingMode.TowardZero);
					return ConstantFP.Get(ty, u);
				}
			default:
				break;
			}
			return null;
		}

		if (let op = operands[0] as ConstantInt)
		{
			switch (intrinsicID)
			{
			case .Bswap:
				return ConstantInt.Get(ty.mContext, op.mValue.ByteSwap());
			case .Ctpop:
				return ConstantInt.Get(ty, (uint64)op.mValue.PopCount());
			case .Bitreverse:
				return ConstantInt.Get(ty.mContext, op.mValue.ReverseBits());
			case .ConvertFromFp16:
				var val = APFloat(.Half, op.mValue);

				val = val.Convert(ty.FloatKind);

				// Conversion is always precise.

				return ConstantFP.Get(ty, val);
			default:
			}
		}

		if (operands[0].mType.IsVector)
		{
			let op = (Constant)operands[0];
			switch (intrinsicID)
			{
			case .VectorReduceAdd, .VectorReduceMul, .VectorReduceAnd, .VectorReduceOr, .VectorReduceXor, .VectorReduceSmin, .VectorReduceSmax,
				.VectorReduceUmin, .VectorReduceUmax:
				if (let c = ConstantFoldVectorReduce(intrinsicID, operands[0]))
					return c;
			case .X86SseCvtss2si, .X86SseCvtss2si64, .X86Sse2Cvtsd2si, .X86Sse2Cvtsd2si64:
				if (let fpOp = op.GetAggregateElement(0) as ConstantFP)
					return ConstantFoldSSEConvertToInt(fpOp.mValue, false, ty, true);
			case .X86SseCvttss2si, .X86SseCvttss2si64, .X86Sse2Cvttsd2si, .X86Sse2Cvttsd2si64:
				if (let fpOp = op.GetAggregateElement(0) as ConstantFP)
					return ConstantFoldSSEConvertToInt(fpOp.mValue, true, ty, true);
			default:
				break;
			}
		}

		return null;
	}

	static Constant EvaluateCompare(APFloat op1, APFloat op2, CallBase call)
	{
		FloatStatus st = .OK;
		let fCmp = (CallBase)call;
		CmpPredicate cond = fCmp.ConstrainedPredicate;
		if (fCmp.IsSignalingCompare)
		{
			if (op1.IsNaN || op2.IsNaN)
				st = .InvalidOp;
		}
		else
		{
			if (op1.IsSignaling || op2.IsSignaling)
				st = .InvalidOp;
		}
		bool result = CmpInst.Compare(op1, op2, cond);
		if (MayFoldConstrained((CallBase)fCmp, st))
			return ConstantInt.Get(call.mType.ScalarType, result ? 1 : 0);
		return null;
	}

	static Constant ConstantFoldLibCall2(StringView name, IRType ty, Span<Constant> operands, TargetLibraryInfo tli)
	{
		if (tli == null)
			return null;

		LibFunc func;
		if (!TargetLibraryInfo.GetLibFunc(name, out func))
			return null;

		let op1 = operands[0] as ConstantFP;
		if (op1 == null)
			return null;

		let op2 = operands[1] as ConstantFP;
		if (op2 == null)
			return null;

		let op1V = op1.mValue;
		let op2V = op2.mValue;

		switch (func)
		{
		case .Pow, .Powf, .PowFinite, .PowfFinite:
			if (tli.Has(func))
				return ConstantFoldBinaryFP(=> LibM.Pow, op1V, op2V, ty);
		case .Fmod, .Fmodf:
			if (tli.Has(func))
			{
				var v = op1.mValue;
				if (FloatStatus.OK == v.ModStatus(op2.mValue))
					return ConstantFP.Get(ty, v);
			}
		case .Remainder, .Remainderf:
			if (tli.Has(func))
			{
				var v = op1.mValue;
				if (FloatStatus.OK == v.RemainderStatus(op2.mValue))
					return ConstantFP.Get(ty, v);
			}
		case .Atan2, .Atan2f:
			// atan2(+/-0.0, +/-0.0) is known to raise an exception on some libm
			// (Solaris), so we do not assume a known result for that.
			if (op1V.IsZero && op2V.IsZero)
				return null;
			fallthrough;
		case .Atan2Finite, .Atan2fFinite:
			if (tli.Has(func))
				return ConstantFoldBinaryFP(=> LibM.Atan2, op1V, op2V, ty);
		default:
			break;
		}

		return null;
	}

	static Constant ConstantFoldIntrinsicCall2(IntrinsicID intrinsicID, IRType ty, Span<Constant> operands, CallBase call)
	{
		if (ty.IsFloatingPoint)
		{
			// TODO: We should have undef handling for all of the FP intrinsics that
			//       are attempted to be folded in this function.
			bool isOp0Undef = operands[0] is UndefValue;
			bool isOp1Undef = operands[1] is UndefValue;
			switch (intrinsicID)
			{
			case .Maxnum, .Minnum, .Maximum, .Minimum, .Maximumnum, .Minimumnum:
				// If one argument is undef, return the other argument.
				if (isOp0Undef)
					return operands[1];
				if (isOp1Undef)
					return operands[0];
			default:
			}
		}

		if (let op1 = operands[0] as ConstantFP)
		{
			let op1V = op1.mValue;

			if (let op2 = operands[1] as ConstantFP)
			{
				if (op2.mType != op1.mType)
					return null;
				let op2V = op2.mValue;

				if (let constrIntr = AsConstrainedFPIntrinsic(call))
				{
					RoundingMode rm = GetEvaluationRoundingMode(constrIntr);
					var res = op1V;
					FloatStatus st = default;
					switch (intrinsicID)
					{
					case .ExperimentalConstrainedFadd:
						st = res.AddStatus(op2V, rm);
					case .ExperimentalConstrainedFsub:
						st = res.SubStatus(op2V, rm);
					case .ExperimentalConstrainedFmul:
						st = res.MulStatus(op2V, rm);
					case .ExperimentalConstrainedFdiv:
						st = res.DivStatus(op2V, rm);
					case .ExperimentalConstrainedFrem:
						st = res.ModStatus(op2V);
					case .ExperimentalConstrainedFcmp, .ExperimentalConstrainedFcmps:
						return EvaluateCompare(op1V, op2V, constrIntr);
					default:
						return null;
					}
					if (MayFoldConstrained((CallBase)constrIntr, st))
						return ConstantFP.Get(ty, res);
					return null;
				}

				switch (intrinsicID)
				{
				case .Copysign:
					return ConstantFP.Get(ty, op1V.CopySign(op2V));
				case .Minnum:
					if (op1V.IsSignaling || op2V.IsSignaling)
						return null;
					return ConstantFP.Get(ty, APFloat.MinNum(op1V, op2V));
				case .Maxnum:
					if (op1V.IsSignaling || op2V.IsSignaling)
						return null;
					return ConstantFP.Get(ty, APFloat.MaxNum(op1V, op2V));
				case .Minimum:
					return ConstantFP.Get(ty, APFloat.Minimum(op1V, op2V));
				case .Maximum:
					return ConstantFP.Get(ty, APFloat.Maximum(op1V, op2V));
				case .Minimumnum:
					return ConstantFP.Get(ty, APFloat.MinimumNum(op1V, op2V));
				case .Maximumnum:
					return ConstantFP.Get(ty, APFloat.MaximumNum(op1V, op2V));
				default:
					break;
				}

				if ((!(ty.mKind == .Half)) && (!(ty.mKind == .Float)) && (!(ty.mKind == .Double)))
					return null;

				switch (intrinsicID)
				{
				case .Pow:
					return ConstantFoldBinaryFP(=> LibM.Pow, op1V, op2V, ty);
				default:
					break;
				}
			}
			else if (let op2C = operands[1] as ConstantInt)
			{
				switch (intrinsicID)
				{
				case .Ldexp:
					return ConstantFP.Get(ty, op1V.Scalbn((int)op2C.SExtValue));
				case .IsFpclass:
					FPClassTest mask = (FPClassTest)op2C.ZExtValue;
					bool result = (((mask & FPClassTest.SNaN) != 0) && op1V.IsNaN && op1V.IsSignaling) ||
						(((mask & FPClassTest.QNaN) != 0) && op1V.IsNaN && (!op1V.IsSignaling)) ||
						(((mask & FPClassTest.NegInf) != 0) && (op1V.IsInfinity && op1V.IsNegative)) ||
						(((mask & FPClassTest.NegNormal) != 0) && op1V.IsNormal && op1V.IsNegative) ||
						(((mask & FPClassTest.NegSubnormal) != 0) && op1V.IsDenormal && op1V.IsNegative) ||
						(((mask & FPClassTest.NegZero) != 0) && op1V.IsZero && op1V.IsNegative) ||
						(((mask & FPClassTest.PosZero) != 0) && op1V.IsZero && (!op1V.IsNegative)) ||
						(((mask & FPClassTest.PosSubnormal) != 0) && op1V.IsDenormal && (!op1V.IsNegative)) ||
						(((mask & FPClassTest.PosNormal) != 0) && op1V.IsNormal && (!op1V.IsNegative)) ||
						(((mask & FPClassTest.PosInf) != 0) && (op1V.IsInfinity && !op1V.IsNegative));
					return ConstantInt.Get(ty, result ? 1 : 0);
				case .Powi:
					int exp = (int)op2C.SExtValue;
					switch (ty.mKind)
					{
					case .Half, .Float:
						var res = APFloat((float)LibM.Pow(op1V.ToFloat(), exp));
						if ((ty.mKind == .Half))
						{
							res = res.Convert(FloatKind.Half);
						}
						return ConstantFP.Get(ty, res);
					case .Double:
						return ConstantFP.Get(ty, LibM.Pow(op1V.ToDouble(), exp));
					default:
						return null;
					}
				default:
					break;
				}
			}
			return null;
		}

		if (operands[0].mType.IsInteger && operands[1].mType.IsInteger)
		{
			APInt c0 = default;
			APInt c1 = default;
			if ((!GetConstIntOrUndef(operands[0], ref c0)) || (!GetConstIntOrUndef(operands[1], ref c1)))
				return null;

			switch (intrinsicID)
			{
			case .Smax, .Smin, .Umax, .Umin:
				if ((c0.Width == 0) && (c1.Width == 0))
					return UndefValue.Get(ty);
				if ((c0.Width == 0) || (c1.Width == 0))
					return ConstantInt.Get(ty, intrinsicID.GetSaturationPoint(ty.BitWidth));
				return ConstantInt.Get(ty, CmpInst.Compare(c0, c1, intrinsicID.MinMaxPredicate) ? c0 : c1);
			case .Scmp, .Ucmp:
				if ((c0.Width == 0) || (c1.Width == 0))
					return ConstantInt.Get(ty, 0);

				int res = 0;
				if (intrinsicID == .Scmp)
					res = c0.SGt(c1) ? 1 : c0.SLt(c1) ? -1 : 0;
				else
					res = c0.UGt(c1) ? 1 : c0.ULt(c1) ? -1 : 0;
				return ConstantInt.Get(ty, (uint64)res, true);
			case .UsubWithOverflow, .SsubWithOverflow:
				// X - undef -> { 0, false }
				// undef - X -> { 0, false }
				if ((c0.Width == 0) || (c1.Width == 0))
					return Constant.NullValue(ty);
				fallthrough;
			case .UaddWithOverflow, .SaddWithOverflow:
				// X + undef -> { -1, false }
				// undef + x -> { -1, false }
				if ((c0.Width == 0) || (c1.Width == 0))
					return ConstantAggregate.Get(ty, Constant.AllOnesValue(ty.mContained[0]), Constant.NullValue(ty.mContained[1]));
				fallthrough;
			case .SmulWithOverflow, .UmulWithOverflow:
				// undef * X -> { 0, false }
				// X * undef -> { 0, false }
				if ((c0.Width == 0) || (c1.Width == 0))
					return Constant.NullValue(ty);

				APInt res = default;
				bool overflow = false;
				switch (intrinsicID)
				{
				case .SaddWithOverflow:
					res = c0.SAddOv(c1, out overflow);
				case .UaddWithOverflow:
					res = c0.UAddOv(c1, out overflow);
				case .SsubWithOverflow:
					res = c0.SSubOv(c1, out overflow);
				case .UsubWithOverflow:
					res = c0.USubOv(c1, out overflow);
				case .SmulWithOverflow:
					res = c0.SMulOv(c1, out overflow);
				case .UmulWithOverflow:
					res = c0.UMulOv(c1, out overflow);
				default:
					Runtime.FatalError("Invalid case");
				}
				return ConstantAggregate.Get(ty, ConstantInt.Get(ty.mContext, res), ConstantInt.Get(ty.mContext.Int1Type, overflow ? 1 : 0));
			case .UaddSat, .SaddSat:
				if ((c0.Width == 0) && (c1.Width == 0))
					return UndefValue.Get(ty);
				if ((c0.Width == 0) || (c1.Width == 0))
					return Constant.AllOnesValue(ty);
				if (intrinsicID == .UaddSat)
					return ConstantInt.Get(ty, c0.UAddSat(c1));
				else
					return ConstantInt.Get(ty, c0.SAddSat(c1));
			case .UsubSat, .SsubSat:
				if ((c0.Width == 0) && (c1.Width == 0))
					return UndefValue.Get(ty);
				if ((c0.Width == 0) || (c1.Width == 0))
					return Constant.NullValue(ty);
				if (intrinsicID == .UsubSat)
					return ConstantInt.Get(ty, c0.USubSat(c1));
				else
					return ConstantInt.Get(ty, c0.SSubSat(c1));
			case .Cttz, .Ctlz:

				// cttz(0, 1) and ctlz(0, 1) are poison.
				if (c1.IsOne && ((c0.Width == 0) || c0.IsZero))
					return PoisonValue.Get(ty);
				if (c0.Width == 0)
					return Constant.NullValue(ty);
				if (intrinsicID == .Cttz)
					return ConstantInt.Get(ty, (uint64)c0.CountTrailingZeros());
				else
					return ConstantInt.Get(ty, (uint64)c0.CountLeadingZeros());
			case .Abs:

				// Undef or minimum val operand with poison min --> poison
				if (c1.IsOne && ((c0.Width == 0) || c0.IsSignedMin))
					return PoisonValue.Get(ty);

				// Undef operand with no poison min --> 0 (sign bit must be clear)
				if (c0.Width == 0)
					return Constant.NullValue(ty);

				return ConstantInt.Get(ty, c0.Abs());
			default:
				break;
			}

			return null;
		}

		// Support ConstantVector in case we have an Undef in the top.
		if ((IsConstantVector(operands[0]) || IsConstantDataVector(operands[0])) && (operands[1] is ConstantInt) &&
			((ConstantInt)operands[1]).mValue.IsValue(4))
		{
			// Check for default rounding mode.
			// FIXME: Support other rounding modes?
			let op = (Constant)operands[0];
			switch (intrinsicID)
			{
			case .X86Avx512Vcvtss2si32, .X86Avx512Vcvtss2si64, .X86Avx512Vcvtsd2si32, .X86Avx512Vcvtsd2si64:
				if (let fpOp = op.GetAggregateElement(0) as ConstantFP)
					return ConstantFoldSSEConvertToInt(fpOp.mValue, false, ty, true);
			case .X86Avx512Vcvtss2usi32, .X86Avx512Vcvtss2usi64, .X86Avx512Vcvtsd2usi32, .X86Avx512Vcvtsd2usi64:
				if (let fpOp = op.GetAggregateElement(0) as ConstantFP)
					return ConstantFoldSSEConvertToInt(fpOp.mValue, false, ty, false);
			case .X86Avx512Cvttss2si, .X86Avx512Cvttss2si64, .X86Avx512Cvttsd2si, .X86Avx512Cvttsd2si64:
				if (let fpOp = op.GetAggregateElement(0) as ConstantFP)
					return ConstantFoldSSEConvertToInt(fpOp.mValue, true, ty, true);
			case .X86Avx512Cvttss2usi, .X86Avx512Cvttss2usi64, .X86Avx512Cvttsd2usi, .X86Avx512Cvttsd2usi64:
				if (let fpOp = op.GetAggregateElement(0) as ConstantFP)
					return ConstantFoldSSEConvertToInt(fpOp.mValue, true, ty, false);
			default:
				break;
			}
		}
		return null;
	}

	static Constant ConstantFoldScalarCall3(StringView name, IntrinsicID intrinsicID, IRType ty, Span<Constant> operands, TargetLibraryInfo tli,
		CallBase call)
	{
		if (let op1 = operands[0] as ConstantFP)
		{
			if (let op2 = operands[1] as ConstantFP)
			{
				if (let op3 = operands[2] as ConstantFP)
				{
					let c1 = op1.mValue;
					let c2 = op2.mValue;
					let c3 = op3.mValue;

					if (let constrIntr = AsConstrainedFPIntrinsic(call))
					{
						RoundingMode rm = GetEvaluationRoundingMode(constrIntr);
						var res = c1;
						FloatStatus st = default;
						switch (intrinsicID)
						{
						case .ExperimentalConstrainedFma, .ExperimentalConstrainedFmuladd:
							st = res.FusedMulAddStatus(c2, c3, rm);
						default:
							return null;
						}
						if (MayFoldConstrained((CallBase)constrIntr, st))
							return ConstantFP.Get(ty, res);
						return null;
					}

					switch (intrinsicID)
					{
					case .Fma, .Fmuladd:
						var v = c1;
						v.FusedMulAddStatus(c2, c3, RoundingMode.NearestTiesToEven);
						return ConstantFP.Get(ty, v);
					default:
						break;
					}
				}
			}
		}

		if ((intrinsicID == .SmulFix) || (intrinsicID == .SmulFixSat))
		{
			APInt c0 = default;
			APInt c1 = default;
			if ((!GetConstIntOrUndef(operands[0], ref c0)) || (!GetConstIntOrUndef(operands[1], ref c1)))
				return null;

			// undef * C -> 0
			// C * undef -> 0
			if ((c0.Width == 0) || (c1.Width == 0))
				return Constant.NullValue(ty);

			// This code performs rounding towards negative infinity in case the result
			// cannot be represented exactly for the given scale. Targets that do care
			// about rounding should use a target hook for specifying how rounding
			// should be done, and provide their own folding to be consistent with
			// rounding. This is the same approach as used by
			// DAGTypeLegalizer::ExpandIntRes_MULFIX.
			int scale = (int)((ConstantInt)operands[2]).ZExtValue;
			int width = c0.Width;
			int extendedWidth = width * 2;
			var product = (c0.SExt(extendedWidth) * c1.SExt(extendedWidth)).AShr(scale);
			if (intrinsicID == .SmulFixSat)
			{
				let max = APInt.SignedMax(width).SExt(extendedWidth);
				let min = APInt.SignedMin(width).SExt(extendedWidth);
				product = APInt.SMin(product, max);
				product = APInt.SMax(product, min);
			}
			return ConstantInt.Get(ty.mContext, product.SExtOrTrunc(width));
		}

		if ((intrinsicID == .Fshl) || (intrinsicID == .Fshr))
		{
			APInt c0 = default;
			APInt c1 = default;
			APInt c2 = default;
			if ((!GetConstIntOrUndef(operands[0], ref c0)) || (!GetConstIntOrUndef(operands[1], ref c1)) ||
				(!GetConstIntOrUndef(operands[2], ref c2)))
				return null;

			bool isRight = intrinsicID == .Fshr;
			if (c2.Width == 0)
				return operands[isRight ? 1 : 0];
			if ((c0.Width == 0) && (c1.Width == 0))
				return UndefValue.Get(ty);

			// The shift amount is interpreted as modulo the bitwidth. If the shift
			// amount is effectively 0, avoid UB due to oversized inverse shift below.
			int bitWidth = c2.Width;
			int shAmt = (int)c2.URem((uint64)bitWidth);
			if (shAmt == 0)
				return operands[isRight ? 1 : 0];

			// (C0 << ShlAmt) | (C1 >> LshrAmt)
			int lshrAmt = isRight ? shAmt : bitWidth - shAmt;
			int shlAmt = (!isRight) ? shAmt : bitWidth - shAmt;
			if (c0.Width == 0)
				return ConstantInt.Get(ty, c1.LShr(lshrAmt));
			if (c1.Width == 0)
				return ConstantInt.Get(ty, c0.Shl(shlAmt));
			return ConstantInt.Get(ty, c0.Shl(shlAmt) | c1.LShr(lshrAmt));
		}

		return null;
	}

	static Constant ConstantFoldScalarCall(StringView name, IntrinsicID intrinsicID, IRType ty, Span<Constant> operands, TargetLibraryInfo tli,
		CallBase call)
	{
		var operands;
		if ((intrinsicID != .None) && AnyOf(operands, scope (value) => value is PoisonValue) && ValueTracking.IntrinsicPropagatesPoison(intrinsicID))
			return PoisonValue.Get(ty);

		if (operands.Length == 1)
			return ConstantFoldScalarCall1(name, intrinsicID, ty, operands, tli, call);

		if (operands.Length == 2)
		{
			if (let foldedLibCall = ConstantFoldLibCall2(name, ty, operands, tli))
				return foldedLibCall;
			return ConstantFoldIntrinsicCall2(intrinsicID, ty, operands, call);
		}

		if (operands.Length == 3)
			return ConstantFoldScalarCall3(name, intrinsicID, ty, operands, tli, call);

		return null;
	}

	static Constant ConstantFoldFixedVectorCall(StringView name, IntrinsicID intrinsicID, IRType fvTy, Span<Constant> operands, DataLayout dl,
		TargetLibraryInfo tli, CallBase call)
	{
		let result = scope List<Constant>()..AddRepeated((int)fvTy.NumElements, default);
		let lane = scope List<Constant>()..AddRepeated(operands.Length, default);
		let ty = fvTy.ElementType;

		switch (intrinsicID)
		{
		case .MaskedLoad:
			let srcPtr = operands[0];
			let mask = operands[1];
			let passthru = operands[2];

			let vecData = ConstantFolding.ConstantFoldLoadFromConstPtr(srcPtr, fvTy, dl);

			let newElements = scope List<Constant>();
			for (int i = 0, int end = (int)fvTy.NumElements; i != end; i++)
			{
				let maskElt = mask.GetAggregateElement(i);
				if (maskElt == null)
					break;
				let passthruElt = passthru.GetAggregateElement(i);
				let vecElt = (vecData != null) ? vecData.GetAggregateElement(i) : null;
				if (maskElt is UndefValue)
				{
					if (passthruElt != null)
						newElements.Add(passthruElt);
					else if (vecElt != null)
						newElements.Add(vecElt);
					else
						return null;
				}
				if (maskElt.IsNullValue)
				{
					if (passthruElt == null)
						return null;
					newElements.Add(passthruElt);
				}
				else if (maskElt.IsOneValue)
				{
					if (vecElt == null)
						return null;
					newElements.Add(vecElt);
				}
				else
					return null;
			}
			if (newElements.Count != ((int)fvTy.NumElements))
				return null;
			return ConstantAggregate.Get(newElements);
		case .GetActiveLaneMask:
			let op0 = operands[0] as ConstantInt;
			let op1 = operands[1] as ConstantInt;
			if ((op0 != null) && (op1 != null))
			{
				int lanes = (int)fvTy.NumElements;
				uint64 baseValue = op0.ZExtValue;
				uint64 limit = op1.ZExtValue;

				let nCs = scope List<Constant>();
				for (int i2 = 0; i2 < lanes; i2++)
				{
					if ((baseValue + ((uint64)i2)) < limit)
						nCs.Add(ConstantInt.True(ty));
					else
						nCs.Add(ConstantInt.False(ty));
				}
				return ConstantAggregate.Get(nCs);
			}
			return null;
		case .VectorExtract:
			let idx = operands[1] as ConstantInt;
			let vec = operands[0];
			if ((idx == null) || (!vec.mType.IsFixedVector))
				return null;

			int numElements = (int)fvTy.NumElements;
			int vecNumElements = (int)vec.mType.NumElements;
			int startingIndex = (int)idx.ZExtValue;

			// Extracting entire vector is nop
			if ((numElements == vecNumElements) && (startingIndex == 0))
				return vec;

			for (int i = startingIndex, int end = startingIndex + numElements; i < end; i++)
			{
				let elt = vec.GetAggregateElement(i);
				if (elt == null)
					return null;
				result[i - startingIndex] = elt;
			}

			return ConstantAggregate.Get(result);
		case .VectorInsert:
			let vec = operands[0];
			let subVec = operands[1];
			let idx = operands[2] as ConstantInt;
			if ((idx == null) || (!vec.mType.IsFixedVector))
				return null;

			int subVecNumElements = (int)subVec.mType.NumElements;
			int vecNumElements = (int)vec.mType.NumElements;
			int idxN = (int)idx.ZExtValue;
			// Replacing entire vector with a subvec is nop
			if ((subVecNumElements == vecNumElements) && (idxN == 0))
				return subVec;

			for (int i = 0; i < vecNumElements; i++)
			{
				Constant elt = null;
				if (i < (idxN + subVecNumElements))
					elt = subVec.GetAggregateElement(i - idxN);
				else
					elt = vec.GetAggregateElement(i);
				if (elt == null)
					return null;
				result[i] = elt;
			}
			return ConstantAggregate.Get(result);
		case .VectorInterleave2, .VectorInterleave3, .VectorInterleave4, .VectorInterleave5, .VectorInterleave6, .VectorInterleave7,
			.VectorInterleave8:
			int numElements = (int)operands[0].mType.NumElements;
			int numOperands = operands.Length;
			for (int i = 0; i < numElements; i++)
			{
				for (int j = 0; j < numOperands; j++)
				{
					let elt = operands[j].GetAggregateElement(i);
					if (elt == null)
						return null;
					result[(numOperands * i) + j] = elt;
				}
			}
			return ConstantAggregate.Get(result);
		default:
			break;
		}

		for (int i = 0, int end = (int)fvTy.NumElements; i != end; i++)
		{
			// Gather a column of constants.
			for (int j = 0, int je = operands.Length; j != je; j++)
			{
				// Some intrinsics use a scalar type for certain arguments.
				if (IsVectorIntrinsicWithScalarOpAtArg(intrinsicID, j))
				{
					lane[j] = operands[j];
					continue;
				}

				let agg = operands[j].GetAggregateElement(i);
				if (agg == null)
					return null;

				lane[j] = agg;
			}

			// Use the regular scalar folding to simplify this column.
			let folded = ConstantFoldScalarCall(name, intrinsicID, ty, lane, tli, call);
			if (folded == null)
				return null;
			result[i] = folded;
		}

		return ConstantAggregate.Get(result);
	}

	static Constant ConstantFoldScalableVectorCall(StringView name, IntrinsicID intrinsicID, IRType svTy, Span<Constant> operands, DataLayout dl,
		TargetLibraryInfo tli, CallBase call)
	{
		var operands;
		switch (intrinsicID)
		{
		case .GetActiveLaneMask:
			let op0 = operands[0] as ConstantInt;
			let op1 = operands[1] as ConstantInt;
			if ((op0 != null) && (op1 != null) && op0.mValue.UGe(op1.mValue))
				return Constant.NullValue(svTy);
		case .VectorInterleave2, .VectorInterleave3, .VectorInterleave4, .VectorInterleave5, .VectorInterleave6, .VectorInterleave7,
			.VectorInterleave8:
			let splatVal = operands[0].GetSplatValue();
			if (splatVal == null)
				return null;

			if (!AllEqual(operands))
				return null;

			return ConstantAggregate.Splat(svTy.ElementCount, splatVal);
		default:
			break;
		}

		// If trivially vectorizable, try folding it via the scalar call if all
		// operands are splats.
		// TODO: ConstantFoldFixedVectorCall should probably check this too?
		if (!IsTriviallyVectorizable(intrinsicID))
			return null;

		let splatOps = scope List<Constant>();
		for (int i < operands.Length)
		{
			let op = operands[i];
			if (IsVectorIntrinsicWithScalarOpAtArg(intrinsicID, i))
			{
				splatOps.Add(op);
				continue;
			}
			let splat = op.GetSplatValue();
			if (splat == null)
				return null;
			splatOps.Add(splat);
		}
		let folded = ConstantFoldScalarCall(name, intrinsicID, svTy.ElementType, splatOps, tli, call);
		if (folded == null)
			return null;
		return ConstantAggregate.Splat(svTy.ElementCount, folded);
	}

	/// Mantissa and exponent, or nulls.
	static ConstantPair ConstantFoldScalarFrexpCall(Constant op, IRType intTy)
	{
		if (op is PoisonValue)
			return (op, PoisonValue.Get(intTy));
		let constFP = op as ConstantFP;
		if (constFP == null)
			return (null, null);
		let mantissa = constFP.mValue.Frexp(let exponent);
		// The exponent is unspecified for infinities and NaN.
		return (ConstantFP.Get(constFP.mType, mantissa), mantissa.IsFinite ? ConstantInt.GetSigned(intTy, exponent) : Constant.NullValue(intTy));
	}

	/// Handle intrinsics that return tuples, which may be tuples of vectors.
	static Constant ConstantFoldStructCall(StringView name, IntrinsicID intrinsicID, IRType stTy, Span<Constant> operands, DataLayout dl,
		TargetLibraryInfo tli, CallBase call)
	{
		switch (intrinsicID)
		{
		case .Frexp:
			let ty0 = stTy.mContained[0];
			let ty1 = stTy.mContained[1].ScalarType;

			if (let fvTy0 = ty0.AsFixedVector)
			{
				let results0 = scope List<Constant>()..AddRepeated((int)fvTy0.NumElements, default);
				let results1 = scope List<Constant>()..AddRepeated((int)fvTy0.NumElements, default);

				for (int i = 0, int end = (int)fvTy0.NumElements; i != end; i++)
				{
					let lane = operands[0].GetAggregateElement(i);
					let (mantissa, exponent) = ConstantFoldScalarFrexpCall(lane, ty1);
					results0[i] = mantissa;
					results1[i] = exponent;
					if (results0[i] == null)
						return null;
				}

				return ConstantAggregate.Get(stTy, ConstantAggregate.Get(results0), ConstantAggregate.Get(results1));
			}

			let (result0, result1) = ConstantFoldScalarFrexpCall(operands[0], ty1);
			if (result0 == null)
				return null;
			return ConstantAggregate.Get(stTy, result0, result1);
		case .Sincos:
			let ty = stTy.mContained[0];
			let tyScalar = ty.ScalarType;

			ConstantPair ConstantFoldScalarSincosCall(Constant op)
			{
				var sinResult = ConstantFoldScalarCall(name, IntrinsicID.Sin, tyScalar, scope Constant[](op), tli, call);
				var cosResult = ConstantFoldScalarCall(name, IntrinsicID.Cos, tyScalar, scope Constant[](op), tli, call);
				return (sinResult, cosResult);
			}

			if (let fvTy = ty.AsFixedVector)
			{
				let sinResults = scope List<Constant>()..AddRepeated((int)fvTy.NumElements, default);
				let cosResults = scope List<Constant>()..AddRepeated((int)fvTy.NumElements, default);

				for (int i = 0, int end = (int)fvTy.NumElements; i != end; i++)
				{
					let lane = operands[0].GetAggregateElement(i);
					let (sinResult, cosResult) = ConstantFoldScalarSincosCall(lane);
					sinResults[i] = sinResult;
					cosResults[i] = cosResult;
					if ((sinResults[i] == null) || (cosResults[i] == null))
						return null;
				}

				return ConstantAggregate.Get(stTy, ConstantAggregate.Get(sinResults), ConstantAggregate.Get(cosResults));
			}

			let (sinResult, cosResult) = ConstantFoldScalarSincosCall(operands[0]);
			if ((sinResult == null) || (cosResult == null))
				return null;
			return ConstantAggregate.Get(stTy, sinResult, cosResult);
		case .VectorDeinterleave2, .VectorDeinterleave3, .VectorDeinterleave4, .VectorDeinterleave5, .VectorDeinterleave6, .VectorDeinterleave7,
			.VectorDeinterleave8:
			int numResults = stTy.mContained.Count;
			let vec = operands[0];
			let vecTy = vec.mType;

			let resultEC = ElementCount(vecTy.ElementCount.mCount / (uint64)numResults, vecTy.IsScalableVector);

			if (let eltC = vec.GetSplatValue())
			{
				let resultVec = ConstantAggregate.Splat(resultEC, eltC);
				let results = scope List<Constant>()..AddRepeated(numResults, resultVec);
				return ConstantAggregate.Get(stTy, params (Span<Constant>)results);
			}

			if (resultEC.IsScalable)
				return null;

			int numElements = (int)resultEC.mCount;
			let results = scope List<Constant>()..AddRepeated(numResults, default);
			let elements = scope List<Constant>()..AddRepeated(numElements, default);
			for (int i = 0; i != numResults; i++)
			{
				for (int j = 0; j != numElements; j++)
				{
					let elt = vec.GetAggregateElement((j * numResults) + i);
					if (elt == null)
						return null;
					elements[j] = elt;
				}
				results[i] = ConstantAggregate.Get(elements);
			}
			return ConstantAggregate.Get(stTy, params (Span<Constant>)results);
		default:
			// TODO: Constant folding of vector intrinsics that fall through here does
			// not work (e.g. overflow intrinsics)
			return ConstantFoldScalarCall(name, intrinsicID, stTy, operands, tli, call);
		}

		return null;
	}

	// end anonymous namespace
	public static Constant ConstantFoldBinaryIntrinsic(IntrinsicID id, Constant lhs, Constant rhs, IRType ty, Instruction fmfSource)
	{
		let call = fmfSource as CallBase;
		// Ensure we check flags like StrictFP that might prevent this from getting
		// folded before generating a result.
		if ((call != null) && (!ConstantFolding.CanConstantFoldCallTo(call, call.CalledFunction)))
			return null;
		return ConstantFoldIntrinsicCall2(id, ty, scope Constant[](lhs, rhs), call);
	}

	/// ConstantFoldCall - Attempt to constant fold a call to the specified function
	/// with the specified arguments, returning null if unsuccessful.
	public static Constant ConstantFoldCall(CallBase call, IRFunction f, Span<Constant> operands, TargetLibraryInfo tli = null,
		bool allowNonDeterministic = true)
	{
		if (call.IsNoBuiltin)
			return null;
		if (!f.HasName)
			return null;

		// If this is not an intrinsic and not recognized as a library call, bail out.
		IntrinsicID iid = f.IntrinsicID;
		if (iid == .None)
		{
			if (tli == null)
				return null;
			LibFunc libF = default;
			if (!tli.GetLibFunc(f, out libF))
				return null;
		}

		// Conservatively assume that floating-point libcalls may be
		// non-deterministic.
		let ty = f.ReturnType;
		if ((!allowNonDeterministic) && ty.IsFPOrFPVector)
			return null;

		let name = f.Name;
		if (let fvTy = ty.AsFixedVector)
			return ConstantFoldFixedVectorCall(name, iid, fvTy, operands, f.DataLayout, tli, call);

		if (let svTy = ty.AsScalableVector)
			return ConstantFoldScalableVectorCall(name, iid, svTy, operands, f.DataLayout, tli, call);

		if (let stTy = ty.AsStruct)
			return ConstantFoldStructCall(name, iid, stTy, operands, f.DataLayout, tli, call);

		// TODO: If this is a library function, we already discovered that above,
		//       so we should pass the LibFunc, not the name (and it might be better
		//       still to separate intrinsic handling from libcalls).
		return ConstantFoldScalarCall(name, iid, ty, operands, tli, call);
	}

	/// Check whether the given call has no side-effects.
	/// Specifically checks for math routimes which sometimes set errno.
	public static bool IsMathLibCallNoop(CallBase call, TargetLibraryInfo tli)
	{
		// FIXME: Refactor this code; this duplicates logic in LibCallsShrinkWrap
		// (and to some extent ConstantFoldScalarCall).
		if (call.IsNoBuiltin || call.IsStrictFP)
			return false;
		let f = call.CalledFunction;
		if (f == null)
			return false;

		LibFunc func = default;
		if ((tli == null) || (!tli.GetLibFunc(f, out func)))
			return false;

		if (call.mNumArgs == 1)
		{
			if (let opC = call.GetOperand(0) as ConstantFP)
			{
				let op = opC.mValue;
				switch (func)
				{
				case .Logl, .Log, .Logf, .Log2l, .Log2, .Log2f, .Log10l, .Log10, .Log10f:
					return op.IsNaN || ((!op.IsZero) && (!op.IsNegative));
				case .Ilogb:
					return (!op.IsNaN) && (!op.IsZero) && (!op.IsInfinity);
				case .Expl, .Exp, .Expf:
					// FIXME: These boundaries are slightly conservative.
					if ((opC.mType.mKind == .Double))
						return !((op < APFloat(-745.0)) || (op > APFloat(709.0)));
					if ((opC.mType.mKind == .Float))
						return !((op < APFloat(-103.0f)) || (op > APFloat(88.0f)));
				case .Exp2l, .Exp2, .Exp2f:
					// FIXME: These boundaries are slightly conservative.
					if ((opC.mType.mKind == .Double))
						return !((op < APFloat(-1074.0)) || (op > APFloat(1023.0)));
					if ((opC.mType.mKind == .Float))
						return !((op < APFloat(-149.0f)) || (op > APFloat(127.0f)));
				case .Sinl, .Sin, .Sinf, .Cosl, .Cos, .Cosf:
					return !op.IsInfinity;
				case .Tanl, .Tan, .Tanf:
					// FIXME: Stop using the host math library.
					// FIXME: The computation isn't done in the right precision.
					let ty = opC.mType;
					if ((ty.mKind == .Double) || (ty.mKind == .Float) || (ty.mKind == .Half))
						return ConstantFoldFP(=> LibM.Tan, opC.mValue, ty) != null;
				case .Atan, .Atanf, .Atanl:
					// Per POSIX, this MAY fail if Op is denormal. We choose not failing.
					return true;
				case .Asinl, .Asin, .Asinf, .Acosl, .Acos, .Acosf:
					return !((op < -APFloat.One(op.mKind)) || (op > APFloat.One(op.mKind)));
				case .Sinh, .Cosh, .Sinhf, .Coshf, .Sinhl, .Coshl:
					// FIXME: These boundaries are slightly conservative.
					if ((opC.mType.mKind == .Double))
						return !((op < APFloat(-710.0)) || (op > APFloat(710.0)));
					if ((opC.mType.mKind == .Float))
						return !((op < APFloat(-89.0f)) || (op > APFloat(89.0f)));
				case .Sqrtl, .Sqrt, .Sqrtf:
					return op.IsNaN || op.IsZero || (!op.IsNegative);
				// FIXME: Add more functions: sqrt_finite, atanh, expm1, log1p,
				// maybe others?
				default:
					break;
				}
			}
		}

		if (call.mNumArgs == 2)
		{
			let op0C = call.GetOperand(0) as ConstantFP;
			let op1C = call.GetOperand(1) as ConstantFP;
			if ((op0C != null) && (op1C != null))
			{
				let op0 = op0C.mValue;
				let op1 = op1C.mValue;

				switch (func)
				{
				case .Powl, .Pow, .Powf:
					// FIXME: Stop using the host math library.
					// FIXME: The computation isn't done in the right precision.
					let ty = op0C.mType;
					if ((ty.mKind == .Double) || (ty.mKind == .Float) || (ty.mKind == .Half))
					{
						if (ty == op1C.mType)
							return ConstantFoldBinaryFP(=> LibM.Pow, op0, op1, ty) != null;
					}
				case .Fmodl, .Fmod, .Fmodf, .Remainderl, .Remainder, .Remainderf:
					return op0.IsNaN || op1.IsNaN || ((!op0.IsInfinity) && (!op1.IsZero));
				case .Atan2, .Atan2f, .Atan2l:
					// Although IEEE-754 says atan2(+/-0.0, +/-0.0) are well-defined, and
					// GLIBC and MSVC do not appear to raise an error on those, we
					// cannot rely on that behavior. POSIX and C11 say that a domain error
					// may occur, so allow for that possibility.
					return (!op0.IsZero) || (!op1.IsZero);
				default:
					break;
				}
			}
		}

		return false;
	}

	/// Try to cast C to InvC losslessly, satisfying CastOp(InvC) equals C, or
	/// CastOp(InvC) is a refined value of undefined C. Will try best to
	/// preserve the flags.
	public static Constant GetLosslessInvCast(Constant c, IRType invCastTo, Opcode castOp, DataLayout dl, PreservedCastFlags* flags = null)
	{
		switch (castOp)
		{
		case .BitCast:
			// Bitcast is always lossless.
			return ConstantFolding.ConstantFoldCastOperand(.BitCast, c, invCastTo, dl);
		case .Trunc:
			let zExtC = ConstantFolding.ConstantFoldCastOperand(.ZExt, c, invCastTo, dl);
			if (flags != null)
			{
				// Truncation back on ZExt value is always NUW.
				flags.mNUW = true;
				// Test positivity of C.
				let sExtC = ConstantFolding.ConstantFoldCastOperand(.SExt, c, invCastTo, dl);
				flags.mNSW = zExtC == sExtC;
			}
			return zExtC;
		case .SExt, .ZExt:
			let invC = ConstantExpr.Trunc(c, invCastTo);
			let castInvC = ConstantFolding.ConstantFoldCastOperand(castOp, invC, c.mType, dl);
			// Must satisfy CastOp(InvC) == C.
			if ((castInvC == null) || (castInvC != c))
				return null;
			if ((flags != null) && (castOp == .ZExt))
			{
				let sExtInvC = ConstantFolding.ConstantFoldCastOperand(.SExt, invC, c.mType, dl);
				// Test positivity of InvC.
				flags.mNNeg = castInvC == sExtInvC;
			}
			return invC;
		default:
			return null;
		}
	}

	public static Constant GetLosslessUnsignedTrunc(Constant c, IRType destTy, DataLayout dl, PreservedCastFlags* flags = null)
	{
		return ConstantFolding.GetLosslessInvCast(c, destTy, Opcode.ZExt, dl, flags);
	}

	public static Constant GetLosslessSignedTrunc(Constant c, IRType destTy, DataLayout dl, PreservedCastFlags* flags = null)
	{
		return ConstantFolding.GetLosslessInvCast(c, destTy, Opcode.SExt, dl, flags);
	}

}
