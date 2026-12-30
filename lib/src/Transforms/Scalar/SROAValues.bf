// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the value conversion and promotion checks in llvm/lib/Transforms/Scalar/SROA.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Scalar;

/// Converts between types of the same size, and takes parts out of integers and vectors or puts them in.
static class SROAValues
{
	public static uint64 CommonAlignment(uint64 align, uint64 offset)
	{
		let bits = align | offset;
		return bits & (0 - bits);
	}

	/// The type with the size of sizeType and the elements of element, or null when they do not fit.
	static IRType GetWithSizeAndScalar(IRType sizeType, IRType element)
	{
		let scalar = element.ScalarType;
		if (sizeType.ScalarType == scalar)
			return sizeType;
		let bits = sizeType.NumElements * (uint64)sizeType.ScalarType.PrimitiveSizeInBits;
		let elementBits = (uint64)scalar.PrimitiveSizeInBits;
		if ((elementBits == 0) || (bits % elementBits != 0))
			return null;
		return sizeType.mContext.GetVector(scalar, bits / elementBits, sizeType.IsScalableVector);
	}

	/// Whether Convert can turn a value of one type into the other.
	public static bool CanConvert(DataLayout layout, IRType from, IRType to, uint64 vscale = 0)
	{
		if (from == to)
			return true;
		if (from.IsInteger && to.IsInteger)
			return false;
		var fromSize = layout.SizeInBits(from), toSize = layout.SizeInBits(to);
		var fromScalable = from.IsScalable, toScalable = to.IsScalable;
		if (from.IsVector && to.IsVector && (fromScalable != toScalable))
		{
			if (vscale == 0)
				return false;
			let fromInt = from.IsPtrOrPtrVector ? layout.GetIntPtrType(from) : from;
			let toInt = to.IsPtrOrPtrVector ? layout.GetIntPtrType(to) : to;
			if ((toScalable ? GetWithSizeAndScalar(toInt, fromInt) : GetWithSizeAndScalar(fromInt, toInt)) == null)
				return false;
			if (toScalable)
				toSize *= vscale;
			else
				fromSize *= vscale;
			fromScalable = toScalable = false;
		}
		if ((fromSize != toSize) || (fromScalable != toScalable) || !from.IsSingleValue || !to.IsSingleValue)
			return false;

		let a = from.ScalarType, b = to.ScalarType;
		if (a.IsPointer && b.IsPointer)
		{
			let spaceA = a.AddressSpace, spaceB = b.AddressSpace;
			return (spaceA == spaceB) || (!layout.IsNonIntegral(spaceA) && !layout.IsNonIntegral(spaceB)
				&& (layout.PointerBits(spaceA) == layout.PointerBits(spaceB)));
		}
		if (a.IsPointer)
			return !layout.IsNonIntegral(a.AddressSpace) && b.IsInteger;
		if (b.IsPointer)
			return a.IsInteger && !layout.IsNonIntegral(b.AddressSpace);
		return !a.IsTargetExt && !b.IsTargetExt;
	}

	static Value BitCastLike(FoldingBuilder builder, Value value, IRType type)
	{
		let from = value.mType;
		if (from == type)
			return value;
		if (from.IsVector && type.IsVector && (from.IsScalableVector != type.IsScalableVector))
		{
			let zero = builder.GetInt64(0);
			if (type.IsScalableVector)
			{
				let same = GetWithSizeAndScalar(type, from);
				let inserted = builder.CallIntrinsic("llvm.vector.insert", scope IRType[](same, from),
					scope Value[](builder.mContext.GetPoison(same), value, zero));
				return builder.Cast(.BitCast, inserted, type);
			}
			let source = builder.Cast(.BitCast, value, GetWithSizeAndScalar(from, type));
			return builder.CallIntrinsic("llvm.vector.extract", scope IRType[](type, source.mType), scope Value[](source, zero));
		}
		return builder.Cast(.BitCast, value, type);
	}

	public static Value Convert(DataLayout layout, FoldingBuilder builder, Value value, IRType type)
	{
		let from = value.mType;
		if (from == type)
			return value;
		if (from.IsIntOrIntVector && type.IsPtrOrPtrVector)
			return builder.Cast(.IntToPtr, BitCastLike(builder, value, layout.GetIntPtrType(type)), type);
		if (from.IsPtrOrPtrVector && type.IsIntOrIntVector)
			return BitCastLike(builder, builder.Cast(.PtrToInt, value, layout.GetIntPtrType(from)), type);
		if (from.IsPtrOrPtrVector && type.IsPtrOrPtrVector && (from.AddressSpace != type.AddressSpace))
		{
			let number = builder.Cast(.PtrToInt, value, layout.GetIntPtrType(from));
			return builder.Cast(.IntToPtr, BitCastLike(builder, number, layout.GetIntPtrType(type)), type);
		}
		return BitCastLike(builder, value, type);
	}

	// Vector promotion

	static bool IsVectorViable(Partition partition, Slice slice, IRType type, uint64 elementSize, DataLayout layout, uint64 vscale)
	{
		let begin = Math.Max(slice.mBegin, partition.mBegin) - partition.mBegin;
		let end = Math.Min(slice.mEnd, partition.mEnd) - partition.mBegin;
		if ((begin % elementSize != 0) || (end % elementSize != 0) || (begin / elementSize >= type.NumElements) || (end / elementSize > type.NumElements))
			return false;
		let count = (end - begin) / elementSize;
		let context = type.mContext;
		let sliceType = (count == 1) ? type.ElementType : context.GetVector(type.ElementType, count);
		let user = slice.User;
		if (let call = user as CallBase)
		{
			if (call.IsMemSet || call.IsMemTransfer)
				return !call.IsVolatileMemIntrinsic && slice.mSplittable;
			return call.IsLifetimeMarker || call.IsDroppable;
		}
		if (((user.mOpcode != .Load) && (user.mOpcode != .Store)) || user.IsVolatile)
			return false;
		var accessType = ((MemoryInst)user).AccessType;
		if (accessType.IsStruct)
			return false;
		// Only integers are split.
		if ((partition.mBegin > slice.mBegin) || (partition.mEnd < slice.mEnd))
			accessType = context.GetInt((int)(count * elementSize * 8));
		return (user.mOpcode == .Load) ? CanConvert(layout, sliceType, accessType, vscale) : CanConvert(layout, accessType, sliceType, vscale);
	}

	/// The vector types that accesses suggest.
	class Candidates
	{
		public List<IRType> mTypes = new .() ~ delete _;
		public IRType mCommonElement;
		public bool mHaveCommonElement = true;
		public IRType mPointerVector;
		public bool mHaveCommonPointerVector = true;

		public void Check(IRType type, DataLayout layout)
		{
			if (type.mKind != .FixedVector)
				return;
			if (!mTypes.IsEmpty && (layout.SizeInBits(type) != layout.SizeInBits(mTypes[0])))
			{
				mTypes.Clear();
				return;
			}
			mTypes.Add(type);
			let element = type.ElementType;
			if (mCommonElement == null)
				mCommonElement = element;
			else if (mCommonElement != element)
				mHaveCommonElement = false;
			if (element.IsPointer)
			{
				if (mPointerVector == null)
					mPointerVector = type;
				else if (mPointerVector != type)
					mHaveCommonPointerVector = false;
			}
		}

		/// Adds vectors of the size seen so far with the given element types, and returns a type that suits every slice.
		public IRType Find(SetVector<IRType> elements, List<IRType> sizes, Partition partition, DataLayout layout, uint64 vscale)
		{
			for (let element in elements)
			{
				if (!element.IsInteger && !element.IsFloatingPoint && !element.IsPointer && !element.CanBeVectorElement)
					continue;
				let size = layout.SizeInBits(element);
				for (let type in sizes)
				{
					let vectorSize = layout.SizeInBits(type);
					if ((size != vectorSize) && (size != layout.SizeInBits(type.ElementType)) && (vectorSize % size == 0))
						Check(element.mContext.GetVector(element, vectorSize / size), layout);
				}
			}

			if (mTypes.IsEmpty || ((mPointerVector != null) && !mHaveCommonPointerVector))
				return null;
			if (mHaveCommonElement)
				mTypes.Count = 1;
			else if (mPointerVector != null)
			{
				mTypes.Clear();
				mTypes.Add(mPointerVector);
			}
			else
			{
				for (var type in ref mTypes)
				{
					if (!type.ElementType.IsInteger)
						type = type.WithScalarType(type.mContext.GetInt(type.ElementType.PrimitiveSizeInBits));
				}
				mTypes.Sort(scope (a, b) => a.NumElements <=> b.NumElements);
				int count = 0;
				for (int i < mTypes.Count)
				{
					if ((count == 0) || (mTypes[count - 1].NumElements != mTypes[i].NumElements))
						mTypes[count++] = mTypes[i];
				}
				mTypes.Count = count;
			}

			for (let type in mTypes)
			{
				if ((type.NumElements <= uint16.MaxValue) && SuitsAll(partition, type, layout, vscale))
					return type;
			}
			return null;
		}

		static bool SuitsAll(Partition partition, IRType type, DataLayout layout, uint64 vscale)
		{
			let elementBits = layout.SizeInBits(type.ElementType);
			if (elementBits % 8 != 0)
				return false;
			for (let slice in partition.Slices)
			{
				if (!IsVectorViable(partition, slice, type, elementBits / 8, layout, vscale))
					return false;
			}
			for (let slice in partition.mTails)
			{
				if (!IsVectorViable(partition, slice, type, elementBits / 8, layout, vscale))
					return false;
			}
			return true;
		}
	}

	/// The vector type that lets all accesses to the partition become operations on its elements, or null.
	public static IRType GetViableVector(Partition partition, DataLayout layout, uint64 vscale)
	{
		let candidates = scope Candidates();
		let types = scope SetVector<IRType>();
		let deferred = scope SetVector<IRType>();
		for (let slice in partition.Slices)
		{
			let access = slice.User as MemoryInst;
			if ((access == null) || ((access.mOpcode != .Load) && (access.mOpcode != .Store)))
				continue;
			let type = access.AccessType;
			let whole = (slice.mBegin == partition.mBegin) && (slice.mEnd == partition.mEnd);
			// Pointers are a last resort, since integers do not convert to them everywhere.
			if (type.ScalarType.IsPointer && !whole)
			{
				deferred.Add(type);
				continue;
			}
			types.Add(type);
			if (whole)
				candidates.Check(type, layout);
		}
		let sizes = scope List<IRType>(candidates.mTypes.GetEnumerator());
		let result = candidates.Find(types, sizes, partition, layout, vscale);
		if (result != null)
			return result;
		candidates.mTypes.Clear();
		return candidates.Find(deferred, sizes, partition, layout, vscale);
	}

	// Integer widening

	static bool IsIntegerViable(Slice slice, uint64 partitionBegin, IRType allocaType, DataLayout layout, ref bool wholeAccess)
	{
		let size = layout.StoreSize(allocaType);
		let begin = slice.mBegin &- partitionBegin, end = slice.mEnd - partitionBegin;
		let user = slice.User;
		let call = user as CallBase;
		if ((call != null) && (call.IsLifetimeMarker || call.IsDroppable))
			return true;
		if (end > size)
			return false;
		if (call != null)
			return (call.IsMemSet || call.IsMemTransfer) && !call.IsVolatileMemIntrinsic && (call.GetOperand(2) is Constant) && slice.mSplittable;
		if (((user.mOpcode != .Load) && (user.mOpcode != .Store)) || user.IsVolatile)
			return false;
		let type = ((MemoryInst)user).AccessType;
		if (type.IsScalable || (layout.StoreSize(type) > size) || (slice.mBegin < partitionBegin))
			return false;
		let whole = (begin == 0) && (end == size);
		if (!type.IsVector && whole)
			wholeAccess = true;
		if (type.IsInteger)
			return (uint64)type.BitWidth >= layout.StoreSize(type) * 8;
		return whole && ((user.mOpcode == .Load) ? CanConvert(layout, allocaType, type) : CanConvert(layout, type, allocaType));
	}

	/// All accesses can become shifts and masks of one integer, and at least one covers all of it.
	public static bool IsIntegerWideningViable(Partition partition, IRType allocaType, DataLayout layout)
	{
		let bits = layout.SizeInBits(allocaType);
		if ((bits > (uint64)Context.cMaxIntWidth) || (bits != layout.StoreSize(allocaType) * 8) || (bits == 0))
			return false;
		let intType = allocaType.mContext.GetInt((int)bits);
		if (!CanConvert(layout, allocaType, intType) || !CanConvert(layout, intType, allocaType))
			return false;
		bool wholeAccess = partition.IsEmpty && layout.IsLegalInteger((int)bits);
		for (let slice in partition.Slices)
		{
			if (!IsIntegerViable(slice, partition.mBegin, allocaType, layout, ref wholeAccess))
				return false;
		}
		for (let slice in partition.mTails)
		{
			if (!IsIntegerViable(slice, partition.mBegin, allocaType, layout, ref wholeAccess))
				return false;
		}
		return wholeAccess;
	}

	// Parts of integers and vectors

	static uint64 GetShift(DataLayout layout, IRType whole, IRType part, uint64 offset) =>
		8 * (layout.mBigEndian ? layout.StoreSize(whole) - layout.StoreSize(part) - offset : offset);

	public static Value ExtractInteger(DataLayout layout, FoldingBuilder builder, Value value, IRType type, uint64 offset, StringView name)
	{
		var result = value;
		let shift = GetShift(layout, value.mType, type, offset);
		if (shift != 0)
			result = builder.Binary(.LShr, result, shift, scope:: $"{name}.shift");
		return builder.Cast(.Trunc, result, type, scope $"{name}.trunc");
	}

	public static Value InsertInteger(DataLayout layout, FoldingBuilder builder, Value old, Value value, uint64 offset, StringView name)
	{
		let whole = old.mType, part = value.mType;
		let shift = GetShift(layout, whole, part, offset);
		var result = builder.Cast(.ZExt, value, whole, scope $"{name}.ext");
		if (shift != 0)
			result = builder.Binary(.Shl, result, shift, scope:: $"{name}.shift");
		if ((shift != 0) || (part != whole))
		{
			let mask = ~((~APInt(part.BitWidth, 0)).ZExt(whole.BitWidth).Shl((int)shift));
			let masked = builder.Binary(.And, old, builder.mContext.GetInt(whole, mask), scope:: $"{name}.mask");
			result = builder.Binary(.Or, masked, result, scope:: $"{name}.insert");
		}
		return result;
	}

	public static Value ExtractVector(FoldingBuilder builder, Value value, uint64 begin, uint64 end, StringView name)
	{
		let count = end - begin;
		if (count == value.mType.NumElements)
			return value;
		let fullName = scope $"{name}.extract";
		if (count == 1)
			return builder.ExtractElement(value, builder.GetInt32(begin), fullName);
		let mask = scope int32[(int)count];
		for (int i < mask.Count)
			mask[i] = (.)((int)begin + i);
		return builder.Shuffle(value, null, mask, fullName);
	}

	public static Value InsertVector(FoldingBuilder builder, Value old, Value value, uint64 begin, StringView name)
	{
		let type = old.mType;
		if (!value.mType.IsVector)
			return builder.InsertElement(old, value, builder.GetInt32(begin), scope $"{name}.insert");
		let count = value.mType.NumElements;
		if (count == type.NumElements)
			return value;
		let mask = scope int32[(int)type.NumElements];
		let select = scope List<Constant>();
		for (int i < mask.Count)
		{
			let inside = (i >= (int)begin) && (i < (int)(begin + count));
			mask[i] = inside ? (.)(i - (int)begin) : ShuffleVectorInst.cPoison;
			select.Add(builder.mContext.GetBool(inside));
		}
		let expanded = builder.Shuffle(value, null, mask, scope $"{name}.expand");
		let condition = builder.mContext.GetAggregate(builder.mContext.GetVector(builder.mContext.Int1Type, type.NumElements), select);
		return builder.SelectWithUnknownProfile(condition, expanded, old, "sroa", scope $"{name}blend");
	}

	/// Puts two vectors behind each other, with elements of the given type.
	public static Value MergeVectors(Value first, Value second, DataLayout layout, IRType element, FoldingBuilder builder)
	{
		Value ToElements(Value value)
		{
			let type = value.mType;
			if (type.ElementType == element)
				return value;
			let bits = type.NumElements * layout.SizeInBits(type.ElementType);
			return builder.Cast(.BitCast, value, element.mContext.GetVector(element, bits / layout.SizeInBits(element)));
		}
		var a = ToElements(first), b = ToElements(second);
		let countA = (int)a.mType.NumElements, countB = (int)b.mType.NumElements;
		let large = Math.Max(countA, countB);
		if (countA != countB)
		{
			// Shuffles want operands of one type.
			let extend = scope:: int32[large];
			for (int i < large)
				extend[i] = (i < Math.Min(countA, countB)) ? (.)i : ShuffleVectorInst.cPoison;
			if (countA < countB)
				a = builder.Shuffle(a, null, extend);
			else
				b = builder.Shuffle(b, null, extend);
		}
		let mask = scope int32[countA + countB];
		for (int i < mask.Count)
			mask[i] = (i < countA) ? (.)i : (.)(large + i - countA);
		return builder.Shuffle(a, b, mask);
	}
}
