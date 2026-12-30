// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAG.cpp (memcpy, memmove, memset and other functions of the C library)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension MachinePointerInfo
{
	/// Whether size bytes can be read without a fault.
	public bool IsDereferenceable(uint64 size, DataLayout layout)
	{
		if (mValue == null)
			return false;
		return Loads.IsDereferenceableAndAligned(mValue, 1, APInt(layout.PointerBits(), (uint64)mOffset + size), layout, mValue as Instruction);
	}
}

extension MachineFunction
{
	/// Whether the prologue will align the stack more than callers do.
	public bool HasStackRealignment
	{
		get
		{
			if (!mIsStackRealignable)
				return false;
			if (mSource.HasFnAttribute(.StackAlignment) || mSource.HasFnAttribute("stackrealign"))
				return true;
			let stackAlign = mSource.mModule.mDataLayout.mStackAlign;
			for (let object in mFrameObjects)
			{
				if (object.mAlign > stackAlign)
					return true;
			}
			return false;
		}
	}
}

extension SelectionDAG
{
	/// The byte value as each byte of a type.
	SDValue GetMemsetValue(SDValue source, EVT type, SDLoc loc)
	{
		let bits = type.ScalarBits;
		if (let constant = source.mNode as ConstantSDNode)
		{
			let splat = APInt.Splat(bits, constant.APIntValue);
			if (type.IsInteger)
			{
				let isOpaque = (type.Bits > 64) || !mTLI.IsLegalStoreImmediate(constant.SExtValue);
				return GetConstant(splat, loc, type, false, isOpaque);
			}
			return GetConstantFP(APFloat(type.FloatKind, splat), loc, type);
		}

		var value = source;
		let intVT = type.Scalar.IsInteger ? type.Scalar : EVT.Integer(bits);
		value = GetNode(ISD.ZERO_EXTEND, loc, intVT, value);
		if (bits > 8)
			value = GetNode(ISD.MUL, loc, intVT, value, GetConstant(APInt.Splat(bits, APInt(8, 1)), loc, intVT));
		if ((type != value.Type) && !type.IsInteger)
			value = GetBitcast(type.Scalar, value);
		if (type != value.Type)
			value = GetSplatBuildVector(type, loc, value);
		return value;
	}

	/// The bytes of a constant string, or nothing if a load is better.
	SDValue GetMemsetStringVal(EVT type, SDLoc loc, ConstantDataArraySlice slice)
	{
		if (slice.mArray == null)
		{
			if (type.IsInteger)
				return GetConstant(0, loc, type);
			return GetNode(ISD.BITCAST, loc, type, GetConstant(0, loc, type.ChangeTypeToInteger()));
		}
		Runtime.Assert(!type.IsVector, "strings are not copied as vectors");
		let bytes = type.Bits / 8;
		var value = APInt(type.Bits, 0);
		for (int i < (int)Math.Min((uint64)bytes, slice.mLength))
			value |= APInt(type.Bits, slice[i] & 0xFF).Shl((mDataLayout.mBigEndian ? bytes - i - 1 : i) * 8);
		return mTLI.ShouldConvertConstantLoadToIntImm(value, type.GetType(mContext)) ? GetConstant(value, loc, type) : default;
	}

	static bool IsMemSrcFromConstant(SDValue source, ref ConstantDataArraySlice slice)
	{
		var global = source.mNode as GlobalAddressSDNode;
		uint64 delta = 0;
		if (source.Opcode != ISD.GlobalAddress)
		{
			if (!source.IsAnyAdd || (source[0].Opcode != ISD.GlobalAddress) || (source[1].Opcode != ISD.Constant))
				return false;
			global = (GlobalAddressSDNode)source[0].mNode;
			delta = source.GetConstantOperand(1);
		}
		return ValueTracking.GetConstantDataArrayInfo(global.mGlobal, ref slice, 8, delta + (uint64)global.mOffset);
	}

	/// Aligns an object in the frame for accesses of a type and returns the new alignment of it.
	uint64 RaiseObjectAlign(FrameIndexSDNode frameIndex, EVT type, uint64 alignment)
	{
		var wanted = mDataLayout.ABIAlign(type.GetType(mContext));
		// Do not realign the stack only for this.
		if (!mMF.HasStackRealignment && (mDataLayout.mStackAlign != 0))
			wanted = Math.Min(wanted, mDataLayout.mStackAlign);
		if (wanted <= alignment)
			return alignment;
		if (mMF.GetObjectAlign(frameIndex.mIndex) < wanted)
			mMF.SetObjectAlign(frameIndex.mIndex, wanted);
		return wanted;
	}

	FrameIndexSDNode AsMovableObject(SDValue pointer)
	{
		let frameIndex = pointer.mNode as FrameIndexSDNode;
		return ((frameIndex != null) && !mMF.IsFixedObject(frameIndex.mIndex)) ? frameIndex : null;
	}

	void ChainLoadsAndStoresForMemcpy(SDLoc loc, List<SDValue> chains, int from, int to, List<SDValue> loadChains, List<SDValue> stores)
	{
		for (int i = from; i < to; i++)
			chains.Add(loadChains[i]);
		let token = GetNode(ISD.TokenFactor, loc, MVT.Other, Span<SDValue>(loadChains.Ptr + from, to - from));
		for (int i = from; i < to; i++)
		{
			let store = (StoreSDNode)stores[i].mNode;
			chains.Add(GetTruncStore(token, loc, store.Val, store.BasePtr, store.mMemoryVT, store.mMMO));
		}
	}

	/// Copies with loads and stores, or returns nothing if there would be too many.
	SDValue GetMemcpyLoadsAndStores(SDLoc loc, SDValue chain, SDValue dest, SDValue source, uint64 totalSize, uint64 givenAlign, bool isVolatile, bool alwaysInline,
		MachinePointerInfo destInfo, MachinePointerInfo sourceInfo, AAMDNodes aaInfo, AAResults aa)
	{
		// The bytes may be anything.
		if (source.IsUndef)
			return chain;
		var alignment = givenAlign;
		let object = AsMovableObject(dest);
		let sourceAlign = Math.Max(InferPtrAlign(source), alignment);
		ConstantDataArraySlice slice = default;
		let isFromConstant = !isVolatile && IsMemSrcFromConstant(source, ref slice);
		let isZero = isFromConstant && (slice.mArray == null);
		let limit = alwaysInline ? int.MaxValue : mTLI.GetMaxStoresPerMemcpy(ShouldOptForSize);
		let op = isZero ? MemOp.Set(totalSize, object != null, alignment, true, isVolatile) :
			MemOp.Copy(totalSize, object != null, alignment, sourceAlign, isVolatile, isFromConstant);
		let types = scope List<EVT>();
		if (!mTLI.FindOptimalMemOpLowering(types, limit, op, destInfo.mAddressSpace, sourceInfo.mAddressSpace, Source.mAttributes))
			return default;
		if (object != null)
			alignment = RaiseObjectAlign(object, types[0], alignment);

		// The parts are not of the type that the metadata describes.
		var partInfo = aaInfo;
		partInfo.mTBAA = partInfo.mTBAAStruct = null;
		let isConstant = (aa != null) && (sourceInfo.mValue != null) && aa.PointsToConstantMemory(.(sourceInfo.mValue, .Precise(totalSize), aaInfo));
		let flags = isVolatile ? MachineMemOperand.Flags.Volatile : MachineMemOperand.Flags.None;
		let loadChains = scope List<SDValue>(), stores = scope List<SDValue>(), chains = scope List<SDValue>();
		uint64 sourceOffset = 0, destOffset = 0, size = totalSize;
		for (let type in types)
		{
			let bytes = (uint64)type.Bits / 8;
			if (bytes > size)
			{
				// The last access overlaps the one before.
				sourceOffset -= bytes - size;
				destOffset -= bytes - size;
			}
			SDValue store = default;
			if (isFromConstant && (isZero || (type.IsInteger && !type.IsVector)))
			{
				// Bytes beyond the end of the string are zero.
				ConstantDataArraySlice part = default;
				part.mLength = bytes;
				if (sourceOffset < slice.mLength)
				{
					part = slice;
					part.Move(sourceOffset);
				}
				let value = GetMemsetStringVal(type, loc, part);
				if (value.IsValid)
				{
					store = GetStore(chain, loc, value, GetObjectPtrOffset(loc, dest, destOffset), destInfo.WithOffset((.)destOffset), alignment, flags, partInfo);
					chains.Add(store);
				}
			}
			if (store.IsNull)
			{
				// Types that are not legal are extended by the load and truncated by the store.
				let registerVT = mTLI.GetTypeToTransformTo(type);
				var loadFlags = flags;
				if (sourceInfo.WithOffset((.)sourceOffset).IsDereferenceable(bytes, mDataLayout))
					loadFlags |= .Dereferenceable;
				if (isConstant)
					loadFlags |= .Invariant;
				let load = GetExtLoad(.ExtLoad, loc, registerVT, chain, GetObjectPtrOffset(loc, source, sourceOffset), sourceInfo.WithOffset((.)sourceOffset), type,
					MathExtras.CommonAlignment(sourceAlign, sourceOffset), loadFlags, partInfo);
				loadChains.Add(load.GetValue(1));
				stores.Add(GetTruncStore(chain, loc, load, GetObjectPtrOffset(loc, dest, destOffset), destInfo.WithOffset((.)destOffset), type, alignment, flags, partInfo));
			}
			sourceOffset += bytes;
			destOffset += bytes;
			size &-= bytes;
		}

		let glueLimit = mTLI.MaxGluedStoresPerMemcpy;
		let count = stores.Count;
		if (count != 0)
		{
			if (glueLimit <= 1)
			{
				for (int i < count)
				{
					chains.Add(loadChains[i]);
					chains.Add(stores[i]);
				}
			}
			else if (count <= glueLimit)
				ChainLoadsAndStoresForMemcpy(loc, chains, 0, count, loadChains, stores);
			else
			{
				var end = count;
				for (; end >= glueLimit; end -= glueLimit)
					ChainLoadsAndStoresForMemcpy(loc, chains, end - glueLimit, end, loadChains, stores);
				if (end != 0)
					ChainLoadsAndStoresForMemcpy(loc, chains, 0, end, loadChains, stores);
			}
		}
		return GetNode(ISD.TokenFactor, loc, MVT.Other, (Span<SDValue>)chains);
	}

	/// The same for memory that overlaps: all loads come before the stores.
	SDValue GetMemmoveLoadsAndStores(SDLoc loc, SDValue chain, SDValue dest, SDValue source, uint64 size, uint64 givenAlign, bool isVolatile, bool alwaysInline,
		MachinePointerInfo destInfo, MachinePointerInfo sourceInfo, AAMDNodes aaInfo)
	{
		if (source.IsUndef)
			return chain;
		var alignment = givenAlign;
		let object = AsMovableObject(dest);
		let sourceAlign = Math.Max(InferPtrAlign(source), alignment);
		let limit = alwaysInline ? int.MaxValue : mTLI.GetMaxStoresPerMemmove(ShouldOptForSize);
		let types = scope List<EVT>();
		// Accesses that overlap are not possible here.
		if (!mTLI.FindOptimalMemOpLowering(types, limit, .Copy(size, object != null, alignment, sourceAlign, true), destInfo.mAddressSpace, sourceInfo.mAddressSpace,
			Source.mAttributes))
			return default;
		if (object != null)
			alignment = RaiseObjectAlign(object, types[0], alignment);

		var partInfo = aaInfo;
		partInfo.mTBAA = partInfo.mTBAAStruct = null;
		let flags = isVolatile ? MachineMemOperand.Flags.Volatile : MachineMemOperand.Flags.None;
		let values = scope List<SDValue>(), chains = scope List<SDValue>();
		uint64 offset = 0;
		for (let type in types)
		{
			let bytes = (uint64)type.Bits / 8;
			var loadFlags = flags;
			if (sourceInfo.WithOffset((.)offset).IsDereferenceable(bytes, mDataLayout))
				loadFlags |= .Dereferenceable;
			let load = GetLoad(type, loc, chain, GetObjectPtrOffset(loc, source, offset), sourceInfo.WithOffset((.)offset), sourceAlign, loadFlags, partInfo);
			values.Add(load);
			chains.Add(load.GetValue(1));
			offset += bytes;
		}
		let loaded = GetNode(ISD.TokenFactor, loc, MVT.Other, (Span<SDValue>)chains);
		chains.Clear();
		offset = 0;
		for (int i < types.Count)
		{
			chains.Add(GetStore(loaded, loc, values[i], GetObjectPtrOffset(loc, dest, offset), destInfo.WithOffset((.)offset), alignment, flags, partInfo));
			offset += (uint64)types[i].Bits / 8;
		}
		return GetNode(ISD.TokenFactor, loc, MVT.Other, (Span<SDValue>)chains);
	}

	/// Fills memory with stores, or returns nothing if there would be too many.
	SDValue GetMemsetStores(SDLoc loc, SDValue chain, SDValue dest, SDValue source, uint64 totalSize, uint64 givenAlign, bool isVolatile, bool alwaysInline,
		MachinePointerInfo destInfo, AAMDNodes aaInfo)
	{
		if (source.IsUndef)
			return chain;
		var alignment = givenAlign;
		let object = AsMovableObject(dest);
		let limit = alwaysInline ? int.MaxValue : mTLI.GetMaxStoresPerMemset(ShouldOptForSize);
		let types = scope List<EVT>();
		if (!mTLI.FindOptimalMemOpLowering(types, limit, .Set(totalSize, object != null, alignment, IsNullConstant(source), isVolatile), destInfo.mAddressSpace, -1,
			Source.mAttributes))
			return default;
		if (object != null)
			alignment = RaiseObjectAlign(object, types[0], alignment);

		var largest = types[0];
		for (let type in types)
		{
			if (type.BitsGT(largest))
				largest = type;
		}
		let fill = GetMemsetValue(source, largest, loc);
		var partInfo = aaInfo;
		partInfo.mTBAA = partInfo.mTBAAStruct = null;
		let chains = scope List<SDValue>();
		uint64 offset = 0, size = totalSize;
		for (let type in types)
		{
			let bytes = (uint64)type.Bits / 8;
			if (bytes > size)
				offset -= bytes - size;
			var value = fill;
			if (type.BitsLT(largest))
			{
				// Take a part of the largest value if that is free.
				let partsVT = EVT.Vector(type.Scalar, largest.Bits / type.Bits);
				int index = 0;
				if (!largest.IsVector && !type.IsVector && mTLI.IsTruncateFree(largest, type))
					value = GetNode(ISD.TRUNCATE, loc, type, fill);
				else if (largest.IsVector && !type.IsVector && mTLI.ShallExtractConstSplatVectorElementToStore(largest.GetType(mContext), type.Bits, out index) &&
					mTLI.IsTypeLegal(partsVT) && (largest.Bits == partsVT.Bits))
					value = GetExtractVectorElt(loc, type, GetNode(ISD.BITCAST, loc, partsVT, fill), index);
				else
					value = GetMemsetValue(source, type, loc);
			}
			chains.Add(GetStore(chain, loc, value, GetObjectPtrOffset(loc, dest, offset), destInfo.WithOffset((.)offset), alignment, isVolatile ? .Volatile : .None, partInfo));
			offset += bytes;
			size &-= bytes;
		}
		return GetNode(ISD.TokenFactor, loc, MVT.Other, (Span<SDValue>)chains);
	}

	void CheckAddressSpaceForLibcall(int addressSpace)
	{
		if ((addressSpace != 0) && !mTLI.mTM.IsNoopAddrSpaceCast(addressSpace, 0))
			CodeGenError.Fatal(scope $"cannot lower memory intrinsic in address space {addressSpace}");
	}

	bool IsInTailCallPosition(CallBase call, bool allowReturnsFirstArg)
	{
		if ((call == null) || !call.IsTailCall)
			return false;
		return CodeGenAnalysis.IsInTailCallPosition(call, mTLI, allowReturnsFirstArg && CodeGenAnalysis.FuncReturnsFirstArgOfCall(call));
	}

	ArgListEntry PointerArg(SDValue value) => .(value, mContext.GetPointer(0));
	ArgListEntry SizeArg(SDValue value) => .(value, mContext.GetInt(mDataLayout.PointerBits()));

	/// Copies memory and returns the chain. overrideTailCall decides about a tail call instead of the position of call.
	public SDValue GetMemcpy(SDValue chain, SDLoc loc, SDValue dest, SDValue source, SDValue size, uint64 alignment, bool isVolatile, bool alwaysInline, CallBase call,
		bool? overrideTailCall, MachinePointerInfo destInfo, MachinePointerInfo sourceInfo, AAMDNodes aaInfo = default, AAResults aa = null)
	{
		let constantSize = size.mNode as ConstantSDNode;
		if (constantSize != null)
		{
			if (constantSize.IsZero)
				return chain;
			let result = GetMemcpyLoadsAndStores(loc, chain, dest, source, constantSize.ZExtValue, alignment, isVolatile, false, destInfo, sourceInfo, aaInfo, aa);
			if (result.IsValid)
				return result;
		}
		let targetResult = mTSI.EmitTargetCodeForMemcpy(this, loc, chain, dest, source, size, alignment, isVolatile, alwaysInline, destInfo, sourceInfo);
		if (targetResult.IsValid)
			return targetResult;
		if (alwaysInline)
		{
			if (constantSize == null)
				CodeGenError.Fatal("memcpy.inline with a length that is not a constant");
			return GetMemcpyLoadsAndStores(loc, chain, dest, source, constantSize.ZExtValue, alignment, isVolatile, true, destInfo, sourceInfo, aaInfo, aa);
		}

		CheckAddressSpaceForLibcall(destInfo.mAddressSpace);
		CheckAddressSpaceForLibcall(sourceInfo.mAddressSpace);
		let info = scope CallLoweringInfo(this);
		info.mLoc = loc;
		info.mChain = chain;
		info.mArgs.Add(PointerArg(dest));
		info.mArgs.Add(PointerArg(source));
		info.mArgs.Add(SizeArg(size));
		let libcall = mTLI.MemcpyLibcall;
		info.SetLibCallee(libcall, dest.Type.GetType(mContext));
		info.mIsReturnValueUsed = false;
		info.mIsTailCall = overrideTailCall ?? IsInTailCallPosition(call, libcall == .MEMCPY);
		return mTLI.LowerCallTo(info).chain;
	}

	public SDValue GetMemmove(SDValue chain, SDLoc loc, SDValue dest, SDValue source, SDValue size, uint64 alignment, bool isVolatile, CallBase call, bool? overrideTailCall,
		MachinePointerInfo destInfo, MachinePointerInfo sourceInfo, AAMDNodes aaInfo = default, AAResults aa = null)
	{
		if (let constantSize = size.mNode as ConstantSDNode)
		{
			if (constantSize.IsZero)
				return chain;
			let result = GetMemmoveLoadsAndStores(loc, chain, dest, source, constantSize.ZExtValue, alignment, isVolatile, false, destInfo, sourceInfo, aaInfo);
			if (result.IsValid)
				return result;
		}
		let targetResult = mTSI.EmitTargetCodeForMemmove(this, loc, chain, dest, source, size, alignment, isVolatile, destInfo, sourceInfo);
		if (targetResult.IsValid)
			return targetResult;

		CheckAddressSpaceForLibcall(destInfo.mAddressSpace);
		CheckAddressSpaceForLibcall(sourceInfo.mAddressSpace);
		let info = scope CallLoweringInfo(this);
		info.mLoc = loc;
		info.mChain = chain;
		info.mArgs.Add(PointerArg(dest));
		info.mArgs.Add(PointerArg(source));
		info.mArgs.Add(SizeArg(size));
		info.SetLibCallee(.MEMMOVE, dest.Type.GetType(mContext));
		info.mIsReturnValueUsed = false;
		info.mIsTailCall = overrideTailCall ?? IsInTailCallPosition(call, true);
		return mTLI.LowerCallTo(info).chain;
	}

	public SDValue GetMemset(SDValue chain, SDLoc loc, SDValue dest, SDValue source, SDValue size, uint64 alignment, bool isVolatile, bool alwaysInline, CallBase call,
		MachinePointerInfo destInfo, AAMDNodes aaInfo = default)
	{
		let constantSize = size.mNode as ConstantSDNode;
		if (constantSize != null)
		{
			if (constantSize.IsZero)
				return chain;
			let result = GetMemsetStores(loc, chain, dest, source, constantSize.ZExtValue, alignment, isVolatile, false, destInfo, aaInfo);
			if (result.IsValid)
				return result;
		}
		let targetResult = mTSI.EmitTargetCodeForMemset(this, loc, chain, dest, source, size, alignment, isVolatile, alwaysInline, destInfo);
		if (targetResult.IsValid)
			return targetResult;
		if (alwaysInline)
		{
			if (constantSize == null)
				CodeGenError.Fatal("memset.inline with a length that is not a constant");
			return GetMemsetStores(loc, chain, dest, source, constantSize.ZExtValue, alignment, isVolatile, true, destInfo, aaInfo);
		}

		CheckAddressSpaceForLibcall(destInfo.mAddressSpace);
		let info = scope CallLoweringInfo(this);
		info.mLoc = loc;
		info.mChain = chain;
		let useBZero = mTLI.HasLibcall(.BZERO) && IsNullConstant(source);
		info.mArgs.Add(PointerArg(dest));
		if (!useBZero)
			info.mArgs.Add(.(source, source.Type.GetType(mContext)));
		info.mArgs.Add(SizeArg(size));
		if (useBZero)
			info.SetLibCallee(.BZERO, mContext.VoidType);
		else
			info.SetLibCallee(.MEMSET, dest.Type.GetType(mContext));
		info.mIsReturnValueUsed = false;
		info.mIsTailCall = IsInTailCallPosition(call, !useBZero);
		return mTLI.LowerCallTo(info).chain;
	}

	/// Copies or fills memory in elements that are each accessed atomically. value is the source or the byte to store.
	SDValue GetAtomicMemOp(RTLIB libcall, SDValue chain, SDLoc loc, SDValue dest, SDValue value, IRType valueType, SDValue size, IRType sizeType, bool isTailCall)
	{
		if (!mTLI.HasLibcall(libcall))
			CodeGenError.Fatal("Unsupported element size");
		let info = scope CallLoweringInfo(this);
		info.mLoc = loc;
		info.mChain = chain;
		info.mArgs.Add(SizeArg(dest));
		info.mArgs.Add(.(value, valueType));
		info.mArgs.Add(.(size, sizeType));
		info.SetLibCallee(libcall, mContext.VoidType);
		info.mIsReturnValueUsed = false;
		info.mIsTailCall = isTailCall;
		return mTLI.LowerCallTo(info).chain;
	}

	public SDValue GetAtomicMemcpy(SDValue chain, SDLoc loc, SDValue dest, SDValue source, SDValue size, IRType sizeType, uint64 elementSize, bool isTailCall) =>
		GetAtomicMemOp(.GetMemcpyElementUnorderedAtomic(elementSize), chain, loc, dest, source, mContext.GetInt(mDataLayout.PointerBits()), size, sizeType, isTailCall);
	public SDValue GetAtomicMemmove(SDValue chain, SDLoc loc, SDValue dest, SDValue source, SDValue size, IRType sizeType, uint64 elementSize, bool isTailCall) =>
		GetAtomicMemOp(.GetMemmoveElementUnorderedAtomic(elementSize), chain, loc, dest, source, mContext.GetInt(mDataLayout.PointerBits()), size, sizeType, isTailCall);
	public SDValue GetAtomicMemset(SDValue chain, SDLoc loc, SDValue dest, SDValue value, SDValue size, IRType sizeType, uint64 elementSize, bool isTailCall) =>
		GetAtomicMemOp(.GetMemsetElementUnorderedAtomic(elementSize), chain, loc, dest, value, mContext.Int8Type, size, sizeType, isTailCall);

	/// Calls a function of the C library for call, or returns nothing if there is none.
	(SDValue result, SDValue chain) CallLibrary(RTLIB libcall, SDValue chain, SDLoc loc, CallBase call, IRType resultType, params Span<ArgListEntry> args)
	{
		if (!mTLI.HasLibcall(libcall))
			return default;
		let info = scope CallLoweringInfo(this);
		info.mLoc = loc;
		info.mChain = chain;
		info.mArgs.AddRange(args);
		let isTailCall = IsInTailCallPosition(call, true);
		info.SetLibCallee(libcall, resultType);
		info.mIsTailCall = isTailCall;
		return mTLI.LowerCallTo(info);
	}

	public (SDValue result, SDValue chain) GetMemcmp(SDValue chain, SDLoc loc, SDValue a, SDValue b, SDValue size, CallBase call) =>
		CallLibrary(.MEMCMP, chain, loc, call, mContext.Int32Type, PointerArg(a), PointerArg(b), SizeArg(size));
	public (SDValue result, SDValue chain) GetStrcpy(SDValue chain, SDLoc loc, SDValue dest, SDValue source, CallBase call) =>
		CallLibrary(.STRCPY, chain, loc, call, call.mType, PointerArg(dest), PointerArg(source));
	public (SDValue result, SDValue chain) GetStrlen(SDValue chain, SDLoc loc, SDValue source, CallBase call) =>
		CallLibrary(.STRLEN, chain, loc, call, call.mType, PointerArg(source));
}
