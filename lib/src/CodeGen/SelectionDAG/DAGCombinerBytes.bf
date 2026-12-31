// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.CodeGen;

extension DAGCombiner
{
	/// Where a byte of a value comes from: a load, or nothing if it is zero.
	struct ByteProvider
	{
		public LoadSDNode mSource;
		// The offset of the byte in the result of the load.
		public int64 mDestOffset;
		// The offset in the loaded memory, for vector elements.
		public int64 mSourceOffset;

		public this(LoadSDNode source, int64 destOffset, int64 sourceOffset)
		{
			mSource = source;
			mDestOffset = destOffset;
			mSourceOffset = sourceOffset;
		}

		public static Self Zero => .(null, 0, 0);
		public bool IsConstantZero => mSource == null;
	}

	ByteProvider? CalculateByteProvider(SDValue op, int index, int depth, uint64? vectorIndex, int startingIndex = 0)
	{
		var vectorIndex;
		// Typical i64 by i8 pattern requires recursion up to 8 calls depth
		if (depth == 10)
			return null;
		// Only allow multiple uses if the instruction is a vector load (in which
		// case we will use the load for every ExtractVectorElement)
		if ((depth != 0) && !op.HasOneUse && ((op.Opcode != ISD.LOAD) || !op.Type.IsVector))
			return null;
		// Fail to combine if we have encountered anything but a LOAD after handling
		// an ExtractVectorElement.
		if ((op.Opcode != ISD.LOAD) && vectorIndex.HasValue)
			return null;
		int bitWidth = op.ScalarBits;
		if ((bitWidth % 8) != 0)
			return null;
		int byteWidth = bitWidth / 8;
		switch (op.Opcode)
		{
		case ISD.OR:
			let lhs = CalculateByteProvider(op.mNode[0], index, depth + 1, vectorIndex);
			if (!lhs.HasValue)
				return null;
			let rhs = CalculateByteProvider(op.mNode[1], index, depth + 1, vectorIndex);
			if (!rhs.HasValue)
				return null;
			if (lhs.Value.IsConstantZero)
				return rhs;
			if (rhs.Value.IsConstantZero)
				return lhs;
			return null;
		case ISD.SHL:
			let shiftOp = op.mNode[1].mNode as ConstantSDNode;
			if (shiftOp == null)
				return null;
			let bitShift = shiftOp.ZExtValue;
			if ((bitShift % 8) != 0)
				return null;
			uint64 byteShift = bitShift / 8;
			// If we are shifting by an amount greater than the index we are trying to
			// provide, then do not provide anything. Otherwise, subtract the index by
			// the amount we shifted by.
			return ((uint64)index < byteShift) ? ByteProvider.Zero : CalculateByteProvider(op.mNode[0], (int)((uint64)index - byteShift), depth + 1,
				vectorIndex, index);
		case ISD.ANY_EXTEND, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND:
			let narrowOp = op.mNode[0];
			int narrowBitWidth = narrowOp.ScalarBits;
			if ((narrowBitWidth % 8) != 0)
				return null;
			uint64 narrowByteWidth = (uint64)(narrowBitWidth / 8);
			if ((uint64)index >= narrowByteWidth)
				return (op.Opcode == ISD.ZERO_EXTEND) ? ByteProvider.Zero : null;
			return CalculateByteProvider(narrowOp, index, depth + 1, vectorIndex, startingIndex);
		case ISD.BSWAP:
			return CalculateByteProvider(op.mNode[0], (byteWidth - index) - 1, depth + 1, vectorIndex, startingIndex);
		case ISD.EXTRACT_VECTOR_ELT:
			let offsetOp = op.mNode[1].mNode as ConstantSDNode;
			if (offsetOp == null)
				return null;
			vectorIndex = offsetOp.ZExtValue;
			let narrowOp = op.mNode[0];
			int narrowBitWidth = narrowOp.ScalarBits;
			if ((narrowBitWidth % 8) != 0)
				return null;
			uint64 narrowByteWidth = (uint64)(narrowBitWidth / 8);
			// EXTRACT_VECTOR_ELT can extend the element type to the width of the return
			// type, leaving the high bits undefined.
			if ((uint64)index >= narrowByteWidth)
				return null;
			// Check to see if the position of the element in the vector corresponds
			// with the byte we are trying to provide for. In the case of a vector of
			// i8, this simply means the VectorIndex == StartingIndex. For non i8 cases,
			// the element will provide a range of bytes. For example, if we have a
			// vector of i16s, each element provides two bytes (V[1] provides byte 2 and
			// 3).
			if ((vectorIndex.Value * narrowByteWidth) > (uint64)startingIndex)
				return null;
			if (((vectorIndex.Value + 1) * narrowByteWidth) <= (uint64)startingIndex)
				return null;
			return CalculateByteProvider(op.mNode[0], index, depth + 1, vectorIndex, startingIndex);
		case ISD.LOAD:
			let l = (LoadSDNode)op.mNode;
			if (!l.IsSimple || l.IsIndexed)
				return null;
			int narrowBitWidth = l.mMemoryVT.ScalarBits;
			if ((narrowBitWidth % 8) != 0)
				return null;
			uint64 narrowByteWidth = (uint64)(narrowBitWidth / 8);
			// If the width of the load does not reach byte we are trying to provide for
			// and it is not a ZEXTLOAD, then the load does not provide for the byte in
			// question
			if ((uint64)index >= narrowByteWidth)
				return (l.ExtensionType == LoadExtType.ZExtLoad) ? ByteProvider.Zero : null;
			int bpVectorIndex = (int)(vectorIndex ?? 0);
			return ByteProvider(l, index, bpVectorIndex);
		}
		return null;
	}

	int LittleEndianByteAt(int bw, int i) => i;

	int BigEndianByteAt(int bw, int i) => (bw - i) - 1;

	/// Check if the bytes offsets we are looking at match with either big or
	/// little endian value loaded. Return true for big endian, false for little
	/// endian, and std::nullopt if match failed.
	bool? IsBigEndian(Span<int64> byteOffsets, int64 firstOffset)
	{
		// The endian can be decided only when it is 2 bytes at least.
		let width = byteOffsets.Count;
		if (width < 2)
			return null;
		var bigEndian = true;
		var littleEndian = true;
		for (int i < width)
		{
			int64 currentByteOffset = byteOffsets[i] - firstOffset;
			littleEndian &= currentByteOffset == LittleEndianByteAt(width, i);
			bigEndian &= currentByteOffset == BigEndianByteAt(width, i);
			if (!bigEndian && !littleEndian)
				return null;
		}
		return bigEndian;
	}

	/// Look through one layer of truncate or extend.
	SDValue StripTruncAndExt(SDValue value)
	{
		switch (value.Opcode)
		{
		case ISD.TRUNCATE, ISD.ZERO_EXTEND, ISD.SIGN_EXTEND, ISD.ANY_EXTEND:
			return value[0];
		}
		return default;
	}

	/// Match a pattern where a wide type scalar value is stored by several narrow
	/// stores. Fold it into a single store or a BSWAP and a store if the targets
	/// supports it.
	/// Assuming little endian target:
	///  i8 *p = ...
	///  i32 val = ...
	///  p[0] = (val >> 0) & 0xFF;
	///  p[1] = (val >> 8) & 0xFF;
	///  p[2] = (val >> 16) & 0xFF;
	///  p[3] = (val >> 24) & 0xFF;
	/// =>
	///  *((i32)p) = val;
	///  i8 *p = ...
	///  i32 val = ...
	///  p[0] = (val >> 24) & 0xFF;
	///  p[1] = (val >> 16) & 0xFF;
	///  p[2] = (val >> 8) & 0xFF;
	///  p[3] = (val >> 0) & 0xFF;
	/// =>
	///  *((i32)p) = BSWAP(val);
	SDValue MergeTruncStores(StoreSDNode n)
	{
		// The matching looks for "store (trunc x)" patterns that appear early but are
		// likely to be replaced by truncating store nodes during combining.
		// TODO: If there is evidence that running this later would help, this
		//       limitation could be removed. Legality checks may need to be added
		//       for the created store and optional bswap/rotate.
		if (mLegalOperations || (mOptLevel == CodeGenOptLevel.None))
			return default;
		// We only handle merging simple stores of 1-4 bytes.
		// TODO: Allow unordered atomics when wider type is legal (see D66309)
		let memVT = n.mMemoryVT;
		if (!((memVT == MVT.i8) || (memVT == MVT.i16) || (memVT == MVT.i32)) || !n.IsSimple || n.IsIndexed)
			return default;
		// Collect all of the stores in the chain, upto the maximum store width (i64).
		var chain = n.Chain;
		let stores = scope List<StoreSDNode>()..Add(n);
		int narrowNumBits = memVT.ScalarBits;
		int maxWideNumBits = 64;
		int maxStores = maxWideNumBits / narrowNumBits;
		while (true)
		{
			let store = chain.mNode as StoreSDNode;
			if (store == null)
				break;
			// All stores must be the same size to ensure that we are writing all of the
			// bytes in the wide value.
			// This store should have exactly one use as a chain operand for another
			// store in the merging set. If there are other chain uses, then the
			// transform may not be safe because order of loads/stores outside of this
			// set may not be preserved.
			// TODO: We could allow multiple sizes by tracking each stored byte.
			if ((store.mMemoryVT != memVT) || !store.IsSimple || store.IsIndexed || !store.HasOneUse)
				return default;
			stores.Add(store);
			chain = store.Chain;
			if (maxStores < stores.Count)
				return default;
		}
		// There is no reason to continue if we do not have at least a pair of stores.
		if (stores.Count < 2)
			return default;
		// Handle simple types only.
		let context = mDAG.mContext;
		let numStores = stores.Count;
		int wideNumBits = numStores * narrowNumBits;
		if ((wideNumBits != 16) && (wideNumBits != 32) && (wideNumBits != 64))
			return default;
		// Check if all bytes of the source value that we are looking at are stored
		// to the same base address. Collect offsets from Base address into OffsetMap.
		SDValue sourceValue = default;
		let offsetMap = scope List<int64>()..Resize(numStores, 9223372036854775807);
		int64 firstOffset = 9223372036854775807;
		StoreSDNode firstStore = null;
		BaseIndexOffset? baseValue = null;
		for (let store in stores)
		{
			// All the stores store different parts of the CombinedValue. A truncate is
			// required to get the partial value.
			let trunc = store.Val;
			if (trunc.Opcode != ISD.TRUNCATE)
				return default;
			// Other than the first/last part, a shift operation is required to get the
			// offset.
			int64 offset = 0;
			var wideVal = trunc[0];
			if (((wideVal.Opcode == ISD.SRL) || (wideVal.Opcode == ISD.SRA)) && (wideVal[1].mNode is ConstantSDNode))
			{
				// The shift amount must be a constant multiple of the narrow type.
				// It is translated to the offset address in the wide source value "y".
				// x = srl y, ShiftAmtC
				// i8 z = trunc x
				// store z, ...
				let shiftAmtC = wideVal.GetConstantOperand(1);
				if ((shiftAmtC % (uint64)narrowNumBits) != 0)
					return default;
				// Make sure we aren't reading bits that are shifted in.
				if (shiftAmtC > (uint64)(wideVal.ScalarBits - narrowNumBits))
					return default;
				offset = (int64)(shiftAmtC / (uint64)narrowNumBits);
				wideVal = wideVal[0];
			}
			// Stores must share the same source value with different offsets.
			if (!sourceValue.IsValid)
				sourceValue = wideVal;
			else if (sourceValue != wideVal)
			{
				// Truncate and extends can be stripped to see if the values are related.
				if ((StripTruncAndExt(sourceValue) != wideVal) && (StripTruncAndExt(wideVal) != sourceValue))
					return default;
				if (wideVal.ScalarBits > sourceValue.ScalarBits)
					sourceValue = wideVal;
				// Give up if the source value type is smaller than the store size.
				if (sourceValue.ScalarBits < wideNumBits)
					return default;
			}
			// Stores must share the same base address.
			let ptr = BaseIndexOffset.Match(store, mDAG);
			int64 byteOffsetFromBase = 0;
			if (!baseValue.HasValue)
				baseValue = ptr;
			else if (!baseValue.Value.EqualBaseIndex(ptr, mDAG, out byteOffsetFromBase))
				return default;
			// Remember the first store.
			if (byteOffsetFromBase < firstOffset)
			{
				firstStore = store;
				firstOffset = byteOffsetFromBase;
			}
			// Map the offset in the store and the offset in the combined value, and
			// early return if it has been set before.
			if ((offset < 0) || (offset >= numStores) || (offsetMap[offset] != 9223372036854775807))
				return default;
			offsetMap[offset] = byteOffsetFromBase;
		}
		let wideVT = EVT.Integer(wideNumBits);
		// Check that a store of the wide type is both allowed and fast on the target
		let layout = mDAG.mDataLayout;
		int fast = 0;
		let allowed = mTLI.AllowsMemoryAccess(context, layout, wideVT, firstStore.mMMO, out fast);
		if (!allowed || (fast == 0))
			return default;
		// Check if the pieces of the value are going to the expected places in memory
		// to merge the stores.
		bool CheckOffsets(bool matchLittleEndian)
		{
			if (matchLittleEndian)
			{
				for (int i = 0; i != numStores; i++)
				{
					if (offsetMap[i] != ((i * (narrowNumBits / 8)) + firstOffset))
						return false;
				}
			}
			else
			{
				// MatchBigEndian by reversing loop counter.
				int j = numStores - 1;
				for (int i = 0; i != numStores; i++, j--)
				{
					if (offsetMap[j] != ((i * (narrowNumBits / 8)) + firstOffset))
						return false;
				}
			}
			return true;
		}
		// Check if the offsets line up for the native data layout of this target.
		var needBswap = false;
		var needRotate = false;
		if (!CheckOffsets(!layout.mBigEndian))
		{
			// Special-case: check if byte offsets line up for the opposite endian.
			if ((narrowNumBits == 8) && CheckOffsets(layout.mBigEndian))
				needBswap = true;
			else if ((numStores == 2) && CheckOffsets(layout.mBigEndian))
				needRotate = true;
			else
				return default;
		}
		SDLoc loc = n;
		if (wideVT != sourceValue.Type)
			sourceValue = mDAG.GetNode(ISD.TRUNCATE, loc, wideVT, sourceValue);
		// Before legalize we can introduce illegal bswaps/rotates which will be later
		// converted to an explicit bswap sequence. This way we end up with a single
		// store and byte shuffling instead of several stores and byte shuffling.
		if (needBswap)
			sourceValue = mDAG.GetNode(ISD.BSWAP, loc, wideVT, sourceValue);
		else if (needRotate)
		{
			let rotAmt = mDAG.GetConstant((uint64)(wideNumBits / 2), loc, wideVT);
			sourceValue = mDAG.GetNode(ISD.ROTR, loc, wideVT, sourceValue, rotAmt);
		}
		let newStore = mDAG.GetStore(chain, loc, sourceValue, firstStore.BasePtr, firstStore.PointerInfo, firstStore.Align);
		// Rely on other DAG combine rules to remove the other individual stores.
		mDAG.ReplaceAllUsesWith(n, newStore.mNode);
		return newStore;
	}

	/// Match a pattern where a wide type scalar value is loaded by several narrow
	/// loads and combined by shifts and ors. Fold it into a single load or a load
	/// and a BSWAP if the targets supports it.
	/// Assuming little endian target:
	///  i8 *a = ...
	///  i32 val = a[0] | (a[1] << 8) | (a[2] << 16) | (a[3] << 24)
	/// =>
	///  i32 val = *((i32)a)
	///  i8 *a = ...
	///  i32 val = (a[0] << 24) | (a[1] << 16) | (a[2] << 8) | a[3]
	/// =>
	///  i32 val = BSWAP(*((i32)a))
	/// TODO: This rule matches complex patterns with OR node roots and doesn't
	/// interact well with the worklist mechanism. When a part of the pattern is
	/// updated (e.g. one of the loads) its direct users are put into the worklist,
	/// but the root node of the pattern which triggers the load combine is not
	/// necessarily a direct user of the changed node. For example, once the address
	/// of t28 load is reassociated load combine won't be triggered:
	///             t25: i32 = add t4, Constant:i32<2>
	///           t26: i64 = sign_extend t25
	///        t27: i64 = add t2, t26
	///       t28: i8,ch = load<LD1[%tmp9]> t0, t27, undef:i64
	///     t29: i32 = zero_extend t28
	///   t32: i32 = shl t29, Constant:i8<8>
	/// t33: i32 = or t23, t32
	/// As a possible fix visitLoad can check if the load can be a part of a load
	/// combine pattern and add corresponding OR roots to the worklist.
	SDValue MatchLoadCombine(SDNode n)
	{
		// Handles simple types only
		let type = n.GetType(0);
		if ((type != MVT.i16) && (type != MVT.i32) && (type != MVT.i64))
			return default;
		int byteWidth = type.Bits / 8;
		let isBigEndianTarget = mDAG.mDataLayout.mBigEndian;
		int MemoryByteOffset(ByteProvider p)
		{
			let load = (LoadSDNode)p.mSource;
			int loadBitWidth = load.mMemoryVT.ScalarBits;
			int loadByteWidth = loadBitWidth / 8;
			return isBigEndianTarget ? BigEndianByteAt(loadByteWidth, p.mDestOffset) : LittleEndianByteAt(loadByteWidth, p.mDestOffset);
		}
		BaseIndexOffset? baseValue = null;
		SDValue chain = default;
		let loads = scope HashSet<LoadSDNode>();
		ByteProvider? firstByteProvider = null;
		int64 firstOffset = 9223372036854775807;
		// Check if all the bytes of the OR we are looking at are loaded from the same
		// base address. Collect bytes offsets from Base address in ByteOffsets.
		let byteOffsets = scope List<int64>()..Resize(byteWidth);
		int zeroExtendedBytes = 0;
		for (int i = byteWidth - 1; i >= 0; i--)
		{
			let p = CalculateByteProvider(SDValue(n, 0), i, 0, null, i);
			if (!p.HasValue)
				return default;
			if (p.Value.IsConstantZero)
			{
				// It's OK for the N most significant bytes to be 0, we can just
				// zero-extend the load.
				if (++zeroExtendedBytes != (byteWidth - i))
					return default;
				continue;
			}
			let l = (LoadSDNode)p.Value.mSource;
			// All loads must share the same chain
			let lChain = l.Chain;
			if (!chain.IsValid)
				chain = lChain;
			else if (chain != lChain)
				return default;
			// Loads must share the same base address
			var ptr = BaseIndexOffset.Match(l, mDAG);
			int64 byteOffsetFromBase = 0;
			// For vector loads, the expected load combine pattern will have an
			// ExtractElement for each index in the vector. While each of these
			// ExtractElements will be accessing the same base address as determined
			// by the load instruction, the actual bytes they interact with will differ
			// due to different ExtractElement indices. To accurately determine the
			// byte position of an ExtractElement, we offset the base load ptr with
			// the index multiplied by the byte size of each element in the vector.
			if (l.mMemoryVT.IsVector)
			{
				int loadWidthInBit = l.mMemoryVT.ScalarBits;
				if ((loadWidthInBit % 8) != 0)
					return default;
				int byteOffsetFromVector = (p.Value.mSourceOffset * loadWidthInBit) / 8;
				ptr.mOffset = (ptr.mOffset ?? 0) + byteOffsetFromVector;
			}
			if (!baseValue.HasValue)
				baseValue = ptr;
			else if (!baseValue.Value.EqualBaseIndex(ptr, mDAG, out byteOffsetFromBase))
				return default;
			// Calculate the offset of the current byte from the base address
			byteOffsetFromBase += MemoryByteOffset(p.Value);
			byteOffsets[i] = byteOffsetFromBase;
			// Remember the first byte load
			if (byteOffsetFromBase < firstOffset)
			{
				firstByteProvider = p;
				firstOffset = byteOffsetFromBase;
			}
			loads.Add(l);
		}
		let needsZext = zeroExtendedBytes > 0;
		let memVT = EVT.Integer((byteWidth - zeroExtendedBytes) * 8);
		if (!memVT.IsSimple)
			return default;
		// Before legalize we can introduce too wide illegal loads which will be later
		// split into legal sized loads. This enables us to combine i64 load by i8
		// patterns to a couple of i32 loads on 32 bit targets.
		if (mLegalOperations && !mTLI.IsLoadExtLegal((needsZext ? LoadExtType.ZExtLoad : LoadExtType.NonExtLoad), type, memVT))
			return default;
		// Check if the bytes of the OR we are looking at match with either big or
		// little endian value load
		let isBigEndian = IsBigEndian(Span<int64>(byteOffsets.Ptr, byteOffsets.Count - zeroExtendedBytes), firstOffset);
		if (!isBigEndian.HasValue)
			return default;
		// Ensure that the first byte is loaded from zero offset of the first load.
		// So the combined value can be loaded from the first load address.
		if (MemoryByteOffset(firstByteProvider.Value) != 0)
			return default;
		let firstLoad = (LoadSDNode)firstByteProvider.Value.mSource;
		// The node we are looking at matches with the pattern, check if we can
		// replace it with a single (possibly zero-extended) load and bswap + shift if
		// needed.
		// If the load needs byte swap check if the target supports it
		let needsBswap = isBigEndianTarget != isBigEndian.Value;
		// Before legalize we can introduce illegal bswaps which will be later
		// converted to an explicit bswap sequence. This way we end up with a single
		// load and byte shuffling instead of several loads and byte shuffling.
		// We do not introduce illegal bswaps when zero-extending as this tends to
		// introduce too many arithmetic instructions.
		if (needsBswap && (mLegalOperations || needsZext) && !mTLI.IsOperationLegal(ISD.BSWAP, type))
			return default;
		// If we need to bswap and zero extend, we have to insert a shift. Check that
		// it is legal.
		if (needsBswap && needsZext && mLegalOperations && !mTLI.IsOperationLegal(ISD.SHL, type))
			return default;
		// Check that a load of the wide type is both allowed and fast on the target
		int fast = 0;
		let allowed = mTLI.AllowsMemoryAccess(mDAG.mContext, mDAG.mDataLayout, memVT, firstLoad.mMMO, out fast);
		if (!allowed || (fast == 0))
			return default;
		let newLoad = mDAG.GetExtLoad(needsZext ? LoadExtType.ZExtLoad : LoadExtType.NonExtLoad, n, type, chain, firstLoad.BasePtr, firstLoad.PointerInfo,
			memVT, firstLoad.Align);
		// Transfer chain users from old loads to the new load.
		for (let l in loads)
			mDAG.MakeEquivalentMemoryOrdering(l, newLoad);
		if (!needsBswap)
			return newLoad;
		let shiftedLoad = needsZext ? mDAG.GetNode(ISD.SHL, n, type, newLoad, mDAG.GetShiftAmountConstant((uint64)(zeroExtendedBytes * 8), type, n)) : newLoad;
		return mDAG.GetNode(ISD.BSWAP, n, type, shiftedLoad);
	}
}
