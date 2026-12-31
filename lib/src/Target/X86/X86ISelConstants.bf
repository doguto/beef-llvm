// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/Target/X86/X86ISelLowering.cpp that read constants out of nodes
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	static ConstantPoolSDNode GetTargetConstantPoolFromBasePtr(SDValue pointer)
	{
		let isWrapper = (pointer.Opcode == X86ISD.Wrapper) || (pointer.Opcode == X86ISD.WrapperRIP);
		return (isWrapper ? pointer[0] : pointer).mNode as ConstantPoolSDNode;
	}

	/// TODO: Add support for non-zero offsets.
	public static Constant GetTargetConstantFromBasePtr(SDValue ptr)
	{
		let cNode = GetTargetConstantPoolFromBasePtr(ptr);
		if ((cNode == null) || (cNode.mValue == null) || (cNode.mOffset != 0))
			return null;
		return cNode.mValue;
	}

	public static Constant GetTargetConstantFromNode(LoadSDNode load)
	{
		if ((load == null) || !X86ISelHelpers.IsNormalLoad(load))
			return null;
		return GetTargetConstantFromBasePtr(load.BasePtr);
	}

	public static Constant GetTargetConstantFromNode(SDValue op)
	{
		var op;
		op = SDPattern.PeekThroughBitcasts(op);
		return GetTargetConstantFromNode(op.mNode as LoadSDNode);
	}

	/// Extract raw constant bits from constant pools.
	public static bool GetTargetConstantBitsFromNode(SDValue op, int eltSizeInBits, ref APInt undefElts, List<APInt> eltBits, bool allowWholeUndefs = true,
		bool allowPartialUndefs = false)
	{
		var op;
		op = SDPattern.PeekThroughBitcasts(op);
		let type = op.Type;
		int sizeInBits = type.Bits;
		int numElts = sizeInBits / eltSizeInBits;
		// Can't split constant.
		if ((sizeInBits % eltSizeInBits) != 0)
			return false;
		// Bitcast a source array of element bits to the target size.
		bool CastBitData(ref APInt undefSrcElts, Span<APInt> srcEltBits)
		{
			let numSrcElts = undefSrcElts.Width;
			let srcEltSizeInBits = srcEltBits[0].Width;
			// Don't split if we don't allow undef bits.
			let allowUndefs = allowWholeUndefs || allowPartialUndefs;
			if (!undefSrcElts.IsZero && !allowUndefs)
				return false;
			// If we're already the right size, don't bother bitcasting.
			if (numSrcElts == numElts)
			{
				undefElts = undefSrcElts;
				eltBits.Clear();
				eltBits.AddRange(srcEltBits);
				return true;
			}
			// Extract all the undef/constant element data and pack into single bitsets.
			var undefBits = APInt(sizeInBits, 0);
			var maskBits = APInt(sizeInBits, 0);
			for (int i < numSrcElts)
			{
				int bitOffset = i * srcEltSizeInBits;
				if (undefSrcElts[i])
					undefBits.SetBits(bitOffset, bitOffset + srcEltSizeInBits);
				maskBits.InsertBits(srcEltBits[i], bitOffset);
			}
			// Split the undef/constant single bitset data into the target elements.
			undefElts = APInt(numElts, 0);
			eltBits.Resize(numElts, APInt(eltSizeInBits, 0));
			for (int i < numElts)
			{
				int bitOffset = i * eltSizeInBits;
				let undefEltBits = undefBits.Extract(eltSizeInBits, bitOffset);
				// Only treat an element as UNDEF if all bits are UNDEF.
				if (undefEltBits.IsAllOnes)
				{
					if (!allowWholeUndefs)
						return false;
					undefElts.SetBit(i);
					continue;
				}
				// If only some bits are UNDEF then treat them as zero (or bail if not
				// supported).
				if (!undefEltBits.IsZero && !allowPartialUndefs)
					return false;
				eltBits[i] = maskBits.Extract(eltSizeInBits, bitOffset);
			}
			return true;
		}
		// Collect constant bits and insert into mask/undef bit masks.
		bool CollectConstantBits(Constant cst, ref APInt mask, ref APInt undefs, int undefBitIndex)
		{
			if (cst == null)
				return false;
			if (cst is UndefValue)
			{
				undefs.SetBit(undefBitIndex);
				return true;
			}
			if (let cInt = cst as ConstantInt)
			{
				mask = cInt.mValue;
				return true;
			}
			if (let cfp = cst as ConstantFP)
			{
				mask = cfp.mValue.mBits;
				return true;
			}
			// Upstream's ConstantDataSequential: only numbers of the common sizes.
			if (let data = cst as ConstantAggregate)
			{
				let elementType = data.mType.IsStruct ? null : data.mType.ElementType;
				if ((elementType == null) || (elementType.IsInteger ? !((elementType.mNumber == 8) || (elementType.mNumber == 16) || (elementType.mNumber == 32) ||
					(elementType.mNumber == 64)) : !((elementType.mKind == .Half) || (elementType.mKind == .Float) || (elementType.mKind == .Double))))
					return false;
				mask = APInt.Zero(data.mType.PrimitiveSizeInBits);
				let size = elementType.PrimitiveSizeInBits;
				for (int i < data.NumOperands)
				{
					let element = data.GetElement(i);
					if (let number = element as ConstantInt)
						mask.InsertBits(number.mValue, i * size);
					else if (let number = element as ConstantFP)
						mask.InsertBits(number.mValue.mBits, i * size);
					else
						return false;
				}
				return true;
			}
			return false;
		}
		// Handle UNDEFs.
		if (op.IsUndef)
		{
			var undefSrcElts = APInt.AllOnes(numElts);
			let srcEltBits = scope List<APInt>()..Resize(numElts, APInt(eltSizeInBits, 0));
			return CastBitData(ref undefSrcElts, srcEltBits);
		}
		// Extract scalar constant bits.
		if (let cst = op.mNode as ConstantSDNode)
		{
			var undefSrcElts = APInt.Zero(1);
			let srcEltBits = scope List<APInt>()..Resize(1, cst.APIntValue);
			return CastBitData(ref undefSrcElts, srcEltBits);
		}
		if (let cst = op.mNode as ConstantFPSDNode)
		{
			var undefSrcElts = APInt.Zero(1);
			let rawBits = cst.APFValue.mBits;
			let srcEltBits = scope List<APInt>()..Resize(1, rawBits);
			return CastBitData(ref undefSrcElts, srcEltBits);
		}
		// Extract constant bits from build vector.
		if (let bv = op.mNode as BuildVectorSDNode)
		{
			let undefs = scope List<bool>();
			let srcEltBits = scope List<APInt>();
			int srcEltSizeInBits = type.ScalarBits;
			if (bv.GetConstantRawBits(true, srcEltSizeInBits, srcEltBits, undefs))
			{
				var undefSrcElts = APInt.Zero(srcEltBits.Count);
				for (int i < srcEltBits.Count)
				{
					if (undefs[i])
						undefSrcElts.SetBit(i);
				}
				return CastBitData(ref undefSrcElts, srcEltBits);
			}
		}
		// Extract constant bits from constant pool vector.
		let cst = GetTargetConstantFromNode(op);
		if (cst != null)
		{
			let cstTy = cst.mType;
			int cstSizeInBits = cstTy.PrimitiveSizeInBits;
			if (!cstTy.IsVector || ((cstSizeInBits % sizeInBits) != 0))
				return false;
			let srcEltSizeInBits = cstTy.ScalarType.PrimitiveSizeInBits;
			int numSrcElts = sizeInBits / srcEltSizeInBits;
			if ((sizeInBits % srcEltSizeInBits) != 0)
				return false;
			var undefSrcElts = APInt(numSrcElts, 0);
			let srcEltBits = scope List<APInt>()..Resize(numSrcElts, APInt.Zero(srcEltSizeInBits));
			for (int i < numSrcElts)
			{
				if (!CollectConstantBits(cst.GetAggregateElement(i), ref srcEltBits[i], ref undefSrcElts, i))
					return false;
			}
			return CastBitData(ref undefSrcElts, srcEltBits);
		}
		// Extract constant bits from a broadcasted constant pool scalar.
		if ((op.Opcode == X86ISD.VBROADCAST_LOAD) && (eltSizeInBits <= type.ScalarBits))
		{
			let memIntr = (MemIntrinsicSDNode)op.mNode;
			if (memIntr.mMemoryVT.StoreSizeInBits != type.ScalarBits)
				return false;
			let ptr = memIntr.BasePtr;
			let c = GetTargetConstantFromBasePtr(ptr);
			if (c != null)
			{
				int srcEltSizeInBits = type.ScalarBits;
				int numSrcElts = sizeInBits / srcEltSizeInBits;
				var undefSrcElts = APInt(numSrcElts, 0);
				let srcEltBits = scope List<APInt>()..Add(APInt.Zero(srcEltSizeInBits));
				if (CollectConstantBits(c, ref srcEltBits[0], ref undefSrcElts, 0))
				{
					if (undefSrcElts[0])
						undefSrcElts.SetBits(0, numSrcElts);
					if (srcEltBits[0].Width != srcEltSizeInBits)
						srcEltBits[0] = srcEltBits[0].Trunc(srcEltSizeInBits);
					for (int i < numSrcElts - 1)
						srcEltBits.Add(srcEltBits[0]);
					return CastBitData(ref undefSrcElts, srcEltBits);
				}
			}
		}
		// Extract constant bits from a subvector broadcast.
		if (op.Opcode == X86ISD.SUBV_BROADCAST_LOAD)
		{
			let memIntr = (MemIntrinsicSDNode)op.mNode;
			let ptr = memIntr.BasePtr;
			// The source constant may be larger than the subvector broadcast,
			// ensure we extract the correct subvector constants.
			let cst = GetTargetConstantFromBasePtr(ptr);
			if (cst != null)
			{
				let cstTy = cst.mType;
				int cstSizeInBits = cstTy.PrimitiveSizeInBits;
				int subVecSizeInBits = memIntr.mMemoryVT.StoreSizeInBits;
				if (!cstTy.IsVector || ((cstSizeInBits % subVecSizeInBits) != 0) || ((sizeInBits % subVecSizeInBits) != 0))
					return false;
				let cstEltSizeInBits = cstTy.ScalarType.PrimitiveSizeInBits;
				int numSubElts = subVecSizeInBits / cstEltSizeInBits;
				int numSubVecs = sizeInBits / subVecSizeInBits;
				var undefSubElts = APInt(numSubElts, 0);
				let subEltBits = scope List<APInt>()..Resize(numSubElts * numSubVecs, APInt.Zero(cstEltSizeInBits));
				for (int i < numSubElts)
				{
					if (!CollectConstantBits(cst.GetAggregateElement(i), ref subEltBits[i], ref undefSubElts, i))
						return false;
					for (int j = 1; j < numSubVecs; j++)
						subEltBits[i + (j * numSubElts)] = subEltBits[i];
				}
				undefSubElts = APInt.Splat(numSubVecs * undefSubElts.Width, undefSubElts);
				return CastBitData(ref undefSubElts, subEltBits);
			}
		}
		// Extract a rematerialized scalar constant insertion.
		if ((op.Opcode == X86ISD.VZEXT_MOVL) && (op[0].Opcode == ISD.SCALAR_TO_VECTOR) && (op[0][0].mNode is ConstantSDNode))
		{
			int srcEltSizeInBits = type.ScalarBits;
			int numSrcElts = sizeInBits / srcEltSizeInBits;
			var undefSrcElts = APInt(numSrcElts, 0);
			let srcEltBits = scope List<APInt>();
			let c = op[0].GetConstantOperandAPInt(0);
			srcEltBits.Add(c.ZExtOrTrunc(srcEltSizeInBits));
			for (int i < numSrcElts - 1)
						srcEltBits.Add(APInt(srcEltSizeInBits, 0));
			return CastBitData(ref undefSrcElts, srcEltBits);
		}
		// Insert constant bits from a base and sub vector sources.
		if (op.Opcode == ISD.INSERT_SUBVECTOR)
		{
			// If bitcasts to larger elements we might lose track of undefs - don't
			// allow any to be safe.
			int srcEltSizeInBits = type.ScalarBits;
			let allowUndefs = eltSizeInBits >= srcEltSizeInBits;
			APInt undefSrcElts = default;
			APInt undefSubElts = default;
			let eltSrcBits = scope List<APInt>();
			let eltSubBits = scope List<APInt>();
			if (GetTargetConstantBitsFromNode(op[1], srcEltSizeInBits, ref undefSubElts, eltSubBits, allowWholeUndefs && allowUndefs, allowPartialUndefs &&
				allowUndefs) && GetTargetConstantBitsFromNode(op[0], srcEltSizeInBits, ref undefSrcElts, eltSrcBits, allowWholeUndefs &&
				allowUndefs, allowPartialUndefs && allowUndefs))
			{
				int baseIdx = (int)op.GetConstantOperand(2);
				undefSrcElts.InsertBits(undefSubElts, baseIdx);
				for (int i < eltSubBits.Count)
					eltSrcBits[baseIdx + i] = eltSubBits[i];
				return CastBitData(ref undefSrcElts, eltSrcBits);
			}
		}
		// Extract constant bits from a subvector's source.
		if ((op.Opcode == ISD.EXTRACT_SUBVECTOR) && GetTargetConstantBitsFromNode(op[0], eltSizeInBits, ref undefElts, eltBits, allowWholeUndefs,
			allowPartialUndefs))
		{
			let srcVT = op[0].Type;
			int numSrcElts = srcVT.Bits / eltSizeInBits;
			int numSubElts = type.Bits / eltSizeInBits;
			int baseOfs = (int)(op.GetConstantOperand(1) * (uint64)type.ScalarBits);
			int baseIdx = baseOfs / eltSizeInBits;
			undefElts = undefElts.Extract(numSubElts, baseIdx);
			if ((baseIdx + numSubElts) != numSrcElts)
				eltBits.RemoveRange(baseIdx + numSubElts, eltBits.Count - baseIdx - numSubElts);
			if (baseIdx != 0)
				eltBits.RemoveRange(0, baseIdx);
			return true;
		}
		// Extract constant bits from shuffle node sources.
		if (let svn = op.mNode as ShuffleVectorSDNode)
		{
			// TODO - support shuffle through bitcasts.
			if (eltSizeInBits != type.ScalarBits)
				return false;
			let mask = svn.Mask;
			if ((!allowWholeUndefs || !allowPartialUndefs) && X86ISelHelpers.IsAnyInRange(mask, int32.MinValue, 0))
				return false;
			APInt undefElts0 = default;
			APInt undefElts1 = default;
			let eltBits0 = scope List<APInt>();
			let eltBits1 = scope List<APInt>();
			if (X86ISelHelpers.IsAnyInRange(mask, 0, numElts) && !GetTargetConstantBitsFromNode(op[0], eltSizeInBits, ref undefElts0, eltBits0, allowWholeUndefs,
				allowPartialUndefs))
				return false;
			if (X86ISelHelpers.IsAnyInRange(mask, numElts, 2 * numElts) && !GetTargetConstantBitsFromNode(op[1], eltSizeInBits, ref undefElts1, eltBits1, allowWholeUndefs,
				allowPartialUndefs))
				return false;
			undefElts = APInt.Zero(numElts);
			for (int i < numElts)
			{
				let m = mask[i];
				if (m < 0)
				{
					undefElts.SetBit(i);
					eltBits.Add(APInt.Zero(eltSizeInBits));
				}
				else if (m < numElts)
				{
					if (undefElts0[m])
						undefElts.SetBit(i);
					eltBits.Add(eltBits0[m]);
				}
				else
				{
					if (undefElts1[m - numElts])
						undefElts.SetBit(i);
					eltBits.Add(eltBits1[m - numElts]);
				}
			}
			return true;
		}
		return false;
	}

	public static bool IsConstantSplat(SDValue op, ref APInt splatVal, bool allowPartialUndefs = true)
	{
		APInt undefElts = default;
		let eltBits = scope List<APInt>();
		if (GetTargetConstantBitsFromNode(op, op.ScalarBits, ref undefElts, eltBits, true, allowPartialUndefs))
		{
			int splatIndex = -1;
			for (int i < eltBits.Count)
			{
				if (undefElts[i])
					continue;
				if ((0 <= splatIndex) && (eltBits[i] != eltBits[splatIndex]))
				{
					splatIndex = -1;
					break;
				}
				splatIndex = i;
			}
			if (0 <= splatIndex)
			{
				splatVal = eltBits[splatIndex];
				return true;
			}
		}
		return false;
	}
}
