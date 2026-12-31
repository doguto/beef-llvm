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
	/// Helper structure used to slice a load in smaller loads.
	/// Basically a slice is obtained from the following sequence:
	/// Origin = load Ty1, Base
	/// Shift = srl Ty1 Origin, CstTy Amount
	/// Inst = trunc Shift to Ty2
	/// Then, it will be rewritten into:
	/// Slice = load SliceTy, Base + SliceOffset
	/// [Inst = zext Slice to Ty2], only if SliceTy <> Ty2
	/// SliceTy is deduced from the number of bits that are actually used to
	/// build Inst.
	struct LoadedSlice
	{
		/// Helper structure used to compute the cost of a slice.
		public struct Cost
		{
			/// Are we optimizing for code size.
			public bool mForCodeSize = false;
			/// Various cost.
			public int mLoads = 0;
			public int mTruncates = 0;
			public int mCrossRegisterBanksCopies = 0;
			public int mZExts = 0;
			public int mShift = 0;
			public this(bool forCodeSize)
			{
				this = default;
				mForCodeSize = forCodeSize;
			}

			/// Get the cost of one isolated slice.
			public this(LoadedSlice slice, bool forCodeSize)
			{
				this = default;
				mForCodeSize = forCodeSize;
				mLoads = 1;
				let truncType = slice.mInst.GetType(0);
				let loadedType = slice.GetLoadedType();
				if ((truncType != loadedType) && !slice.mDAG.mTLI.IsZExtFree(loadedType, truncType))
					mZExts = 1;
			}

			/// Account for slicing gain in the current cost.
			/// Slicing provide a few gains like removing a shift or a
			/// truncate. This method allows to grow the cost of the original
			/// load with the gain from this slice.
			public void AddSliceGain(LoadedSlice slice) mut
			{
				// Each slice saves a truncate.
				let tli = slice.mDAG.mTLI;
				if (!tli.IsTruncateFree(slice.mInst[0], slice.mInst.GetType(0)))
					mTruncates++;
				// If there is a shift amount, this slice gets rid of it.
				if (slice.mShift != 0)
					mShift++;
				// If this slice can merge a cross register bank copy, account for it.
				if (slice.CanMergeExpensiveCrossRegisterBankCopy())
					mCrossRegisterBanksCopies++;
			}

			public static Cost operator+(Cost a, Cost b)
			{
				var result = a;
				result.mLoads += b.mLoads;
				result.mTruncates += b.mTruncates;
				result.mCrossRegisterBanksCopies += b.mCrossRegisterBanksCopies;
				result.mZExts += b.mZExts;
				result.mShift += b.mShift;
				return result;
			}

			public static bool operator<(Cost a, Cost b)
			{
				// Assume cross register banks copies are as expensive as loads.
				let expensiveA = a.mLoads + a.mCrossRegisterBanksCopies;
				let expensiveB = b.mLoads + b.mCrossRegisterBanksCopies;
				// Unless we are optimizing for code size, consider the
				// expensive operation first.
				if (!a.mForCodeSize && (expensiveA != expensiveB))
					return expensiveA < expensiveB;
				return (a.mTruncates + a.mZExts + a.mShift + expensiveA) < (b.mTruncates + b.mZExts + b.mShift + expensiveB);
			}

			public static bool operator>(Cost a, Cost b) => b < a;
		}

		// The last instruction that represent the slice. This should be a
		// truncate instruction.
		public SDNode mInst;
		// The original load instruction.
		public LoadSDNode mOrigin;
		// The right shift amount in bits from the original load.
		public int mShift;
		// The DAG from which Origin came from.
		// This is used to get some contextual information about legal types, etc.
		public SelectionDAG mDAG;
		public this(SDNode inst, LoadSDNode origin, int shift, SelectionDAG dag)
		{
			mInst = inst;
			mOrigin = origin;
			mShift = shift;
			mDAG = dag;
		}

		/// Get the bits used in a chunk of bits \p BitWidth large.
		/// \return Result is \p BitWidth and has used bits set to 1 and
		///         not used bits set to 0.
		public APInt GetUsedBits()
		{
			// Reproduce the trunc(lshr) sequence:
			// - Start from the truncated value.
			// - Zero extend to the desired bit width.
			// - Shift left.
			int bitWidth = mOrigin.GetType(0).Bits;
			var usedBits = APInt(mInst.GetType(0).Bits, 0);
			usedBits.SetAllBits();
			usedBits = usedBits.ZExt(bitWidth);
			usedBits <<= mShift;
			return usedBits;
		}

		/// Get the size of the slice to be loaded in bytes.
		public int GetLoadedSize()
		{
			let sliceSize = GetUsedBits().PopCount();
			return sliceSize / 8;
		}

		/// Get the type that will be loaded for this slice.
		/// Note: This may not be the final type for the slice.
		public EVT GetLoadedType()
		{
			let ctxt = mDAG.mContext;
			return EVT.Integer(GetLoadedSize() * 8);
		}

		/// Get the alignment of the load used for this slice.
		public uint64 GetAlign()
		{
			var alignment = mOrigin.Align;
			let offset = GetOffsetFromBase();
			if (offset != 0)
				alignment = MathExtras.CommonAlignment(alignment, alignment + offset);
			return alignment;
		}

		/// Check if this slice can be rewritten with legal operations.
		public bool IsLegal()
		{
			// An invalid slice is not legal.
			if ((mOrigin == null) || (mInst == null) || (mDAG == null))
				return false;
			// Offsets are for indexed load only, we do not handle that.
			if (!mOrigin.Offset.IsUndef)
				return false;
			let tli = mDAG.mTLI;
			// Check that the type is legal.
			let sliceType = GetLoadedType();
			if (!tli.IsTypeLegal(sliceType))
				return false;
			// Check that the load is legal for this type.
			if (!tli.IsOperationLegal(ISD.LOAD, sliceType))
				return false;
			// Check that the offset can be computed.
			// 1. Check its type.
			let ptrType = mOrigin.BasePtr.Type;
			if ((ptrType == MVT.Untyped) || ptrType.IsExtended)
				return false;
			// 2. Check that it fits in the immediate.
			if (!tli.IsLegalAddImmediate((int64)GetOffsetFromBase()))
				return false;
			// 3. Check that the computation is legal.
			if (!tli.IsOperationLegal(ISD.ADD, ptrType))
				return false;
			// Check that the zext is legal if it needs one.
			let truncateType = mInst.GetType(0);
			if ((truncateType != sliceType) && !tli.IsOperationLegal(ISD.ZERO_EXTEND, truncateType))
				return false;
			return true;
		}

		/// Get the offset in bytes of this slice in the original chunk of
		/// bits.
		/// \pre DAG != nullptr.
		public uint64 GetOffsetFromBase()
		{
			let isBigEndian = mDAG.mDataLayout.mBigEndian;
			uint64 offset = (uint64)(mShift / 8);
			int tySizeInBytes = mOrigin.GetType(0).Bits / 8;
			// If Offset is bigger than TySizeInBytes, it means we are loading all
			// zeros. This should have been optimized before in the process.
			if (isBigEndian)
				offset = ((uint64)tySizeInBytes - offset) - (uint64)GetLoadedSize();
			return offset;
		}

		/// Generate the sequence of instructions to load the slice
		/// represented by this object and redirect the uses of this slice to
		/// this new sequence of instructions.
		/// \pre this->Inst && this->Origin are valid Instructions and this
		/// object passed the legal check: LoadedSlice::isLegal returned true.
		/// \return The last instruction of the sequence used to load the slice.
		public SDValue LoadSlice()
		{
			let oldBaseAddr = mOrigin.BasePtr;
			var baseAddr = oldBaseAddr;
			// Get the offset in that chunk of bytes w.r.t. the endianness.
			let offset = (int64)GetOffsetFromBase();
			if (offset != 0)
			{
				// BaseAddr = BaseAddr + Offset.
				let arithType = baseAddr.Type;
				SDLoc loc = mOrigin;
				baseAddr = mDAG.GetNode(ISD.ADD, loc, arithType, baseAddr, mDAG.GetConstant((uint64)offset, loc, arithType));
			}
			// Create the type of the loaded slice according to its size.
			let sliceType = GetLoadedType();
			// Create the load for the slice.
			var lastInst = mDAG.GetLoad(sliceType, mOrigin, mOrigin.Chain, baseAddr, mOrigin.PointerInfo.WithOffset(offset), GetAlign(), mOrigin.mMMO.mFlags);
			// If the final type is not the same as the loaded type, this means that
			// we have to pad with zero. Create a zero extend for that.
			let finalType = mInst.GetType(0);
			if (sliceType != finalType)
				lastInst = mDAG.GetNode(ISD.ZERO_EXTEND, lastInst, finalType, lastInst);
			return lastInst;
		}

		/// Check if this slice can be merged with an expensive cross register
		/// bank copy. E.g.,
		/// i = load i32
		/// f = bitcast i32 i to float
		public bool CanMergeExpensiveCrossRegisterBankCopy()
		{
			if ((mInst == null) || !mInst.HasOneUse)
				return false;
			let user = mInst.FirstUser;
			if (user.mOpcode != ISD.BITCAST)
				return false;
			let tli = mDAG.mTLI;
			let resVT = user.GetType(0);
			let resRC = tli.GetRegClassFor(resVT.Simple, false);
			let argRC = tli.GetRegClassFor(user[0].Type.Simple, false);
			if ((argRC == resRC) || !tli.IsOperationLegal(ISD.LOAD, resVT))
				return false;
			// At this point, we know that we perform a cross-register-bank copy.
			// Check if it is expensive.
			let tri = mDAG.mMF.mRegisterInfo;
			// Assume bitcasts are cheap, unless both register classes do not
			// explicitly share a common sub class.
			if ((tri == null) || (tri.GetCommonSubClass(argRC, resRC) != null))
				return false;
			// Check if it will be merged with the load.
			// 1. Check the alignment / fast memory access constraint.
			int isFast;
			if (!tli.AllowsMemoryAccess(mDAG.mContext, mDAG.mDataLayout, resVT, mOrigin.AddressSpace, GetAlign(), mOrigin.mMMO.mFlags, out isFast) || (isFast == 0))
				return false;
			// 2. Check that the load is a legal operation for that type.
			if (!tli.IsOperationLegal(ISD.LOAD, resVT))
				return false;
			// 3. Check that we do not have a zext in the way.
			if (mInst.GetType(0) != GetLoadedType())
				return false;
			return true;
		}
	}

	/// end anonymous namespace
	/// Check that all bits set in \p UsedBits form a dense region, i.e.,
	/// \p UsedBits looks like 0..0 1..1 0..0.
	bool AreUsedBitsDense(APInt usedBits)
	{
		// If all the bits are one, this is dense!
		if (usedBits.IsAllOnes)
			return true;
		// Get rid of the unused bits on the right.
		var narrowedUsedBits = usedBits.LShr(usedBits.CountTrailingZeros());
		// Get rid of the unused bits on the left.
		if (narrowedUsedBits.CountLeadingZeros() != 0)
			narrowedUsedBits = narrowedUsedBits.Trunc(narrowedUsedBits.ActiveBits);
		// Check that the chunk of bits is completely used.
		return narrowedUsedBits.IsAllOnes;
	}

	/// Check whether or not \p First and \p Second are next to each other
	/// in memory. This means that there is no hole between the bits loaded
	/// by \p First and the bits loaded by \p Second.
	bool AreSlicesNextToEachOther(LoadedSlice first, LoadedSlice second)
	{
		var usedBits = first.GetUsedBits();
		usedBits |= second.GetUsedBits();
		return AreUsedBitsDense(usedBits);
	}

	/// Adjust the \p GlobalLSCost according to the target
	/// paring capabilities and the layout of the slices.
	/// \pre \p GlobalLSCost should account for at least as many loads as
	/// there is in the slices in \p LoadedSlices.
	void AdjustCostForPairing(List<LoadedSlice> loadedSlices, ref LoadedSlice.Cost globalLSCost)
	{
		let numberOfSlices = loadedSlices.Count;
		// If there is less than 2 elements, no pairing is possible.
		if (numberOfSlices < 2)
			return;
		// Sort the slices so that elements that are likely to be next to each
		// other in memory are next to each other in the list.
		Algorithms.StableSort<LoadedSlice>(loadedSlices, scope (lhs, rhs) => lhs.GetOffsetFromBase() < rhs.GetOffsetFromBase());
		let tli = loadedSlices[0].mDAG.mTLI;
		// First (resp. Second) is the first (resp. Second) potentially candidate
		// to be placed in a paired load.
		LoadedSlice* first = null;
		LoadedSlice* second = null;
		for (int currSlice = 0; currSlice < numberOfSlices; currSlice++, first = second)
		{
			second = &loadedSlices[currSlice];
			// If First is NULL, it means we start a new pair.
			// Get to the next slice.
			if (first == null)
				continue;
			let loadedType = first.GetLoadedType();
			// If the types of the slices are different, we cannot pair them.
			if (loadedType != second.GetLoadedType())
				continue;
			// Check if the target supplies paired loads for this type.
			uint64 requiredAlignment = 0;
			if (!tli.HasPairedLoad(loadedType, ref requiredAlignment))
			{
				// move to the next pair, this type is hopeless.
				second = null;
				continue;
			}
			// Check if we meet the alignment requirement.
			if (first.GetAlign() < requiredAlignment)
				continue;
			// Check that both loads are next to each other in memory.
			if (!AreSlicesNextToEachOther(*first, *second))
				continue;
			--globalLSCost.mLoads;
			// Move to the next pair.
			second = null;
		}
	}

	/// Check the profitability of all involved LoadedSlice.
	/// Currently, it is considered profitable if there is exactly two
	/// involved slices (1) which are (2) next to each other in memory, and
	/// whose cost (\see LoadedSlice::Cost) is smaller than the original load (3).
	/// Note: The order of the elements in \p LoadedSlices may be modified, but not
	/// the elements themselves.
	/// FIXME: When the cost model will be mature enough, we can relax
	/// constraints (1) and (2).
	bool IsSlicingProfitable(List<LoadedSlice> loadedSlices, APInt usedBits, bool forCodeSize)
	{
		let numberOfSlices = loadedSlices.Count;
		if (CodeGenTuning.sStressesLoadSlicing)
			return numberOfSlices > 1;
		// Check (1).
		if (numberOfSlices != 2)
			return false;
		// Check (2).
		if (!AreUsedBitsDense(usedBits))
			return false;
		// Check (3).
		var origCost = LoadedSlice.Cost(forCodeSize);
		var globalSlicingCost = LoadedSlice.Cost(forCodeSize);
		// The original code has one big load.
		origCost.mLoads = 1;
		for (int currSlice = 0; currSlice < numberOfSlices; currSlice++)
		{
			let ls = loadedSlices[currSlice];
			// Accumulate the cost of all the slices.
			let sliceCost = LoadedSlice.Cost(ls, forCodeSize);
			globalSlicingCost += sliceCost;
			// Account as cost in the original configuration the gain obtained
			// with the current slices.
			origCost.AddSliceGain(ls);
		}
		// If the target supports paired load, adjust the cost accordingly.
		AdjustCostForPairing(loadedSlices, ref globalSlicingCost);
		return origCost > globalSlicingCost;
	}

	/// If the given load, \p LI, is used only by trunc or trunc(lshr)
	/// operations, split it in the various pieces being extracted.
	/// This sort of thing is introduced by SROA.
	/// This slicing takes care not to insert overlapping loads.
	/// \pre LI is a simple load (i.e., not an atomic or volatile load).
	bool SliceUpLoad(SDNode n)
	{
		if (mLevel < CombineLevel.AfterLegalizeDAG)
			return false;
		let ld = (LoadSDNode)n;
		if (!ld.IsSimple || !SDPattern.IsNormalLoad(ld) || !(ld.GetType(0).IsInteger))
			return false;
		// The algorithm to split up a load of a scalable vector into individual
		// elements currently requires knowing the length of the loaded type,
		// so will need adjusting to work on scalable vectors.
		if (ld.GetType(0).IsScalableVector)
			return false;
		// Keep track of already used bits to detect overlapping values.
		// In that case, we will just abort the transformation.
		var usedBits = APInt(ld.GetType(0).Bits, 0);
		let loadedSlices = scope List<LoadedSlice>();
		// Check if this load is used as several smaller chunks of bits.
		// Basically, look for uses in trunc or trunc(lshr) and record a new chain
		// of computation for each trunc.
		for (let u in ld.Uses)
		{
			// Skip the uses of the chain.
			if (u.ResNo != 0)
				continue;
			var user = u.mUser;
			int shift = 0;
			// Check if this is a trunc(lshr).
			if ((user.mOpcode == ISD.SRL) && user.HasOneUse && (user[1].mNode is ConstantSDNode))
			{
				shift = (int)user.GetConstantOperand(1);
				user = user.FirstUser;
			}
			// At this point, User is a Truncate, iff we encountered, trunc or
			// trunc(lshr).
			if (user.mOpcode != ISD.TRUNCATE)
				return false;
			// The width of the type must be a power of 2 and greater than 8-bits.
			// Otherwise the load cannot be represented in LLVM IR.
			// Moreover, if we shifted with a non-8-bits multiple, the slice
			// will be across several bytes. We do not support that.
			int width = user.GetType(0).Bits;
			if ((width < 8) || !MathExtras.IsPowerOf2((uint32)width) || ((shift & 0x7) != 0))
				return false;
			// Build the slice for this chain of computations.
			let ls = LoadedSlice(user, ld, shift, mDAG);
			let currentUsedBits = ls.GetUsedBits();
			// Check if this slice overlaps with another.
			if ((currentUsedBits & usedBits) != 0)
				return false;
			// Update the bits used globally.
			usedBits |= currentUsedBits;
			// Check if the new slice would be legal.
			if (!ls.IsLegal())
				return false;
			// Record the slice.
			loadedSlices.Add(ls);
		}
		// Abort slicing if it does not seem to be profitable.
		if (!IsSlicingProfitable(loadedSlices, usedBits, mForCodeSize))
			return false;
		// Rewrite each chain to use an independent load.
		// By construction, each chain can be represented by a unique load.
		// Prepare the argument for the new token factor for all the slices.
		let argChains = scope List<SDValue>();
		for (let ls in loadedSlices)
		{
			var sliceInst = ls.LoadSlice();
			CombineTo(ls.mInst, sliceInst, true);
			if (sliceInst.Opcode != ISD.LOAD)
				sliceInst = sliceInst[0];
			argChains.Add(sliceInst.GetValue(1));
		}
		let chain = mDAG.GetNode(ISD.TokenFactor, ld, MVT.Other, argChains);
		mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 1), chain);
		AddToWorklist(chain.mNode);
		return true;
	}

	/// Check to see if V is (and load (ptr), imm), where the load is having
	/// specific bytes cleared out.  If so, return the byte size being masked out
	/// and the shift amount.
	(int, int) CheckForMaskedLoad(SDValue v, SDValue ptr, SDValue chain)
	{
		var result = (0, 0);
		// Check for the structure we're looking for.
		if ((v.mNode.mOpcode != ISD.AND) || !(v.mNode[1].mNode is ConstantSDNode) || !SDPattern.IsNormalLoad(v.mNode[0].mNode))
			return result;
		// Check the chain and pointer.
		let ld = (LoadSDNode)v.mNode[0].mNode;
		if (ld.BasePtr != ptr)
			return result;
		// Not from same pointer.
		// This only handles simple types.
		if ((v.Type != MVT.i16) && (v.Type != MVT.i32) && (v.Type != MVT.i64))
			return result;
		// Check the constant mask.  Invert it so that the bits being masked out are
		// 0 and the bits being kept are 1.  Use getSExtValue so that leading bits
		// follow the sign bit for uniformity.
		uint64 notMask = (uint64)~((ConstantSDNode)v.mNode[1].mNode).SExtValue;
		var notMaskLZ = MathExtras.CountLeadingZeros(notMask);
		if ((notMaskLZ & 7) != 0)
			return result;
		// Must be multiple of a byte.
		let notMaskTZ = MathExtras.CountTrailingZeros(notMask);
		if ((notMaskTZ & 7) != 0)
			return result;
		// Must be multiple of a byte.
		if (notMaskLZ == 64)
			return result;
		// All zero mask.
		// See if we have a continuous run of bits.  If so, we have 0*1+0*
		if (((MathExtras.CountTrailingOnes(notMask >> notMaskTZ) + notMaskTZ) + notMaskLZ) != 64)
			return result;
		// Adjust NotMaskLZ down to be from the actual size of the int instead of i64.
		if ((v.Type != MVT.i64) && (notMaskLZ != 0))
			notMaskLZ -= 64 - v.Bits;
		int maskedBytes = ((v.Bits - notMaskLZ) - notMaskTZ) / 8;
		switch (maskedBytes)
		{
		case 1, 2, 4:
			break;
		default:
			return result;
		// All one mask, or 5-byte mask.
		}
		// Verify that the first bit starts at a multiple of mask so that the access
		// is aligned the same as the access width.
		if ((notMaskTZ != 0) && (((notMaskTZ / 8) % maskedBytes) != 0))
			return result;
		// For narrowing to be valid, it must be the case that the load the
		// immediately preceding memory operation before the store.
		if (ld == chain.mNode)
		{
		}
		else if ((chain.mNode.mOpcode == ISD.TokenFactor) && SDValue(ld, 1).HasOneUse)
		{
			// LD has only 1 chain use so they are no indirect dependencies.
			if (!ld.IsOperandOf(chain.mNode))
				return result;
		}
		else
			return result;
		// Fail.
		result.0 = maskedBytes;
		result.1 = notMaskTZ / 8;
		return result;
	}

	/// Check to see if IVal is something that provides a value as specified by
	/// MaskInfo. If so, replace the specified store with a narrower store of
	/// truncated IVal.
	SDValue ShrinkLoadReplaceStoreWithStore((int, int) maskInfo, SDValue iVal, StoreSDNode st, DAGCombiner dc)
	{
		var iVal;
		let numBytes = maskInfo.0;
		let byteShift = maskInfo.1;
		let dag = dc.mDAG;
		// Check to see if IVal is all zeros in the part being masked in by the 'or'
		// that uses this.  If not, this is not a replacement.
		let mask = ~APInt.BitsSet(iVal.Bits, byteShift * 8, (byteShift + numBytes) * 8);
		if (!dag.MaskedValueIsZero(iVal, mask))
			return default;
		// Check that it is legal on the target to do this.  It is legal if the new
		// VT we're shrinking to (i8/i16/i32) is legal or we're still before type
		// legalization. If the source type is legal, but the store type isn't, see
		// if we can use a truncating store.
		let type = MVT.Integer(numBytes * 8);
		let tli = dag.mTLI;
		bool useTruncStore = false;
		if (dc.IsTypeLegal(type))
			useTruncStore = false;
		else if (tli.IsTypeLegal(iVal.Type) && tli.IsTruncStoreLegal(iVal.Type, type))
			useTruncStore = true;
		else
			return default;
		// Can't do this for indexed stores.
		if (st.IsIndexed)
			return default;
		// Check that the target doesn't think this is a bad idea.
		if ((st.mMMO != null) && !tli.AllowsMemoryAccess(dag.mContext, dag.mDataLayout, type, st.mMMO, ?))
			return default;
		// Okay, we can do this!  Replace the 'St' store with a store of IVal that is
		// shifted by ByteShift and truncated down to NumBytes.
		if (byteShift != 0)
		{
			SDLoc loc = iVal;
			iVal = dag.GetNode(ISD.SRL, loc, iVal.Type, iVal, dag.GetShiftAmountConstant((uint64)(byteShift * 8), iVal.Type, loc));
		}
		// Figure out the offset for the store and the alignment of the access.
		int stOffset = 0;
		if (!dag.mDataLayout.mBigEndian)
			stOffset = byteShift;
		else
			stOffset = (iVal.Type.StoreSize - byteShift) - numBytes;
		var ptr = st.BasePtr;
		if (stOffset != 0)
		{
			SDLoc loc = iVal;
			ptr = dag.GetMemBasePlusOffset(ptr, (uint64)stOffset, loc);
		}
		if (useTruncStore)
			return dag.GetTruncStore(st.Chain, st, iVal, ptr, st.PointerInfo.WithOffset(stOffset), type, st.BaseAlign);
		// Truncate down to the new size.
		iVal = dag.GetNode(ISD.TRUNCATE, iVal, type, iVal);
		return dag.GetStore(st.Chain, st, iVal, ptr, st.PointerInfo.WithOffset(stOffset), st.BaseAlign);
	}

	/// Look for sequence of load / op / store where op is one of 'or', 'xor', and
	/// 'and' of immediates. If 'op' is only touching some of the loaded bits, try
	/// narrowing the load and store if it would end up being a win for performance
	/// or code size.
	SDValue ReduceLoadOpStoreWidth(SDNode n)
	{
		let st = (StoreSDNode)n;
		if (!st.IsSimple)
			return default;
		let chain = st.Chain;
		let value = st.Val;
		let ptr = st.BasePtr;
		let type = value.Type;
		if (st.IsTruncatingStore || type.IsVector)
			return default;
		int32 opc = value.Opcode;
		if (((opc != ISD.OR) && (opc != ISD.XOR) && (opc != ISD.AND)) || !value.HasOneUse)
			return default;
		// If this is "store (or X, Y), P" and X is "(and (load P), cst)", where cst
		// is a byte mask indicating a consecutive number of bytes, check to see if
		// Y is known to provide just those bytes.  If so, we try to replace the
		// load + replace + store sequence with a single (narrower) store, which makes
		// the load dead.
		if ((opc == ISD.OR) && CodeGenTuning.sEnableShrinkLoadStore)
		{
			(int, int) maskedLoad = default;
			maskedLoad = CheckForMaskedLoad(value[0], ptr, chain);
			if (maskedLoad.0 != 0)
			{
				let newST = ShrinkLoadReplaceStoreWithStore(maskedLoad, value[1], st, this);
				if (newST.IsValid)
					return newST;
			}
			// Or is commutative, so try swapping X and Y.
			maskedLoad = CheckForMaskedLoad(value[1], ptr, chain);
			if (maskedLoad.0 != 0)
			{
				let newST = ShrinkLoadReplaceStoreWithStore(maskedLoad, value[0], st, this);
				if (newST.IsValid)
					return newST;
			}
		}
		if (!CodeGenTuning.sEnableReduceLoadStoreWidth || (value[1].Opcode != ISD.Constant))
			return default;
		var n0 = value[0];
		if (SDPattern.IsNormalLoad(n0.mNode) && n0.HasOneUse && (chain == SDValue(n0.mNode, 1)))
		{
			let ld = (LoadSDNode)n0.mNode;
			if ((ld.BasePtr != ptr) || (ld.PointerInfo.mAddressSpace != st.PointerInfo.mAddressSpace))
				return default;
			// Find the type NewVT to narrow the load / op / store to.
			let n1 = value[1];
			int bitWidth = n1.Bits;
			var imm = n1.mNode.AsAPIntValue;
			if (opc == ISD.AND)
				imm.FlipAllBits();
			if ((imm == 0) || imm.IsAllOnes)
				return default;
			// Find least/most significant bit that need to be part of the narrowed
			// operation. We assume target will need to address/access full bytes, so
			// we make sure to align LSB and MSB at byte boundaries.
			int bitsPerByteMask = 7;
			int lsb = imm.CountTrailingZeros() & ~bitsPerByteMask;
			int msb = (imm.ActiveBits - 1) | bitsPerByteMask;
			int newBW = (int)MathExtras.NextPowerOf2((uint64)(msb - lsb));
			var newVT = EVT.Integer(newBW);
			// The narrowing should be profitable, the load/store operation should be
			// legal (or custom) and the store size should be equal to the NewVT width.
			while ((newBW < bitWidth) && ((newVT.StoreSizeInBits != newBW) || !mTLI.IsOperationLegalOrCustom(opc, newVT) || !mTLI.IsNarrowingProfitable(n, type, newVT)))
			{
				newBW = (int)MathExtras.NextPowerOf2((uint64)newBW);
				newVT = EVT.Integer(newBW);
			}
			if (newBW >= bitWidth)
				return default;
			// If we come this far NewVT/NewBW reflect a power-of-2 sized type that is
			// large enough to cover all bits that should be modified. This type might
			// however be larger than really needed (such as i32 while we actually only
			// need to modify one byte). Now we need to find our how to align the memory
			// accesses to satisfy preferred alignments as well as avoiding to access
			// memory outside the store size of the orignal access.
			int vtStoreSize = type.StoreSizeInBits;
			// Let ShAmt denote amount of bits to skip, counted from the least
			// significant bits of Imm. And let PtrOff how much the pointer needs to be
			// offsetted (in bytes) for the new access.
			int shAmt = 0;
			uint64 ptrOff = 0;
			for (; (shAmt + newBW) <= vtStoreSize; shAmt += 8)
			{
				// Make sure the range [ShAmt, ShAmt+NewBW) cover both LSB and MSB.
				if (shAmt > lsb)
					return default;
				if ((shAmt + newBW) < msb)
					continue;
				// Calculate PtrOff.
				int ptrAdjustmentInBits = mDAG.mDataLayout.mBigEndian ? ((vtStoreSize - newBW) - shAmt) : shAmt;
				ptrOff = (uint64)(ptrAdjustmentInBits / 8);
				// Now check if narrow access is allowed and fast, considering alignments.
				int isFast;
				let newAlign = MathExtras.CommonAlignment(ld.Align, ptrOff);
				if (mTLI.AllowsMemoryAccess(mDAG.mContext, mDAG.mDataLayout, newVT, ld.AddressSpace, newAlign, ld.mMMO.mFlags, out isFast) && (isFast != 0))
					break;
			}
			// If loop above did not find any accepted ShAmt we need to exit here.
			if ((shAmt + newBW) > vtStoreSize)
				return default;
			var newImm = imm.LShr(shAmt).Trunc(newBW);
			if (opc == ISD.AND)
				newImm.FlipAllBits();
			let newAlign = MathExtras.CommonAlignment(ld.Align, ptrOff);
			let newPtr = mDAG.GetMemBasePlusOffset(ptr, ptrOff, ld);
			let newLD = mDAG.GetLoad(newVT, n0, ld.Chain, newPtr, ld.PointerInfo.WithOffset((int64)ptrOff), newAlign, ld.mMMO.mFlags, ld.AAInfo);
			let newVal = mDAG.GetNode(opc, value, newVT, newLD, mDAG.GetConstant(newImm, value, newVT));
			let newST = mDAG.GetStore(chain, n, newVal, newPtr, st.PointerInfo.WithOffset((int64)ptrOff), newAlign);
			AddToWorklist(newPtr.mNode);
			AddToWorklist(newLD.mNode);
			AddToWorklist(newVal.mNode);
			let deadNodes = scope WorklistRemover(this);
			mDAG.ReplaceAllUsesOfValueWith(n0.GetValue(1), newLD.GetValue(1));
			return newST;
		}
		return default;
	}

	/// For a given floating point load / store pair, if the load value isn't used
	/// by any other operations, then consider transforming the pair to integer
	/// load / store operations if the target deems the transformation profitable.
	SDValue TransformFPLoadStorePair(SDNode n)
	{
		let st = (StoreSDNode)n;
		var value = st.Val;
		if (SDPattern.IsNormalStore(st) && SDPattern.IsNormalLoad(value.mNode) && value.HasOneUse)
		{
			let ld = (LoadSDNode)value.mNode;
			let type = ld.mMemoryVT;
			if (!type.IsSimple || !type.IsFloatingPoint || (type != st.mMemoryVT) || ld.IsNonTemporal || st.IsNonTemporal || (ld.PointerInfo.mAddressSpace != 0) ||
				(st.PointerInfo.mAddressSpace != 0))
				return default;
			let vtSize = type.Bits;
			int fastLD = 0;
			int fastST = 0;
			let intVT = EVT.Integer(vtSize);
			if (!mTLI.IsOperationLegal(ISD.LOAD, intVT) || !mTLI.IsOperationLegal(ISD.STORE, intVT) || !mTLI.IsDesirableToTransformToIntegerOp(ISD.LOAD, type) ||
				!mTLI.IsDesirableToTransformToIntegerOp(ISD.STORE, type) || !mTLI.AllowsMemoryAccess(mDAG.mContext, mDAG.mDataLayout, intVT, ld.mMMO, out fastLD) ||
				!mTLI.AllowsMemoryAccess(mDAG.mContext, mDAG.mDataLayout, intVT, st.mMMO, out fastST) || (fastLD == 0) || (fastST == 0))
				return default;
			let newLD = mDAG.GetLoad(intVT, value, ld.Chain, ld.BasePtr, ld.mMMO);
			let newST = mDAG.GetStore(st.Chain, n, newLD, st.BasePtr, st.mMMO);
			AddToWorklist(newLD.mNode);
			AddToWorklist(newST.mNode);
			let deadNodes = scope WorklistRemover(this);
			mDAG.ReplaceAllUsesOfValueWith(value.GetValue(1), newLD.GetValue(1));
			return newST;
		}
		return default;
	}

	/// This is a helper function for visitMUL to check the profitability
	/// of folding (mul (add x, c1), c2) -> (add (mul x, c2), c1*c2).
	/// MulNode is the original multiply, AddNode is (add x, c1),
	/// and ConstNode is c2.
	/// If the (add x, c1) has multiple uses, we could increase
	/// the number of adds if we make this transformation.
	/// It would only be worth doing this if we can remove a
	/// multiply in the process. Check for that here.
	/// To illustrate:
	///     (A + c1) * c3
	///     (A + c2) * c3
	/// We're checking for cases where we have common "c3 * A" expressions.
	bool IsMulAddWithConstProfitable(SDNode mulNode, SDValue addNode, SDValue constNode)
	{
		// If the add only has one use, and the target thinks the folding is
		// profitable or does not lead to worse code, this would be OK to do.
		if (addNode.mNode.HasOneUse && mTLI.IsMulAddWithConstProfitable(addNode, constNode))
			return true;
		// Walk all the users of the constant with which we're multiplying.
		for (let user in constNode.mNode.Users)
		{
			if (user == mulNode)
				continue;
			if (user.mOpcode == ISD.MUL)
			{
				// We have another multiply use.
				SDNode otherOp = null;
				let mulVar = addNode[0].mNode;
				// OtherOp is what we're multiplying against the constant.
				if (user[0] == constNode)
					otherOp = user[1].mNode;
				else
					otherOp = user[0].mNode;
				// Check to see if multiply is with the same operand of our "add".
				//     ConstNode  = CONST
				//     User = ConstNode * A  <-- visiting User. OtherOp is A.
				//     ...
				//     AddNode  = (A + c1)  <-- MulVar is A.
				//         = AddNode * ConstNode   <-- current visiting instruction.
				// If we make this transformation, we will have a common
				// multiply (ConstNode * A) that we can save.
				if (otherOp == mulVar)
					return true;
				// Now check to see if a future expansion will give us a common
				// multiply.
				//     ConstNode  = CONST
				//     AddNode    = (A + c1)
				//     ...   = AddNode * ConstNode <-- current visiting instruction.
				//     ...
				//     OtherOp = (A + c2)
				//     User    = OtherOp * ConstNode <-- visiting User.
				// If we make this transformation, we will have a common
				// multiply (CONST * A) after we also do the same transformation
				// to the "t2" instruction.
				if ((otherOp.mOpcode == ISD.ADD) && mDAG.IsConstantIntBuildVectorOrConstantInt(otherOp[1]) && (otherOp[0].mNode == mulVar))
					return true;
			}
		}
		// Didn't find a case where this would be profitable.
		return false;
	}
}
