// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/ExpandMemCmp.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.CodeGen;

/// Expands memcmp() calls into optimally-sized loads and compares for the target.
class ExpandMemCmpPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let library = analyses.Get<TargetLibraryInfo>(func);
		let target = analyses.Get<TargetTransformInfo>(func);
		let summary = scope ProfileSummaryInfo(func.mModule);
		let frequencies = summary.HasProfileSummary ? analyses.Get<BlockFrequencyInfo>(func) : null;
		bool changed = false;
		// If changes were made, restart the function from the beginning, since
		// the structure of the function was changed.
		while (RunOnce(func, library, target, summary, frequencies))
			changed = true;
		if (!changed)
			return PreservedAnalyses.All();
		for (var block = func.mFirst; block != null; block = block.mNext)
			Local.SimplifyInstructionsInBlock(block);
		return PreservedAnalyses.None();
	}

	static bool RunOnce(IRFunction func, TargetLibraryInfo library, TargetTransformInfo target, ProfileSummaryInfo summary, BlockFrequencyInfo frequencies)
	{
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call == null) || (call.mOpcode != .Call) || (call.CalledFunction == null))
					continue;
				if (library.GetLibFunc(call, let which) && ((which == .Memcmp) || (which == .Bcmp)) &&
					Expand(call, target, summary, frequencies, which == .Bcmp))
					return true;
			}
		}
		return false;
	}

	/// This function checks to see if an expansion of memcmp can be generated.
	/// It checks for constant compare size that is less than the max inline size.
	/// If an expansion cannot occur, returns false to leave as a library call.
	/// Otherwise, the library call is replaced with a new IR instruction sequence.
	/// We want to transform:
	/// %call = call signext i32 @memcmp(i8* %0, i8* %1, i64 15)
	/// To:
	/// loadbb:
	///  %4 = load i64, i64* %2
	///  %5 = load i64, i64* %3
	///  %6 = call i64 @llvm.bswap.i64(i64 %4)
	///  %7 = call i64 @llvm.bswap.i64(i64 %5)
	///  %9 = icmp eq i64 %6, %7
	///  br i1 %9, label %loadbb1, label %res_block
	/// res_block:                                        ; preds = %loadbb1, %loadbb
	///  %phi.src1 = phi i64 [ %6, %loadbb ], [ %22, %loadbb1 ]
	///  %phi.src2 = phi i64 [ %7, %loadbb ], [ %23, %loadbb1 ]
	///  %10 = icmp ult i64 %phi.src1, %phi.src2
	///  %11 = select i1 %10, i32 -1, i32 1
	///  br label %endblock
	/// loadbb1:                                          ; preds = %loadbb
	///  ... the same with the next bytes
	/// endblock:                                         ; preds = %res_block, %loadbb1
	///  %phi.res = phi i32 [ 0, %loadbb1 ], [ %11, %res_block ]
	///  ret i32 %phi.res
	static bool Expand(CallBase call, TargetTransformInfo target, ProfileSummaryInfo summary, BlockFrequencyInfo frequencies, bool isBCmp)
	{
		// Early exit from expansion if -Oz.
		if (call.Func.HasMinSize)
			return false;
		// Early exit from expansion if size is not a constant.
		let size = call.GetOperand(2) as ConstantInt;
		if ((size == null) || size.mValue.IsZero)
			return false;

		// TTI call to check if target would like to expand memcmp. Also, get the
		// available load sizes.
		let isUsedForZeroCmp = isBCmp || ValueTracking.IsOnlyUsedInZeroEqualityComparison(call);
		let options = scope MemCmpExpansionOptions();
		target.EnableMemCmpExpansion(summary.ShouldOptimizeForSize(call.mParent, frequencies), isUsedForZeroCmp, options);
		if (!options.IsEnabled)
			return false;
		if (CodeGenTuning.sMemcmpLoadsPerBlock != null)
			options.mNumLoadsPerBlock = CodeGenTuning.sMemcmpLoadsPerBlock.Value;
		options.mMaxNumLoads = (summary.ShouldOptimizeForSize(call.mParent, frequencies) ? CodeGenTuning.sMaxLoadsPerMemcmpForSize : CodeGenTuning.sMaxLoadsPerMemcmp) ??
			options.mMaxNumLoads;

		let expansion = scope MemCmpExpansion(call, size.mValue.ZExtValue, options, isUsedForZeroCmp);
		// Don't expand if this will require more loads than desired by the target.
		if (expansion.NumLoads == 0)
			return false;
		let result = expansion.GetMemCmpExpansion();
		if (result != null)
		{
			// Replace call with result of expansion and erase call.
			call.ReplaceAllUsesWith(result);
			call.EraseFromParent();
		}
		return true;
	}
}

/// This class provides helper functions to expand a memcmp library call into an
/// inline expansion.
class MemCmpExpansion
{
	/// The size of the load for this block and the offset of this load from the base pointer, in bytes.
	///
	/// Represents the decomposition in blocks of the expansion. For example,
	/// comparing 33 bytes on X86+sse can be done with 2x16-byte loads and
	/// 1x1-byte load, which would be represented as [{16, 0}, {16, 16}, {1, 32}.
	struct LoadEntry : this(int mSize, int mOffset);

	CallBase mCall;
	Context mContext;
	DataLayout mLayout;
	FoldingBuilder mBuilder ~ delete _;
	int mSize;
	int mMaxLoadSize;
	int mLoadsPerBlockForZeroCmp;
	bool mIsUsedForZeroCmp;
	List<LoadEntry> mLoads = new .() ~ delete _;

	BasicBlock mResultBlock;
	PHINode mPhiSrc1;
	PHINode mPhiSrc2;
	List<BasicBlock> mLoadCmpBlocks = new .() ~ delete _;
	BasicBlock mEndBlock;
	PHINode mPhiRes;

	public int NumLoads => mLoads.Count;

	int NumBlocks => mIsUsedForZeroCmp ? (NumLoads + mLoadsPerBlockForZeroCmp - 1) / mLoadsPerBlockForZeroCmp : NumLoads;

	// Decomposition

	/// Leaves result empty if there would be too many loads.
	static void ComputeGreedyLoadSequence(int size, List<int> loadSizes, int maxNumLoads, List<LoadEntry> result)
	{
		var size;
		int offset = 0;
		for (let loadSize in loadSizes)
		{
			if (size == 0)
				break;
			if (loadSize > size)
				continue;
			let count = size / loadSize;
			if (result.Count + count > maxNumLoads)
			{
				// Do not expand if the total number of loads is larger than what the
				// target allows. Note that it's important that we exit before completing
				// the expansion to avoid using a ton of memory to store the expansion for
				// large sizes.
				result.Clear();
				return;
			}
			for (int i < count)
			{
				result.Add(.(loadSize, offset));
				offset += loadSize;
			}
			size %= loadSize;
		}
	}

	static void ComputeOverlappingLoadSequence(int size, int maxLoadSize, int maxNumLoads, List<LoadEntry> result)
	{
		// These are already handled by the greedy approach.
		if ((size < 2) || (maxLoadSize < 2))
			return;
		// We try to do as many non-overlapping loads as possible starting from the
		// beginning.
		let count = size / maxLoadSize;
		// There remain 0 to (MaxLoadSize - 1) bytes to load, this will be done with
		// an overlapping load.
		// Bail if we do not need an overloapping store, this is already handled by
		// the greedy approach.
		// Bail if the number of loads (non-overlapping + potential overlapping one)
		// is larger than the max allowed.
		if ((size % maxLoadSize == 0) || (count + 1 > maxNumLoads))
			return;
		// Add non-overlapping loads.
		for (int i < count)
			result.Add(.(maxLoadSize, i * maxLoadSize));
		// Add the last overlapping load.
		result.Add(.(maxLoadSize, size - maxLoadSize));
	}

	/// Merges allowed subsequences into single loads of allowed sizes. If it is for zero
	/// comparison or if no allowed tail expansions are specified, we exit early.
	void OptimiseLoadSequence(MemCmpExpansionOptions options)
	{
		if (mIsUsedForZeroCmp || options.mAllowedTailExpansions.IsEmpty)
			return;
		while (mLoads.Count >= 2)
		{
			let last = mLoads[mLoads.Count - 1];
			let previous = mLoads[mLoads.Count - 2];
			let size = last.mSize + previous.mSize;
			// Exit the loop if the two sequences are not contiguous
			if ((previous.mOffset + previous.mSize != last.mOffset) || !options.mAllowedTailExpansions.Contains(size))
				break;
			// Remove the last two sequences and replace with the combined sequence
			mLoads.PopBack();
			mLoads.PopBack();
			mLoads.Add(.(size, previous.mOffset));
		}
	}

	public this(CallBase call, uint64 size, MemCmpExpansionOptions options, bool isUsedForZeroCmp)
	{
		mCall = call;
		mContext = call.Context;
		mLayout = call.DataLayout;
		mBuilder = new FoldingBuilder(call);
		mLoadsPerBlockForZeroCmp = options.mNumLoadsPerBlock;
		mIsUsedForZeroCmp = isUsedForZeroCmp;
		// No target takes that many loads.
		if (size > int32.MaxValue)
			return;
		mSize = (int)size;
		// Scale the max size down if the target can load more bytes than we need.
		for (let loadSize in options.mLoadSizes)
		{
			mMaxLoadSize = loadSize;
			if (loadSize <= mSize)
				break;
		}
		// Compute the decomposition.
		ComputeGreedyLoadSequence(mSize, options.mLoadSizes, options.mMaxNumLoads, mLoads);
		// If we allow overlapping loads and the load sequence is not already optimal,
		// use overlapping loads.
		if (options.mAllowOverlappingLoads && (mLoads.IsEmpty || (mLoads.Count > 2)))
		{
			let overlapping = scope List<LoadEntry>();
			ComputeOverlappingLoadSequence(mSize, mMaxLoadSize, options.mMaxNumLoads, overlapping);
			if (!overlapping.IsEmpty && (mLoads.IsEmpty || (overlapping.Count < mLoads.Count)))
			{
				mLoads.Clear();
				mLoads.AddRange(overlapping);
			}
		}
		OptimiseLoadSequence(options);
	}

	// Blocks

	BasicBlock CreateBlock(StringView name)
	{
		let block = new BasicBlock(mContext);
		mEndBlock.mFunc.Insert(block, mEndBlock);
		block.SetName(name);
		return block;
	}

	/// A source of the call with an offset, and its alignment.
	Value GetAddress(int operand, int offset, out uint64 alignment)
	{
		let source = mCall.GetOperand(operand);
		alignment = source.GetPointerAlignment(mLayout);
		if (offset == 0)
			return source;
		alignment = MathExtras.CommonAlignment(alignment, (uint64)offset);
		return mBuilder.CreateGEP(mContext.Int8Type, source, scope Value[](mBuilder.GetInt64((uint64)offset)));
	}

	/// Creates a constant or a load.
	Value LoadFrom(Value address, IRType type, uint64 alignment)
	{
		if (let constant = address as Constant)
		{
			let value = ConstantFolding.ConstantFoldLoadFromConstPtr(constant, type, mLayout);
			if (value != null)
				return value;
		}
		return mBuilder.Load(type, address, alignment);
	}

	/// Loads both sources, swaps the bytes if swapType is given and extends to cmpType if that is given.
	void GetLoadPair(IRType loadType, IRType swapType, IRType cmpType, int offset, out Value lhs, out Value rhs)
	{
		let leftAddress = GetAddress(0, offset, let leftAlign);
		let rightAddress = GetAddress(1, offset, let rightAlign);
		lhs = LoadFrom(leftAddress, loadType, leftAlign);
		rhs = LoadFrom(rightAddress, loadType, rightAlign);
		if (swapType != null)
		{
			// Zero extend if Byte Swap intrinsic has different type
			if (loadType != swapType)
			{
				lhs = mBuilder.CreateZExt(lhs, swapType);
				rhs = mBuilder.CreateZExt(rhs, swapType);
			}
			// Swap bytes. Upstream does not fold these.
			let swap = Intrinsic.Get(.Bswap).Declare(mCall.Module, swapType);
			lhs = mBuilder.Call(swap, scope Value[](lhs));
			rhs = mBuilder.Call(swap, scope Value[](rhs));
		}
		// Zero extend if required.
		if ((cmpType != null) && (cmpType != lhs.mType))
		{
			lhs = mBuilder.CreateZExt(lhs, cmpType);
			rhs = mBuilder.CreateZExt(rhs, cmpType);
		}
	}

	/// The integer type for a number of bytes, rounded up to a power of 2.
	IRType GetPowerOf2Type(int bytes) => mContext.GetInt((int)MathExtras.PowerOf2Ceil((uint64)bytes) * 8);

	/// This function creates the IR instructions for loading and comparing 1 byte.
	/// It loads 1 byte from each source of the memcmp parameters with the given
	/// offset. It then subtracts the two loaded values and adds this result to the
	/// final phi node for selecting the memcmp result.
	void EmitLoadCompareByteBlock(int index, int offset)
	{
		let block = mLoadCmpBlocks[index];
		mBuilder.SetInsertPoint(block);
		GetLoadPair(mContext.Int8Type, null, mContext.Int32Type, offset, let lhs, let rhs);
		let diff = mBuilder.CreateSub(lhs, rhs);
		mPhiRes.AddIncoming(diff, block);
		if (index < mLoadCmpBlocks.Count - 1)
		{
			// Early exit branch if difference found to EndBlock. Otherwise, continue to
			// next LoadCmpBlock,
			let compare = mBuilder.CreateICmpNE(diff, Constant.NullValue(diff.mType));
			mBuilder.CondBr(compare, mEndBlock, mLoadCmpBlocks[index + 1]);
		}
		else
			// The last block has an unconditional branch to EndBlock.
			mBuilder.Br(mEndBlock);
	}

	/// Generate an equality comparison for one or more pairs of loaded values.
	/// This is used in the case where the memcmp() call is compared equal or not
	/// equal to zero.
	Value GetCompareLoadPairs(int blockIndex, ref int loadIndex)
	{
		let numLoads = Math.Min(NumLoads - loadIndex, mLoadsPerBlockForZeroCmp);
		// For a single-block expansion, start inserting before the memcmp call.
		if (mLoadCmpBlocks.IsEmpty)
			mBuilder.SetInsertPoint(mCall);
		else
			mBuilder.SetInsertPoint(mLoadCmpBlocks[blockIndex]);

		if (numLoads == 1)
		{
			// If there's only one load per block, we just compare the loaded values.
			let entry = mLoads[loadIndex++];
			GetLoadPair(mContext.GetInt(entry.mSize * 8), null, null, entry.mOffset, let lhs, let rhs);
			return mBuilder.CreateICmpNE(lhs, rhs);
		}

		// If we have multiple loads per block, we need to generate a composite
		// comparison using xor+or. The type for the combinations is the largest load
		// type.
		let maxLoadType = mContext.GetInt(mMaxLoadSize * 8);
		let values = scope List<Value>();
		for (int i < numLoads)
		{
			let entry = mLoads[loadIndex++];
			GetLoadPair(mContext.GetInt(entry.mSize * 8), null, maxLoadType, entry.mOffset, let lhs, let rhs);
			values.Add(mBuilder.CreateZExt(mBuilder.CreateXor(lhs, rhs), maxLoadType));
		}
		// Pairwise OR the results until one result left.
		while (values.Count != 1)
		{
			int count = 0;
			for (int i = 0; i < values.Count - 1; i += 2)
				values[count++] = mBuilder.CreateOr(values[i], values[i + 1]);
			if (values.Count % 2 != 0)
				values[count++] = values.Back;
			values.Resize(count);
		}
		return mBuilder.CreateICmpNE(values[0], Constant.NullValue(maxLoadType));
	}

	/// Ends the current block: goes to the result block when a difference was found, else to the next one.
	void EmitEarlyExit(int index, Value condition, bool exitsIfTrue)
	{
		let isLast = index == mLoadCmpBlocks.Count - 1;
		let next = isLast ? mEndBlock : mLoadCmpBlocks[index + 1];
		let branch = mBuilder.CondBr(condition, exitsIfTrue ? mResultBlock : next, exitsIfTrue ? next : mResultBlock);
		ProfData.SetUnknownIfProfiled(branch, "expand-memcmp", mCall.Func);
		// Add a phi edge for the last LoadCmpBlock to Endblock with a value of 0
		// since early exit to ResultBlock was not taken (no difference was found in
		// any of the bytes).
		if (isLast)
			mPhiRes.AddIncoming(mBuilder.GetInt32(0), mLoadCmpBlocks[index]);
	}

	/// This function creates the IR intructions for loading and comparing using the
	/// given LoadSize. It loads the number of bytes specified by LoadSize from each
	/// source of the memcmp parameters. If a difference is found, it branches
	/// with an early exit to the ResultBlock for calculating which source was
	/// larger. Otherwise, it falls through to the either the next LoadCmpBlock or
	/// the EndBlock if this is the last LoadCmpBlock. Loading 1 byte is handled with
	/// a special case through EmitLoadCompareByteBlock. The special handling can
	/// simply subtract the loaded values and add it to the result phi node.
	void EmitLoadCompareBlock(int index)
	{
		// There is one load per block in this case.
		let entry = mLoads[index];
		if (entry.mSize == 1)
		{
			EmitLoadCompareByteBlock(index, entry.mOffset);
			return;
		}
		let maxLoadType = mContext.GetInt(Math.Max(mMaxLoadSize, (int)MathExtras.PowerOf2Ceil((uint64)entry.mSize)) * 8);
		let block = mLoadCmpBlocks[index];
		mBuilder.SetInsertPoint(block);
		GetLoadPair(mContext.GetInt(entry.mSize * 8), mLayout.mBigEndian ? null : GetPowerOf2Type(entry.mSize), maxLoadType, entry.mOffset, let lhs,
			let rhs);
		// Add the loaded values to the phi nodes for calculating memcmp result.
		mPhiSrc1.AddIncoming(lhs, block);
		mPhiSrc2.AddIncoming(rhs, block);
		EmitEarlyExit(index, mBuilder.CreateICmpEQ(lhs, rhs), false);
	}

	/// This function populates the ResultBlock with a sequence to calculate the
	/// memcmp result. It compares the two loaded source values and returns -1 if
	/// src1 < src2 and 1 if src1 > src2.
	void EmitMemCmpResultBlock()
	{
		mBuilder.SetInsertPoint(mResultBlock);
		// Special case: if memcmp result is used in a zero equality, result does not
		// need to be calculated and can simply return 1.
		Value result = mBuilder.GetInt32(1);
		if (!mIsUsedForZeroCmp)
		{
			let compare = mBuilder.CreateICmpULT(mPhiSrc1, mPhiSrc2);
			result = mBuilder.CreateSelect(compare, Constant.AllOnesValue(mContext.Int32Type), result);
			if (let select = result as Instruction)
				ProfData.SetUnknownIfProfiled(select, "expand-memcmp", mCall.Func);
		}
		mPhiRes.AddIncoming(result, mResultBlock);
		mBuilder.Br(mEndBlock);
	}

	/// A memcmp expansion that only has one block of load and compare can bypass
	/// the compare, branch, and phi IR that is required in the general case.
	/// This function also analyses users of memcmp, and if there is only one user
	/// from which we can conclude that only 2 out of 3 memcmp outcomes really
	/// matter, then it generates more efficient code with only one comparison.
	Value GetMemCmpOneBlock()
	{
		let needsSwap = !mLayout.mBigEndian && (mSize != 1);
		let loadType = mContext.GetInt(mSize * 8);
		let swapType = needsSwap ? GetPowerOf2Type(mSize) : null;
		// The i8 and i16 cases don't need compares. We zext the loaded values and
		// subtract them to get the suitable negative, zero, or positive i32 result.
		if (mSize <= 2)
		{
			GetLoadPair(loadType, swapType, mContext.Int32Type, 0, let left, let right);
			return mBuilder.CreateSub(left, right);
		}
		let maxLoadType = mContext.GetInt(Math.Max(mMaxLoadSize, (int)MathExtras.PowerOf2Ceil((uint64)mSize)) * 8);
		GetLoadPair(loadType, swapType, maxLoadType, 0, let lhs, let rhs);

		// If a user of memcmp cares only about two outcomes, for example:
		//    bool result = memcmp(a, b, NBYTES) > 0;
		// We can generate more optimal code with a smaller number of operations
		if (mCall.HasOneUser)
		{
			let user = (Instruction)mCall.mUseList.mUser;
			CmpPredicate predicate = .FFalse;
			bool needsZExt = false;
			let compare = user as CmpInst;
			// This is a special case because instead of checking if the result is less
			// than zero:
			//    bool result = memcmp(a, b, NBYTES) < 0;
			// Compiler is clever enough to generate the following code:
			//    bool result = memcmp(a, b, NBYTES) >> 31;
			if (Match(user, m_LShr(m_Value(), m_SpecificInt((uint64)(mCall.mType.BitWidth - 1)))))
			{
				predicate = .ISLT;
				needsZExt = true;
			}
			else if ((compare != null) && (compare.mOpcode == .ICmp) && (compare.GetOperand(0) == mCall))
			{
				let right = compare.GetOperand(1);
				// Adjust predicate as if it compared with 0.
				if ((compare.mPredicate == .ISGT) && Match(right, m_AllOnes()))
					predicate = .ISGE;
				else if ((compare.mPredicate == .ISLT) && Match(right, m_One()))
					predicate = .ISLE;
				else if (Match(right, m_Zero()))
					predicate = compare.mPredicate;
			}
			// Generate new code and remove the original memcmp call and the user
			if (predicate.IsSigned)
			{
				var result = mBuilder.CreateICmp(predicate.Unsigned, lhs, rhs);
				if (needsZExt)
					result = mBuilder.CreateZExt(result, user.mType);
				user.ReplaceAllUsesWith(result);
				user.EraseFromParent();
				mCall.EraseFromParent();
				return null;
			}
		}

		// The result of memcmp is negative, zero, or positive.
		return mBuilder.CreateIntrinsic(.Ucmp, scope IRType[](mContext.Int32Type, lhs.mType), scope Value[](lhs, rhs));
	}

	/// This function expands the memcmp call into an inline expansion and returns
	/// the memcmp result. Returns null if the memcmp is already replaced.
	public Value GetMemCmpExpansion()
	{
		let location = mCall.DebugLoc;
		int loadIndex = 0;
		if (NumBlocks == 1)
		{
			mBuilder.mLocation = location;
			// A memcmp expansion that compares equality with 0 and only has one block of
			// load and compare can bypass the compare, branch, and phi IR that is required
			// in the general case.
			if (mIsUsedForZeroCmp)
				return mBuilder.CreateZExt(GetCompareLoadPairs(0, ref loadIndex), mContext.Int32Type);
			return GetMemCmpOneBlock();
		}

		// Create the basic block framework for a multi-block expansion.
		let start = mCall.mParent;
		mEndBlock = BasicBlockUtils.SplitBlock(start, mCall, null, null, "endblock");
		mBuilder.SetInsertPoint(mEndBlock, mEndBlock.mFirst);
		mPhiRes = mBuilder.CreatePHI(mContext.Int32Type, 2, "phi.res");
		mResultBlock = CreateBlock("res_block");
		// If return value of memcmp is not used in a zero equality, we need to
		// calculate which source was larger. The calculation requires the
		// two loaded source values of each load compare block.
		// These will be saved in the phi nodes.
		if (!mIsUsedForZeroCmp)
		{
			let maxLoadType = mContext.GetInt(mMaxLoadSize * 8);
			mBuilder.SetInsertPoint(mResultBlock);
			// Note: this assumes one load per block.
			mPhiSrc1 = mBuilder.CreatePHI(maxLoadType, NumLoads, "phi.src1");
			mPhiSrc2 = mBuilder.CreatePHI(maxLoadType, NumLoads, "phi.src2");
		}
		// Create the number of required load compare basic blocks.
		for (int i < NumBlocks)
			mLoadCmpBlocks.Add(CreateBlock("loadbb"));
		// Update the terminator added by SplitBlock to branch to the first
		// LoadCmpBlock.
		start.Terminator.SetSuccessor(0, mLoadCmpBlocks[0]);

		mBuilder.mLocation = location;
		for (int i < NumBlocks)
		{
			if (mIsUsedForZeroCmp)
				// Early exit branch if difference found to ResultBlock. Otherwise,
				// continue to next LoadCmpBlock or EndBlock.
				EmitEarlyExit(i, GetCompareLoadPairs(i, ref loadIndex), true);
			else
				EmitLoadCompareBlock(i);
		}
		EmitMemCmpResultBlock();
		return mPhiRes;
	}
}
