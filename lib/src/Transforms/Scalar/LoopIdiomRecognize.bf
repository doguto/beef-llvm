// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LoopIdiomRecognize.cpp and isConsecutiveAccess in llvm/lib/Analysis/LoopAccessAnalysis.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.Analysis.SCEVPatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// loop-idiom: replaces loops, or stores in them, by calls that do the same at once: memset, memcpy, memmove, strlen and
/// intrinsics that count bits. Loops that compute a CRC bit by bit get a table.
class LoopIdiomRecognizePass : LoopPass
{
	public override bool Run(Loop loop, LoopPassContext context)
	{
		if (context.mAnalyses.HasFlag("disable-loop-idiom-all"))
			return false;
		return scope LoopIdiomRecognize(loop, context).Run();
	}
}

/// Makes no call to memory functions that the target does not have. The other half, for loops whose number of iterations
/// is unknown, is in LoopIdiomNoncountable.bf.
class LoopIdiomRecognize
{
	enum StoreKind { None, Memset, MemsetPattern, Memcpy }

	Loop mLoop;
	AnalysisManager mAnalyses;
	AAResults mAA;
	DominatorTree mTree;
	LoopInfo mLoops;
	ScalarEvolution mEvolution;
	TargetLibraryInfo mLibrary;
	TargetTransformInfo mTarget;
	DataLayout mLayout;
	MemorySSAUpdater mUpdater ~ delete _;
	SCEV mBackedges;
	bool mForSize;
	bool mHasMemset, mHasMemsetPattern, mHasMemcpy, mForcePattern;

	public this(Loop loop, LoopPassContext context)
	{
		mLoop = loop;
		mAnalyses = context.mAnalyses;
		let func = context.mFunc;
		mAA = mAnalyses.Get<AAResults>(func);
		mTree = context.mTree;
		mLoops = context.mLoops;
		mEvolution = context.mEvolution;
		mLibrary = mAnalyses.Get<TargetLibraryInfo>(func);
		mTarget = mAnalyses.Get<TargetTransformInfo>(func);
		mLayout = func.mModule.mDataLayout;
		if (context.mMemory != null)
			mUpdater = new .(context.mMemory);
	}

	public bool Run()
	{
		if (mLoop.Preheader == null)
			return false;
		let func = mLoop.Header.mFunc;
		// Not a memset that calls itself.
		switch (func.Name)
		{
		case "memset", "memcpy", "strlen", "wcslen": return false;
		default:
		}
		mForSize = func.HasOptSize && (mAnalyses.GetOption("use-lir-code-size-heurs", 1) != 0);
		mHasMemset = mLibrary.Has(.Memset);
		mHasMemsetPattern = mLibrary.Has(.MemsetPattern16);
		mHasMemcpy = mLibrary.Has(.Memcpy);
		mForcePattern = mAnalyses.HasFlag("loop-idiom-force-memset-pattern-intrinsic");
		if ((mHasMemset || mHasMemsetPattern || mForcePattern || mHasMemcpy || !mAnalyses.HasFlag("disable-loop-idiom-hashrecognize"))
			&& mEvolution.HasLoopInvariantBackedgeTakenCount(mLoop))
			return RunOnCountable();
		return RunOnNoncountable();
	}

	bool RunOnCountable()
	{
		mBackedges = mEvolution.GetBackedgeTakenCount(mLoop);
		// A loop that runs once should be peeled.
		if (mBackedges.IsZero)
			return false;
		let exits = mLoop.GetUniqueExitBlocks(.. scope .());
		// Stores move to the preheader.
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.MayThrow)
					return false;
			}
		}
		bool changed = false;
		for (let block in mLoop.mBlocks)
		{
			if (mLoops.GetLoop(block) == mLoop)
				changed |= RunOnBlock(block, exits);
		}
		if (!mForSize && !mAnalyses.HasFlag("disable-loop-idiom-hashrecognize"))
		{
			if (scope HashRecognize(mLoop, mEvolution).Recognize(let info) == null)
				changed |= scope CRCTableLoop(mLoop, mEvolution, info).Run();
		}
		return changed;
	}

	bool RunOnBlock(BasicBlock block, List<BasicBlock> exits)
	{
		// Only stores that every run of the loop does can move.
		for (let exit in exits)
		{
			if (!mTree.Dominates(block, exit))
				return false;
		}
		// Memsets by the object they write to, in program order.
		let memsets = scope List<List<MemoryInst>>(), patterns = scope List<List<MemoryInst>>();
		let copies = scope List<MemoryInst>();
		CollectStores(block, memsets, patterns, copies);
		defer
		{
			ClearAndDeleteItems!(memsets);
			ClearAndDeleteItems!(patterns);
		}
		bool changed = false;
		for (let stores in memsets)
			changed |= ProcessStores(stores, false);
		for (let stores in patterns)
			changed |= ProcessStores(stores, true);
		for (let store in copies)
			changed |= ProcessStoreOfLoad(store);
		changed |= ProcessMemIntrinsics(block, true);
		changed |= ProcessMemIntrinsics(block, false);
		return changed;
	}

	static APInt GetStride(SCEVAddRecExpr recurrence) => ((SCEVConstant)recurrence.mOperands[1]).mValue.mValue;

	/// The value as pattern for llvm.experimental.memset.pattern, or null.
	static Constant GetPatternValue(Value value, DataLayout layout)
	{
		let constant = value as Constant;
		if ((constant == null) || (constant is ConstantExpr))
			return null;
		let type = constant.mType;
		if (!type.IsInteger && !type.IsPointer && !type.IsFloatingPoint)
			return null;
		// Up to 16 bytes, and a power of two of them.
		let bits = layout.SizeInBits(type);
		return ((bits >= 8) && (bits <= 128) && ((bits & (bits - 1)) == 0) && !layout.mBigEndian) ? constant : null;
	}

	/// The recurrence of the address in this loop if its step is constant, or null.
	SCEVAddRecExpr GetStridedAddress(Value pointer)
	{
		let recurrence = mEvolution.GetSCEV(pointer) as SCEVAddRecExpr;
		return ((recurrence != null) && (recurrence.mLoop == mLoop) && recurrence.IsAffine && (recurrence.mOperands[1] is SCEVConstant)) ? recurrence : null;
	}

	StoreKind Classify(MemoryInst store)
	{
		if (!store.IsUnordered || (store.GetMetadata((.)MDKind.NonTemporal) != null))
			return .None;
		let value = store.GetOperand(0), pointer = store.Pointer;
		// Those cannot be written as integers.
		if (mLayout.IsNonIntegralPointerType(value.mType.ScalarType) || value.mType.IsScalable)
			return .None;
		let bits = mLayout.SizeInBits(value.mType);
		if ((bits % 8 != 0) || (bits >> 32 != 0))
			return .None;
		let address = GetStridedAddress(pointer);
		if (address == null)
			return .None;
		if (!store.IsAtomic && !mAnalyses.HasFlag("disable-loop-idiom-memset"))
		{
			if (mHasMemset)
			{
				let byte = ValueTracking.IsBytewiseValue(value, mLayout);
				if ((byte != null) && mLoop.IsInvariant(byte))
					return .Memset;
			}
			if ((mHasMemsetPattern || mForcePattern) && (pointer.mType.AddressSpace == 0) && (GetPatternValue(value, mLayout) != null))
				return .MemsetPattern;
		}
		if (!mHasMemcpy || mAnalyses.HasFlag("disable-loop-idiom-memcpy"))
			return .None;
		// Every byte has to be written, with what a load with the same stride reads.
		let stride = GetStride(address);
		let size = APInt(stride.Width, mLayout.StoreSize(value.mType) & uint32.MaxValue);
		if ((size != stride) && (size != -stride))
			return .None;
		if (value.OperatorOpcode != .Load)
			return .None;
		let load = (MemoryInst)value;
		if (!load.IsUnordered)
			return .None;
		let source = GetStridedAddress(load.Pointer);
		return ((source != null) && (source.mOperands[1] == address.mOperands[1])) ? .Memcpy : .None;
	}

	void CollectStores(BasicBlock block, List<List<MemoryInst>> memsets, List<List<MemoryInst>> patterns, List<MemoryInst> copies)
	{
		let memsetsOf = scope Dictionary<Value, List<MemoryInst>>(), patternsOf = scope Dictionary<Value, List<MemoryInst>>();
		for (let inst in block.Instructions)
		{
			if (inst.mOpcode != .Store)
				continue;
			let store = (MemoryInst)inst;
			let kind = Classify(store);
			switch (kind)
			{
			case .None:
			case .Memcpy: copies.Add(store);
			case .Memset, .MemsetPattern:
				let lists = (kind == .Memset) ? memsets : patterns;
				if ((kind == .Memset ? memsetsOf : patternsOf).TryAdd(ValueTracking.GetUnderlyingObject(store.Pointer), ?, let list))
					lists.Add(*list = new .());
				(*list).Add(store);
			}
		}
	}

	/// Whether next starts where store ends.
	bool IsConsecutive(MemoryInst store, MemoryInst next)
	{
		let a = store.Pointer, b = next.Pointer;
		if ((a == b) || (a.mType.AddressSpace != b.mType.AddressSpace))
			return false;
		let width = mLayout.IndexBits(a.mType.AddressSpace);
		var offsetA = APInt(width, 0), offsetB = APInt(width, 0);
		let baseA = a.StripAndAccumulateConstantOffsets(mLayout, ref offsetA, true);
		let baseB = b.StripAndAccumulateConstantOffsets(mLayout, ref offsetB, true);
		APInt distance;
		if (baseA == baseB)
		{
			// Behind an address space cast indices may have another width.
			let baseWidth = mLayout.IndexBits(baseA.mType.AddressSpace);
			distance = offsetB.SExtOrTrunc(baseWidth) - offsetA.SExtOrTrunc(baseWidth);
		}
		else if (let difference = mEvolution.ComputeConstantDifference(mEvolution.GetSCEV(b), mEvolution.GetSCEV(a)))
			distance = difference;
		else
			return false;
		return distance.IsSignedIntN(64) && (distance.SExtValue == (int64)mLayout.StoreSize(store.GetOperand(0).mType));
	}

	/// Turns stores to the same object into memsets where they, or several together, leave no gap between iterations.
	bool ProcessStores(List<MemoryInst> stores, bool isPattern)
	{
		let heads = scope List<MemoryInst>();
		let isHead = scope HashSet<MemoryInst>(), isTail = scope HashSet<MemoryInst>();
		let next = scope Dictionary<MemoryInst, MemoryInst>();
		for (int i < stores.Count)
		{
			let store = stores[i];
			let stride = GetStride((.)mEvolution.GetSCEV(store.Pointer));
			let size = APInt(stride.Width, mLayout.StoreSize(store.GetOperand(0).mType) & uint32.MaxValue);
			if ((stride == size) || (-stride == size))
			{
				heads.Add(store);
				isHead.Add(store);
				continue;
			}
			var value = GetStoredValue(store, isPattern);
			// First those behind this store, then those in front of it from near to far: neighbors are likely to match.
			for (int k = 1; k < stores.Count; k++)
			{
				let index = (i + k < stores.Count) ? i + k : stores.Count - 1 - k;
				let other = stores[index];
				if ((stride != GetStride((.)mEvolution.GetSCEV(other.Pointer))) || !IsConsecutive(store, other))
					continue;
				let otherValue = GetStoredValue(other, isPattern);
				if (value is UndefValue)
					value = otherValue;
				if (value != otherValue)
					continue;
				isTail.Add(other);
				if (isHead.Add(store))
					heads.Add(store);
				next[store] = other;
				break;
			}
		}

		// Chains may merge into one, but no store is transformed twice.
		let transformed = scope HashSet<MemoryInst>();
		bool changed = false;
		for (let head in heads)
		{
			if (isTail.Contains(head))
				continue;
			let chain = scope List<Instruction>();
			uint32 size = 0;
			var store = head;
			while ((store != null) && (isTail.Contains(store) || isHead.Contains(store)) && !transformed.Contains(store))
			{
				chain.Add(store);
				size += (uint32)mLayout.StoreSize(store.GetOperand(0).mType);
				if (!next.TryGetValue(store, out store))
					store = null;
			}
			let address = (SCEVAddRecExpr)mEvolution.GetSCEV(head.Pointer);
			let stride = GetStride(address);
			let sizeValue = APInt(stride.Width, size);
			if ((sizeValue != stride) && (sizeValue != -stride))
				continue;
			let sizeSCEV = mEvolution.GetConstant(mLayout.GetIndexType(head.Pointer.mType), size);
			if (ProcessStridedStore(head.Pointer, sizeSCEV, head.mAlign, head.GetOperand(0), head, chain, address, sizeValue == -stride, false))
			{
				for (let inst in chain)
					transformed.Add((.)inst);
				changed = true;
			}
		}
		return changed;
	}

	Value GetStoredValue(MemoryInst store, bool isPattern) =>
		isPattern ? GetPatternValue(store.GetOperand(0), mLayout) : ValueTracking.IsBytewiseValue(store.GetOperand(0), mLayout);

	/// Makes one call of the memcpys, or else of the memsets, in the block.
	bool ProcessMemIntrinsics(BasicBlock block, bool isCopy)
	{
		bool changed = false;
		var inst = block.mFirst;
		while (inst != null)
		{
			let call = isCopy ? InstCast.AsMemCpyInst(inst) : InstCast.AsMemSetInst(inst);
			inst = inst.mNext;
			if (call == null)
				continue;
			// These erase nothing else in the block.
			changed |= isCopy ? ProcessMemCpy(call) : ProcessMemSet(call);
		}
		return changed;
	}

	bool ProcessMemCpy(CallBase copy)
	{
		let length = copy.GetOperand(2) as ConstantInt;
		if (copy.IsVolatileMemIntrinsic || (length == null) || mAnalyses.HasFlag("disable-loop-idiom-memcpy"))
			return false;
		if (!mHasMemcpy && !copy.IntrinsicBase.EndsWith(".inline"))
			return false;
		let dest = copy.GetOperand(0), source = copy.GetOperand(1);
		let destAddress = GetStridedAddress(dest), sourceAddress = GetStridedAddress(source);
		if ((destAddress == null) || (sourceAddress == null))
			return false;
		let size = length.mValue.ZExtValue;
		let destStride = GetStride(destAddress), sourceStride = GetStride(sourceAddress);
		if ((size >> 32 != 0) || (destStride.Width > 64) || (sourceStride.Width > 64))
			return false;
		if (!IsSameNumber(destStride, size) && !IsSameNumber(-destStride, size))
			return false;
		if (destStride.SExtValue != sourceStride.SExtValue)
			return false;
		return ProcessCopy(dest, source, mEvolution.GetConstant(mEvolution.GetEffectiveSCEVType(dest.mType), size), GetKnownAlign(copy, 0), GetKnownAlign(copy, 1),
			copy, copy, destAddress, sourceAddress);
	}

	/// 0 if the call says nothing about it.
	static uint64 GetKnownAlign(CallBase call, int index) => call.mAttributes.GetParam(index)?.Get(.Alignment)?.mInt ?? 0;

	static bool IsSameNumber(APInt a, uint64 b) => a.IsIntN(64) && (a.ZExtValue == b);

	bool ProcessMemSet(CallBase memset)
	{
		if (memset.IsVolatileMemIntrinsic || !mHasMemset || mAnalyses.HasFlag("disable-loop-idiom-memset"))
			return false;
		let pointer = memset.GetOperand(0);
		let address = mEvolution.GetSCEV(pointer) as SCEVAddRecExpr;
		if ((address == null) || (address.mLoop != mLoop) || !address.IsAffine)
			return false;
		let stride = address.mOperands[1];
		let size = mEvolution.GetSCEV(memset.GetOperand(2));
		bool isNegative;
		if (let length = memset.GetOperand(2) as ConstantInt)
		{
			let step = stride as SCEVConstant;
			if (step == null)
				return false;
			let bytes = length.mValue.ZExtValue;
			isNegative = IsSameNumber(-step.mValue.mValue, bytes);
			if (!isNegative && !IsSameNumber(step.mValue.mValue, bytes))
				return false;
		}
		else
		{
			if ((pointer.mType.AddressSpace != 0) || !mEvolution.IsLoopInvariant(size, mLoop))
				return false;
			isNegative = stride.IsNonConstantNegative;
			let positive = isNegative ? mEvolution.GetNegativeSCEV(stride) : stride;
			if ((positive != size) && (mEvolution.ApplyLoopGuards(positive, mLoop) != mEvolution.ApplyLoopGuards(size, mLoop)))
				return false;
		}
		let value = memset.GetOperand(1);
		if (!mLoop.IsInvariant(value))
			return false;
		return ProcessStridedStore(pointer, size, GetKnownAlign(memset, 0), value, memset, scope List<Instruction>()..Add(memset), address, isNegative, true);
	}

	/// Whether anything in the loop but the ignored instructions may access what is written, or read, through the address over
	/// all iterations.
	bool MayAccess(Value pointer, ModRefInfo access, SCEV size, HashSet<Instruction> ignored)
	{
		var extent = LocationSize.AfterPointer;
		let backedges = mBackedges as SCEVConstant, bytes = size as SCEVConstant;
		if ((backedges != null) && (bytes != null) && backedges.mValue.mValue.IsIntN(64) && bytes.mValue.mValue.IsIntN(64))
			extent = LocationSize.Precise((backedges.mValue.mValue.ZExtValue &+ 1) &* bytes.mValue.mValue.ZExtValue);
		let location = MemoryLocation(pointer, extent);
		for (let block in mLoop.mBlocks)
		{
			for (let inst in block.Instructions)
			{
				if (!ignored.Contains(inst) && !(mAA.GetModRefInfo(inst, location) & access).IsNone)
					return true;
			}
		}
		return false;
	}

	/// The lowest address of a loop that goes down from start.
	SCEV GetLowestStart(SCEV start, IRType indexType, SCEV size)
	{
		var index = mEvolution.GetTruncateOrZeroExtend(mBackedges, indexType);
		if (!size.IsOne)
			index = mEvolution.GetMulExpr(index, mEvolution.GetTruncateOrZeroExtend(size, indexType), .NUW);
		return mEvolution.GetMinusSCEV(start, index);
	}

	/// What all iterations together write.
	SCEV GetTotalSize(IRType indexType, SCEV size) =>
		mEvolution.GetMulExpr(mEvolution.GetTripCountFromExitCount(mBackedges, indexType, mLoop), mEvolution.GetTruncateOrZeroExtend(size, indexType), .NUW);

	/// When optimizing for size, a loop with several blocks is left alone, as it most likely stays anyway.
	bool IsBadForSize(bool isMemsetInLoop) => mForSize && (mLoop.mBlocks.Count > 1) && (mLoop.mParent == null) && !isMemsetInLoop;

	/// Replaces the stores, which write size bytes from pointer on, by a memset in front of the loop. Returns whether
	/// anything changed.
	bool ProcessStridedStore(Value pointer, SCEV size, uint64 align, Value value, Instruction store, List<Instruction> stores,
		SCEVAddRecExpr address, bool isNegative, bool isMemset)
	{
		let end = mLoop.Preheader.Terminator;
		let builder = scope FoldingBuilder(end);
		let expander = scope SCEVExpander(mEvolution, "loop-idiom");
		bool isUsed = false;
		defer
		{
			if (!isUsed)
				expander.Undo();
		}
		let pointerType = pointer.mType, indexType = mLayout.GetIndexType(pointerType);
		var start = address.mOperands[0];
		if (isNegative)
			start = GetLowestStart(start, indexType, size);
		if (!expander.IsSafeToExpand(start))
			return false;
		// The address is needed to ask what else accesses the memory.
		let base_ = expander.ExpandCodeFor(start, pointerType, end);
		let ignored = scope HashSet<Instruction>();
		for (let inst in stores)
			ignored.Add(inst);
		if (MayAccess(base_, .ModRef, size, ignored) || IsBadForSize(isMemset))
			return true;

		let byte = ValueTracking.IsBytewiseValue(value, mLayout);
		let pattern = (byte == null) ? GetPatternValue(value, mLayout) : null;
		// The number of bytes, or of repetitions of the pattern.
		Value count;
		int64 bytesWritten = -1;
		if ((pattern != null) && (mHasMemsetPattern || mForcePattern))
		{
			let tripCount = mEvolution.GetTripCountFromExitCount(mBackedges, indexType, mLoop);
			let bytes = size as SCEVConstant;
			if (!expander.IsSafeToExpand(tripCount) || (bytes == null))
				return true;
			count = expander.ExpandCodeFor(tripCount, indexType, end);
			let bytesPerTrip = bytes.mValue.mValue.ZExtValue;
			if (let constant = count as ConstantInt)
				bytesWritten = (.)(constant.mValue.ZExtValue &* bytesPerTrip);
			let perTrip = bytesPerTrip * 8 / mLayout.SizeInBits(pattern.mType);
			if (perTrip != 1)
				count = builder.Binary(.Mul, count, builder.GetInt(indexType, perTrip));
		}
		else
		{
			let total = GetTotalSize(indexType, size);
			if (!expander.IsSafeToExpand(total))
				return true;
			count = expander.ExpandCodeFor(total, indexType, end);
			if (let constant = count as ConstantInt)
				bytesWritten = (.)constant.mValue.ZExtValue;
		}

		var tags = AAMDNodes(store);
		for (let inst in stores)
			tags = tags.Merge(.(inst));
		tags = tags.ExtendTo(bytesWritten);
		CallBase call;
		if (byte != null)
			call = builder.MemSet(base_, byte, count, align);
		else if (mForcePattern || BuildLibCalls.IsLibFuncEmittable(store.mParent.mFunc.mModule, mLibrary, .MemsetPattern16))
		{
			call = builder.CallIntrinsic("llvm.experimental.memset.pattern", scope IRType[](pointerType, pattern.mType, indexType),
				scope Value[](base_, pattern, count, builder.mContext.GetBool(false)));
			if (align != 0)
				call.SetParamAlign(0, align);
		}
		else
			return true;
		tags.ApplyTo(call);
		call.DebugLoc = store.DebugLoc;
		AddToMemorySSA(call);
		for (let inst in stores)
			Erase(inst);
		isUsed = true;
		return true;
	}

	void AddToMemorySSA(CallBase call)
	{
		if (mUpdater != null)
			mUpdater.InsertDef((.)mUpdater.CreateInBlock(call, null, call.mParent, .BeforeTerminator), true);
	}

	void Erase(Instruction inst)
	{
		mUpdater?.Remove(inst, true);
		inst.ReplaceAllUsesWith(inst.Context.GetPoison(inst.mType));
		inst.EraseFromParent();
	}

	bool ProcessStoreOfLoad(MemoryInst store)
	{
		let load = (MemoryInst)store.GetOperand(0);
		let size = mEvolution.GetConstant(mEvolution.GetEffectiveSCEVType(store.Pointer.mType), mLayout.StoreSize(load.mType));
		return ProcessCopy(store.Pointer, load.Pointer, size, store.mAlign, load.mAlign, store, load,
			(.)mEvolution.GetSCEV(store.Pointer), (.)mEvolution.GetSCEV(load.Pointer));
	}

	/// Replaces a store and the load that feeds it, or a memcpy as both, by a memcpy or memmove in front of the loop. Returns
	/// whether anything changed.
	bool ProcessCopy(Value dest, Value source, SCEV size, uint64 destAlign, uint64 sourceAlign, Instruction store, Instruction load,
		SCEVAddRecExpr destAddress, SCEVAddRecExpr sourceAddress)
	{
		let isMemCpy = store is CallBase;
		// llvm.memcpy.inline cannot have a variable size, and must not become a call.
		if (isMemCpy && ((CallBase)store).IntrinsicBase.EndsWith(".inline"))
			return false;
		let end = mLoop.Preheader.Terminator;
		let builder = scope FoldingBuilder(end);
		let expander = scope SCEVExpander(mEvolution, "loop-idiom");
		bool isUsed = false;
		defer
		{
			if (!isUsed)
				expander.Undo();
		}
		let indexType = mLayout.GetIndexType(dest.mType);
		let bytes = (int64)((SCEVConstant)size).mValue.mValue.ZExtValue;
		let isNegative = IsSameNumber(-GetStride(destAddress), (.)bytes);
		var destStart = destAddress.mOperands[0];
		if (isNegative)
			destStart = GetLowestStart(destStart, indexType, size);
		let destBase = expander.ExpandCodeFor(destStart, dest.mType, end);

		let ignored = scope HashSet<Instruction>()..Add(store);
		let isDestAccessed = MayAccess(destBase, .ModRef, size, ignored);
		if (isDestAccessed)
		{
			// It may still be a memmove if only the load does so, for this store alone.
			if (!load.HasOneUse)
				return true;
			ignored.Add(load);
			if (MayAccess(destBase, .ModRef, size, ignored))
				return true;
			ignored.Remove(load);
		}

		var sourceStart = sourceAddress.mOperands[0];
		if (isNegative)
			sourceStart = GetLowestStart(sourceStart, indexType, size);
		let sourceBase = expander.ExpandCodeFor(sourceStart, source.mType, end);
		let sourceObject = ValueTracking.GetPointerBaseWithConstantOffset(sourceBase.StripPointerCasts(), let sourceOffset, mLayout);
		let destObject = ValueTracking.GetPointerBaseWithConstantOffset(destBase.StripPointerCasts(), let destOffset, mLayout);
		let isSameObject = sourceObject == destObject;
		// A memcpy may write to what another iteration reads.
		if (isMemCpy && !isSameObject)
			ignored.Remove(store);
		if (MayAccess(sourceBase, .Mod, size, ignored))
			return true;

		let isAtomic = !isMemCpy && (((MemoryInst)store).IsAtomic || ((MemoryInst)load).IsAtomic);
		let isMove = isMemCpy ? isSameObject : isDestAccessed;
		if (isAtomic && (isMove || (destAlign < (uint64)bytes) || (sourceAlign < (uint64)bytes) || (bytes > mTarget.AtomicMemIntrinsicMaxElementSize)))
			return true;
		if (isMove)
		{
			// Every iteration has to read what no earlier one has written.
			if (isMemCpy)
			{
				if (isNegative ? (sourceOffset >= destOffset) : (sourceOffset <= destOffset))
					return true;
			}
			else
			{
				let loadSize = (int64)mLayout.SizeInBits(load.mType) / 8;
				if (!isSameObject || (loadSize != bytes) || (isNegative ? (sourceOffset + loadSize > destOffset) : (sourceOffset < destOffset + bytes)))
					return true;
			}
		}
		if (IsBadForSize(false))
			return true;

		let count = expander.ExpandCodeFor(GetTotalSize(indexType, size), indexType, end);
		let tags = AAMDNodes(load).Merge(.(store)).ExtendTo(((count as ConstantInt) != null) ? (.)((ConstantInt)count).mValue.ZExtValue : -1);
		CallBase call;
		if (isAtomic)
		{
			call = builder.CallIntrinsic("llvm.memcpy.element.unordered.atomic", scope IRType[](dest.mType, source.mType, count.mType),
				scope Value[](destBase, sourceBase, count, builder.GetInt32((.)bytes)));
			call.SetParamAlign(0, destAlign);
			call.SetParamAlign(1, sourceAlign);
		}
		else
			call = builder.MemTransfer(isMove ? "llvm.memmove" : "llvm.memcpy", destBase, destAlign, sourceBase, sourceAlign, count);
		tags.ApplyTo(call);
		call.DebugLoc = store.DebugLoc;
		AddToMemorySSA(call);
		Erase(store);
		isUsed = true;
		return true;
	}
}

/// Rewrites a loop that computes a CRC so that it processes a byte per iteration, with a table.
class CRCTableLoop
{
	Loop mLoop;
	ScalarEvolution mEvolution;
	PolynomialInfo mInfo;

	public this(Loop loop, ScalarEvolution evolution, PolynomialInfo info)
	{
		mLoop = loop;
		mEvolution = evolution;
		mInfo = info;
	}

	public bool Run()
	{
		let block = mLoop.Header;
		let module = block.mFunc.mModule, context = block.Context;
		// That target has instructions for it, which another pass uses.
		if (module.mTargetTriple.StartsWith("hexagon"))
			return false;
		let type = mInfo.mStart.mType;
		let width = type.BitWidth;
		APInt[256] table = default;
		HashRecognize.GetTable(mInfo.mPolynomial, mInfo.mIsBigEndian, ref table);
		Constant[256] elements = default;
		for (int i < 256)
			elements[i] = context.GetInt(type, table[i]);
		let tableType = context.GetArray(type, 256);
		let global = module.AddGlobal(".crctable", tableType, true, .Private, context.GetAggregate(tableType, elements));

		let induction = mLoop.CanonicalInductionVariable;
		let dead = scope List<PHINode>();
		for (let phi in block.Phis)
		{
			if (phi == induction)
				continue;
			phi.ReplaceAllUsesWith(context.GetPoison(phi.mType));
			dead.Add(phi);
		}

		let branch = block.Terminator;
		let oldCondition = (Instruction)branch.GetOperand(0);
		let condition = scope FoldingBuilder(oldCondition).Compare((branch.GetSuccessor(0) == block) ? .INE : .IEQ, induction,
			context.GetInt(induction.mType, (.)(mInfo.mTripCount / 8 - 1)), "exit.cond");
		oldCondition.ReplaceAllUsesWith(condition);
		oldCondition.EraseFromParent();

		// crc = (crc >> 8) ^ table[byte of the data ^ lowest byte of crc], or with a shift to the left and the highest byte.
		let builder = scope FoldingBuilder(context);
		builder.SetInsertPoint(block, block.FirstNonPhi, true);
		let crc = builder.Phi(type, "crc");
		crc.AddIncoming(mInfo.mStart, mLoop.Preheader);
		Value index = crc;
		if (mInfo.mData != null)
		{
			let dataType = mInfo.mData.mType;
			let bits = Resize(builder, builder.Binary(.Shl, induction, 3, "iv.bits"), dataType, "iv.indexer");
			let data = builder.Binary(mInfo.mIsBigEndian ? .Shl : .LShr, mInfo.mData, bits, "data.indexer");
			index = builder.Binary(.Xor, data, Resize(builder, index, dataType, "crc.indexer.cast"), "crc.data.indexer");
		}
		if (mInfo.mIsBigEndian)
		{
			if (width > 8)
				index = builder.Binary(.LShr, index, (.)(width - 8), "indexer.hi");
			index = Resize(builder, index, context.Int8Type, "indexer.hi.lo.byte");
		}
		else
			index = Resize(builder, index, context.Int8Type, "indexer.lo");
		let layout = module.mDataLayout;
		index = builder.Cast(.ZExt, index, layout.GetIndexType(global.mType), "indexer.ext");
		let address = builder.GEP(type, global, scope Value[](index), "tbl.ptradd", .InBounds);
		Value next = builder.Load(type, address, layout.ABIAlign(type), "tbl.ld");
		if (width > 8)
		{
			let shifted = mInfo.mIsBigEndian ? builder.Binary(.Shl, crc, 8, "crc.be.shift") : builder.Binary(.LShr, crc, 8, "crc.le.shift");
			next = builder.Binary(.Xor, shifted, next, "crc.next");
		}
		crc.AddIncoming(next, block);
		LoopIdiomRecognize.ReplaceUsesOutside(mInfo.mComputed, next, block);

		for (let phi in dead)
			Local.RecursivelyDeleteDeadPHINode(phi);
		mEvolution.ForgetLoop(mLoop);
		return true;
	}

	static Value Resize(FoldingBuilder builder, Value value, IRType type, StringView name) =>
		builder.Cast((value.mType.BitWidth < type.BitWidth) ? .ZExt : .Trunc, value, type, name);
}
