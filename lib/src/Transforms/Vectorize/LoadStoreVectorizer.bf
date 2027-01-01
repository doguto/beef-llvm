// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/LoadStoreVectorizer.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.GepTypes;

namespace BeefLLVM.Transforms.Vectorize;

/// load-store-vectorizer: merges loads/stores to/from sequential memory addresses into vector loads/stores. Although there's nothing GPU-specific
/// in here, this pass is motivated by the microarchitectural quirks of nVidia and AMD GPUs, for which extracting the elements of a vector is free.
///
/// Overview of the algorithm and terminology in this pass:
///
/// - Break up each basic block into pseudo-BBs, composed of instructions which are guaranteed to transfer control to their successors.
/// - Within a single pseudo-BB, find all loads, and group them into "equivalence classes" according to GetUnderlyingObject() and loaded element
///   size. Do the same for stores.
/// - For each equivalence class, greedily build "chains". Each chain has a leader instruction, and every other member of the chain has a known
///   constant offset from the first instr in the chain.
/// - Break up chains so that they contain only contiguous accesses of legal size with no intervening may-alias instrs.
/// - Convert each chain to vector instructions.
///
/// The O(n^2) behavior of this pass comes from initially building the chains. In the worst case we have to compare each new instruction to all of
/// those that came before. To limit this, we only calculate the offset to the leaders of the N most recently-used chains.
class LoadStoreVectorizerPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		// Don't vectorize when the attribute NoImplicitFloat is used.
		if (func.HasFnAttribute(.NoImplicitFloat))
			return .All();
		return (scope LoadStoreVectorizer(func, analyses)).Run() ? .CFG() : .All();
	}
}

class LoadStoreVectorizer
{
	// FIXME: Assuming stack alignment of 4 is always good enough
	const uint64 cStackAdjustedAlignment = 4;
	const int cMaxDepth = 3, cMaxChainsToTry = 64;

	/// The initial grouping of loads/stores. Loads/stores with different keys are never merged.
	struct ClassKey : this(Value mObject, int mAddressSpace, int mElementBits, bool mIsLoad);

	class EquivalenceClass
	{
		public ClassKey mKey;
		public List<MemoryInst> mInsts = new .() ~ delete _;
	}

	/// An access, and its address relative to the first instruction of the chain in the block.
	struct Element : this(MemoryInst mInst, int64 mOffset);

	/// A set of instructions that are all loads or all stores of the same equivalence class. It is sorted by position in the block or by offset.
	typealias Chain = List<Element>;

	IRFunction mFunc;
	AAResults mAA;
	AssumptionCache mAssumptions;
	DominatorTree mTree;
	ScalarEvolution mEvolution;
	TargetTransformInfo mTarget;
	DataLayout mLayout;
	FoldingBuilder mBuilder ~ delete _;
	/// We could erase instrs right after vectorizing them, but it's simpler just to wait until we're done with the BB and erase all at once.
	List<MemoryInst> mToErase = new .() ~ delete _;
	/// We insert load/store instructions and GEPs to fill gaps and extend chains to enable vectorization. Keep track and delete them later.
	SetVector<Instruction> mExtraElements = new .() ~ delete _;

	public this(IRFunction func, AnalysisManager analyses)
	{
		mFunc = func;
		mAA = analyses.Get<AAResults>(func);
		mAssumptions = analyses.Get<AssumptionCache>(func);
		mTree = analyses.Get<DominatorTree>(func);
		mEvolution = analyses.Get<ScalarEvolution>(func);
		mTarget = analyses.Get<TargetTransformInfo>(func);
		mLayout = func.mModule.mDataLayout;
		mBuilder = new .(func.Context);
	}

	// The accesses

	static IRType TypeOf(MemoryInst inst) => (inst.mOpcode == .Load) ? inst.mType : inst.GetOperand(0).mType;
	int BytesOf(MemoryInst inst) => (.)mLayout.StoreSize(TypeOf(inst));
	int BitsOf(IRType type) => (.)mLayout.SizeInBits(type);
	static int AddressSpaceOf(MemoryInst inst) => inst.Pointer.mType.AddressSpace;
	static bool IsInvariantLoad(Instruction inst) => (inst.mOpcode == .Load) && (inst.GetMetadata((.)MDKind.InvariantLoad) != null);

	static void SortInBlockOrder(Chain chain)
	{
		UnstableSort.Sort<Element>(chain, scope (a, b) => a.mInst.ComesBefore(b.mInst) ? -1 : 0);
	}

	static void SortInOffsetOrder(Chain chain)
	{
		UnstableSort.Sort<Element>(chain, scope (a, b) => ((a.mOffset != b.mOffset) ? (a.mOffset < b.mOffset) : a.mInst.ComesBefore(b.mInst)) ? -1 : 0);
	}

	bool ContainsExtraElements(Span<Element> chain)
	{
		for (let element in chain)
		{
			if (mExtraElements.Contains(element.mInst))
				return true;
		}
		return false;
	}

	// The driver

	public bool Run()
	{
		bool changed = false;
		// Break up the BB if there are any instrs which aren't guaranteed to transfer execution to their successor.
		//
		// Consider, for example:
		//
		// def assert_arr_len(int n) { if (n < 2) exit(); }
		//
		// load arr[0]
		// call assert_array_len(arr.length)
		// load arr[1]
		//
		// Even though assert_arr_len does not read or write any memory, we can't speculate the second load before the call.
		for (let block in GraphUtils.GetPostOrder(mFunc.mFirst, .. scope List<BasicBlock>()))
		{
			// The accesses between two such instructions. They are taken before anything changes.
			let parts = scope List<List<MemoryInst>>();
			defer { ClearAndDeleteItems!(parts); }
			parts.Add(new .());
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (!ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(inst))
					parts.Add(new .());
				if ((inst.mOpcode == .Load) || (inst.mOpcode == .Store))
					parts.Back.Add((MemoryInst)inst);
			}
			for (let part in parts)
				changed |= RunOnPseudoBlock(part);
			for (let inst in mToErase)
			{
				// These will get deleted in DeleteExtraElements.
				if (mExtraElements.Contains(inst))
					continue;
				let pointer = inst.Pointer;
				if (!inst.HasUses)
					inst.EraseFromParent();
				Local.RecursivelyDeleteTriviallyDeadInstructions(pointer);
			}
			mToErase.Clear();
			DeleteExtraElements();
		}
		return changed;
	}

	/// Runs the vectorizer on the accesses of a range of instructions within one BB that all go on with the next one.
	bool RunOnPseudoBlock(List<MemoryInst> insts)
	{
		bool changed = false;
		let classes = scope List<EquivalenceClass>();
		defer { ClearAndDeleteItems!(classes); }
		CollectEquivalenceClasses(insts, classes);
		for (let equivalent in classes)
		{
			let chains = scope List<Chain>();
			defer { ClearAndDeleteItems!(chains); }
			GatherChains(equivalent.mInsts, chains);
			for (let chain in chains)
				changed |= RunOnChain(chain);
		}
		return changed;
	}

	/// Runs the vectorizer on one chain, i.e. a subset of an equivalence class where all instructions access a known, constant offset from the first
	/// instruction.
	bool RunOnChain(Chain chain)
	{
		// Split up the chain into increasingly smaller chains, until we can finally vectorize the chains.
		bool changed = false;
		let unaliased = scope List<Chain>();
		defer { ClearAndDeleteItems!(unaliased); }
		SplitByMayAliasInstrs(chain, unaliased);
		for (let part in unaliased)
		{
			let contiguous = scope List<Chain>();
			defer { ClearAndDeleteItems!(contiguous); }
			SplitByContiguity(part, contiguous);
			for (let block in contiguous)
			{
				let aligned = scope List<Chain>();
				defer { ClearAndDeleteItems!(aligned); }
				SplitByAlignment(block, aligned);
				for (let final in aligned)
					changed |= VectorizeChain(final);
			}
		}
		return changed;
	}

	// Splitting chains

	/// Splits the chain into subchains where it's safe to hoist loads up to the beginning of the sub-chain and it's safe to sink stores down to the
	/// end of the sub-chain. Discards any length-1 subchains.
	void SplitByMayAliasInstrs(Chain chain, List<Chain> result)
	{
		SortInBlockOrder(chain);
		// We know that elements in the chain with nonverlapping offsets can't alias, but AA may not be smart enough to figure this out.
		let offsets = scope Dictionary<Instruction, int64>();
		for (let element in chain)
			offsets[element.mInst] = element.mOffset;
		// Across a single invocation of this function the IR is not changing, so using a batched Alias Analysis is safe and can reduce compile time.
		let query = scope AAQuery(mAA);
		// Loads get hoisted up to the first load in the chain. Stores get sunk down to the last store in the chain. Our algorithm for loads is:
		//
		// - Take the first element of the chain. This is the start of a new chain.
		// - Take the next element of `Chain` and check for may-alias instructions up to the start of NewChain. If no may-alias instrs, add it to
		//   NewChain. Otherwise, start a new NewChain.
		//
		// For stores it's the same except in the reverse direction.
		let isLoad = chain[0].mInst.mOpcode == .Load;
		for (int i < chain.Count)
		{
			let element = chain[isLoad ? i : chain.Count - 1 - i];
			if ((i == 0) || !IsSafeToMove(isLoad, element.mInst, result.Back[0].mInst, offsets, query))
				result.Add(new .());
			result.Back.Add(element);
		}
		RemoveSingleElements(result);
	}

	static void RemoveSingleElements(List<Chain> chains)
	{
		chains.RemoveAll(scope (chain) =>
			{
				if (chain.Count > 1)
					return false;
				delete chain;
				return true;
			});
	}

	/// Determines whether the element can be moved up (if isLoadChain) or down (if not) to begin -- i.e. there are no intervening may-alias
	/// instructions.
	bool IsSafeToMove(bool isLoadChain, MemoryInst element, MemoryInst begin, Dictionary<Instruction, int64> offsets, AAQuery query)
	{
		if (element == begin)
			return true;
		// Invariant loads can always be reordered; by definition they are not clobbered by stores.
		if (IsInvariantLoad(element))
			return true;
		let elementOffset = offsets[element];
		let elementSize = BytesOf(element);
		Instruction inst = element;
		repeat
		{
			inst = isLoadChain ? inst.mPrev : inst.mNext;
			if (!inst.MayReadOrWriteMemory)
				continue;
			// Loads can be reordered with other loads.
			if (isLoadChain && (inst.mOpcode == .Load))
				continue;
			// Stores can be sunk below invariant loads.
			if (!isLoadChain && IsInvariantLoad(inst))
				continue;
			// If inst is in the chain, we can tell whether it aliases the element by checking what offset it accesses. This may be better than AA is
			// able to do.
			//
			// We should really only have duplicate offsets for stores (the duplicate loads should be CSE'ed), but in case we have a duplicate load,
			// we'll split the chain so we don't have to handle this case specially.
			if (offsets.TryGetValue(inst, let offset))
			{
				if ((offset == elementOffset) || ((offset < elementOffset) && (offset &+ BytesOf((MemoryInst)inst) > elementOffset)) ||
					((elementOffset < offset) && (elementOffset &+ elementSize > offset)))
					return false; // We found an aliasing instruction; bail.
				continue; // We're confident there's no alias.
			}
			let effect = query.GetModRefInfo(inst, MemoryLocation.Get(element));
			if (isLoadChain ? effect.IsMod : !effect.IsNone)
				return false;
		}
		while (inst != begin);
		return true;
	}

	static uint64 CommonAlignment(uint64 align, uint64 offset) => (offset == 0) ? align : Math.Min(align, offset & (0 &- offset));

	IRType GetVectorType(IRType element, int count) => element.mContext.GetVector(element, (.)count);

	bool IsLegalMasked(bool isLoad, IRType type, uint64 align) => isLoad ? mTarget.IsLegalMaskedLoad(type, align) : mTarget.IsLegalMaskedStore(type, align);

	/// Splits the chain into subchains of instructions which read/write a contiguous block of memory. Discards any length-1 subchains (because
	/// there's nothing to vectorize in there). Also attempts to fill gaps with "extra" elements to artificially make chains contiguous in some cases.
	void SplitByContiguity(Chain chain, List<Chain> result)
	{
		SortInOffsetOrder(chain);
		// If the chain is not contiguous, we try to fill the gap with "extra" elements to artificially make it contiguous, to try to enable
		// vectorization. We only fill gaps if there is potential to end up with a legal masked load/store given the target, address space, and element
		// type. At this point, when querying the TTI, optimistically assume max alignment and max vector size, as SplitByAlignment will ensure the
		// final vector shape passes the legalization check.
		let first = chain[0];
		let elementType = TypeOf(first.mInst).ScalarType;
		let maxBits = mTarget.GetLoadStoreVecRegBitWidth(AddressSpaceOf(first.mInst));
		let tryFillGaps = IsLegalMasked(first.mInst.mOpcode == .Load, GetVectorType(elementType, maxBits / BitsOf(elementType)), (.)maxBits / 8);
		// Cache the best aligned element in the chain for use when creating extra elements.
		var bestAlign = first.mInst.mAlign;
		var bestOffset = first.mOffset;
		for (let element in chain)
		{
			if (element.mInst.mAlign > bestAlign)
			{
				bestAlign = element.mInst.mAlign;
				bestOffset = element.mOffset;
			}
		}
		result.Add(new .() { first });
		let typeBits = BitsOf(GetElementType(chain));
		var previous = first;
		for (int i = 1; i < chain.Count; i++)
		{
			let element = chain[i];
			let current = result.Back;
			let previousSize = BytesOf(previous.mInst), size = BytesOf(element.mInst);
			let previousEnd = previous.mOffset &+ previousSize, end = element.mOffset &+ size;
			// Add this instruction to the end of the current chain, or start a new one. Allow redundancy: partial or full overlap counts as contiguous,
			// if it is a multiple of the element size after vectorization.
			bool isContiguous = (element.mOffset <= previousEnd) && ((8 * (previousEnd &- element.mOffset)) % typeBits == 0);
			// If the chain is not contiguous, try to fill in gaps between the previous one and this. For now, we aren't filling gaps between load/stores
			// of different sizes. Additionally, as a conservative heuristic, we only fill gaps of 1-2 elements. Generating loads/stores with too many
			// unused bytes has a side effect of increasing register pressure (on NVIDIA targets at least), which could cancel out the benefits of
			// reducing number of load/stores.
			if (!isContiguous && tryFillGaps && (previousSize == size))
			{
				Element Fill(Element after, int64 offset) => CreateExtraElementAfter(after, TypeOf(previous.mInst), previousSize, "GapFill",
					CommonAlignment(bestAlign, (.)Math.Abs(offset &- bestOffset)));
				let gap = element.mOffset &- previousEnd;
				if (gap == previousSize)
				{
					// There is a single gap, create one extra element
					current.Add(Fill(previous, previousEnd));
					isContiguous = true;
				}
				// There are two gaps, only create two extra elements if the previous one is the first element in a sequence of four. This has the highest
				// chance of resulting in a beneficial vectorization.
				if ((gap == 2 * previousSize) && (current.Count % 4 == 1))
				{
					let extra = Fill(previous, previousEnd);
					current.Add(extra);
					current.Add(Fill(extra, previousEnd &+ previousSize));
					isContiguous = true;
				}
			}
			if (!isContiguous)
				result.Add(new .());
			result.Back.Add(element);
			// In certain cases when handling redundant elements with partial overlaps, the previous element may still extend beyond the current element.
			// Only update it if the current element is the new end of the chain.
			if (end >= previousEnd)
				previous = element;
		}
		RemoveSingleElements(result);
	}

	/// Gets the element type of the vector that the chain will load or store. This is nontrivial because the chain may contain elements of different
	/// types; e.g. it's legal to have a chain that contains both i32 and float.
	IRType GetElementType(Chain chain)
	{
		// The rules are:
		// - If there are any pointer types in the chain, use an integer type.
		// - Prefer an integer type if it appears in the chain.
		// - Otherwise, use the first type in the chain.
		//
		// The rule about pointer types is a simplification when we merge e.g. a load of a ptr and a double. There's no direct conversion from a ptr to
		// a double; it requires a ptrtoint followed by a bitcast.
		let first = TypeOf(chain[0].mInst).ScalarType;
		for (let element in chain)
		{
			if (TypeOf(element.mInst).ScalarType.IsPointer)
				return mFunc.Context.GetInt(BitsOf(first));
		}
		for (let element in chain)
		{
			let type = TypeOf(element.mInst).ScalarType;
			if (type.IsInteger)
				return type;
		}
		return first;
	}

	/// Splits the chain into subchains that make legal, aligned accesses. Discards any length-1 subchains.
	void SplitByAlignment(Chain chain, List<Chain> result)
	{
		// We use a simple greedy algorithm.
		// - Given a chain of length N, find all prefixes that
		//   (a) are not longer than the max register length, and
		//   (b) are a power of 2.
		// - Starting from the longest prefix, try to create a vector of that length.
		// - If one of them works, great. Repeat the algorithm on any remaining elements in the chain.
		// - If none of them work, discard the first element and repeat on a chain of length N-1.
		SortInOffsetOrder(chain);
		let vecRegBytes = mTarget.GetLoadStoreVecRegBitWidth(AddressSpaceOf(chain[0].mInst)) / 8;
		// For compile time reasons, we cache whether or not the superset of all candidate chains contains any extra loads/stores from earlier gap
		// filling.
		let mayContainExtra = ContainsExtraElements(chain);
		let candidates = scope List<(int end, int sizeBytes)>();
		for (int begin = 0; begin < chain.Count; begin++)
		{
			// Find candidate chains of size not greater than the largest vector reg. These chains are over the closed interval [begin, end].
			candidates.Clear();
			// Need to compute the size of every candidate chain from its beginning because of possible overlapping among chain elements.
			int size = BytesOf(chain[begin].mInst);
			var previousEnd = chain[begin].mOffset &+ size;
			for (int end = begin + 1; end < chain.Count; end++)
			{
				let readEnd = chain[end].mOffset &+ BytesOf(chain[end].mInst);
				size += Math.Max(0, readEnd &- previousEnd);
				if (size > vecRegBytes)
					break;
				candidates.Add((end, size));
				previousEnd = Math.Max(previousEnd, readEnd);
			}
			// Consider the longest chain first.
			for (int i = candidates.Count - 1; i >= 0; i--)
			{
				let extending = scope Chain();
				let end = candidates[i].end;
				if (!IsLegalAccess(chain, begin, end, candidates[i].sizeBytes, vecRegBytes, mayContainExtra, extending))
					continue;
				// Hooray, we can vectorize this chain!
				let part = new Chain();
				for (int j = begin; j <= end; j++)
					part.Add(chain[j]);
				part.AddRange(extending);
				result.Add(part);
				begin = end; // Skip over the instructions we've added to the chain.
				break;
			}
		}
	}

	/// Whether these elements can be accessed together, perhaps with some more that are added to extending.
	bool IsLegalAccess(Chain chain, int begin, int end, int candidateBytes, int vecRegBytes, bool mayContainExtra, Chain extending)
	{
		let first = chain[begin].mInst;
		let isLoad = first.mOpcode == .Load;
		let addressSpace = AddressSpaceOf(first);
		let elementType = GetElementType(chain);
		// Note, the element type is a power of 2, but might be less than one byte. For example, we can vectorize 2 x <2 x i4> to <4 x i4>, and in this
		// case it would be i4.
		let elementBits = BitsOf(elementType);
		int sizeBytes = candidateBytes;
		int count = 8 * sizeBytes / elementBits;
		let type = GetVectorType(elementType, count);
		let factor = 8 * vecRegBytes / elementBits;
		// Check that TTI is happy with this vectorization factor.
		let targetFactor = isLoad ? mTarget.GetLoadVectorFactor(factor, elementBits, elementBits * count / 8, type) :
			mTarget.GetStoreVectorFactor(factor, elementBits, elementBits * count / 8, type);
		if ((targetFactor != factor) && (targetFactor < count))
			return false;
		// If we're loading/storing from an alloca, align it if possible.
		//
		// FIXME: We eagerly upgrade the alignment, regardless of whether TTI tells us this is beneficial. This feels a bit odd, but it matches existing
		// tests. This isn't *so* bad, because at most we align to 4 bytes (current value of cStackAdjustedAlignment).
		//
		// FIXME: We will upgrade the alignment of the alloca even if it turns out we can't vectorize for some other reason.
		let pointer = first.Pointer;
		let isAlloca = (addressSpace == mLayout.mAllocaAddressSpace) && (pointer.StripPointerCasts() is AllocaInst);
		var align = first.mAlign;
		if (isAlloca && (align % (.)sizeBytes != 0) && IsAllowedAndFast(sizeBytes, addressSpace, cStackAdjustedAlignment, elementBits))
			align = Math.Max(align, Local.GetOrEnforceKnownAlignment(pointer, cStackAdjustedAlignment, mLayout, first, null, mTree));
		if (!IsAllowedAndFast(sizeBytes, addressSpace, align, elementBits))
		{
			// If we have a non-power-of-2 element count, attempt to extend the chain to the next power-of-2 if it makes the access allowed and fast.
			if ((count >= targetFactor) || MathExtras.IsPowerOf2((.)count) || (elementBits < 8))
				return false;
			let elementBytes = elementBits / 8;
			// targetFactor may be a lot higher than count, so only extend to the next power of 2.
			let newCount = (int)MathExtras.NextPowerOf2((.)count), newBytes = elementBytes * newCount;
			// Only artificially increase the chain if it would be allowed and fast and if the resulting masked load/store will be legal for the target.
			if (!IsLegalMasked(isLoad, GetVectorType(elementType, newCount), align) || !IsAllowedAndFast(newBytes, addressSpace, align, elementBits))
				return false;
			// We are basing each extra element on the first one, which means the offsets should be based on sizeBytes, which represents the offset from
			// there to the current end of the chain.
			for (int i < newCount - count)
				extending.Add(CreateExtraElementAfter(chain[begin], elementType, sizeBytes + i * elementBytes, "Extend", 1));
			// Update the size and number of elements for upcoming checks.
			sizeBytes = newBytes;
			count = newCount;
		}
		// If the candidate chain contains extra loads/stores from an earlier optimization, confirm legality now. This filter is essential because when
		// filling gaps in SplitByContiguity, we queried the API to check that (for a given element type and address space) there *may* have been a legal
		// masked load/store we could possibly create. Now, we need to check if the actual chain we ended up with is legal to turn into a masked
		// load/store.
		return !mayContainExtra || !ContainsExtraElements(((Span<Element>)chain).Slice(begin, end - begin + 1)) ||
			IsLegalMasked(isLoad, GetVectorType(elementType, count), align);
	}

	/// Checks if a potential vector load/store with a given alignment is allowed and fast. Aligned accesses are always allowed and fast, while
	/// misaligned accesses depend on TTI checks to determine whether they can and should be vectorized or kept as element-wise accesses.
	bool IsAllowedAndFast(int sizeBytes, int addressSpace, uint64 align, int elementBits)
	{
		// Aligned vector accesses are ALWAYS faster than element-wise accesses.
		if (align % (.)sizeBytes == 0)
			return true;
		// Ask TTI whether misaligned accesses are faster as vector or element-wise.
		if (!mTarget.AllowsMisalignedMemoryAccesses(sizeBytes * 8, addressSpace, align, let isVectorFast))
			return false;
		mTarget.AllowsMisalignedMemoryAccesses(elementBits, addressSpace, align, let isElementFast);
		return isVectorFast || !isElementFast;
	}

	// Code

	/// Converts the instrs in the chain into a single vectorized load or store. Adds the old scalar loads/stores to mToErase.
	bool VectorizeChain(Chain chain)
	{
		if (chain.Count < 2)
			return false;
		let hasExtra = ContainsExtraElements(chain);
		// If we are left with a two-element chain, and one of the elements is an extra element, we don't want to vectorize
		if ((chain.Count == 2) && hasExtra)
			return false;
		SortInOffsetOrder(chain);
		let elementType = GetElementType(chain);
		let elementBits = BitsOf(elementType);
		let first = chain[0].mInst;
		int chainBytes = BytesOf(first);
		var previousEnd = chain[0].mOffset &+ chainBytes;
		for (int i = 1; i < chain.Count; i++)
		{
			// Consider possible overlap.
			let end = chain[i].mOffset &+ BytesOf(chain[i].mInst);
			chainBytes += Math.Max(0, end &- previousEnd);
			previousEnd = Math.Max(previousEnd, end);
		}
		// The vector type is a power of 2 and 1 byte at smallest, but the element type may be smaller than 1 byte (e.g. <32 x i1>).
		let count = 8 * chainBytes / elementBits;
		let type = GetVectorType(elementType, count);
		var align = first.mAlign;
		// If this is a load/store of an alloca, we might have upgraded the alloca's alignment earlier. Get the new alignment.
		if (AddressSpaceOf(first) == mLayout.mAllocaAddressSpace)
			align = Math.Max(align, Local.GetOrEnforceKnownAlignment(first.Pointer, 0, mLayout, first, null, mTree));
		int IndexOf(Element element) => (.)(8 * (element.mOffset &- chain[0].mOffset)) / elementBits;
		// Loads get hoisted to the location of the first load in the chain. Stores get sunk to the location of the last store in the chain.
		let isLoad = first.mOpcode == .Load;
		var position = first;
		for (let element in chain)
		{
			if (isLoad ? element.mInst.ComesBefore(position) : position.ComesBefore(element.mInst))
				position = element.mInst;
		}
		mBuilder.SetInsertPoint(position);
		Instruction vectorized;
		if (isLoad)
		{
			// If the chain contains extra loads, we need to vectorize into a masked load.
			if (hasExtra)
				vectorized = mBuilder.CreateMaskedLoad(type, first.Pointer, align, CreateMaskForExtraElements(chain, type));
			else
				// A single element can happen due to a chain of redundant loads. In this case, just use the element-type, and avoid ExtractElement.
				vectorized = mBuilder.CreateAlignedLoad((count == 1) ? elementType : type, first.Pointer, align);
			for (let element in chain)
			{
				let inst = element.mInst;
				let index = IndexOf(element);
				Value value = vectorized;
				if (vectorized.mType.IsVector)
				{
					if (inst.mType.IsFixedVector)
					{
						let mask = scope List<int32>();
						for (int i < (.)inst.mType.NumElements)
							mask.Add((.)(index + i));
						value = mBuilder.CreateShuffleVector(vectorized, mask, inst.mName);
					}
					else
						value = mBuilder.CreateExtractElement(vectorized, mBuilder.GetInt32(index), inst.mName);
				}
				if (value.mType != inst.mType)
					value = mBuilder.CreateBitOrPointerCast(value, inst.mType);
				inst.ReplaceAllUsesWith(value);
			}
			// Finally, we need to reorder the instrs in the BB so that the (transitive) operands of the load appear before it. To see why, suppose we
			// have vectorized the following code:
			//
			// ptr1  = gep a, 1
			// load1 = load i32 ptr1
			// ptr0  = gep a, 0
			// load0 = load i32 ptr0
			//
			// We will put the vectorized load at the location of the earliest load in the BB, i.e. load1. We get:
			//
			// ptr1  = gep a, 1
			// loadv = load <2 x i32> ptr0
			// load0 = extractelement loadv, 0
			// load1 = extractelement loadv, 1
			// ptr0 = gep a, 0
			//
			// Notice that loadv uses ptr0, which is defined *after* it!
			Reorder(vectorized);
		}
		else
		{
			// Build the vector to store.
			Value vector = PoisonValue.Get(type);
			for (let element in chain)
			{
				let index = IndexOf(element);
				let stored = element.mInst.GetOperand(0);
				let lanes = stored.mType.IsFixedVector ? (int)stored.mType.NumElements : 1;
				for (int i < lanes)
				{
					var value = stored.mType.IsFixedVector ? mBuilder.CreateExtractElement(stored, mBuilder.GetInt32(i)) : stored;
					if (value.mType != elementType)
						value = mBuilder.CreateBitOrPointerCast(value, elementType);
					vector = mBuilder.CreateInsertElement(vector, value, mBuilder.GetInt32(index + i));
				}
			}
			// If the chain originates from extra stores, we need to vectorize into a masked store.
			if (hasExtra)
				vectorized = mBuilder.CreateMaskedStore(vector, first.Pointer, align, CreateMaskForExtraElements(chain, type));
			else
				vectorized = mBuilder.CreateAlignedStore(vector, first.Pointer, align);
		}
		let values = scope List<Value>();
		for (let element in chain)
			values.Add(element.mInst);
		VectorUtils.PropagateMetadata(vectorized, values);
		for (let element in chain)
			mToErase.Add(element.mInst);
		return true;
	}

	/// Reorders the instructions that inst depends on (the instructions defining its operands), to ensure they dominate it.
	static void Reorder(Instruction inst)
	{
		let toMove = scope HashSet<Instruction>();
		let work = scope List<Instruction>();
		work.Add(inst);
		while (!work.IsEmpty)
		{
			for (let operand in work.PopBack().Operands)
			{
				let used = operand as Instruction;
				// If it is in another BB, no need to move it, because this pass only vectorizes instructions within one BB.
				if ((used == null) || (used.mOpcode == .PHI) || (used.mParent != inst.mParent) || used.ComesBefore(inst))
					continue;
				toMove.Add(used);
				work.Add(used);
			}
		}
		// All instructions to move should follow inst.
		var next = inst.mNext;
		while (next != null)
		{
			let current = next;
			next = next.mNext;
			if (toMove.Contains(current))
				current.MoveBefore(inst);
		}
	}

	/// Create a new GEP and a new Load/Store instruction such that the GEP is pointing at the previous element + offset. In the case of stores, store
	/// poison. Extra elements will either be combined into a masked load/store or deleted before the end of the pass.
	Element CreateExtraElementAfter(Element previous, IRType type, int64 offset, StringView prefix, uint64 align)
	{
		mBuilder.SetInsertPoint(previous.mInst.mNext);
		let pointer = previous.mInst.Pointer;
		let index = mFunc.Context.GetInt(mFunc.Context.GetInt(mLayout.IndexBits(pointer.mType.AddressSpace)), (uint64)offset);
		let address = mBuilder.CreatePtrAdd(pointer, index, scope $"{prefix}GEP");
		let inst = (previous.mInst.mOpcode == .Load) ? mBuilder.CreateAlignedLoad(type, address, align, prefix) :
			mBuilder.CreateAlignedStore(PoisonValue.Get(type), address, align);
		// Attach all metadata to the new element. PropagateMetadata will fold it into the final vector when applicable.
		inst.CopyMetadata(previous.mInst);
		// Cache created elements for tracking and cleanup
		mExtraElements.Add(inst);
		return .(inst, previous.mOffset &+ offset);
	}

	/// Create a mask that masks off the extra elements in the chain, to be used for the creation of a masked load/store vector.
	Constant CreateMaskForExtraElements(Chain chain, IRType type)
	{
		let context = mFunc.Context;
		let elements = scope List<Constant>();
		for (int i < (.)type.NumElements)
			elements.Add(context.GetBool(false));
		for (let element in chain)
		{
			if (mExtraElements.Contains(element.mInst))
				continue;
			let index = (int)(8 * (element.mOffset &- chain[0].mOffset)) / BitsOf(type.ScalarType);
			let accessed = TypeOf(element.mInst);
			for (int i < (accessed.IsFixedVector ? (int)accessed.NumElements : 1))
				elements[index + i] = context.GetBool(true);
		}
		return context.GetAggregate(context.GetVector(context.GetInt(1), type.NumElements), elements);
	}

	/// Delete dead GEPs and extra Load/Store instructions created by CreateExtraElementAfter
	void DeleteExtraElements()
	{
		for (let extra in mExtraElements)
		{
			if (extra.mOpcode == .Load)
			{
				Local.RecursivelyDeleteTriviallyDeadInstructions(extra);
				continue;
			}
			// Unlike Extra Loads, Extra Stores won't be "dead", but should all be deleted regardless. They will have either been combined into a masked
			// store, or will be left behind and need to be cleaned up.
			let pointer = ((MemoryInst)extra).Pointer;
			extra.EraseFromParent();
			Local.RecursivelyDeleteTriviallyDeadInstructions(pointer);
		}
		mExtraElements.Clear();
	}

	// Distances between pointers

	static bool HasNoWrapFlag(Instruction inst, bool isSigned) => inst.mFlags.HasFlag(isSigned ? .NSW : .NUW);

	/// The constant that an addition without overflow adds.
	static int64? GetAddedConstant(Instruction inst, bool isSigned)
	{
		if ((inst == null) || (inst.mOpcode != .Add) || !HasNoWrapFlag(inst, isSigned))
			return null;
		let constant = inst.GetOperand(1) as ConstantInt;
		return (constant != null) ? constant.mValue.SExtValue : null;
	}

	static bool IsSafeAddSequence(int64 difference, Instruction a, int matchingA, Instruction b, int matchingB, bool isSigned)
	{
		// If both a and b are adds with NSW/NUW and with one of the operands being the same, we can guarantee that the transformation is safe if we can
		// prove that a won't overflow when the difference is added to its other operand. For example:
		// %tmp7 = add nsw i32 %tmp2, %v0
		// %tmp8 = sext i32 %tmp7 to i64
		// ...
		// %tmp11 = add nsw i32 %v0, 1
		// %tmp12 = add nsw i32 %tmp2, %tmp11
		// %tmp13 = sext i32 %tmp12 to i64
		//
		// Both %tmp7 and %tmp12 have the nsw flag and the first operand is %tmp2. It's guaranteed that adding 1 to %tmp7 won't overflow because %tmp11
		// adds 1 to %v0 and both %tmp11 and %tmp12 have the nsw flag.
		if (a.GetOperand(matchingA) != b.GetOperand(matchingB))
			return false;
		let otherA = a.GetOperand(1 - matchingA), otherB = b.GetOperand(1 - matchingB);
		let constantA = GetAddedConstant(otherA as Instruction, isSigned), constantB = GetAddedConstant(otherB as Instruction, isSigned);
		// Match `x +nsw/nuw y` and `x +nsw/nuw (y +nsw/nuw difference)`.
		if ((constantB != null) && (((Instruction)otherB).GetOperand(0) == otherA) && (difference == constantB.Value))
			return true;
		// Match `x +nsw/nuw (y +nsw/nuw -difference)` and `x +nsw/nuw (y +nsw/nuw x)`.
		if ((constantA != null) && (((Instruction)otherA).GetOperand(0) == otherB) && (difference == 0 &- constantA.Value))
			return true;
		// Match `x +nsw/nuw (y +nsw/nuw c)` and `x +nsw/nuw (y +nsw/nuw (c + difference))`.
		return (constantA != null) && (constantB != null) && (((Instruction)otherA).GetOperand(0) == ((Instruction)otherB).GetOperand(0)) &&
			(difference == constantB.Value &- constantA.Value);
	}

	/// Tries to compute the offset in bytes b - a.
	int64? GetConstantOffset(Value a, Value b, Instruction context, int depth = 0)
	{
		let bits = mLayout.IndexBits(a.mType.AddressSpace);
		APInt offsetA = .(bits, 0), offsetB = .(bits, 0);
		let pointerA = a.StripAndAccumulateConstantOffsets(mLayout, ref offsetA, false);
		let pointerB = b.StripAndAccumulateConstantOffsets(mLayout, ref offsetB, false);
		let width = mLayout.StoreSize(pointerA.mType) * 8;
		if (width != mLayout.StoreSize(pointerB.mType) * 8)
			return null;
		let known = offsetB.SExtValue &- offsetA.SExtValue;
		int64 Result(int64 offset) => APInt(bits, (uint64)offset, true).SExtValue;
		if (pointerA == pointerB)
			return Result(known);
		// Try to compute B - A.
		let distance = mEvolution.GetMinusSCEV(mEvolution.GetSCEV(pointerB), mEvolution.GetSCEV(pointerA));
		if (!(distance is SCEVCouldNotCompute))
		{
			if (let single = mEvolution.GetSignedRange(distance).SingleElement)
				return Result(known &+ single.SExtOrTrunc((.)width).SExtValue);
		}
		if (let difference = GetConstantOffsetComplexAddrs(pointerA, pointerB, context, depth))
			return Result(known &+ difference);
		return null;
	}

	int64? GetConstantOffsetComplexAddrs(Value a, Value b, Instruction context, int depth)
	{
		let gepA = a as GetElementPtrInst, gepB = b as GetElementPtrInst;
		if ((gepA == null) || (gepB == null))
			return GetConstantOffsetSelects(a, b, context, depth);
		// Look through GEPs after checking they're the same except for the last index.
		if ((gepA.NumOperands != gepB.NumOperands) || (gepA.NumOperands < 2))
			return null;
		let last = gepA.NumOperands - 1;
		var step = GepTypeBegin(gepA);
		for (int i < last)
		{
			if (gepA.GetOperand(i) != gepB.GetOperand(i))
				return null;
			if (i > 0)
				step.Next();
		}
		let extensionA = gepA.GetOperand(last) as Instruction, extensionB = gepB.GetOperand(last) as Instruction;
		if ((extensionA == null) || (extensionB == null) || (extensionA.mOpcode != extensionB.mOpcode) || (extensionA.mType != extensionB.mType))
			return null;
		// Only look through a ZExt/SExt.
		if ((extensionA.mOpcode != .SExt) && (extensionA.mOpcode != .ZExt))
			return null;
		let stride = (uint64)step.GetSequentialElementStride(mLayout).KnownMinValue;
		let isSigned = extensionA.mOpcode == .SExt;
		// At this point A could be a function parameter, i.e. not an instruction
		let valueA = extensionA.GetOperand(0);
		let instB = extensionB.GetOperand(0) as Instruction;
		if ((instB == null) || (valueA.mType != instB.mType))
			return null;
		let distance = mEvolution.GetMinusSCEV(mEvolution.GetSCEV(instB), mEvolution.GetSCEV(valueA));
		if (distance is SCEVCouldNotCompute)
			return null;
		let single = mEvolution.GetSignedRange(distance).SingleElement;
		if (single == null)
			return null;
		let difference = single.Value;
		// Now we need to prove that adding the difference to A won't overflow.
		bool isSafe = false;
		// First attempt: if B is an add with NSW/NUW, and B is the difference added to A, we're okay.
		if (let constant = GetAddedConstant(instB, isSigned))
			isSafe = difference.SExtValue <= constant;
		// Second attempt: check if we have eligible add NSW/NUW instruction sequences.
		let instA = valueA as Instruction;
		if (!isSafe && (instA != null) && (instA.mOpcode == .Add) && (instB.mOpcode == .Add) && HasNoWrapFlag(instA, isSigned) &&
			HasNoWrapFlag(instB, isSigned))
		{
			// In the checks below a matching operand in A and B is an operand which is the same in those two instructions. Below we account for possible
			// orders of the operands of these add instructions.
			for (int i < 4)
				isSafe |= IsSafeAddSequence(difference.SExtValue, instA, i / 2, instB, i % 2, isSigned);
		}
		// Third attempt:
		//
		// Assuming the difference is positive: If all set bits of it or any higher order bit other than the sign bit are known to be zero in A, we can
		// add it while guaranteeing no overflow of any sort.
		//
		// If the difference is negative, do the same, but swap A and B.
		if (!isSafe)
		{
			// When computing known bits, use the GEPs as context instructions, since they likely are in the same BB as the load/store.
			let known = ValueTracking.ComputeKnownBits(difference.IsNegative ? instB : valueA, mLayout, mAssumptions, context, mTree);
			var allowed = known.mZero;
			if (isSigned)
				allowed.ClearBit(allowed.Width - 1);
			isSafe = allowed.UGe(difference.Abs());
		}
		return isSafe ? (difference * APInt(difference.Width, stride)).SExtValue : null;
	}

	int64? GetConstantOffsetSelects(Value a, Value b, Instruction context, int depth)
	{
		if (depth == cMaxDepth)
			return null;
		let selectA = a as Instruction, selectB = b as Instruction;
		if ((selectA == null) || (selectB == null) || (selectA.mOpcode != .Select) || (selectB.mOpcode != .Select) ||
			(selectA.GetOperand(0) != selectB.GetOperand(0)))
			return null;
		let ifTrue = GetConstantOffset(selectA.GetOperand(1), selectB.GetOperand(1), context, depth + 1);
		if (ifTrue == null)
			return null;
		let ifFalse = GetConstantOffset(selectA.GetOperand(2), selectB.GetOperand(2), context, depth + 1);
		return ((ifFalse != null) && (ifTrue.Value == ifFalse.Value)) ? ifTrue : null;
	}

	// Finding chains

	static EquivalenceClass GetClass(List<EquivalenceClass> classes, ClassKey key)
	{
		for (let existing in classes)
		{
			if (existing.mKey == key)
				return existing;
		}
		let result = new EquivalenceClass();
		result.mKey = key;
		classes.Add(result);
		return result;
	}

	/// Merges the equivalence classes if they have underlying objects that differ by one level of indirection (i.e., one is a getelementptr and the
	/// other is the base pointer in that getelementptr).
	static void MergeEquivalenceClasses(List<EquivalenceClass> classes)
	{
		if (classes.Count < 2) // There is nothing to merge.
			return;
		// Groups of potentially merge-able equivalence classes: the same key but for the object.
		let groups = scope List<(ClassKey key, List<Value> objects)>();
		defer
		{
			for (let group in groups)
				delete group.objects;
		}
		for (let existing in classes)
		{
			var key = existing.mKey;
			key.mObject = null;
			List<Value> objects = null;
			for (let group in groups)
			{
				if (group.key == key)
					objects = group.objects;
			}
			if (objects == null)
				groups.Add((key, objects = new .()));
			objects.Add(existing.mKey.mObject);
		}
		for (let group in groups)
		{
			if (group.objects.Count < 2)
				continue;
			// Compute the ultimate targets for the underlying objects, where each step is a 1-level indirection only.
			let indirections = scope Dictionary<Value, Value>();
			for (let object in group.objects)
			{
				let target = ValueTracking.GetUnderlyingObject(object, 1);
				if (target != object)
					indirections[object] = target;
			}
			for (let object in group.objects)
			{
				var target = object;
				while (indirections.TryGetValue(target, let next))
					target = next;
				if (target == object)
					continue;
				var key = group.key;
				key.mObject = target;
				let to = GetClass(classes, key);
				key.mObject = object;
				let from = GetClass(classes, key);
				let merged = scope List<MemoryInst>();
				int i = 0, j = 0;
				while ((i < from.mInsts.Count) || (j < to.mInsts.Count))
				{
					if ((j == to.mInsts.Count) || ((i < from.mInsts.Count) && !to.mInsts[j].ComesBefore(from.mInsts[i])))
						merged.Add(from.mInsts[i++]);
					else
						merged.Add(to.mInsts[j++]);
				}
				to.mInsts.Clear();
				to.mInsts.AddRange(merged);
				classes.Remove(from);
				delete from;
			}
		}
	}

	/// Collects loads and stores grouped by "equivalence class", where:
	/// - all elements in an eq class are a load or all are a store,
	/// - they all load/store the same element size (it's OK to have e.g. i8 and <4 x i8> in the same class, but not i32 and <4 x i8>), and
	/// - they all have the same value for GetUnderlyingObject().
	void CollectEquivalenceClasses(List<MemoryInst> insts, List<EquivalenceClass> classes)
	{
		for (let inst in insts)
		{
			if (!inst.IsSimple)
				continue;
			let type = TypeOf(inst);
			let scalar = type.ScalarType;
			if (!scalar.IsInteger && !scalar.IsFloatingPoint && !scalar.IsPointer)
				continue;
			// Skip weird non-byte sizes. They probably aren't worth the effort of handling correctly.
			if (type.IsScalableVector)
				continue;
			let bits = BitsOf(type);
			if (bits % 8 != 0)
				continue;
			// Skip vectors of pointers. The vectorized load/store has an integer type, and there is no casting between the integer type and a vector of
			// pointers (e.g. i64 to <2 x ptr>)
			if (type.IsVector && scalar.IsPointer)
				continue;
			// Only handle power-of-two sized elements.
			if (!MathExtras.IsPowerOf2((.)BitsOf(scalar)))
				continue;
			let addressSpace = AddressSpaceOf(inst);
			let registerBits = mTarget.GetLoadStoreVecRegBitWidth(addressSpace);
			// No point in looking at these if they're too big to vectorize.
			if ((bits > registerBits / 2) || (type.IsVector && (mTarget.GetLoadVectorFactor(registerBits / bits, bits, bits / 8, type) == 0)))
				continue;
			var object = ValueTracking.GetUnderlyingObject(inst.Pointer);
			// The select's themselves are distinct instructions even if they share the same condition and evaluate to consecutive pointers for true and
			// false values of the condition. Therefore using the select's themselves for grouping instructions would put consecutive accesses into
			// different lists and they won't be even checked for being consecutive, and won't be vectorized.
			let select = object as Instruction;
			if ((select != null) && (select.mOpcode == .Select))
				object = select.GetOperand(0);
			GetClass(classes, .(object, addressSpace, BitsOf(scalar), inst.mOpcode == .Load)).mInsts.Add(inst);
		}
		MergeEquivalenceClasses(classes);
	}

	/// Partitions the instructions into "chains" where every instruction has a known constant offset from the first instr in the chain.
	void GatherChains(List<MemoryInst> insts, List<Chain> chains)
	{
		// Compare each instruction to leader of the N most recently-used chains. This limits the O(n^2) behavior of this pass while also allowing us to
		// build arbitrarily long chains. The chain used last is at the end here.
		for (let inst in insts)
		{
			Chain match = null;
			for (int i = chains.Count - 1; (i >= 0) && (chains.Count - i <= cMaxChainsToTry); i--)
			{
				let leader = chains[i][0].mInst;
				if (let offset = GetConstantOffset(leader.Pointer, inst.Pointer, leader.ComesBefore(inst) ? inst : leader))
				{
					match = chains[i];
					match.Add(.(inst, offset));
					chains.RemoveAt(i);
					break;
				}
			}
			chains.Add(match ?? new .() { .(inst, 0) });
		}
		for (int i < chains.Count / 2)
			Swap!(chains[i], chains[chains.Count - 1 - i]);
		RemoveSingleElements(chains);
	}
}
