// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/VectorUtils.cpp and llvm/include/llvm/Analysis/VectorUtils.h: groups of interleaved accesses
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// Loads or stores with the same stride, which together touch neighbouring elements
class InterleaveGroup
{
	public int mFactor;
	public bool mIsReverse;
	public uint64 mAlign;
	/// Keys are relative to the first member that was added.
	Dictionary<int, Instruction> mMembers = new .() ~ delete _;
	int mSmallestKey, mLargestKey;
	/// To avoid breaking dependences, vectorized instructions of an interleave group should be inserted at either the first load or the last store in
	/// program order.
	///
	/// E.g. %even = load i32             // Insert Position
	///      %add = add i32 %even         // Use of %even
	///      %odd = load i32
	///
	///      store i32 %even
	///      %odd = add i32               // Def of %odd
	///      store i32 %odd               // Insert Position
	public Instruction mInsertPos;

	public this(int factor, bool isReverse, uint64 align)
	{
		mFactor = factor;
		mIsReverse = isReverse;
		mAlign = align;
	}

	public this(Instruction inst, int stride, uint64 align)
	{
		mAlign = align;
		mInsertPos = inst;
		mFactor = Math.Abs(stride);
		mIsReverse = stride < 0;
		mMembers[0] = inst;
	}

	public int NumMembers => mMembers.Count;
	public bool IsFull => NumMembers == mFactor;

	/// Tries to add an access. Its index is relative to the current first member and may be negative.
	public bool InsertMember(Instruction inst, int index, uint64 align)
	{
		// Make sure the key fits in an int32, and is no special value of upstream's map.
		let key = index + mSmallestKey;
		if ((key != (int32)key) || (key == int32.MaxValue) || (key == int32.MinValue))
			return false;
		// Skip if there is already a member with the same index.
		if (mMembers.ContainsKey(key))
			return false;
		// The largest index is always less than the interleave factor.
		if (key > mLargestKey)
		{
			if (index >= mFactor)
				return false;
			mLargestKey = key;
		}
		else if (key < mSmallestKey)
		{
			if (mLargestKey - key >= mFactor)
				return false;
			mSmallestKey = key;
		}
		// It's always safe to select the minimum alignment.
		mAlign = Math.Min(mAlign, align);
		mMembers[key] = inst;
		return true;
	}

	public Instruction GetMember(int index) => mMembers.TryGetValue(mSmallestKey + index, let inst) ? inst : null;

	public int GetIndex(Instruction inst)
	{
		for (let member in mMembers)
		{
			if (member.value == inst)
				return member.key - mSmallestKey;
		}
		Runtime.FatalError("InterleaveGroup contains no such member");
	}

	/// Gives the wide access the metadata that all members have.
	public void AddMetadata(Instruction inst)
	{
		let values = scope List<Value>();
		for (int i < mFactor)
		{
			if (let member = GetMember(i))
				values.Add(member);
		}
		VectorUtils.PropagateMetadata(inst, values);
	}

	/// A group of loads, with gaps, and without a last member would read beyond the end.
	public bool RequiresScalarEpilogue
	{
		get
		{
			if (GetMember(mFactor - 1) != null)
				return false;
			// We have a group with gaps. It therefore can't be a reversed access, because such groups get invalidated (TODO).
			Runtime.Assert(!mIsReverse, "Group should have been invalidated");
			return true;
		}
	}
}

/// Finds the interleaved accesses of a loop.
///
/// Use this class to analyze interleaved accesses only when we can vectorize a loop. Otherwise it's meaningless to do analysis as the vectorization on
/// interleaved accesses is unsafe.
class InterleavedAccessInfo
{
	class StrideDescriptor
	{
		public Instruction mInst;
		/// It is negative for a reverse access.
		public int64 mStride;
		public SCEV mExpr;
		public int64 mSize;
		public uint64 mAlign;
	}

	PredicatedScalarEvolution mPredicated;
	Loop mLoop;
	DominatorTree mTree;
	LoopInfo mLoops;
	LoopAccessInfo mAccesses;
	int mMaxFactor;
	/// Load groups with gaps were found: the last iterations have to run in a scalar loop.
	public bool mRequiresScalarEpilogue;
	Dictionary<Instruction, InterleaveGroup> mGroupOf = new .() ~ delete _;
	public List<InterleaveGroup> mGroups = new .() ~ DeleteContainerAndItems!(_);
	/// Groups live until the end, as lists may still name them.
	List<InterleaveGroup> mReleased = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<Instruction, HashSet<Instruction>> mDependences = new .() ~ DeleteDictionaryAndValues!(_);

	public this(PredicatedScalarEvolution predicated, Loop loop, DominatorTree tree, LoopInfo loops, LoopAccessInfo accesses, int maxFactor)
	{
		mPredicated = predicated;
		mLoop = loop;
		mTree = tree;
		mLoops = loops;
		mAccesses = accesses;
		mMaxFactor = maxFactor;
	}

	public bool HasGroups => !mGroups.IsEmpty;
	public bool IsInterleaved(Instruction inst) => mGroupOf.ContainsKey(inst);
	public InterleaveGroup GetGroup(Instruction inst) => mGroupOf.TryGetValue(inst, let group) ? group : null;

	/// Forgets all groups. Tells whether there were any.
	public bool InvalidateGroups()
	{
		if (mGroups.IsEmpty)
			return false;
		mGroupOf.Clear();
		mReleased.AddRange(mGroups);
		mGroups.Clear();
		mRequiresScalarEpilogue = false;
		return true;
	}

	void Release(InterleaveGroup group)
	{
		mGroups.Remove(group);
		for (int i < group.mFactor)
		{
			if (let member = group.GetMember(i))
				mGroupOf.Remove(member);
		}
		mReleased.Add(group);
	}

	public void InvalidateGroupsRequiringScalarEpilogue()
	{
		if (!mRequiresScalarEpilogue)
			return;
		let old = scope List<InterleaveGroup>(mGroups.GetEnumerator());
		for (let group in old)
		{
			if (group.RequiresScalarEpilogue)
				Release(group);
		}
		mRequiresScalarEpilogue = false;
	}

	bool IsStrided(int64 stride) => (Math.Abs(stride) >= 2) && (Math.Abs(stride) <= mMaxFactor);
	bool IsPredicated(BasicBlock block) => LoopAccessInfo.BlockNeedsPredication(block, mLoop, mTree);

	void CollectConstStrideAccesses(List<StrideDescriptor> result)
	{
		let layout = mLoop.Header.mFunc.mModule.mDataLayout;
		// Since it's desired that the load/store instructions be maintained in "program order" for the interleaved access analysis, we have to visit the
		// blocks in the loop in reverse postorder (i.e., in a topological order). Such an ordering will ensure that any load/store that may be executed
		// before a second load/store will precede the second load/store in the list.
		let order = scope LoopBlocksDFS(mLoop, mLoops);
		for (int i < order.Count)
		{
			for (let inst in order.GetRPO(i).Instructions)
			{
				if ((inst.mOpcode != .Load) && (inst.mOpcode != .Store))
					continue;
				let access = (MemoryInst)inst;
				let type = access.AccessType;
				// Currently, codegen doesn't support cases where the type size doesn't match the alloc size. Skip them for now.
				let size = layout.AllocSize(type);
				if (type.IsScalable || (size * 8 != layout.SizeInBits(type)))
					continue;
				// We don't check wrapping here because we don't know yet if Ptr will be part of a full group or a group with gaps. Checking wrapping for all
				// pointers (even those that end up in groups with no gaps) will be overly conservative. For full groups, wrapping should be ok since if we
				// would wrap around the address space we would do a memory access at nullptr even without the transformation. The wrapping checks are
				// therefore deferred until after we've formed the interleaved groups.
				let entry = new StrideDescriptor();
				entry.mInst = inst;
				entry.mStride = LoopAccessInfo.GetPtrStride(mPredicated, type, access.Pointer, mLoop, mTree, mAccesses.SymbolicStrides, true, false) ?? 0;
				entry.mExpr = LoopAccessInfo.ReplaceSymbolicStride(mPredicated, mAccesses.SymbolicStrides, access.Pointer);
				entry.mSize = (int64)size;
				entry.mAlign = access.mAlign;
				result.Add(entry);
			}
		}
	}

	/// Code motion for interleaved accesses can potentially hoist strided loads and sink strided stores. This checks the legality of the following two
	/// conditions:
	///
	/// 1. Potentially moving a strided load (B) before any store (A) that precedes B, or
	///
	/// 2. Potentially moving a strided store (A) after any load or store (B) that A precedes.
	///
	/// It's legal to reorder A and B if we know there isn't a dependence from A to B. Note that this determination is conservative since some dependences
	/// could potentially be reordered safely.
	bool CanReorder(StrideDescriptor a, StrideDescriptor b)
	{
		// Code motion for interleaved accesses can't violate WAR dependences. Thus, reordering is legal if the source isn't a write.
		if (!a.mInst.MayWriteMemory)
			return true;
		// At least one of the accesses must be strided.
		if (!IsStrided(a.mStride) && !IsStrided(b.mStride))
			return true;
		// If dependence information is not available from LoopAccessInfo, conservatively assume the instructions can't be reordered.
		if (mAccesses?.Dependences == null)
			return false;
		return !mDependences.TryGetValue(a.mInst, let sinks) || !sinks.Contains(b.mInst);
	}

	// Analyze interleaved accesses and collect them into interleaved load and store groups.
	//
	// When generating code for an interleaved load group, we effectively hoist all loads in the group to the location of the first load in program order. When
	// generating code for an interleaved store group, we sink all stores to the location of the last store. This code motion can change the order of load and
	// store instructions and may break dependences.
	//
	// The code generation strategy mentioned above ensures that we won't violate any write-after-read (WAR) dependences.
	//
	// E.g., for the WAR dependence:  a = A[i];      // (1)
	//                                A[i] = b;      // (2)
	//
	// The store group of (2) is always inserted at or below (2), and the load group of (1) is always inserted at or above (1). Thus, the instructions will
	// never be reordered. All other dependences are checked to ensure the correctness of the instruction reordering.
	//
	// The algorithm visits all memory accesses in the loop in bottom-up program order. Program order is established by traversing the blocks in the loop in
	// reverse postorder when collecting the accesses.
	//
	// We visit the memory accesses in bottom-up order because it can simplify the construction of store groups in the presence of write-after-write (WAW)
	// dependences.
	//
	// E.g., for the WAW dependence:  A[i] = a;      // (1)
	//                                A[i] = b;      // (2)
	//                                A[i + 1] = c;  // (3)
	//
	// We will first create a store group with (3) and (2). (1) can't be added to this group because it and (2) are dependent. However, (1) can be grouped with
	// other accesses that may precede it in program order. Note that a bottom-up order does not imply that WAW dependences should not be checked.
	public void Analyze(bool allowPredicated)
	{
		// Holds all accesses with a constant stride.
		let accesses = scope List<StrideDescriptor>();
		defer { ClearAndDeleteItems!(accesses); }
		CollectConstStrideAccesses(accesses);
		if (accesses.IsEmpty)
			return;
		let descriptorOf = scope Dictionary<Instruction, StrideDescriptor>();
		for (let access in accesses)
			descriptorOf[access.mInst] = access;

		// Collect the dependences in the loop.
		if (mAccesses?.Dependences != null)
		{
			for (let dependence in mAccesses.Dependences)
			{
				if (mDependences.TryAdd(mAccesses.mMemoryInstructions[dependence.mSource], ?, let sinks))
					*sinks = new .();
				(*sinks).Add(mAccesses.mMemoryInstructions[dependence.mDestination]);
			}
		}

		let storeGroups = scope List<InterleaveGroup>();
		let loadGroups = scope List<InterleaveGroup>();
		// Groups added to this set cannot have new members added.
		let completedLoadGroups = scope List<InterleaveGroup>();

		// Search in bottom-up program order for pairs of accesses (A and B) that can form interleaved load or store groups. In the algorithm below, access A
		// precedes access B in program order. We initialize a group for B in the outer loop of the algorithm, and then in the inner loop, we attempt to insert
		// each A into B's group if:
		//
		//  1. A and B have the same stride,
		//  2. A and B have the same memory object size, and
		//  3. A belongs in B's group according to its distance from B.
		//
		// Special care is taken to ensure group formation will not break any dependences.
		for (int indexB = accesses.Count - 1; indexB >= 0; indexB--)
		{
			let b = accesses[indexB];
			// Initialize a group for B if it has an allowable stride. Even if we don't create a group for B, we continue with the bottom-up algorithm to ensure
			// we don't break any of B's dependences.
			InterleaveGroup groupB = null;
			if (IsStrided(b.mStride) && (!IsPredicated(b.mInst.mParent) || allowPredicated))
			{
				groupB = GetGroup(b.mInst);
				if (groupB == null)
				{
					groupB = new .(b.mInst, (int)b.mStride, b.mAlign);
					mGroupOf[b.mInst] = groupB;
					mGroups.Add(groupB);
					(b.mInst.MayWriteMemory ? storeGroups : loadGroups).Add(groupB);
				}
			}
			let isLoadGroup = (groupB != null) && loadGroups.Contains(groupB);

			for (int indexA = indexB - 1; indexA >= 0; indexA--)
			{
				let a = accesses[indexA];
				// Our code motion strategy implies that we can't have dependences between accesses in an interleaved group and other accesses located between
				// the first and last member of the group. Note that this also means that a group can't have more than one member at a given offset. The accesses
				// in a group can have dependences with other accesses, but we must ensure we don't extend the boundaries of the group such that we encompass
				// those dependent accesses.
				//
				// For example, assume we have the sequence of accesses shown below in a stride-2 loop:
				//
				//  (1, 2) is a group | A[i]   = a;  // (1)
				//                    | A[i-1] = b;  // (2) |
				//                      A[i-3] = c;  // (3)
				//                      A[i]   = d;  // (4) | (2, 4) is not a group
				//
				// Because accesses (2) and (3) are dependent, we can group (2) with (1) but not with (4). If we did, the dependent access (3) would be within
				// the boundaries of the (2, 4) group.
				let groupA = GetGroup(a.mInst);

				// If A is a load, dependencies are tolerable, there's nothing to do here. If both A and B belong to the same (store) group, they are
				// independent, even if dependencies have not been recorded. If both GroupA and GroupB are null, there's nothing to do here.
				if (a.mInst.MayWriteMemory && (groupA != groupB))
				{
					// If GroupB is a load group, we have to compare AI against all members of GroupB because if any load within GroupB has a dependency on AI,
					// we need to mark GroupB as complete and also release the store GroupA (if A belongs to one). The former prevents incorrect hoisting of
					// load B above store A while the latter prevents incorrect sinking of store A below load B.
					bool isDependent = false;
					if (isLoadGroup)
					{
						for (int i < groupB.mFactor)
						{
							let member = groupB.GetMember(i);
							isDependent |= (member != null) && !CanReorder(a, descriptorOf[member]);
						}
					}
					else
						isDependent = !CanReorder(a, b);
					if (isDependent)
					{
						// A has a store dependence on B (or on some load within GroupB) and is part of a store group. Release A's group to prevent illegal
						// sinking of A below B. A will then be free to form another group with instructions that precede it.
						if ((groupA != null) && storeGroups.Contains(groupA))
						{
							storeGroups.Remove(groupA);
							Release(groupA);
						}
						// If B is a load and part of an interleave group, no earlier loads can be added to B's interleave group, because this would mean the
						// DependentInst would move across store A. Mark the interleave group as complete.
						if (isLoadGroup && !completedLoadGroups.Contains(groupB))
							completedLoadGroups.Add(groupB);
					}
				}
				// Skip trying to add A to B, continue to look for other conflicting A's in groups to be released.
				if ((groupB != null) && completedLoadGroups.Contains(groupB))
					continue;

				// At this point, we've checked for illegal code motion. If either A or B isn't strided, there's nothing left to do.
				if (!IsStrided(a.mStride) || !IsStrided(b.mStride))
					continue;
				// Ignore A if it's already in a group or isn't the same kind of memory operation as B.
				if (IsInterleaved(a.mInst) || (a.mInst.MayReadMemory != b.mInst.MayReadMemory) || (a.mInst.MayWriteMemory != b.mInst.MayWriteMemory))
					continue;
				// Check rules 1 and 2. Ignore A if its stride or size is different from that of B.
				if ((a.mStride != b.mStride) || (a.mSize != b.mSize))
					continue;
				// Ignore A if the memory object of A and B don't belong to the same address space
				if (((MemoryInst)a.mInst).Pointer.mType.AddressSpace != ((MemoryInst)b.mInst).Pointer.mType.AddressSpace)
					continue;
				// Calculate the distance from A to B.
				let distance = mPredicated.mSE.GetMinusSCEV(a.mExpr, b.mExpr) as SCEVConstant;
				if (distance == null)
					continue;
				let bytes = distance.mValue.SExtValue;
				// Check rule 3. Ignore A if its distance to B is not a multiple of the size.
				if (bytes % b.mSize != 0)
					continue;
				// All members of a predicated interleave-group must have the same predicate, and currently must reside in the same BB.
				if ((IsPredicated(a.mInst.mParent) || IsPredicated(b.mInst.mParent)) && (!allowPredicated || (a.mInst.mParent != b.mInst.mParent)))
					continue;
				// The index of A is the index of B plus A's distance to B in multiples of the size.
				let index = (int32)(groupB.GetIndex(b.mInst) + bytes / b.mSize);
				// Try to insert A into B's group.
				if (groupB.InsertMember(a.mInst, index, a.mAlign))
				{
					mGroupOf[a.mInst] = groupB;
					// Set the first load in program order as the insert position.
					if (a.mInst.MayReadMemory)
						groupB.mInsertPos = a.mInst;
				}
			}
		}

		// Remove interleaved groups with gaps whose memory accesses may wrap around. We have to revisit the getPtrStride analysis, this time with
		// ShouldCheckWrap=true, since collectConstStrideAccesses does not check wrapping (see documentation there).
		// FORNOW we use Assume=false;
		for (let group in loadGroups)
		{
			// Case 1: A full group. Can Skip the checks; For full groups, if the wide load would wrap around the address space we would do a memory access at
			// nullptr even without the transformation.
			if (group.IsFull)
				continue;
			// Case 2: If first and last members of the group don't wrap this implies that all the pointers in the group don't wrap. So we check only group
			// member 0 (which is always guaranteed to exist), and group member Factor - 1; If the latter doesn't exist we rely on peeling (if it is a
			// non-reversed access -- see Case 3).
			if (ReleaseIfMemberMayWrap(group, 0))
				continue;
			if (group.GetMember(group.mFactor - 1) != null)
				ReleaseIfMemberMayWrap(group, group.mFactor - 1);
			else if (group.mIsReverse)
				Release(group);
			else
			{
				// Case 3: A non-reversed interleaved load group with gaps: We need to execute at least one scalar epilogue iteration. This will ensure we don't
				// speculatively access memory out-of-bounds. We only need to look for a member at index factor - 1, since every group must have a member at
				// index zero.
				mRequiresScalarEpilogue = true;
			}
		}
		for (let group in storeGroups)
		{
			// Case 1: A full group, as above.
			if (group.IsFull)
				continue;
			// Interleave-store-group with gaps is implemented using masked wide store. Remove interleaved store groups with gaps if masked-interleaved-accesses
			// are not enabled by the target.
			if (!allowPredicated)
			{
				Release(group);
				continue;
			}
			// Case 2: as above with the last group member. Case 3 (scalar epilog) is not relevant for stores with gaps, which are implemented with masked-store
			// (rather than speculative access, as in loads).
			if (ReleaseIfMemberMayWrap(group, 0))
				continue;
			for (int index = group.mFactor - 1; index > 0; index--)
			{
				if (group.GetMember(index) != null)
				{
					ReleaseIfMemberMayWrap(group, index);
					break;
				}
			}
		}
	}

	bool ReleaseIfMemberMayWrap(InterleaveGroup group, int index)
	{
		let member = (MemoryInst)group.GetMember(index);
		let stride = LoopAccessInfo.GetPtrStride(mPredicated, member.AccessType, member.Pointer, mLoop, mTree, mAccesses.SymbolicStrides, false, true);
		if ((stride ?? 0) != 0)
			return false;
		Release(group);
		return true;
	}
}

extension VectorUtils
{
	/// The narrowest types in which the values can be computed without changing what is used of them, by instruction. Instructions that need their whole
	/// type are left out.
	public static void ComputeMinimumValueSizes(List<BasicBlock> blocks, DemandedBits demandedBits, TargetTransformInfo target,
		List<(Instruction inst, int width)> result)
	{
		// DemandedBits will give us every value's live-out bits. But we want to ensure no extra casts would need to be inserted, so every DAG of connected
		// values must have the same minimum bitwidth.
		let classes = scope EquivalenceClasses<Value>();
		let worklist = scope List<Instruction>();
		let roots = scope HashSet<Instruction>();
		let visited = scope HashSet<Instruction>();
		let bits = scope Dictionary<Value, uint64>();
		let known = scope HashSet<Instruction>();

		// Determine the roots. We work bottom-up, from truncs or icmps.
		bool seenExtFromIllegalType = false;
		for (let block in blocks)
		{
			for (let inst in block.Instructions)
			{
				known.Add(inst);
				if ((target != null) && ((inst.mOpcode == .ZExt) || (inst.mOpcode == .SExt)) && !target.IsTypeLegal(inst.GetOperand(0).mType))
					seenExtFromIllegalType = true;
				// Only deal with non-vector integers up to 64-bits wide.
				if (((inst.mOpcode == .Trunc) || (inst.mOpcode == .ICmp)) && !inst.mType.IsVector && (inst.GetOperand(0).mType.ScalarSizeInBits <= 64))
				{
					// Don't make work for ourselves. If we know the loaded type is legal, don't add it to the worklist.
					if ((target != null) && (inst.mOpcode == .Trunc) && target.IsTypeLegal(inst.mType))
						continue;
					worklist.Add(inst);
					roots.Add(inst);
				}
			}
		}
		if (worklist.IsEmpty || ((target != null) && !seenExtFromIllegalType))
			return;

		void AddBits(Value value, uint64 mask)
		{
			if (bits.TryAdd(value, ?, let current))
				*current = mask;
			else
				*current |= mask;
		}

		// Now proceed breadth-first, unioning values together.
		while (!worklist.IsEmpty)
		{
			let inst = worklist.PopBack();
			classes.Insert(inst);
			let leader = classes.GetLeader(inst);
			if (!visited.Add(inst))
				continue;
			// If we encounter a type that is larger than 64 bits, we can't represent it so bail out.
			let demanded = demandedBits.GetDemandedBits(inst);
			if (demanded.Width > 64)
				return;
			let mask = demanded.ZExtValue;
			AddBits(leader, mask);
			bits[inst] = mask;
			// Casts, loads and instructions outside of our range terminate a chain successfully.
			if ((inst.mOpcode == .SExt) || (inst.mOpcode == .ZExt) || (inst.mOpcode == .Load) || !known.Contains(inst))
				continue;
			// Unsafe casts terminate a chain unsuccessfully. We can't do anything useful with bitcasts, ptrtoints or inttoptrs and it'd be unsafe to transform
			// anything that relies on them.
			if ((inst.mOpcode == .BitCast) || (inst.mOpcode == .PtrToInt) || (inst.mOpcode == .IntToPtr) || !inst.mType.IsInteger)
			{
				AddBits(leader, uint64.MaxValue);
				continue;
			}
			// We don't modify the types of PHIs. Reductions will already have been truncated if possible, and inductions' sizes will have been chosen by
			// indvars. Don't modify the types of operands of a call, as doing that would cause a signature mismatch.
			if ((inst is PHINode) || (inst is CallBase))
				continue;
			// All bits demanded, no point continuing.
			if (bits[leader] == uint64.MaxValue)
				continue;
			for (let operand in inst.Operands)
			{
				if (operand is BasicBlock)
					continue;
				classes.Union(leader, operand);
				if (let other = operand as Instruction)
					worklist.Add(other);
			}
		}

		// Now we've discovered all values, walk them to see if there are any users we didn't see. If there are, we can't optimize that chain.
		let values = scope List<Value>(bits.Keys);
		for (let value in values)
		{
			for (let use in value.Uses)
			{
				if (use.mUser.mType.IsInteger && !bits.ContainsKey(use.mUser))
				{
					classes.Insert(value);
					AddBits(classes.GetLeader(value), uint64.MaxValue);
				}
			}
		}

		for (let members in classes.GetSets(.. scope .()))
		{
			uint64 demanded = 0;
			for (let member in members)
			{
				if (bits.TryGetValue(member, let mask))
					demanded |= mask;
			}
			// Round up to a power of 2
			let minWidth = CeilWidth(demanded);
			// We don't modify the types of PHIs. If we are required to shrink a PHI, abandon this entire equivalence class.
			bool abort = false;
			for (let member in members)
				abort |= (member is PHINode) && (minWidth < member.mType.ScalarSizeInBits);
			if (abort)
				continue;
			for (let member in members)
			{
				let inst = member as Instruction;
				if (inst == null)
					continue;
				let type = roots.Contains(inst) ? inst.GetOperand(0).mType : inst.mType;
				if (minWidth >= type.ScalarSizeInBits)
					continue;
				// If any of M's operands demand more bits than MinBW then M cannot be performed safely in MinBW.
				bool needsMore = false;
				let count = (inst is CallBase) ? ((CallBase)inst).mNumArgs : inst.NumOperands;
				for (int i < count)
				{
					let number = inst.GetOperand(i) as ConstantInt;
					// For constants shift amounts, check if the shift would result in poison.
					if ((number != null) && inst.IsShift && (i == 1))
						needsMore |= number.mValue.UGe((uint64)minWidth);
					else if (!(inst.GetOperand(i) is BasicBlock))
						needsMore |= CeilWidth(demandedBits.GetDemandedBits(inst.GetOperandUse(i)).ZExtValue) > minWidth;
				}
				if (!needsMore)
					result.Add((inst, minWidth));
			}
		}
	}

	/// The number of bits in use, as a power of 2
	static int CeilWidth(uint64 mask)
	{
		let width = BeefLLVM.Support.MathExtras.BitWidth(mask);
		return (width <= 1) ? 1 : 1 << BeefLLVM.Support.MathExtras.BitWidth((uint64)width - 1);
	}

	// Masks

	/// Null if the group has no gaps.
	public static Constant CreateBitMaskForGaps(Context context, int lanes, InterleaveGroup group)
	{
		if (group.IsFull)
			return null;
		// TODO: support reversed access.
		let elements = scope List<Constant>();
		for (int i < lanes)
		{
			for (int j < group.mFactor)
				elements.Add(context.GetBool(group.GetMember(j) != null));
		}
		return context.GetAggregate(context.GetVector(context.Int1Type, (uint64)elements.Count), elements);
	}

	/// <0,0,0,1,1,1,2,2,2,3,3,3> for a factor of 3 and 4 lanes
	public static void CreateReplicatedMask(int factor, int lanes, List<int32> mask)
	{
		for (int i < lanes)
			mask.AddRepeated(factor, (int32)i);
	}

	/// <0, 4, 1, 5, 2, 6, 3, 7> for 4 lanes and 2 vectors
	public static void CreateInterleaveMask(int lanes, int vectors, List<int32> mask)
	{
		for (int i < lanes)
		{
			for (int j < vectors)
				mask.Add((int32)(j * lanes + i));
		}
	}

	public static void CreateStrideMask(int start, int stride, int lanes, List<int32> mask)
	{
		for (int i < lanes)
			mask.Add((int32)(start + i * stride));
	}

	public static void CreateSequentialMask(int start, int count, int undefs, List<int32> mask)
	{
		for (int i < count)
			mask.Add((int32)(start + i));
		mask.AddRepeated(undefs, -1);
	}

	/// Concatenates vectors of the same type. Only the last may be shorter.
	public static Value ConcatenateVectors(FoldingBuilder builder, Span<Value> vectors)
	{
		let current = scope List<Value>()..AddRange(vectors);
		while (current.Count > 1)
		{
			let next = scope List<Value>();
			for (int i = 0; i + 1 < current.Count; i += 2)
				next.Add(ConcatenateTwo(builder, current[i], current[i + 1]));
			if (current.Count % 2 != 0)
				next.Add(current.Back);
			current.Clear();
			current.AddRange(next);
		}
		return current[0];
	}

	static Value ConcatenateTwo(FoldingBuilder builder, Value a, Value b)
	{
		let countA = (int)a.mType.NumElements, countB = (int)b.mType.NumElements;
		var second = b;
		if (countA > countB)
			second = builder.CreateShuffleVector(b, CreateSequentialMask(0, countB, countA - countB, .. scope .()));
		return builder.CreateShuffleVector(a, second, CreateSequentialMask(0, countA + countB, 0, .. scope .()));
	}
}
