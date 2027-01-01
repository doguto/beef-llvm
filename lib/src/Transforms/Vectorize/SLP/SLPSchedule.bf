// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BlockScheduling
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.Transforms.Vectorize.SLPUtils;

namespace BeefLLVM.Transforms.Vectorize;

interface IReadyList
{
	void Insert(BoUpSLP.ScheduleEntity entity);
}

/// The ready-list of the dry-run.
class DryRunReadyList : SetVector<BoUpSLP.ScheduleEntity>, IReadyList
{
	public void Insert(BoUpSLP.ScheduleEntity entity) => Add(entity);
}

/// The ready-list of the real scheduling, sorted by the original instruction location. This lets the final schedule be as close as possible to
/// the original instruction order. Of two entities with the same priority only the first is kept.
class SortedReadyList : IReadyList
{
	/// In ascending order
	List<BoUpSLP.ScheduleEntity> mItems = new .() ~ delete _;

	public bool IsEmpty => mItems.IsEmpty;
	public BoUpSLP.ScheduleEntity PopFirst() => mItems.PopBack();

	public void Insert(BoUpSLP.ScheduleEntity entity)
	{
		int low = 0, high = mItems.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (mItems[middle].mPriority < entity.mPriority)
				low = middle + 1;
			else
				high = middle;
		}
		if ((low == mItems.Count) || (mItems[low].mPriority != entity.mPriority))
			mItems.Insert(low, entity);
	}
}

extension BoUpSLP
{
	/// The initial value for the dependency counters. It means that the dependencies are not calculated yet.
	const int cInvalidDeps = -1;
	/// Limits the number of alias checks. The limit is chosen so that it has no negative effect on the llvm benchmarks.
	const int cAliasedCheckLimit = 10;
	/// If a memory instruction has more than this distance to another, there is a dependency without an alias check.
	const int cMaxMemDepDistance = 160;
	/// If the scheduling region budget is used up by some instructions, we allow small regions to be scheduled even then.
	const int cMinScheduleRegionSize = 16;

	/// Represents a scheduling entity: data for single instructions to gather dependencies, a batch of instructions, going to be grouped
	/// together, or the extra user for "copyable" instructions.
	public abstract class ScheduleEntity : IHashable
	{
		/// Used for getting a "good" final ordering of instructions.
		public int mPriority;
		/// True if this instruction (or bundle) is scheduled (or considered as scheduled in the dry-run).
		public bool mIsScheduled;

		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(this) / 16;
		public abstract bool IsReady { get; }
		/// The dependency information has been calculated. Note that validity can vary between instructions within a single bundle.
		public abstract bool HasValidDependencies { get; }
	}

	public abstract class ScheduleMember : ScheduleEntity
	{
		public Instruction mInst;
		/// This data is in the current scheduling region if this matches the ID of the block scheduling.
		public int mSchedulingRegionID;
		/// The number of dependencies. Constitutes of the number of users of the instruction plus the number of dependent memory instructions (if
		/// any). This value is calculated on demand.
		public int mDependencies = cInvalidDeps;
		/// The number of dependencies minus the number of dependencies of scheduled instructions. As soon as this is zero, the instruction/bundle
		/// gets ready for scheduling. Note that this is negative as long as the dependencies are not calculated.
		public int mUnscheduledDeps = cInvalidDeps;

		public override bool IsReady => (mUnscheduledDeps == 0) && !mIsScheduled;
		public override bool HasValidDependencies => mDependencies != cInvalidDeps;
		public void ResetUnscheduledDeps() => mUnscheduledDeps = mDependencies;

		public void InitDependencies()
		{
			mDependencies = 0;
			mUnscheduledDeps = 0;
		}

		public void AddDependency(bool isScheduled)
		{
			mDependencies++;
			if (!isScheduled)
				mUnscheduledDeps++;
		}

		/// Clears all direct dependencies only, except for control and memory dependencies. Required for copyable elements to correctly handle
		/// control/memory deps and avoid extra recalculation of such deps.
		public void ClearDirectDependencies()
		{
			mDependencies = cInvalidDeps;
			mUnscheduledDeps = cInvalidDeps;
			mIsScheduled = false;
		}

		public virtual void ClearDependencies() => ClearDirectDependencies();
	}

	/// Contains all scheduling relevant data for an instruction: a single one or a member of an instruction bundle.
	public class ScheduleData : ScheduleMember
	{
		/// Single linked list of all memory instructions (e.g. load, store, call) in the block - until the end of the scheduling region.
		public ScheduleData mNextLoadStore;
		/// The dependent memory instructions, derived on demand in CalculateDependencies.
		public List<ScheduleData> mMemoryDependencies = new .() ~ delete _;
		/// List of instructions which this instruction could be control dependent on. Allowing such nodes to be scheduled below this one could
		/// introduce a runtime fault which didn't exist in the original program.
		/// ex: this is a load or udiv following a readonly call which inf loops
		public List<ScheduleData> mControlDependencies = new .() ~ delete _;

		public void Init(int regionID, Instruction inst)
		{
			mNextLoadStore = null;
			mSchedulingRegionID = regionID;
			ClearDependencies();
			mInst = inst;
		}

		public override void ClearDependencies()
		{
			ClearDirectDependencies();
			mMemoryDependencies.Clear();
			mControlDependencies.Clear();
		}
	}

	public class ScheduleBundle : ScheduleEntity
	{
		public List<ScheduleMember> mBundle = new .() ~ delete _;
		/// The TreeEntry that this bundle corresponds to.
		public TreeEntry mTE;

		public int UnscheduledDeps
		{
			get
			{
				int sum = 0;
				for (let member in mBundle)
				{
					if (member.mUnscheduledDeps == cInvalidDeps)
						return cInvalidDeps;
					sum += member.mUnscheduledDeps;
				}
				return sum;
			}
		}

		public override bool HasValidDependencies
		{
			get
			{
				for (let member in mBundle)
				{
					if (!member.HasValidDependencies)
						return false;
				}
				return true;
			}
		}

		public override bool IsReady => (UnscheduledDeps == 0) && !mIsScheduled;
	}

	/// Contains all scheduling relevant data for the copyable instruction. It models the virtual instructions, supposed to replace the original
	/// instructions. E.g., if instruction %0 = load is a part of the bundle [%0, %1], where %1 = add, then this models virtual instruction
	/// %virt = add %0, 0.
	public class ScheduleCopyableData : ScheduleMember
	{
		public EdgeInfo mEI;
		/// Bundle, this data is part of.
		public ScheduleBundle mBundle;

		public this(int regionID, Instruction inst, EdgeInfo edge, ScheduleBundle bundle)
		{
			mInst = inst;
			mEI = edge;
			mSchedulingRegionID = regionID;
			mBundle = bundle;
		}
	}

	/// Contains all scheduling data for a basic block. It does not schedule instructions, which are not memory read/write instructions and their
	/// operands are either constants, or arguments, or phis, or instructions from others blocks, or their users are phis or from the other
	/// blocks. The resulting vector instructions can be placed at the beginning of the basic block without scheduling (if operands does not need
	/// to be scheduled) or at the end of the block (if users are outside of the block). It allows to save some compile time and memory used by
	/// the compiler. ScheduleData is assigned for each instruction in between the boundaries of the tree entry, even for those, which are not
	/// part of the graph. It is required to correctly follow the dependencies between the instructions and their correct scheduling. The
	/// ScheduleData is not allocated for the instructions, which do not require scheduling, like phis, nodes with
	/// extractelements/insertelements only or nodes with instructions, with uses/operands outside of the block.
	public class BlockScheduling
	{
		BoUpSLP mSLP;
		public BasicBlock mBlock;
		/// Attaches ScheduleData to instructions. Note that the mapping survives during all vectorization iterations, i.e. the data is recycled.
		Dictionary<Instruction, ScheduleData> mData = new .() ~ DeleteDictionaryAndValues!(_);
		/// Attaches data to an edge and the operand instruction, represented as copyable element.
		Dictionary<SLPKey, ScheduleCopyableData> mCopyable = new .() ~ DeleteDictionaryAndValues!(_);
		/// Represents mapping between instruction and all related data (for all uses in the tree, represented as copyable element). The SLP tree
		/// may contain several representations of the same instruction.
		Dictionary<Instruction, List<ScheduleCopyableData>> mCopyableByInst = new .() ~ DeleteDictionaryAndValues!(_);
		/// Represents mapping between user value and operand number, the operand value and all related data. The relation is 1:n, because the same
		/// user may reference the same operand in different tree entries and the operand may be modelled by the different copyable data element.
		Dictionary<SLPKey, List<ScheduleCopyableData>> mCopyableByInstUser = new .() ~ DeleteDictionaryAndValues!(_);
		/// Represents mapping between instruction and all related data. It represents the mapping between the actual instruction and the last
		/// copyable data element in the chain. E.g., if the graph models the following instructions:
		/// %0 = non-add instruction ...
		/// ...
		/// %4 = add %3, 1
		/// %5 = add %4, 1
		/// %6 = insertelement poison, %0, 0
		/// %7 = insertelement %6, %5, 1
		/// And the graph is modeled as:
		/// [%5, %0] -> [%4, copyable %0 <0> ] -> [%3, copyable %0 <1> ]
		///          -> [1, 0]                 -> [%1, 0]
		///
		/// this map will map %0 only to the copyable element <1>, which is the last user (direct user of the actual instruction). <0> uses <1>, so
		/// <1> will keep the map to <0>, not the %0.
		Dictionary<Instruction, SetVector<ScheduleCopyableData>> mCopyableByUsers = new .() ~ DeleteDictionaryAndValues!(_);
		Dictionary<Instruction, List<ScheduleBundle>> mScheduledBundles = new .() ~ DeleteDictionaryAndValues!(_);
		List<ScheduleBundle> mScheduledBundlesList = new .() ~ DeleteContainerAndItems!(_);
		DryRunReadyList mReadyInsts = new .() ~ delete _;
		public Instruction mScheduleStart;
		/// The first instruction _after_ the scheduling region.
		public Instruction mScheduleEnd;
		/// The first and last memory accessing instruction in the scheduling region (can be null).
		ScheduleData mFirstLoadStoreInRegion, mLastLoadStoreInRegion;
		/// Is there an llvm.Stacksave or llvm.Stackrestore in the scheduling region? Used to optimize the dependence calculation for the common
		/// case where there isn't.
		bool mRegionHasStackSave;
		public int mRegionSize;
		public int mRegionSizeLimit;
		/// The ID of the scheduling region. For a new vectorization iteration this is incremented which "removes" all data from the region.
		int mRegionID = 1;

		public this(BoUpSLP slp, BasicBlock block)
		{
			mSLP = slp;
			mBlock = block;
			mRegionSizeLimit = slp.mOptions.mScheduleRegionSizeBudget;
		}

		public void Clear()
		{
			ClearWithValues!(mScheduledBundles);
			ClearAndDeleteItems!(mScheduledBundlesList);
			ClearWithValues!(mCopyable);
			ClearWithValues!(mCopyableByInst);
			ClearWithValues!(mCopyableByInstUser);
			ClearWithValues!(mCopyableByUsers);
			mReadyInsts.Clear();
			mScheduleStart = null;
			mScheduleEnd = null;
			mFirstLoadStoreInRegion = null;
			mLastLoadStoreInRegion = null;
			mRegionHasStackSave = false;
			// Reduce the maximum schedule region size by the size of the previous scheduling run.
			mRegionSizeLimit = Math.Max(mRegionSizeLimit - mRegionSize, cMinScheduleRegionSize);
			mRegionSize = 0;
			// Make a new scheduling region, i.e. all existing data is not in the new region yet.
			mRegionID++;
		}

		public ScheduleData GetScheduleData(Value value)
		{
			let inst = value as Instruction;
			if ((inst == null) || (inst.mParent != mBlock))
				return null;
			if (!mData.TryGetValue(inst, let data))
				return null;
			return IsInSchedulingRegion(data) ? data : null;
		}

		public ScheduleCopyableData GetScheduleCopyableData(EdgeInfo edge, Value value)
		{
			if (!mCopyable.TryGetValue(edge.KeyFor(value), let data))
				return null;
			return IsInSchedulingRegion(data) ? data : null;
		}

		/// For a user, its operand number and the operand
		void GetScheduleCopyableData(Value user, int operand, Value value, List<ScheduleCopyableData> result)
		{
			if (!mCopyableByInstUser.TryGetValue(.(user, operand, value), let list))
				return;
			for (let data in list)
			{
				if (IsInSchedulingRegion(data))
					result.Add(data);
			}
		}

		public void GetScheduleCopyableData(Instruction inst, List<ScheduleCopyableData> result)
		{
			if (!mCopyableByInst.TryGetValue(inst, let list))
				return;
			for (let data in list)
			{
				if (IsInSchedulingRegion(data))
					result.Add(data);
			}
		}

		public void GetScheduleCopyableDataUsers(Instruction inst, List<ScheduleCopyableData> result)
		{
			if (!mCopyableByUsers.TryGetValue(inst, let set))
				return;
			for (let data in set)
			{
				if (IsInSchedulingRegion(data))
					result.Add(data);
			}
		}

		static int NextIndex(List<Value> values, Value value, int start)
		{
			for (int i = start; i < values.Count; i++)
			{
				if (values[i] == value)
					return i;
			}
			return -1;
		}

		static int LaneOf(TreeEntry entry, int position, bool isStore) =>
			(isStore && !entry.mReorderIndices.IsEmpty) ? entry.mReorderIndices[position] : position;

		/// All operands of the given user are replaced by copyable data. If the instruction uses the same operand several times, check for the
		/// first use, then the second, etc.
		bool AreAllOperandsReplacedByCopyableData(Instruction user, Instruction op, int numOps)
		{
			if (mCopyable.IsEmpty)
				return false;
			let entries = mSLP.GetTreeEntries(user);
			if (entries.IsEmpty)
				return false;
			let reordered = scope Dictionary<TreeEntry, int>();
			int currentNumOps = 0;
			for (int operand < user.NumOperands)
			{
				if (user.GetOperand(operand) != op)
					continue;
				currentNumOps++;
				// Check all tree entries, if they have operands replaced by copyable data.
				for (let entry in entries)
				{
					int increment = 0;
					// Count the number of unique phi nodes, which are the parent for parent entry, and exit, if all the unique phis are processed.
					if (entry.IsNonSchedulableWithParentPhiNode)
					{
						let unique = scope HashSet<Value>();
						for (let value in entry.mUserTreeIndex.mUserTE.mScalars)
						{
							let phi = value as PHINode;
							if ((phi == null) || !unique.Add(phi))
								continue;
							for (int i < phi.NumIncoming)
							{
								if (phi.GetIncomingValue(i) == user)
								{
									increment++;
									break;
								}
							}
						}
					}
					else
					{
						for (let value in entry.mScalars)
						{
							if (value == user)
								increment++;
						}
					}
					// Check if the user is commutative. The commutatives are handled later, as their operands can be reordered. Same applies even for
					// non-commutative cmps, because we can invert their predicate potentially and, thus, reorder the operands.
					bool isCommutative = IsCommutative(user) && IsCommutableOperand(user, operand);
					if (!isCommutative)
					{
						let main = entry.GetMatchingMainOpOrAltOp(user);
						isCommutative = IsCommutative(main, user) && IsCommutableOperand(main, operand);
					}
					// The commutative user with the same operands can be safely considered as non-commutative, operands reordering does not change the
					// semantics.
					let hasSameOps = isCommutative && (user.GetOperand(0) == user.GetOperand(1));
					if ((!isCommutative || hasSameOps) && !(user is CmpInst))
					{
						if ((currentNumOps != numOps) || (GetScheduleCopyableData(.(entry, operand), op) != null))
							continue;
						return false;
					}
					reordered.TryAdd(entry, 0);
					reordered[entry] += increment;
				}
			}
			// Check the commutative/cmp entries.
			for (let (entry, known) in reordered)
			{
				var count = known;
				let unique = scope HashSet<Value>();
				let isNonSchedulable = entry.IsNonSchedulableWithParentPhiNode;
				for (int position = NextIndex(entry.mScalars, user, 0); position >= 0;)
				{
					let lane = LaneOf(entry, position, user.mOpcode == .Store);
					if (isNonSchedulable)
					{
						let phi = entry.mUserTreeIndex.mUserTE.mScalars[lane];
						if (!unique.Add(phi))
						{
							position = NextIndex(entry.mScalars, phi, position + 1);
							continue;
						}
					}
					for (int i < GetNumberOfPotentiallyCommutativeOps(entry.MainOp))
					{
						if ((entry.GetOperand(i)[lane] == op) && (GetScheduleCopyableData(.(entry, i), op) != null))
							count--;
					}
					// If parent node is schedulable, it will be handled correctly.
					position = NextIndex(entry.mScalars, user, position + 1);
				}
				if (count != numOps - 1)
					return false;
			}
			return true;
		}

		ScheduleCopyableData AddScheduleCopyableData(EdgeInfo edge, Instruction inst, ScheduleBundle bundle)
		{
			let key = edge.KeyFor(inst);
			if (!mCopyable.TryGetValue(key, var data))
				mCopyable[key] = data = new .(mRegionID, inst, edge, bundle);
			ListOf(mCopyableByInst, inst).Add(data);
			if (!mCopyableByUsers.TryGetValue(inst, var users))
				mCopyableByUsers[inst] = users = new .();
			if (!edge.IsValid)
			{
				users.Add(data);
				return data;
			}
			let entry = edge.mUserTE;
			let operand = entry.GetOperand(edge.mEdgeIdx);
			let visited = scope HashSet<Instruction>();
			for (int position = NextIndex(operand, inst, 0); position >= 0; position = NextIndex(operand, inst, position + 1))
			{
				let user = (Instruction)entry.mScalars[LaneOf(entry, position, IsOpcode(entry.mScalars[position], .Store))];
				if (!visited.Add(user))
					continue;
				ListOf(mCopyableByInstUser, .(user, edge.mEdgeIdx, inst)).Add(data);
				users.Add(data);
				// Remove extra deps for users, becoming non-immediate users of the instruction. It may happen, if the chain of same copyable elements
				// appears in the tree.
				if (user == inst)
				{
					let userData = GetScheduleCopyableData(entry.mUserTreeIndex, user);
					if (userData != null)
						users.Remove(userData);
				}
			}
			return data;
		}

		public Span<ScheduleBundle> GetScheduleBundles(Value value)
		{
			let inst = value as Instruction;
			if (inst == null)
				return default;
			if (mScheduledBundles.TryGetValue(inst, let bundles))
				return bundles;
			return default;
		}

		bool IsInSchedulingRegion(ScheduleMember member) => member.mSchedulingRegionID == mRegionID;

		bool IsInSchedulingRegion(ScheduleBundle bundle)
		{
			for (let member in bundle.mBundle)
			{
				if (!IsInSchedulingRegion(member))
					return false;
			}
			return true;
		}

		/// Decrement the unscheduled counter and insert to ready list if ready.
		void DecrementUnscheduled(ScheduleMember data, IReadyList readyList, bool isControl = false)
		{
			if ((!isControl && !data.HasValidDependencies) || (--data.mUnscheduledDeps != 0))
				return;
			// There are no more unscheduled dependencies after decrementing, so we can put the dependent instruction into the ready list.
			if (let copyable = data as ScheduleCopyableData)
			{
				if (copyable.mBundle.UnscheduledDeps == 0)
					readyList.Insert(copyable.mBundle);
				return;
			}
			let bundles = GetScheduleBundles(data.mInst);
			for (let bundle in bundles)
			{
				if (bundle.UnscheduledDeps == 0)
					readyList.Insert(bundle);
			}
			if (bundles.IsEmpty)
				readyList.Insert(data);
		}

		/// Counts of the uses of instruction operands that are still to be scheduled.
		class OperandUses
		{
			public Dictionary<Instruction, int> mUses = new .() ~ delete _;
			public int mTotal;
			public HashSet<SLPKey> mChecked = new .() ~ delete _;
		}

		void DecrementForOperand(Instruction inst, TreeEntry user, int operand, OperandUses uses, IReadyList readyList)
		{
			let copyable = GetScheduleCopyableData(.(user, operand), inst);
			if (copyable != null)
			{
				if (uses.mChecked.Add(.(copyable, operand, null)))
					DecrementUnscheduled(copyable, readyList);
				return;
			}
			if (!uses.mUses.TryGetValue(inst, let count) || (count <= 0))
				return;
			let data = GetScheduleData(inst);
			if ((data != null) && !uses.mChecked.Add(.(data, operand, null)))
				return;
			uses.mUses[inst] = count - 1;
			uses.mTotal--;
			if (data != null)
				DecrementUnscheduled(data, readyList);
		}

		void ProcessBundleMember(ScheduleMember member, Span<ScheduleBundle> bundles, IReadyList readyList)
		{
			// Handle the def-use chain dependencies.
			let inst = member.mInst;
			// If the member is in a vector bundle, its operands may have been reordered while the tree was built. We therefore need to get its
			// operands through the TreeEntry.
			if (!bundles.IsEmpty)
			{
				// Count uses of each instruction operand.
				let uses = scope OperandUses();
				if (member is ScheduleCopyableData)
				{
					// Copyable data is used only once (uses itself).
					uses.mUses[inst] = 1;
					uses.mTotal = 1;
				}
				else
				{
					for (let operand in inst.Operands)
					{
						if (let op = operand as Instruction)
						{
							uses.mUses.TryAdd(op, 0);
							uses.mUses[op]++;
							uses.mTotal++;
						}
					}
				}
				for (let bundle in bundles)
				{
					if (mCopyable.IsEmpty && (uses.mTotal == 0))
						break;
					let unique = scope HashSet<Value>();
					// Need to search for the lane since the tree entry can be reordered.
					let entry = bundle.mTE;
					let isNonSchedulable = entry.IsNonSchedulableWithParentPhiNode;
					for (int position = NextIndex(entry.mScalars, inst, 0); position >= 0; position = NextIndex(entry.mScalars, inst, position + 1))
					{
						let lane = LaneOf(entry, position, inst.mOpcode == .Store);
						// Count the number of unique phi nodes, which are the parent for parent entry, and exit, if all the unique phis are processed.
						if (isNonSchedulable && !unique.Add(entry.mUserTreeIndex.mUserTE.mScalars[lane]))
							continue;
						for (let operand in entry.mOperands)
						{
							if (let op = operand[lane] as Instruction)
								DecrementForOperand(op, entry, @operand.Index, uses, readyList);
						}
						// If parent node is schedulable, it will be handled correctly.
						if (entry.IsCopyableElement(inst))
							break;
					}
				}
			}
			else
			{
				// If it is a stand-alone instruction, no operand reordering has taken place, so we directly access its operands.
				for (int i < inst.NumOperands)
				{
					let op = inst.GetOperand(i) as Instruction;
					if (op == null)
						continue;
					let copyables = scope List<ScheduleCopyableData>();
					GetScheduleCopyableData(inst, i, op, copyables);
					for (let copyable in copyables)
						DecrementUnscheduled(copyable, readyList);
					if (!copyables.IsEmpty)
						continue;
					let data = GetScheduleData(op);
					if (data != null)
						DecrementUnscheduled(data, readyList);
				}
			}
			let data = member as ScheduleData;
			if (data == null)
				return;
			let visited = scope HashSet<ScheduleData>();
			for (let dependency in data.mMemoryDependencies)
			{
				if (visited.Add(dependency))
					DecrementUnscheduled(dependency, readyList);
			}
			visited.Clear();
			for (let dependency in data.mControlDependencies)
			{
				if (visited.Add(dependency))
					DecrementUnscheduled(dependency, readyList, true);
			}
		}

		/// Marks an instruction as scheduled and puts all dependent ready instructions into the ready-list.
		public void Schedule(ScheduleEntity entity, IReadyList readyList)
		{
			entity.mIsScheduled = true;
			if (let data = entity as ScheduleData)
			{
				let bundles = scope List<ScheduleBundle>();
				defer { ClearAndDeleteItems!(bundles); }
				let inst = data.mInst;
				for (let entry in mSLP.GetTreeEntries(inst))
				{
					if ((inst.mOpcode != .ExtractValue) && (inst.mOpcode != .ExtractElement) && !(inst is CallBase) && (inst.NumOperands != entry.NumOperands))
						continue;
					let bundle = new ScheduleBundle();
					bundle.mTE = entry;
					bundle.mBundle.Add(data);
					bundles.Add(bundle);
				}
				ProcessBundleMember(data, bundles, readyList);
				return;
			}
			let bundle = (ScheduleBundle)entity;
			for (let member in bundle.mBundle)
			{
				if (member is ScheduleCopyableData)
				{
					member.mIsScheduled = true;
					ProcessBundleMember(member, scope ScheduleBundle[](bundle), readyList);
					continue;
				}
				let bundles = GetScheduleBundles(member.mInst);
				bool areAllScheduled = !bundles.IsEmpty;
				for (let other in bundles)
					areAllScheduled &= other.mIsScheduled;
				if (areAllScheduled)
				{
					member.mIsScheduled = true;
					ProcessBundleMember(member, bundles, readyList);
				}
			}
		}

		/// Put all instructions into the ready list which are ready for scheduling.
		public void InitialFillReadyList(IReadyList readyList)
		{
			let visited = scope HashSet<ScheduleBundle>();
			for (var inst = mScheduleStart; inst != mScheduleEnd; inst = inst.mNext)
			{
				let data = GetScheduleData(inst);
				if ((data == null) || !data.HasValidDependencies || !data.IsReady)
					continue;
				let bundles = GetScheduleBundles(inst);
				for (let bundle in bundles)
				{
					if (visited.Add(bundle) && bundle.HasValidDependencies && bundle.IsReady)
						readyList.Insert(bundle);
				}
				if (bundles.IsEmpty)
					readyList.Insert(data);
			}
		}

		/// Build a bundle from the data nodes corresponding to the scalar instruction for each lane.
		ScheduleBundle BuildBundle(Span<Value> values, InstructionsState state, EdgeInfo edge)
		{
			let bundle = new ScheduleBundle();
			mScheduledBundlesList.Add(bundle);
			for (let value in values)
			{
				if (state.IsNonSchedulable(value))
					continue;
				let inst = (Instruction)value;
				if (state.IsCopyableElement(value))
				{
					// Add a copyable element model.
					bundle.mBundle.Add(AddScheduleCopyableData(edge, inst, bundle));
					continue;
				}
				// Group the instructions to a bundle.
				bundle.mBundle.Add(GetScheduleData(value));
				ListOf(mScheduledBundles, inst).Add(bundle);
			}
			return bundle;
		}

		static bool IsStackSaveOrRestore(Instruction inst) => (IntrinsicOf(inst) == .Stacksave) || (IntrinsicOf(inst) == .Stackrestore);

		void AddIfControlDependent(ScheduleData data, List<ScheduleData> controlDependent)
		{
			if (mRegionHasStackSave || !ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(data.mInst))
				controlDependent.Add(data);
		}

		/// It may not be possible to find the right order if copyable elements are involved.
		bool CannotScheduleCopyables(Span<Value> values, InstructionsState state, EdgeInfo edge)
		{
			let user = edge.mUserTE;
			// If the parent node is non-schedulable and the current node is copyable, and any of parent instructions are used outside several basic
			// blocks or in bin-op node - cancel scheduling, it may cause wrong def-use deps in analysis, leading to a crash. Non-scheduled nodes may
			// not have related data, which may lead to a skipped dep analysis.
			if ((user != null) && user.HasState && user.mDoesNotNeedToSchedule && (user.Opcode != .PHI))
			{
				for (let value in user.mScalars)
				{
					let inst = value as Instruction;
					if ((inst == null) || HasOneUser(inst))
						continue;
					for (let use in inst.Uses)
					{
						if (((Instruction)use.mUser).IsBinaryOp)
							return true;
					}
				}
			}
			if ((user != null) && user.HasState && user.HasCopyableElements && (user.MainOp.mParent == state.mMainOp.mParent))
			{
				bool areAllOutside = true;
				for (let value in values)
					areAllOutside &= state.IsCopyableElement(value) || IsUsedOutsideBlock(value);
				if (areAllOutside)
					return true;
			}
			// If any instruction is used outside block only and its operand is placed immediately before it, do not schedule, it may cause wrong
			// def-use chain.
			for (let value in values)
			{
				if ((value is PoisonValue) || state.IsCopyableElement(value) || !IsUsedOutsideBlock(value))
					continue;
				for (let operand in ((Instruction)value).Operands)
				{
					let inst = operand as Instruction;
					if (inst == null)
						continue;
					if (mSLP.IsVectorized(inst) && (inst.mNext == value))
						return true;
					break;
				}
			}
			if ((user != null) && user.IsNonSchedulableWithParentPhiNode)
			{
				let parent = user.mUserTreeIndex.mUserTE;
				let pairs = scope HashSet<SLPKey>();
				for (let value in parent.mScalars)
				{
					let op = parent.GetOperand(user.mUserTreeIndex.mEdgeIdx)[@value.Index] as Instruction;
					if ((op != null) && IsCommutative(op) && !pairs.Add(.(value, 0, op)))
						return true;
				}
			}
			return false;
		}

		/// Clear deps or recalculate the region, if the memory instruction is a copyable. It may have memory deps, which must be recalculated.
		void ClearDepsIfNeeded(ScheduleBundle bundle, InstructionsState state, EdgeInfo edge, List<ScheduleData> controlDependent)
		{
			let user = edge.mUserTE;
			let numOps = scope Dictionary<SLPKey, int>();
			for (let member in bundle.mBundle)
			{
				let inst = member.mInst;
				if (member is ScheduleCopyableData)
				{
					let data = GetScheduleData(inst);
					if ((data != null) && data.HasValidDependencies)
					{
						data.ClearDirectDependencies();
						AddIfControlDependent(data, controlDependent);
					}
					continue;
				}
				if (member.HasValidDependencies && (!state.AreInstructionsWithCopyableElements || !state.IsCopyableElement(inst)) &&
					!GetScheduleCopyableData(inst, .. scope .()).IsEmpty && (user != null) && user.HasState &&
					(!user.HasCopyableElements || !user.IsCopyableElement(inst)))
					member.ClearDirectDependencies();
				for (let operand in inst.Operands)
				{
					let key = SLPKey(inst, 0, operand);
					numOps.TryAdd(key, 0);
					let count = ++numOps[key];
					let op = operand as Instruction;
					if ((op == null) || !AreAllOperandsReplacedByCopyableData(inst, op, count))
						continue;
					let data = GetScheduleData(op);
					if ((data != null) && data.HasValidDependencies)
					{
						data.ClearDirectDependencies();
						AddIfControlDependent(data, controlDependent);
					}
				}
			}
		}

		void TryScheduleBundleImpl(bool mustReschedule, ScheduleBundle bundle, InstructionsState state, EdgeInfo edge, Instruction oldScheduleEnd)
		{
			var mustReschedule;
			let controlDependent = scope List<ScheduleData>();
			// The scheduling region got new instructions at the lower end (or it is a new region for the first bundle). This makes it necessary to
			// recalculate all dependencies. It is seldom that this needs to be done a second time after adding the initial bundle to the region.
			if ((oldScheduleEnd != null) && (mScheduleEnd != oldScheduleEnd))
			{
				for (let data in mData.Values)
				{
					if ((data.mInst.mParent == mBlock) && IsInSchedulingRegion(data))
						data.ClearDependencies();
				}
				for (let list in mCopyableByInst.Values)
				{
					for (let data in list)
					{
						if (IsInSchedulingRegion(data))
							data.ClearDependencies();
					}
				}
				mustReschedule = true;
			}
			// Check if the bundle data has deps for copyable elements already. In this case need to reset deps and recalculate it.
			if ((bundle != null) && !bundle.mBundle.IsEmpty)
			{
				if (state.AreInstructionsWithCopyableElements || !mCopyable.IsEmpty)
					ClearDepsIfNeeded(bundle, state, edge, controlDependent);
				CalculateDependencies(bundle, !mustReschedule, controlDependent);
			}
			if (mustReschedule)
			{
				ResetSchedule();
				InitialFillReadyList(mReadyInsts);
			}
			// Now try to schedule the new bundle or (if no bundle) just calculate dependencies. As soon as the bundle is "ready" it means that there
			// are no cyclic dependencies and we can schedule it. Note that's important that we don't "schedule" the bundle yet.
			while (((bundle == null) ? mustReschedule : !bundle.IsReady) && !mReadyInsts.IsEmpty)
			{
				let picked = mReadyInsts.PopBack();
				Schedule(picked, mReadyInsts);
				if (picked == bundle)
					break;
			}
		}

		/// Checks if a bundle of instructions can be scheduled, i.e. has no cyclic dependencies. This is only a dry-run, no instructions are
		/// actually moved at this stage. The bundle is null if none is needed.
		public bool TryScheduleBundle(Span<Value> values, InstructionsState state, EdgeInfo edge, out ScheduleBundle result)
		{
			result = null;
			// No need to schedule PHIs, insertelement, extractelement and extractvalue instructions.
			if ((state.mMainOp is PHINode) || IsVectorLikeInstWithConstOps(state.mMainOp))
				return true;
			let hasCopyables = state.AreInstructionsWithCopyableElements;
			if (hasCopyables && CannotScheduleCopyables(values, state, edge))
				return false;
			if ((!hasCopyables && DoesNotNeedToSchedule(values)) || AreAllNonSchedulable(state, values))
			{
				// If all operands were replaced by copyables, the operands of this node might be not, so need to recalculate dependencies for schedule
				// data, replaced by copyable schedule data.
				for (let value in values)
				{
					let inst = value as Instruction;
					if ((inst == null) || (hasCopyables && state.IsCopyableElement(value)))
						continue;
					let numOps = scope Dictionary<Value, int>();
					for (let operand in inst.Operands)
					{
						numOps.TryAdd(operand, 0);
						let count = ++numOps[operand];
						let op = operand as Instruction;
						if ((op == null) || !AreAllOperandsReplacedByCopyableData(inst, op, count))
							continue;
						// TODO: investigate how to improve it instead of early exiting.
						let data = GetScheduleData(op);
						if ((data != null) && data.HasValidDependencies)
							return false;
					}
				}
				return true;
			}
			// Initialize the instruction bundle.
			let oldScheduleEnd = mScheduleEnd;
			// Make sure that the scheduling region contains all instructions of the bundle.
			for (let value in values)
			{
				if (state.IsNonSchedulable(value))
					continue;
				if (!ExtendSchedulingRegion((Instruction)value))
				{
					// If the scheduling region got new instructions at the lower end (or it is a new region for the first bundle). This makes it necessary
					// to recalculate all dependencies. Otherwise the compiler may crash trying to incorrectly calculate dependencies and emit
					// instruction in the wrong order at the actual scheduling.
					TryScheduleBundleImpl(false, null, state, edge, oldScheduleEnd);
					return false;
				}
			}
			bool mustReschedule = false;
			for (let value in values)
			{
				if (state.IsNonSchedulable(value))
					continue;
				for (let copyable in GetScheduleCopyableData((Instruction)value, .. scope .()))
					mReadyInsts.Remove(copyable);
				let member = GetScheduleData(value);
				if (member == null)
					continue;
				// Make sure we don't leave the pieces of the bundle in the ready list when whole bundle might not be ready.
				mReadyInsts.Remove(member);
				for (let bundle in GetScheduleBundles(value))
					mReadyInsts.Remove(bundle);
				// A bundle member was scheduled as single instruction before and now needs to be scheduled as part of the bundle. We just get rid of the
				// existing schedule. Or a bundle member has deps calculated before it was copyable element - need to reschedule.
				if (state.IsCopyableElement(value) || member.mIsScheduled)
					mustReschedule = true;
			}
			let bundle = BuildBundle(values, state, edge);
			TryScheduleBundleImpl(mustReschedule, bundle, state, edge, oldScheduleEnd);
			if (bundle.IsReady)
			{
				result = bundle;
				return true;
			}
			RemoveBundle(bundle, values, state, edge);
			return false;
		}

		/// Restores what was before the bundle that cannot be scheduled.
		void RemoveBundle(ScheduleBundle bundle, Span<Value> values, InstructionsState state, EdgeInfo edge)
		{
			for (let member in bundle.mBundle)
			{
				// Copyable data scheduling is just removed.
				if ((member is ScheduleCopyableData) || !member.IsReady)
					continue;
				let bundles = GetScheduleBundles(member.mInst);
				if (bundles.IsEmpty)
				{
					mReadyInsts.Add(member);
					continue;
				}
				for (let other in bundles)
				{
					if (other.IsReady)
						mReadyInsts.Add(other);
				}
			}
			mScheduledBundlesList.PopBack();
			mReadyInsts.Remove(bundle);
			let controlDependent = scope List<ScheduleData>();
			for (let value in values)
			{
				if (state.IsNonSchedulable(value))
					continue;
				let inst = (Instruction)value;
				if (!state.IsCopyableElement(inst))
				{
					mScheduledBundles[inst].PopBack();
					continue;
				}
				// Remove the copyable data from the scheduling region and restore previous mappings.
				let data = mCopyableByInst[inst].PopBack();
				if (!mCopyableByUsers.TryGetValue(inst, var users))
					mCopyableByUsers[inst] = users = new .();
				users.Remove(data);
				if (edge.IsValid)
				{
					let entry = edge.mUserTE;
					let operand = entry.GetOperand(edge.mEdgeIdx);
					let visited = scope HashSet<Instruction>();
					for (int position = NextIndex(operand, inst, 0); position >= 0; position = NextIndex(operand, inst, position + 1))
					{
						let user = (Instruction)entry.mScalars[LaneOf(entry, position, IsOpcode(entry.mScalars[position], .Store))];
						if (!visited.Add(user))
							break;
						let list = ListOf(mCopyableByInstUser, .(user, edge.mEdgeIdx, inst));
						if (!list.IsEmpty)
							list.PopBack();
					}
					let userData = GetScheduleCopyableData(entry.mUserTreeIndex, inst);
					if (userData != null)
						users.Add(userData);
				}
				if (users.IsEmpty)
				{
					mCopyableByUsers.Remove(inst);
					delete users;
				}
				if (mCopyable.GetAndRemove(edge.KeyFor(inst)) case .Ok(let removed))
				{
					mReadyInsts.Remove(removed.value);
					delete removed.value;
				}
				// Need to recalculate dependencies for the actual schedule data.
				let actual = GetScheduleData(inst);
				if ((actual != null) && actual.HasValidDependencies)
				{
					actual.ClearDirectDependencies();
					AddIfControlDependent(actual, controlDependent);
				}
			}
			delete bundle;
			if (!controlDependent.IsEmpty)
				CalculateDependencies(null, false, controlDependent);
		}

		/// Extends the scheduling region so that the instruction is inside the region. Returns whether the region size is within the limit.
		bool ExtendSchedulingRegion(Instruction inst)
		{
			if (GetScheduleData(inst) != null)
				return true;
			if (mScheduleStart == null)
			{
				// It's the first instruction in the new region.
				InitScheduleData(inst, inst.mNext, null, null);
				mScheduleStart = inst;
				mScheduleEnd = inst.mNext;
				return true;
			}
			// Search up and down at the same time, because we don't know if the new instruction is above or below the existing scheduling region.
			// Ignore "AssumeLike" intrinsics so that's not counted against the budget. Otherwise debug info could affect codegen.
			Instruction SkipUp(Instruction start)
			{
				var current = start;
				while ((current != null) && ValueTracking.IsAssumeLikeIntrinsic(current))
					current = current.mPrev;
				return current;
			}
			Instruction SkipDown(Instruction start)
			{
				var current = start;
				while ((current != null) && ValueTracking.IsAssumeLikeIntrinsic(current))
					current = current.mNext;
				return current;
			}
			var up = SkipUp(mScheduleStart.mPrev), down = SkipDown(mScheduleEnd);
			while ((up != null) && (down != null) && (up != inst) && (down != inst))
			{
				if (++mRegionSize > mRegionSizeLimit)
					return false;
				up = SkipUp(up.mPrev);
				down = SkipDown(down.mNext);
			}
			if ((down == null) || (up == inst))
			{
				InitScheduleData(inst, mScheduleStart, null, mFirstLoadStoreInRegion);
				mScheduleStart = inst;
				return true;
			}
			InitScheduleData(mScheduleEnd, inst.mNext, mLastLoadStoreInRegion, null);
			mScheduleEnd = inst.mNext;
			return true;
		}

		/// Initialize the data structures for new instructions in the scheduling region.
		void InitScheduleData(Instruction from, Instruction to, ScheduleData previousLoadStore, ScheduleData nextLoadStore)
		{
			var current = previousLoadStore;
			for (var inst = from; inst != to; inst = inst.mNext)
			{
				// No need to allocate data for non-schedulable instructions.
				if (inst is PHINode)
					continue;
				if (!mData.TryGetValue(inst, var data))
					mData[inst] = data = new .();
				data.Init(mRegionID, inst);
				// If there is a simple load marked as invariant, we can ignore it. But, in the (unlikely) case of non-simple invariant load, we should
				// not ignore it.
				if (inst.MayReadOrWriteMemory && !((inst.mOpcode == .Load) && ((MemoryInst)inst).IsSimple && (inst.GetMetadata((.)MDKind.InvariantLoad) != null)) &&
					(IntrinsicOf(inst) != .Sideeffect) && (IntrinsicOf(inst) != .Pseudoprobe))
				{
					// Update the linked list of memory accessing instructions.
					if (current != null)
						current.mNextLoadStore = data;
					else
						mFirstLoadStoreInRegion = data;
					current = data;
				}
				if (IsStackSaveOrRestore(inst))
					mRegionHasStackSave = true;
			}
			if (nextLoadStore != null)
			{
				if (current != null)
					current.mNextLoadStore = nextLoadStore;
			}
			else
				mLastLoadStoreInRegion = current;
		}

		void AddUser(ScheduleMember member, ScheduleMember user, bool insertInReadyList, List<ScheduleMember> work)
		{
			member.AddDependency(user.mIsScheduled);
			if (!user.HasValidDependencies || (insertInReadyList && user.IsReady))
				work.Add(user);
		}

		void CalculateDependencies(ScheduleCopyableData data, bool insertInReadyList, List<ScheduleMember> work)
		{
			if (data.HasValidDependencies)
				return;
			data.InitDependencies();
			let entry = data.mEI.mUserTE;
			if (entry == null)
				return;
			let operand = entry.GetOperand(data.mEI.mEdgeIdx);
			let visited = scope HashSet<Instruction>();
			for (int position = NextIndex(operand, data.mInst, 0); position >= 0; position = NextIndex(operand, data.mInst, position + 1))
			{
				let user = (Instruction)entry.mScalars[LaneOf(entry, position, IsOpcode(entry.mScalars[position], .Store))];
				ScheduleMember userData = null;
				if (entry.IsCopyableElement(user))
				{
					// We may have not have related copyable scheduling data, if the instruction is non-schedulable.
					userData = GetScheduleCopyableData(entry.mUserTreeIndex, user);
				}
				else if (visited.Add(user))
					userData = GetScheduleData(user);
				if (userData != null)
					AddUser(data, userData, insertInReadyList, work);
			}
			if (!data.IsReady || (data.mDependencies != 0) || !entry.HasState)
				return;
			let main = entry.MainOp;
			bool hasOtherUses = main.mParent != data.mInst.mParent;
			if (!hasOtherUses && (main is PHINode))
			{
				hasOtherUses = main.HasNUsesOrMore(cUsesLimit);
				if (!hasOtherUses)
				{
					for (let use in main.Uses)
						hasOtherUses |= (use.mUser as Instruction)?.mParent == main.mParent;
				}
			}
			// If no uses in the block - mark as having pseudo-use, which cannot be scheduled. Prevents incorrect def-use tracking between external
			// user and actual instruction.
			if (hasOtherUses)
				data.AddDependency(false);
		}

		void CalculateDependencies(ScheduleData member, bool insertInReadyList, List<ScheduleMember> work)
		{
			if (member.HasValidDependencies)
				return;
			member.InitDependencies();
			let source = member.mInst;
			// Handle def-use chain dependencies.
			let numOps = scope Dictionary<Value, int>();
			for (let use in source.Uses)
			{
				let user = use.mUser;
				if (user is PHINode)
					continue;
				let data = GetScheduleData(user);
				if (data == null)
					continue;
				// The operand is a copyable element - skip.
				numOps.TryAdd(user, 0);
				let count = ++numOps[user];
				if (!AreAllOperandsReplacedByCopyableData((Instruction)user, source, count))
					AddUser(member, data, insertInReadyList, work);
			}
			for (let data in GetScheduleCopyableDataUsers(source, .. scope .()))
				AddUser(member, data, insertInReadyList, work);

			let visited = scope HashSet<Instruction>();
			void MakeControlDependent(Instruction inst)
			{
				// Do not mark control dependent twice.
				if (!visited.Add(inst))
					return;
				let data = GetScheduleData(inst);
				data.mControlDependencies.Add(member);
				AddUser(member, data, insertInReadyList, work);
			}
			// Any instruction which isn't safe to speculate at the beginning of the block is control depend on any early exit or non-willreturn call
			// which proceeds it.
			if (!ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(source))
			{
				for (var inst = source.mNext; inst != mScheduleEnd; inst = inst.mNext)
				{
					if (ValueTracking.IsSafeToSpeculativelyExecute(inst, mBlock.mFirst, mSLP.mAssumptions))
						continue;
					MakeControlDependent(inst);
					// Everything past here must be control dependent on I.
					if (!ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(inst))
						break;
				}
			}
			if (mRegionHasStackSave)
			{
				// If we have an inalloc alloca instruction, it needs to be scheduled after any preceding stacksave. We also need to prevent any alloca
				// from reordering above a preceding stackrestore.
				if (IsStackSaveOrRestore(source))
				{
					for (var inst = source.mNext; inst != mScheduleEnd; inst = inst.mNext)
					{
						// Any allocas past here must be control dependent on I, and I must be memory dependent on the source.
						if (IsStackSaveOrRestore(inst))
							break;
						if (inst.mOpcode == .Alloca)
							MakeControlDependent(inst);
					}
				}
				// In addition to the cases handle just above, we need to prevent allocas and loads/stores from moving below a stacksave or a
				// stackrestore. Avoiding moving allocas below stackrestore is currently thought to be conservatism. Moving loads/stores below a
				// stackrestore can lead to incorrect code.
				if ((source.mOpcode == .Alloca) || source.MayReadOrWriteMemory)
				{
					for (var inst = source.mNext; inst != mScheduleEnd; inst = inst.mNext)
					{
						if (!IsStackSaveOrRestore(inst))
							continue;
						MakeControlDependent(inst);
						break;
					}
				}
			}
			// Handle the memory dependencies (if any).
			if (member.mNextLoadStore == null)
				return;
			let location = GetLocation(source);
			let mayWrite = source.MayWriteMemory;
			int numAliased = 0, distance = 1;
			let isNonSimple = (location.mPtr == null) || !IsSimple(source);
			for (var data = member.mNextLoadStore; data != null; data = data.mNextLoadStore)
			{
				// We have two limits to reduce the complexity:
				// 1) cAliasedCheckLimit: It's a small limit to reduce calls to IsAliased (which is the expensive part in this loop).
				// 2) cMaxMemDepDistance: It's for very large blocks and it aborts the whole loop (even if the loop is fast, it's quadratic). It's
				//    important for the loop break condition (see below) to check this limit even between two read-only instructions.
				if ((distance >= cMaxMemDepDistance) || ((mayWrite || data.mInst.MayWriteMemory) &&
					(isNonSimple || (numAliased >= cAliasedCheckLimit) || mSLP.IsAliased(location, source, data.mInst))))
				{
					// We increment the counter only if the locations are aliased (instead of counting all alias checks). This gives a better balance
					// between reduced runtime and accurate dependencies.
					numAliased++;
					data.mMemoryDependencies.Add(member);
					AddUser(member, data, insertInReadyList, work);
				}
				// Example, explaining the loop break condition: Let's assume our starting instruction is i0 and the limit is 3.
				//
				//                      +--------v--v--v
				//             i0,i1,i2,i3,i4,i5,i6,i7,i8
				//             +--------^--^--^
				//
				// The limit let us stop alias-checking at i3 and we add dependencies from i0 to i3,i4,.. (even if they are not aliased). Previously we
				// already added dependencies from i3 to i6,i7,i8. As we added a dependency from i0 to i3, we have transitive dependencies from i0 to
				// i6,i7,i8 and we can abort this loop at i6.
				if (distance >= 2 * cMaxMemDepDistance)
					break;
				distance++;
			}
		}

		void CalculateMemberDependencies(ScheduleMember member, bool insertInReadyList, List<ScheduleMember> work)
		{
			if (let copyable = member as ScheduleCopyableData)
				CalculateDependencies(copyable, insertInReadyList, work);
			else
				CalculateDependencies((ScheduleData)member, insertInReadyList, work);
		}

		/// Updates the dependency information of a bundle (which may be missing) and of all instructions/bundles which depend on the original
		/// bundle.
		public void CalculateDependencies(ScheduleBundle original, bool insertInReadyList, List<ScheduleData> controlDependent = null)
		{
			let work = scope List<ScheduleMember>();
			if (original != null)
				work.Add(original.mBundle[0]);
			if (controlDependent != null)
			{
				for (let data in controlDependent)
					work.Add(data);
			}
			let visited = scope HashSet<ScheduleBundle>();
			while (!work.IsEmpty)
			{
				let member = work.PopBack();
				let copyable = member as ScheduleCopyableData;
				let bundles = (copyable != null) ? Span<ScheduleBundle>(&copyable.mBundle, 1) : GetScheduleBundles(member.mInst);
				if (bundles.IsEmpty)
				{
					if (!member.HasValidDependencies)
						CalculateMemberDependencies(member, insertInReadyList, work);
					if (insertInReadyList && member.IsReady)
						mReadyInsts.Add(member);
					continue;
				}
				for (let bundle in bundles)
				{
					if (bundle.HasValidDependencies || !visited.Add(bundle))
						continue;
					for (let other in bundle.mBundle)
						CalculateMemberDependencies(other, insertInReadyList, work);
				}
				if (insertInReadyList && member.IsReady)
				{
					for (let bundle in bundles)
					{
						if (bundle.IsReady)
							mReadyInsts.Add(bundle);
					}
				}
			}
		}

		/// Sets all instruction in the scheduling region to un-scheduled.
		public void ResetSchedule()
		{
			for (let data in mData.Values)
			{
				if ((data.mInst.mParent == mBlock) && IsInSchedulingRegion(data))
				{
					data.mIsScheduled = false;
					data.ResetUnscheduledDeps();
				}
			}
			for (let list in mCopyableByInst.Values)
			{
				for (let data in list)
				{
					if (IsInSchedulingRegion(data))
					{
						data.mIsScheduled = false;
						data.ResetUnscheduledDeps();
					}
				}
			}
			for (let bundles in mScheduledBundles.Values)
			{
				for (let bundle in bundles)
				{
					if (IsInSchedulingRegion(bundle))
						bundle.mIsScheduled = false;
				}
			}
			for (let data in mCopyable.Values)
			{
				if (IsInSchedulingRegion(data))
				{
					data.mIsScheduled = false;
					data.ResetUnscheduledDeps();
				}
			}
			mReadyInsts.Clear();
		}
	}

	BlockScheduling GetBlockScheduling(BasicBlock block)
	{
		if (!mBlocksSchedules.TryGetValue(block, var schedule))
		{
			mBlocksSchedules[block] = schedule = new .(this, block);
			mBlocksSchedulesList.Add(schedule);
		}
		return schedule;
	}

	void SetLastInstruction(TreeEntry entry, Instruction inst)
	{
		if (!mEntryToLastInstruction.ContainsKey(entry))
			mEntryToLastInstruction[entry] = new .(inst);
	}

	/// Performs the "real" scheduling. Done before vectorization is actually performed in a basic block.
	void ScheduleBlock(BlockScheduling schedule)
	{
		if (schedule.mScheduleStart == null)
			return;
		// A key point - if we got here, pre-scheduling was able to find a valid scheduling of the sub-graph of the scheduling window which consists
		// of all vector bundles and their transitive users. As such, we do not need to reschedule anything *outside of* that subgraph.
		schedule.ResetSchedule();
		// WARNING: If changing this order causes a correctness issue, that means there is some missing dependence edge in the schedule data graph.
		let ready = scope SortedReadyList();
		// Ensure that all dependency data is updated (for nodes in the sub-graph) and fill the ready-list with initial instructions.
		int index = 0;
		for (var inst = schedule.mScheduleStart; inst != schedule.mScheduleEnd; inst = inst.mNext)
		{
			let bundles = schedule.GetScheduleBundles(inst);
			let copyables = scope List<ScheduleCopyableData>();
			if (!bundles.IsEmpty)
			{
				for (let bundle in bundles)
				{
					bundle.mPriority = index++;
					if (!bundle.HasValidDependencies)
						schedule.CalculateDependencies(bundle, false);
				}
				schedule.GetScheduleCopyableData(inst, copyables);
			}
			else
			{
				schedule.GetScheduleCopyableDataUsers(inst, copyables);
				let data = schedule.GetScheduleData(inst);
				if (data != null)
				{
					data.mPriority = index++;
					if (!data.HasValidDependencies)
					{
						bool isNeeded = !copyables.IsEmpty;
						if (!isNeeded && mValueToGatherNodes.TryGetValue(inst, let entries))
						{
							for (let entry in entries)
								isNeeded |= entry.HasState && entry.HasCopyableElements && entry.IsCopyableElement(inst);
						}
						// Need to calculate deps for these nodes to correctly handle copyable dependencies, even if they were cancelled. If copyables bundle
						// was cancelled, the deps are cleared and need to recalculate them.
						if (isNeeded)
						{
							let bundle = scope ScheduleBundle();
							bundle.mBundle.Add(data);
							schedule.CalculateDependencies(bundle, false);
						}
					}
				}
			}
			for (int i = copyables.Count - 1; i >= 0; i--)
			{
				let bundle = copyables[i].mBundle;
				bundle.mPriority = index++;
				if (!bundle.HasValidDependencies)
					schedule.CalculateDependencies(bundle, false);
			}
		}
		schedule.InitialFillReadyList(ready);
		var last = schedule.mScheduleEnd;
		void Place(Instruction inst)
		{
			if (inst.mNext != last)
				inst.MoveBefore(last);
			last = inst;
		}
		// Do the "real" scheduling.
		let scheduled = scope HashSet<Instruction>();
		while (!ready.IsEmpty)
		{
			let picked = ready.PopFirst();
			// Move the scheduled instruction(s) to their dedicated places, if not there yet.
			if (let bundle = picked as ScheduleBundle)
			{
				for (let member in bundle.mBundle)
				{
					// If copyable must be schedule as part of something else, skip it.
					let inst = member.mInst;
					if (bundle.mTE.IsCopyableElement(inst) ? (schedule.GetScheduleData(inst) != null) : !scheduled.Add(inst))
						continue;
					Place(inst);
				}
				SetLastInstruction(bundle.mTE, last);
			}
			else
				Place(((ScheduleData)picked).mInst);
			schedule.Schedule(picked, ready);
		}
		// Avoid duplicate scheduling of the block.
		schedule.mScheduleStart = null;
	}
}
