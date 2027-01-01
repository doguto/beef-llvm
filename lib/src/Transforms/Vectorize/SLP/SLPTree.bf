// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: BoUpSLP, TreeEntry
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

/// A key of up to two objects and a number.
struct SLPKey : this(Object mA, int mB, Object mC), IHashable
{
	static int HashOf(Object object) => (int)Internal.UnsafeCastToPtr(object) / 16;
	public int GetHashCode() => (HashOf(mA) * 31 + mB) * 31 + HashOf(mC);
	public static bool operator==(Self a, Self b) => (a.mA === b.mA) && (a.mB == b.mB) && (a.mC === b.mC);
}

/// Tries to vectorize the scalars of a function bottom up: from a list of values that form the root of the tree to the operands.
class BoUpSLP : SLPBase
{
	/// Tracks the state we can represent the loads in the given sequence.
	public enum LoadsState
	{
		Gather,
		Vectorize,
		ScatterVectorize,
		StridedVectorize,
		CompressVectorize
	}

	/// If we decide to generate strided load / store, this struct contains all the necessary info. Note that Stride can be given either as a
	/// SCEV or as a Value if it already exists. To get the stride in bytes, it has to by multiplied by the size of element of the type.
	public struct StridedPtrInfo
	{
		public Value mStrideVal;
		public SCEV mStrideSCEV;
		public IRType mType;
	}

	/// This structure holds any data we need about the edges being traversed during BuildTreeRec: the user TreeEntry and the index of the edge.
	public struct EdgeInfo
	{
		public TreeEntry mUserTE;
		/// -1 if there is no user.
		public int mEdgeIdx = -1;

		public this()
		{
			mUserTE = null;
		}

		public this(TreeEntry user, int index)
		{
			mUserTE = user;
			mEdgeIdx = index;
		}

		public bool IsValid => mUserTE != null;
		public SLPKey KeyFor(Value value = null) => .(mUserTE, mEdgeIdx, value);
	}

	public enum EntryState
	{
		/// The node is regularly vectorized.
		case Vectorize;
		/// Masked scatter/gather node.
		case ScatterVectorize;
		/// Strided loads (and stores)
		case StridedVectorize;
		/// (Masked) load with compress.
		case CompressVectorize;
		/// Gather/buildvector node.
		case NeedToGather;
		/// Vectorized node, combined with its user into more complex node like select/cmp to minmax, mul/add to fma, etc. Must be used for the
		/// following nodes in the pattern, not the very first one.
		case CombinedVectorize;
		/// Splits the node into 2 subnodes, vectorizes them independently and then combines back.
		case SplitVectorize;
	}

	public enum CombinedOpcode
	{
		NotCombinedOp,
		MinMax,
		FMulAdd
	}

	public class TreeEntry
	{
		public List<Value> mScalars = new .() ~ delete _;
		/// The Scalars are vectorized into this value.
		WeakValue mVectorized = new .(null) ~ delete _;
		public EntryState mState;
		public CombinedOpcode mCombinedOp = .NotCombinedOp;
		/// Does this sequence require some shuffling?
		public List<int32> mReuseShuffleIndices = new .() ~ delete _;
		/// Does this entry require reordering?
		public List<int32> mReorderIndices = new .() ~ delete _;
		/// The TreeEntry index containing the user of this entry.
		public EdgeInfo mUserTreeIndex = .();
		/// The index of this entry in the tree.
		public int mIdx;
		/// For gather/buildvector/alt opcode nodes, which are combined from other nodes as a series of insertvector instructions.
		public List<(int entry, int lane)> mCombinedEntriesWithIndices = new .() ~ delete _;
		/// The operands of each instruction in each lane. This helps avoid the replication of the code that performs the reordering of operands.
		public List<List<Value>> mOperands = new .() ~ DeleteContainerAndItems!(_);
		/// Copyable elements of the entry node.
		HashSet<Value> mCopyableElements = new .() ~ delete _;
		public InstructionsState mS = .Invalid;
		/// Interleaving factor for interleaved loads Vectorize nodes.
		public int mInterleaveFactor;
		/// True if the node does not require scheduling.
		public bool mDoesNotNeedToSchedule;

		public Value VectorizedValue
		{
			get => mVectorized.Value;
			set => mVectorized.Set(value);
		}

		public bool IsGather => mState == .NeedToGather;
		public bool HasState => mS.IsValid;
		public Opcode Opcode => mS.Opcode;
		public Opcode AltOpcode => mS.AltOpcode;
		public Instruction MainOp => mS.mMainOp;
		public Instruction AltOp => mS.mAltOp;
		public bool IsAltShuffle => mS.IsAltShuffle;
		/// Its opcode, if all of the scalars have one.
		public bool HasOpcode(Opcode opcode) => HasState && (mS.Opcode == opcode);

		/// Common mask for reorder indices and reused scalars.
		public void GetCommonMask(List<int32> mask)
		{
			mask.Clear();
			if (mState == .SplitVectorize)
				return;
			InversePermutation(mReorderIndices, mask);
			AddMask(mask, mReuseShuffleIndices);
		}

		/// The mask for split nodes.
		public void GetSplitMask(List<int32> mask)
		{
			FillMask(mask, VectorFactor);
			let offset = mCombinedEntriesWithIndices.Back.lane;
			let commonVF = Math.Max(offset, mScalars.Count - offset);
			for (let position in mReorderIndices)
			{
				let index = @position.Index;
				mask[position] = (int32)(index + ((index >= offset) ? commonVF - offset : 0));
			}
		}

		/// Updates (reorders) SplitVectorize node according to the given mask and order.
		public void ReorderSplitNode(int index, Span<int32> mask, Span<int32> maskOrder)
		{
			let newMask = scope List<int32>(), newMaskOrder = scope List<int32>();
			Iota(newMask, VectorFactor);
			Iota(newMaskOrder, VectorFactor);
			let offset = (index == 0) ? 0 : mCombinedEntriesWithIndices.Back.lane;
			for (int i < mask.Length)
			{
				newMask[i + offset] = mask[i] + (.)offset;
				newMaskOrder[i + offset] = maskOrder[i] + (.)offset;
			}
			ReorderScalars(mScalars, newMask);
			ReorderOrder(mReorderIndices, newMaskOrder, true);
			if (!mReorderIndices.IsEmpty && IsIdentityOrder(mReorderIndices))
				mReorderIndices.Clear();
		}

		static bool IsSame(Span<Value> values, Span<Value> scalars, Span<int32> mask)
		{
			if ((mask.Length != values.Length) && (values.Length == scalars.Length))
				return SameValues(values, scalars);
			if (values.Length != mask.Length)
				return false;
			for (int i < values.Length)
			{
				if ((mask[i] == cPoison) ? !(values[i] is UndefValue) : (values[i] != scalars[mask[i]]))
					return false;
			}
			return true;
		}

		/// The scalars are equal to this entry.
		public bool IsSame(Span<Value> values)
		{
			if (mReorderIndices.IsEmpty)
				return IsSame(values, mScalars, mReuseShuffleIndices);
			// TODO: implement matching if the nodes are just reordered, still can treat the vector as the same if the list of scalars matches VL
			// directly, without reordering.
			let mask = scope List<int32>();
			InversePermutation(mReorderIndices, mask);
			if (values.Length == mScalars.Count)
				return IsSame(values, mScalars, mask);
			if (values.Length == mReuseShuffleIndices.Count)
			{
				AddMask(mask, mReuseShuffleIndices);
				return IsSame(values, mScalars, mask);
			}
			return false;
		}

		/// The entry has same operands as the other.
		public bool HasEqualOperands(TreeEntry other)
		{
			if (other.NumOperands != NumOperands)
				return false;
			let used = scope bool[NumOperands];
			for (let operand in other.mOperands)
			{
				bool isFound = false;
				for (int k < NumOperands)
				{
					if (!used[k] && SameValues(mOperands[k], operand))
					{
						used[k] = true;
						isFound = true;
						break;
					}
				}
				if (!isFound)
					return false;
			}
			return true;
		}

		/// Final vectorization factor for the node. Defined by the total number of vectorized scalars, including those, used several times in the
		/// entry and counted in the reuse indices, if any.
		public int VectorFactor => mReuseShuffleIndices.IsEmpty ? mScalars.Count : mReuseShuffleIndices.Count;

		public void SetOperand(int index, Span<Value> values)
		{
			while (mOperands.Count <= index)
				mOperands.Add(new .());
			Assign(mOperands[index], values);
		}

		public void SetOperands(List<List<Value>> operands)
		{
			for (let operand in operands)
				SetOperand(@operand.Index, operand);
		}

		public void ReorderOperands(Span<int32> mask)
		{
			for (let operand in mOperands)
				ReorderScalars(operand, mask);
		}

		public List<Value> GetOperand(int index) => mOperands[index];
		public int NumOperands => mOperands.Count;
		public Instruction GetMatchingMainOpOrAltOp(Instruction inst) => mS.GetMatchingMainOpOrAltOp(inst);
		public void AddCopyableElement(Value value) => mCopyableElements.Add(value);
		public bool IsCopyableElement(Value value) => mCopyableElements.Contains(value);
		public bool HasCopyableElements => !mCopyableElements.IsEmpty;

		/// The position of the value within the vector of scalars, or its first use in the reuse indices if there are any.
		public int FindLaneForValue(Value value)
		{
			int found = VectorFactor;
			for (int i < mScalars.Count)
			{
				if (mScalars[i] != value)
					continue;
				found = i;
				if (!mReorderIndices.IsEmpty)
					found = mReorderIndices[found];
				if (mReuseShuffleIndices.IsEmpty)
					break;
				let position = mReuseShuffleIndices.IndexOf((.)found);
				if (position >= 0)
				{
					found = position;
					break;
				}
			}
			return found;
		}

		/// Build a shuffle mask for graph entry which represents a merge of main and alternate operations.
		public void BuildAltOpShuffleMask(delegate bool(Instruction) isAltOp, List<int32> mask, List<Value> opScalars = null, List<Value> altScalars = null)
		{
			let count = mScalars.Count;
			FillMask(mask, count);
			let orderMask = scope List<int32>();
			if (!mReorderIndices.IsEmpty)
				InversePermutation(mReorderIndices, orderMask);
			for (int i < count)
			{
				let index = mReorderIndices.IsEmpty ? i : orderMask[i];
				if (mScalars[index] is PoisonValue)
					continue;
				let inst = (Instruction)mScalars[index];
				if (isAltOp(inst))
				{
					mask[i] = (.)(count + index);
					altScalars?.Add(inst);
				}
				else
				{
					mask[i] = (.)index;
					opScalars?.Add(inst);
				}
			}
			if (!mReuseShuffleIndices.IsEmpty)
			{
				let old = scope List<int32>(mask.GetEnumerator());
				mask.Clear();
				for (let index in mReuseShuffleIndices)
					mask.Add((index != cPoison) ? old[index] : cPoison);
			}
		}

		public bool IsNonPowOf2Vec => !IsPowerOf2(mScalars.Count);

		public Value GetOrdered(int index)
		{
			if (mReorderIndices.IsEmpty)
				return mScalars[index];
			return mScalars[mReorderIndices.IndexOf((.)index)];
		}

		/// The node is not scheduled, and the only user is a node of phis.
		public bool IsNonSchedulableWithParentPhiNode => mDoesNotNeedToSchedule && mUserTreeIndex.IsValid && mUserTreeIndex.mUserTE.HasState &&
			(mUserTreeIndex.mUserTE.mState != .SplitVectorize) && (mUserTreeIndex.mUserTE.Opcode == .PHI);
	}

	/// This struct describes one external user in the vectorized tree.
	public struct ExternalUser
	{
		public Value mScalar;
		/// Null if the scalar will be used later, after vectorization.
		public User mUser;
		/// Vector node, the value is part of.
		public TreeEntry mE;
		/// Which lane does the scalar belong to.
		public int mLane;

		public this(Value scalar, User user, TreeEntry entry, int lane)
		{
			mScalar = scalar;
			mUser = user;
			mE = entry;
			mLane = lane;
		}
	}

	/// The mask, the type of the load, the interleave factor and whether the load is masked.
	public class CompressData
	{
		public List<int32> mMask = new .() ~ delete _;
		public IRType mLoadType;
		public int mInterleaveFactor;
		public bool mIsMasked;
	}

	// Vectorization state
	public List<TreeEntry> mTree = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<TreeEntry, StridedPtrInfo> mStridedPtrInfos = new .() ~ delete _;
	/// Maps a specific scalar to its tree entry(ies).
	Dictionary<Value, List<TreeEntry>> mScalarToTreeEntries = new .() ~ DeleteDictionaryAndValues!(_);
	/// List of deleted non-profitable nodes.
	HashSet<TreeEntry> mDeletedNodes = new .() ~ delete _;
	/// List of nodes, transformed to gathered, with their conservative gather/buildvector cost estimation.
	Dictionary<TreeEntry, InstructionCost> mTransformedToGatherNodes = new .() ~ delete _;
	/// Maps the operand index and entry to the corresponding tree entry.
	Dictionary<SLPKey, TreeEntry> mOperandsToTreeEntry = new .() ~ delete _;

	/// The node of an operand.
	public TreeEntry GetOperandEntry(TreeEntry entry, int index) => mOperandsToTreeEntry[EdgeInfo(entry, index).KeyFor()];

	/// Scalars, used in split vectorize nodes.
	Dictionary<Value, List<TreeEntry>> mScalarsInSplitNodes = new .() ~ DeleteDictionaryAndValues!(_);
	/// Maps a value to the proposed vectorizable size.
	Dictionary<Value, int> mInstrElementSize = new .() ~ delete _;
	/// A list of scalars that we found that we need to keep as scalars.
	HashSet<Value> mMustGather = new .() ~ delete _;
	/// A set of first non-schedulable values.
	HashSet<Value> mNonScheduledFirst = new .() ~ delete _;
	/// A map between the vectorized entries and the last instructions in the bundles. The bundles are built in use order, not in the def order of
	/// the instructions. So, we cannot rely directly on the last instruction in the bundle being the last instruction in the program order during
	/// vectorization process since the basic blocks are affected, need to pre-gather them before.
	Dictionary<TreeEntry, WeakValue> mEntryToLastInstruction = new .() ~ DeleteDictionaryAndValues!(_);
	/// Keeps the mapping between the last instructions and their insertion points, which is an instruction-after-the-last-instruction.
	Dictionary<Instruction, Instruction> mLastInstructionToPos = new .() ~ delete _;
	/// List of gather nodes, depending on other gather/vector nodes, which should be emitted after the vector instruction emission process to
	/// correctly handle order of the vector instructions and shuffles.
	SetVector<TreeEntry> mPostponedGathers = new .() ~ delete _;
	Dictionary<Value, SetVector<TreeEntry>> mValueToGatherNodes = new .() ~ DeleteDictionaryAndValues!(_);
	/// A list of the load entries (node indices), which can be vectorized using strided or masked gather approach, but attempted to be
	/// represented as contiguous loads.
	SetVector<int> mLoadEntriesToVectorize = new .() ~ delete _;
	/// true if graph nodes transforming mode is on.
	bool mIsGraphTransformMode;
	/// The index of the first gathered load entry in the tree.
	int? mGatheredLoadsEntriesFirst;
	/// Maps compress entries to their mask data for the final codegen.
	Dictionary<TreeEntry, CompressData> mCompressEntryToData = new .() ~ DeleteDictionaryAndValues!(_);
	/// Cache for alias results.
	Dictionary<SLPKey, bool> mAliasCache = new .() ~ delete _;
	/// Cache for queries inside AA. This is preserved globally through SLP because we don't perform any action which invalidates capture results.
	AAQuery mBatchAA ~ delete _;
	/// Temporary store for deleted instructions. Instructions will be deleted eventually when the object is destructed. The deferral is required
	/// to ensure that there are no incorrect collisions in the alias cache, which can happen if a new instruction is allocated at the same
	/// address as a previously deleted instruction.
	SetVector<Instruction> mDeletedInstructions = new .() ~ delete _;
	/// Set of the instruction, being analyzed already for reductions.
	HashSet<Instruction> mAnalyzedReductionsRoots = new .() ~ delete _;
	/// Set of hashes for the list of reduction values already being analyzed.
	HashSet<int> mAnalyzedReductionVals = new .() ~ delete _;
	/// Values, already been analyzed for minimal bitwidth and found to be non-profitable.
	HashSet<Value> mAnalyzedMinBWVals = new .() ~ delete _;
	/// A list of values that need to extracted out of the tree.
	List<ExternalUser> mExternalUses = new .() ~ delete _;
	/// A list of GEPs which can be replaced by scalar GEPs instead of extractelement instructions.
	HashSet<Value> mExternalUsesAsOriginalScalar = new .() ~ delete _;
	/// A list of scalar to be extracted without specific user because of too many uses.
	HashSet<Value> mExternalUsesWithNonUsers = new .() ~ delete _;
	/// Values used only by @llvm.assume calls.
	HashSet<Value> mEphValues = new .() ~ delete _;
	/// Holds all of the instructions that we gathered, shuffle instructions and extractelements.
	SetVector<Instruction> mGatherShuffleExtractSeq = new .() ~ delete _;
	/// A list of blocks that we are going to CSE.
	HashSet<BasicBlock> mCSEBlocks = new .() ~ delete _;
	/// List of hashes of vector of loads, which are known to be non vectorizable.
	HashSet<int> mKnownNonVectorizableLoads = new .() ~ delete _;
	/// Attaches the scheduling structures to basic blocks, in the order in which these were found.
	Dictionary<BasicBlock, BlockScheduling> mBlocksSchedules = new .() ~ delete _;
	List<BlockScheduling> mBlocksSchedulesList = new .() ~ DeleteContainerAndItems!(_);
	/// List of users to ignore during scheduling and that don't need extracting. Belongs to the caller.
	HashSet<Value> mUserIgnoreList;

	// Analysis and block reference.
	public IRFunction mFunc;
	public ScalarEvolution mEvolution;
	public LoopInfo mLoops;
	public DominatorTree mDominators;
	public DemandedBits mDemandedBits;
	int mMaxVecRegSize;
	int mMinVecRegSize;
	public TargetBuilder mBuilder ~ delete _;
	/// A map of entries of scalar integer values to the smallest bit width with which they can legally be represented, and whether the value must
	/// be signed-extended, rather than zero-extended, back to its original width.
	Dictionary<TreeEntry, (int bits, bool isSigned)> mMinBWs = new .() ~ delete _;
	/// Final size of the reduced vector, if the current graph represents the input for the reduction and it was possible to narrow the size of
	/// the reduction.
	int mReductionBitWidth;
	/// Canonical graph size before the transformations.
	int mBaseGraphSize = 1;
	/// If the tree contains any zext/sext/trunc nodes, contains max-min pair of type sizes, used in the tree.
	(int max, int min)? mCastMaxMinBWSizes;
	/// Indices of the vectorized nodes, which supposed to be the roots of the new bitwidth analysis attempt, like trunc, IToFP or ICmp.
	SetVector<int> mExtraBitWidthNodes = new .() ~ delete _;

	public this(IRFunction func, AnalysisManager analyses) : base(func, analyses)
	{
		mFunc = func;
		mEvolution = analyses.Get<ScalarEvolution>(func);
		mLoops = analyses.Get<LoopInfo>(func);
		mDominators = analyses.Get<DominatorTree>(func);
		mDemandedBits = analyses.Get<DemandedBits>(func);
		mBatchAA = new .(analyses.Get<AAResults>(func));
		mBuilder = new .(func.Context, mLayout);
		CodeMetrics.GetEphemeralValues(null, mAssumptions, mEphValues);
		// Use the vector register size specified by the target unless overridden by a command-line option.
		// TODO: It would be better to limit the vectorization factor based on data type rather than just register size. For example, x86 AVX has
		//       256-bit registers, but it does not support integer operations at that width (that requires AVX2).
		mMaxVecRegSize = mOptions.mMaxVectorRegSize ?? mTarget.VectorRegisterBitWidth;
		mMinVecRegSize = mOptions.mMinVectorRegSize ?? mTarget.MinVectorRegisterBitWidth;
	}

	public ~this()
	{
		let dead = scope List<Instruction>();
		for (let inst in mDeletedInstructions)
		{
			if (inst.mParent == null)
				continue;
			for (let operand in inst.Operands)
			{
				let op = operand as Instruction;
				if ((op != null) && !IsDeleted(op) && HasOneUser(op) && Local.WouldBeTriviallyDead(op, mLibrary) && !dead.Contains(op))
					dead.Add(op);
			}
			inst.DropAllReferences();
		}
		for (let inst in mDeletedInstructions)
			inst.EraseFromParent();
		// Cleanup any dead scalar code feeding the vectorized instructions
		let handles = scope WeakValueList();
		for (let inst in dead)
			handles.Add(inst);
		while (!handles.IsEmpty)
		{
			if (let inst = handles.PopBack() as Instruction)
				Local.RecursivelyDeleteTriviallyDeadInstructions(inst, mLibrary);
		}
	}

	/// The scalars of the root node.
	public List<Value> RootNodeScalars => mTree[0].mScalars;
	public int TreeSize => mTree.Count;
	/// The base graph size, before any transformations.
	public int CanonicalGraphSize => mBaseGraphSize;
	public int MaxVecRegSize => mMaxVecRegSize;
	public int MinVecRegSize => mMinVecRegSize;
	public int GetMinVF(int size) => Math.Max(2, mMinVecRegSize / size);

	public int GetMaximumVF(int elementWidth, Opcode opcode)
	{
		let result = mOptions.mMaxVF ?? mTarget.GetMaximumVF(elementWidth, opcode);
		return (result != 0) ? result : uint32.MaxValue;
	}

	/// The type/is-signed info for the root node in the graph without casting.
	public (IRType type, bool isSigned)? RootNodeTypeWithNoCast
	{
		get
		{
			let root = mTree[0];
			let type = root.mScalars[0].mType;
			if ((root.mState != .Vectorize) || root.IsAltShuffle || !type.IsInteger)
				return null;
			if (mMinBWs.TryGetValue(root, let width))
				return (type.mContext.GetInt(width.bits), width.isSigned);
			if ((root.Opcode == .ZExt) || (root.Opcode == .SExt))
				return (root.MainOp.GetOperand(0).mType, root.Opcode == .SExt);
			return null;
		}
	}

	/// The signedness of the root graph node, which can be emitted with narrower bitwidth.
	public bool IsSignedMinBitwidthRootNode => mMinBWs[mTree[0]].isSigned;

	/// Reduction type after minimum bitwidth analysis.
	public IRType ReductionType
	{
		get
		{
			let type = mTree[0].mScalars[0].mType;
			if ((mReductionBitWidth == 0) || !type.IsInteger || (mReductionBitWidth >= type.BitWidth))
				return GetWidenedType(type, mTree[0].VectorFactor);
			return GetWidenedType(type.mContext.GetInt(mReductionBitWidth), mTree[0].VectorFactor);
		}
	}

	/// Clear the internal data structures that are created by BuildTree.
	public void DeleteTree()
	{
		ClearWithValues!(mScalarToTreeEntries);
		mDeletedNodes.Clear();
		mTransformedToGatherNodes.Clear();
		mOperandsToTreeEntry.Clear();
		ClearWithValues!(mScalarsInSplitNodes);
		mMustGather.Clear();
		mNonScheduledFirst.Clear();
		ClearWithValues!(mEntryToLastInstruction);
		mLastInstructionToPos.Clear();
		mLoadEntriesToVectorize.Clear();
		mIsGraphTransformMode = false;
		mGatheredLoadsEntriesFirst = null;
		ClearWithValues!(mCompressEntryToData);
		mExternalUses.Clear();
		mExternalUsesAsOriginalScalar.Clear();
		mExternalUsesWithNonUsers.Clear();
		for (let schedule in mBlocksSchedulesList)
			schedule.Clear();
		mMinBWs.Clear();
		mReductionBitWidth = 0;
		mBaseGraphSize = 1;
		mCastMaxMinBWSizes = null;
		mExtraBitWidthNodes.Clear();
		mInstrElementSize.Clear();
		mUserIgnoreList = null;
		mPostponedGathers.Clear();
		ClearWithValues!(mValueToGatherNodes);
		mStridedPtrInfos.Clear();
		ClearAndDeleteItems!(mTree);
	}

	/// Registers a non-vectorizable sequence of loads
	public void RegisterNonVectorizableLoads(Span<Value> values) => mKnownNonVectorizableLoads.Add(HashValues(values));
	public bool AreKnownNonVectorizableLoads(Span<Value> values) => mKnownNonVectorizableLoads.Contains(HashValues(values));

	// Deletion

	public static bool HasOneUser(Value value)
	{
		User first = null;
		for (let use in value.Uses)
		{
			if (first == null)
				first = use.mUser;
			else if (first != use.mUser)
				return false;
		}
		return first != null;
	}

	/// Checks if the instruction is marked for deletion.
	public bool IsDeleted(Instruction inst) => mDeletedInstructions.Contains(inst);
	/// The actual deletion is delayed until this object is destructed.
	public void EraseInstruction(Instruction inst) => mDeletedInstructions.Add(inst);

	/// Remove instructions from the parent function and clear their operands, marking for deletion trivially dead operands. These are kept if
	/// they are one of the vectors.
	public void RemoveInstructionsAndOperands(Span<Value> dead, Span<VectorValueAndScale> vectors)
	{
		let work = scope WeakValueList();
		for (let value in dead)
			EraseInstruction((Instruction)value);
		let processed = scope HashSet<Value>();
		for (let value in dead)
		{
			if (!processed.Add(value))
				continue;
			let inst = (Instruction)value;
			Local.SalvageDebugInfo(inst);
			let entries = GetTreeEntries(inst);
			for (let operand in inst.Operands)
			{
				let op = operand as Instruction;
				if ((op == null) || IsDeleted(op) || !HasOneUser(op) || !Local.WouldBeTriviallyDead(op, mLibrary))
					continue;
				bool isVector = false;
				for (let entry in entries)
					isVector |= entry.VectorizedValue == op;
				if (!isVector)
					work.Add(op);
			}
			inst.DropAllReferences();
		}
		for (let value in dead)
		{
			let inst = (Instruction)value;
			if (inst.mParent == null)
				continue;
			inst.RemoveFromParent();
			mEvolution.ForgetValue(inst);
		}
		// Process the dead instruction list until empty.
		while (!work.IsEmpty)
		{
			let inst = work.PopBack() as Instruction;
			if (inst?.mParent == null)
				continue;
			// Don't lose the debug info while deleting the instructions.
			Local.SalvageDebugInfo(inst);
			// Null out all of the instruction's operands to see if any operand becomes dead as we go.
			for (int i < inst.NumOperands)
			{
				let operand = inst.GetOperand(i);
				if (operand == null)
					continue;
				inst.SetOperand(i, null);
				if (operand.HasUses)
					continue;
				// If the operand is an instruction that became dead as we nulled out the operand, and if it is 'trivially' dead, delete it in a
				// future loop iteration.
				let op = operand as Instruction;
				if ((op == null) || IsDeleted(op))
					continue;
				bool isVector = false;
				if (op.mType.IsVector)
				{
					for (let vector in vectors)
						isVector |= vector.mVector == op;
				}
				if (!isVector && Local.IsTriviallyDead(op, mLibrary))
					work.Add(op);
			}
			inst.RemoveFromParent();
			EraseInstruction(inst);
			mEvolution.ForgetValue(inst);
		}
	}

	// Reductions that were looked at

	public bool IsAnalyzedReductionRoot(Instruction inst) => mAnalyzedReductionsRoots.Contains(inst);
	public void AnalyzedReductionRoot(Instruction inst) => mAnalyzedReductionsRoots.Add(inst);
	public bool AreAnalyzedReductionVals(Span<Value> values) => mAnalyzedReductionVals.Contains(HashValues(values));
	public void AnalyzedReductionVals(Span<Value> values) => mAnalyzedReductionVals.Add(HashValues(values));

	public void ClearReductionData()
	{
		mAnalyzedReductionsRoots.Clear();
		mAnalyzedReductionVals.Clear();
		mAnalyzedMinBWVals.Clear();
	}

	/// Checks if any of the values is gathered in one of the nodes.
	public bool IsAnyGathered(HashSet<Value> values)
	{
		for (let value in values)
		{
			if (mMustGather.Contains(value))
				return true;
		}
		return false;
	}

	public bool IsGathered(Value value) => mMustGather.Contains(value);
	/// Checks if the specified value was not scheduled.
	public bool IsNotScheduled(Value value) => mNonScheduledFirst.Contains(value);
	/// Check if the value is vectorized in the tree.
	public bool IsVectorized(Value value) => mScalarToTreeEntries.ContainsKey(value);

	/// The vector entries, associated with the value.
	public Span<TreeEntry> GetTreeEntries(Value value) => mScalarToTreeEntries.TryGetValue(value, let entries) ? entries : default;
	/// The split vector entries, associated with the value.
	public Span<TreeEntry> GetSplitTreeEntries(Value value) => mScalarsInSplitNodes.TryGetValue(value, let entries) ? entries : default;

	public static bool ContainsEntry(Span<TreeEntry> entries, TreeEntry entry)
	{
		for (let other in entries)
		{
			if (other == entry)
				return true;
		}
		return false;
	}

	/// First vector node for the value, matching the values.
	public TreeEntry GetSameValuesTreeEntry(Value value, Span<Value> values, bool sameVF = false)
	{
		for (let entry in GetTreeEntries(value))
		{
			if ((!sameVF || (entry.VectorFactor == values.Length)) && entry.IsSame(values))
				return entry;
		}
		return null;
	}

	/// Checks if two instructions may access the same memory. The location is that of the first one.
	bool IsAliased(MemoryLocation location1, Instruction inst1, Instruction inst2)
	{
		let key = SLPKey(inst1, 0, inst2);
		if (mAliasCache.TryGetValue(key, let known))
			return known;
		let isAliased = mBatchAA.GetModRefInfo(inst2, location1) != .NoModRef;
		mAliasCache[key] = isAliased;
		return isAliased;
	}

	// New entries

	TreeEntry NewGatherTreeEntry(Span<Value> values, InstructionsState state, EdgeInfo user, Span<int32> reuseShuffleIndices = default) =>
		NewTreeEntry(values, .NeedToGather, null, state, user, reuseShuffleIndices);

	static void AddEntry(Dictionary<Value, List<TreeEntry>> map, Value value, TreeEntry entry, HashSet<Value> processed)
	{
		if (processed.Add(value))
			ListOf(map, value).Add(entry);
	}

	/// The bundle is null if the node is not scheduled. The result is null if there is an entry already.
	TreeEntry NewTreeEntry(Span<Value> values, EntryState entryState, ScheduleBundle bundle, InstructionsState state, EdgeInfo user,
		Span<int32> reuseShuffleIndices = default, Span<int32> reorderIndices = default, int interleaveFactor = 0)
	{
		// Gathered loads still gathered? Do not create entry, use the original one.
		if (mGatheredLoadsEntriesFirst.HasValue && (entryState == .NeedToGather) && state.IsValid && (state.Opcode == .Load) && (user.mEdgeIdx == -1) &&
			!user.IsValid)
			return null;
		let last = new TreeEntry();
		last.mIdx = mTree.Count;
		last.mState = entryState;
		mTree.Add(last);
		if (user.IsValid)
			mOperandsToTreeEntry.TryAdd(user.KeyFor(), last);
		// FIXME: Remove once support for ReuseShuffleIndices has been implemented for non-power-of-two vectors.
		last.mReuseShuffleIndices.AddRange(reuseShuffleIndices);
		if (reorderIndices.IsEmpty)
		{
			last.mScalars.AddRange(values);
			if (state.IsValid)
				last.mS = state;
		}
		else
		{
			// Reorder scalars and build final mask.
			for (let index in reorderIndices)
				last.mScalars.Add((index >= values.Length) ? UndefValue.Get(values[0].mType) : values[index]);
			let reordered = GetSameOpcode(last.mScalars);
			if (reordered.IsValid)
				last.mS = reordered;
			last.mReorderIndices.AddRange(reorderIndices);
		}
		let processed = scope HashSet<Value>();
		if (entryState == .SplitVectorize)
		{
			last.mS = state;
			for (let value in values)
			{
				if (value is Instruction)
					AddEntry(mScalarsInSplitNodes, value, last, processed);
			}
		}
		else if (!last.IsGather)
		{
			if ((state.mMainOp is PHINode) || IsVectorLikeInstWithConstOps(state.mMainOp) ||
				(!state.AreInstructionsWithCopyableElements && DoesNotNeedToSchedule(values)) || AreAllNonSchedulable(state, values))
				last.mDoesNotNeedToSchedule = true;
			for (let value in values)
			{
				if (value is PoisonValue)
					continue;
				if (state.IsCopyableElement(value))
					last.AddCopyableElement(value);
				else
					AddEntry(mScalarToTreeEntries, value, last, processed);
			}
			// Update the scheduler bundle to point to this TreeEntry.
			if ((bundle != null) && !bundle.mBundle.IsEmpty)
				bundle.mTE = last;
		}
		else
		{
			// Build a map for gathered scalars to the nodes where they are used.
			bool allConstsOrCasts = true;
			for (let value in values)
			{
				if (state.IsValid && state.AreInstructionsWithCopyableElements && state.IsCopyableElement(value))
					last.AddCopyableElement(value);
				if (!IsConstant(value))
				{
					let inst = value as Instruction;
					allConstsOrCasts &= (inst != null) && inst.IsCast && inst.mType.IsInteger;
					if ((user.mEdgeIdx != -1) || !user.IsValid || !user.mUserTE.IsGather)
					{
						if (!mValueToGatherNodes.TryGetValue(value, var nodes))
							mValueToGatherNodes[value] = nodes = new .();
						nodes.Add(last);
					}
				}
			}
			if (allConstsOrCasts)
				mCastMaxMinBWSizes = (uint32.MaxValue, 1);
			for (let value in values)
				mMustGather.Add(value);
		}
		if (user.IsValid)
			last.mUserTreeIndex = user;
		last.mInterleaveFactor = interleaveFactor;
		return last;
	}

	static bool AreAllNonSchedulable(InstructionsState state, Span<Value> values)
	{
		for (let value in values)
		{
			if (!state.IsNonSchedulable(value))
				return false;
		}
		return true;
	}
}

/// A vector that is part of a reduction, how often its elements are used and whether these are signed.
struct VectorValueAndScale : this(Value mVector, int mScale, bool mIsSigned);
