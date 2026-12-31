// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/LICM.cpp and of the default of TargetTransformInfo for the cost of addresses.
// Without -licm-control-flow-hoisting and lnicm.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// Loop invariant code motion: computes what is the same in every iteration before the loop, and what is only used behind
/// the loop there. Memory that is always accessed at the same address is kept in a register.
class LICMPass : LoopPass
{
	/// Queries for clobbering accesses.
	const int cMaxClobberQueries = 100;
	/// In a loop, to promote memory or to sink.
	const int cMaxAccesses = 250;
	const int cMaxUsesForInvariantStart = 8;
	const int cMaxReassociations = 5;

	/// Moves instructions out of conditions if they cannot do harm.
	readonly bool mAllowSpeculation;

	Loop mLoop;
	LoopInfo mLoops;
	DominatorTree mTree;
	AAResults mAA;
	AssumptionCache mAssumptions;
	TargetLibraryInfo mLibrary;
	DataLayout mLayout;
	MemorySSA mMemory;
	MemorySSAUpdater mUpdater;
	ScalarEvolution mEvolution;
	LoopSafetyInfo mSafety;
	BasicBlock mPreheader;
	bool mIsSink;
	/// Moved instructions may be executed several times per loop.
	bool mMayDuplicate;
	bool mTooManyAccesses;
	int mNumClobberQueries;

	public override bool NeedsMemorySSA => true;

	public this(bool allowSpeculation)
	{
		mAllowSpeculation = allowSpeculation;
	}

	/// Makes CanSinkOrHoist answer for instructions that move into the loop, for LoopSink.
	public void StartSinking(Loop loop, IRFunction func, AnalysisManager analyses, MemorySSA memory)
	{
		mLoop = loop;
		mTree = analyses.Get<DominatorTree>(func);
		mAA = analyses.Get<AAResults>(func);
		mLayout = func.DataLayout;
		mMemory = memory;
		mNumClobberQueries = 0;
		mIsSink = true;
		mMayDuplicate = true;
		int numAccesses = 0;
		for (let block in loop.mBlocks)
		{
			for (var access = memory.GetBlock(block)?.mFirst; access != null; access = access.mNext)
				numAccesses++;
		}
		mTooManyAccesses = numAccesses > cMaxAccesses;
	}

	public override bool Run(Loop loop, LoopPassContext context)
	{
		if (HasDisableHint(loop))
			return false;
		let func = context.mFunc;
		mLoop = loop;
		mLoops = context.mLoops;
		mEvolution = context.mEvolution;
		mTree = context.mTree;
		mAA = context.mAnalyses.Get<AAResults>(func);
		mAssumptions = context.mAnalyses.Get<AssumptionCache>(func);
		mLibrary = context.mAnalyses.Get<TargetLibraryInfo>(func);
		mLayout = func.mModule.mDataLayout;
		mMemory = context.mMemory;
		mUpdater = scope .(mMemory);
		mSafety = scope .(loop);
		mPreheader = loop.Preheader;
		mTooManyAccesses = false;
		mNumClobberQueries = 0;
		bool hasSuspend = false;
		int numAccesses = 0;
		for (let block in loop.mBlocks)
		{
			for (var access = mMemory.GetBlock(block)?.mFirst; access != null; access = access.mNext)
				numAccesses++;
			for (let inst in block.Instructions)
				hasSuspend |= (inst as CallBase)?.IntrinsicID == .CoroSuspend;
		}
		mTooManyAccesses = numAccesses > cMaxAccesses;

		bool changed = false;
		// Sinking first keeps what is only used behind the loop out of registers in it.
		mIsSink = true;
		if (loop.HasDedicatedExits)
			changed |= SinkRegion();
		mIsSink = false;
		if (mPreheader != null)
			changed |= HoistRegion();
		if ((mPreheader != null) && loop.HasDedicatedExits && !mTooManyAccesses && !hasSuspend)
			changed |= Promote();
		// Instructions have moved to other blocks and loops.
		if (changed)
			context.mEvolution.ForgetBlockAndLoopDispositions();
		return changed;
	}

	static bool HasDisableHint(Loop loop)
	{
		let option = loop.FindOption("llvm.licm.disable");
		if (option == null)
			return false;
		if (option.mOperands.Count == 1)
			return true;
		let value = (option.mOperands[1] as ValueAsMetadata)?.Value as ConstantInt;
		return (value == null) || !value.IsNullValue;
	}

	bool IsInSubLoop(BasicBlock block) => mLoops.GetLoop(block) != mLoop;

	// Bookkeeping

	void Erase(Instruction inst)
	{
		mUpdater.Remove(inst);
		mSafety.OnRemove(inst);
		inst.EraseFromParent();
	}

	void SalvageAndErase(Instruction inst)
	{
		Local.SalvageDebugInfo(inst);
		Erase(inst);
	}

	void Hoist(Instruction inst)
	{
		// What metadata and attributes say may only hold where the instruction was.
		if (((inst.mMetadata != null) || (inst is CallBase)) && !mSafety.IsGuaranteedToExecute(inst, mTree, mLoop))
			inst.DropUBImplyingMetadata();
		mSafety.OnRemove(inst);
		mSafety.OnInsert(inst, mPreheader);
		inst.MoveBefore(mPreheader.Terminator);
		if (let access = mMemory.GetAccess(inst))
			mUpdater.MoveToPlace(access, mPreheader, .BeforeTerminator);
		DebugInfo.DropLocation(inst);
	}

	FoldingBuilder PreheaderBuilder() => new .(mPreheader.Terminator);

	// Whether an instruction may move

	static bool IsHoistableOrSinkable(Instruction inst)
	{
		if (inst.mOpcode.IsCast || inst.mOpcode.IsBinaryOp)
			return true;
		switch (inst.mOpcode)
		{
		case .Load, .Store, .Call, .Fence, .FNeg, .Select, .GetElementPtr, .ICmp, .FCmp, .InsertElement, .ExtractElement, .ShuffleVector,
			.ExtractValue, .InsertValue, .Freeze: return true;
		default: return false;
		}
	}

	/// Covered by an invariant.start without end that comes before the loop.
	bool IsInvariantLoad(MemoryInst load)
	{
		let size = mLayout.SizeInBits(load.mType);
		if (load.mType.IsScalable || (load.Pointer is Constant))
			return false;
		int numUses = 0;
		for (let use in load.Pointer.Uses)
		{
			if (++numUses > cMaxUsesForInvariantStart)
				return false;
			let call = use.mUser as CallBase;
			if ((call == null) || (call.IntrinsicID != .InvariantStart) || call.HasUses)
				continue;
			let covered = (ConstantInt)call.GetOperand(0);
			if (covered.mValue.IsNegative)
				continue;
			if ((size <= covered.ZExtValue * 8) && mTree.ProperlyDominates(call.mParent, mLoop.Header))
				return true;
		}
		return false;
	}

	bool IsOnlyAccess(Instruction inst)
	{
		for (let block in mLoop.mBlocks)
		{
			for (var access = mMemory.GetBlock(block)?.mFirst; access != null; access = access.mNext)
			{
				if ((access is MemoryUseOrDef) && (((MemoryUseOrDef)access).mInst != inst))
					return false;
			}
		}
		return true;
	}

	MemoryAccess GetClobber(MemoryUseOrDef access, AAQuery query)
	{
		if (mNumClobberQueries >= cMaxClobberQueries)
			return access.Defining;
		mNumClobberQueries++;
		return mMemory.Walker.GetClobber(access, query, true);
	}

	bool IsInLoop(MemoryAccess access) => (access != mMemory.mLiveOnEntry) && mLoop.Contains(access.mBlock);

	/// Whether the loop may change what the instruction reads.
	bool IsInvalidated(MemoryUse use, bool hasInvariantGroup)
	{
		if (!mIsSink)
		{
			let source = GetClobber(use, scope AAQuery(mAA));
			// Loads of an invariant group only depend on the first iteration.
			return IsInLoop(source) && !(hasInvariantGroup && (source.mBlock == mLoop.Header) && (source is MemoryPhi));
		}
		// The memory may change after the last use of it, in the same iteration.
		if (mTooManyAccesses)
			return true;
		for (let block in mLoop.mBlocks)
		{
			for (var def = mMemory.GetFirstDef(block); def != null; def = def.mNextDef)
			{
				if ((def is MemoryDef) && ((use.mBlock != block) || !mMemory.LocallyDominates(def, use)))
					return true;
			}
		}
		// The instruction may be in front of the loop.
		if (!mLoop.Contains(use.mBlock))
		{
			for (var def = mMemory.GetFirstDef(use.mBlock); def != null; def = def.mNextDef)
			{
				if ((def is MemoryDef) && !mMemory.LocallyDominates(def, use))
					return true;
			}
		}
		return false;
	}

	/// No other access of the loop touches what a store or call writes.
	bool HasNoConflicts(Instruction inst)
	{
		if (mTooManyAccesses)
			return false;
		let own = mMemory.GetAccess(inst);
		let query = scope AAQuery(mAA);
		if (IsInLoop(GetClobber(own, query)))
			return false;
		for (let block in mLoop.mBlocks)
		{
			for (var access = mMemory.GetBlock(block)?.mFirst; access != null; access = access.mNext)
			{
				if (let use = access as MemoryUse)
				{
					if (IsInLoop(GetClobber(use, query)))
						return false;
					// It reads the old value in the first iteration.
					if (!mIsSink && !mMemory.Dominates(own, use))
						return false;
				}
				else if (let def = access as MemoryDef)
				{
					// Ordered.
					if (def.mInst.mOpcode == .Load)
						return false;
					if ((def.mInst.mOpcode != .Call) || (def.mInst == inst))
						continue;
					let effect = (inst.mOpcode == .Store) ? query.GetModRefInfo(def.mInst, MemoryLocation.Get(inst)) : query.GetModRefInfo(def.mInst, inst);
					if (!effect.IsNone)
						return false;
				}
			}
		}
		return true;
	}

	public bool CanSinkOrHoist(Instruction inst)
	{
		if (!IsHoistableOrSinkable(inst))
			return false;
		switch (inst.mOpcode)
		{
		case .Load:
			let load = (MemoryInst)inst;
			if (!load.IsUnordered)
				return false;
			if (!mAA.GetModRefInfoMask(.GetBeforeOrAfter(load.Pointer)).IsMod || (load.GetMetadata((.)MDKind.InvariantLoad) != null))
				return true;
			if (mMayDuplicate && (load.mOrdering != .NotAtomic))
				return false;
			if (IsInvariantLoad(load))
				return true;
			return !IsInvalidated((MemoryUse)mMemory.GetAccess(load), load.GetMetadata((.)MDKind.InvariantGroup) != null);
		case .Call:
			let call = (CallBase)inst;
			// In a coroutine, a call may see another thread after a suspension.
			if (call.MayThrow || call.IsConvergent || call.Func.IsPresplitCoroutine)
				return false;
			if (call.IntrinsicID == .Assume)
				return true;
			let effects = mAA.GetEffects(call);
			if (effects.DoesNotAccessMemory)
				return true;
			if (effects.OnlyReadsMemory)
			{
				let use = mMemory.GetAccess(call) as MemoryUse;
				return (use != null) && !IsInvalidated(use, false);
			}
			return effects.OnlyWritesMemory && HasNoConflicts(call);
		case .Fence: return IsOnlyAccess(inst);
		case .Store: return ((MemoryInst)inst).IsUnordered && (IsOnlyAccess(inst) || HasNoConflicts(inst));
		default: return true;
		}
	}

	bool IsSafeToExecute(Instruction inst)
	{
		if (mAllowSpeculation && ValueTracking.IsSafeToSpeculativelyExecute(inst, mPreheader.Terminator, mAssumptions, mTree, mLibrary))
			return true;
		return mSafety.IsGuaranteedToExecute(inst, mTree, mLoop);
	}

	// Sinking

	bool SinkRegion()
	{
		let blocks = scope List<BasicBlock>()..Add(mLoop.Header);
		for (int i = 0; i < blocks.Count; i++)
		{
			for (let child in mTree.GetNode(blocks[i]).mChildren)
			{
				if (mLoop.Contains(child.mBlock))
					blocks.Add(child.mBlock);
			}
		}
		bool changed = false;
		for (int i = blocks.Count - 1; i >= 0; i--)
		{
			if (IsInSubLoop(blocks[i]))
				continue;
			for (var inst = blocks[i].mLast; inst != null; )
			{
				var previous = inst.mPrev;
				if (Local.IsTriviallyDead(inst, mLibrary))
				{
					SalvageAndErase(inst);
					changed = true;
				}
				else if (!inst.MayHaveSideEffects && IsUnusedOrFoldable(inst, let isFoldable) && CanSinkOrHoist(inst) && Sink(inst))
				{
					previous = inst.mPrev;
					if (!isFoldable)
						SalvageAndErase(inst);
					changed = true;
				}
				inst = previous;
			}
		}
		return changed;
	}

	/// The address is a part of the instructions that use it.
	bool IsFoldableInLoop(Instruction inst)
	{
		let gep = inst as GetElementPtrInst;
		if ((gep == null) || !AddressCost.IsFree(gep, mLayout))
			return false;
		for (let use in gep.Uses)
		{
			let user = (Instruction)use.mUser;
			if (mLoop.Contains(user.mParent) && ((user.mParent != gep.mParent) || ((user.mOpcode != .Load) && (user.mOpcode != .Store))))
				return false;
		}
		return true;
	}

	/// Whether all users in the loop, if there are any, can do without the instruction. If there are, it is a copy that sinks.
	bool IsUnusedOrFoldable(Instruction inst, out bool isUsed)
	{
		isUsed = false;
		let isFoldable = IsFoldableInLoop(inst);
		for (let use in inst.Uses)
		{
			let user = (Instruction)use.mUser;
			// There is no place for the instruction in such a block.
			if ((user is PHINode) && ((user.mParent.Terminator.mOpcode == .CatchSwitch) || ((inst.mOpcode == .Call)
				&& (mSafety.mColors != null) && (mSafety.mColors[user.mParent].Count != 1))))
				return false;
			if (!mLoop.Contains(user.mParent))
				continue;
			if (!isFoldable)
				return false;
			isUsed = true;
		}
		return true;
	}

	static bool CanSplitPredecessors(BasicBlock block, bool hasFunclets)
	{
		let first = block.FirstNonPhi;
		if (first.IsEHPad && (hasFunclets || !(first is LandingPadInst)))
			return false;
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			if (pred.Terminator.mOpcode == .IndirectBr)
				return false;
		}
		return true;
	}

	static bool HasOnlyIncoming(PHINode phi, Value value)
	{
		for (int i < phi.NumIncoming)
		{
			if (phi.GetIncomingValue(i) != value)
				return false;
		}
		return true;
	}

	/// Copies an instruction that has no users in the loop to the exits where phi nodes use it.
	bool Sink(Instruction inst)
	{
		bool changed = false;
		let visited = scope HashSet<Instruction>();
		for (var use = inst.mUseList; use != null; )
		{
			let current = use;
			use = use.mNext;
			let user = (Instruction)current.mUser;
			if (visited.Contains(user) || mLoop.Contains(user.mParent))
				continue;
			// All users outside are phi nodes, but for ones in dead code.
			if (!mTree.IsReachable(user.mParent) || !mTree.IsReachable(((PHINode)user).GetIncomingBlock(current)))
			{
				current.Set(inst.Context.GetPoison(inst.mType));
				changed = true;
				continue;
			}
			visited.Add(user);
			let phi = (PHINode)user;
			if (HasOnlyIncoming(phi, inst))
				continue;
			if (!CanSplitPredecessors(phi.mParent, mSafety.mColors != null))
				return changed;
			// Give each edge a block of its own, so that the value can be computed on those that need it.
			let exit = phi.mParent;
			let preds = scope SetVector<BasicBlock>();
			for (let pred in exit.GetPredecessors(.. scope .()))
				preds.Add(pred);
			for (let pred in preds)
			{
				let split = BasicBlockUtils.SplitBlockPredecessors(exit, scope BasicBlock[](pred), ".split.loop.exit", mTree, mLoops, true, mUpdater);
				mSafety.CopyColors(split, pred);
			}
			// The uses are in new phi nodes now.
			use = inst.mUseList;
		}
		if (visited.IsEmpty)
			return changed;

		let copies = scope Dictionary<BasicBlock, Instruction>();
		let phis = scope SetVector<Instruction>();
		for (let use in inst.Uses)
			phis.Add((.)use.mUser);
		for (let user in phis)
		{
			if (mLoop.Contains(user.mParent))
				continue;
			let phi = (PHINode)user;
			let exit = phi.mParent;
			if (!copies.TryGetValue(exit, var copy))
			{
				copy = CopyToExit(inst, exit, phi);
				copies[exit] = copy;
			}
			DebugInfo.DropLocation(copy);
			phi.ReplaceAllUsesWith(copy);
			Erase(phi);
			changed = true;
		}
		return changed;
	}

	/// The phi node shows how the exit is reached.
	Instruction CopyToExit(Instruction inst, BasicBlock exit, PHINode phi)
	{
		let copy = inst.Clone();
		copy.DebugLoc = inst.DebugLoc;
		if ((copy.mOpcode == .Call) && (mSafety.mColors != null))
		{
			let pad = mSafety.mColors[exit][0].FirstNonPhi;
			((CallBase)copy).SetFunclet(pad.IsEHPad ? pad : null);
		}
		exit.Insert(copy, exit.FirstInsertionPoint, true);
		if (!inst.Name.IsEmpty)
			exit.mFunc.mSymbols.SetName(copy, scope $"{inst.Name}.le");
		if (mMemory.GetAccess(inst) != null)
		{
			let access = mUpdater.CreateInBlock(copy, null, exit, .Beginning);
			if (let def = access as MemoryDef)
				mUpdater.InsertDef(def, true);
			else if (access != null)
				mUpdater.InsertUse((.)access, true);
		}
		for (int i < copy.NumOperands)
		{
			let operand = copy.GetOperand(i) as Instruction;
			if ((operand == null) || !NeedsLCSSAPhi(operand, exit))
				continue;
			let operandPhi = new PHINode(operand.mType);
			exit.Insert(operandPhi, exit.mFirst, true);
			exit.mFunc.mSymbols.SetName(operandPhi, scope $"{operand.Name}.lcssa");
			for (int j < phi.NumIncoming)
				operandPhi.AddIncoming(operand, phi.GetIncomingBlock(j));
			copy.SetOperand(i, operandPhi);
		}
		return copy;
	}

	/// A use of the value in block would be outside of its loop.
	bool NeedsLCSSAPhi(Value value, BasicBlock block)
	{
		let inst = value as Instruction;
		if ((inst == null) || inst.mType.IsToken)
			return false;
		let loop = mLoops.GetLoop(inst.mParent);
		return (loop != null) && !loop.Contains(block);
	}

	// Hoisting

	bool HoistRegion()
	{
		bool changed = false;
		for (let block in mLoop.GetReversePostOrder(.. scope .()))
		{
			// Inner loops had their turn.
			if (IsInSubLoop(block))
				continue;
			for (var inst = block.mFirst; inst != null; )
			{
				let next = inst.mNext;
				changed |= HoistInstruction(inst);
				inst = next;
			}
		}
		return changed;
	}

	bool HoistInstruction(Instruction inst)
	{
		if (mLoop.HasInvariantOperands(inst) && CanSinkOrHoist(inst) && IsSafeToExecute(inst))
		{
			Hoist(inst);
			return true;
		}

		// A division by an invariant can become a multiplication.
		if ((inst.mOpcode == .FDiv) && inst.HasAllowReciprocal && mLoop.IsInvariant(inst.GetOperand(1)))
		{
			let divisor = inst.GetOperand(1);
			let reciprocal = new Instruction(.FDiv, divisor.mType, ConstantFP.Get(divisor.mType, 1.0), divisor) { mFlags = inst.mFlags & .FastMath };
			mSafety.OnInsert(reciprocal, inst.mParent);
			reciprocal.InsertBefore(inst);
			reciprocal.DebugLoc = inst.DebugLoc;
			let product = new Instruction(.FMul, inst.mType, inst.GetOperand(0), reciprocal) { mFlags = inst.mFlags & .FastMath };
			mSafety.OnInsert(product, inst.mParent);
			product.InsertAfter(inst);
			product.DebugLoc = inst.DebugLoc;
			inst.ReplaceAllUsesWith(product);
			Erase(inst);
			Hoist(reciprocal);
			return true;
		}

		let isInvariantStart = ((inst as CallBase)?.IntrinsicID == .InvariantStart) && !inst.HasUses;
		if ((isInvariantStart || ((inst as CallBase)?.IntrinsicID == .ExperimentalGuard)) && mLoop.HasInvariantOperands(inst)
			&& mSafety.IsGuaranteedToExecute(inst, mTree, mLoop) && !mSafety.IsPrecededByWrite(inst, mLoop))
		{
			Hoist(inst);
			return true;
		}
		return HoistMinMax(inst) || HoistGEP(inst) || HoistAddSub(inst) || HoistMulAdd(inst) || HoistAssociative(inst);
	}

	/// x < a && x < b is x < min(a, b).
	bool HoistMinMax(Instruction inst)
	{
		Value first = null, second = null;
		bool isOr = false;
		if (Match(inst, m_LogicalOr(m_Value(ref first), m_Value(ref second))))
			isOr = true;
		else if (!Match(inst, m_LogicalAnd(m_Value(ref first), m_Value(ref second))))
			return false;

		bool MatchCompare(Value condition, ref SameSignPredicate predicate, ref Value variant, ref Value bound)
		{
			if (!Match(condition, m_OneUse(m_ICmp(ref predicate, m_Value(ref variant), m_Value(ref bound)))))
				return false;
			if (!variant.mType.IsInteger || predicate.IsEquality)
				return false;
			if (mLoop.IsInvariant(variant))
			{
				Swap!(variant, bound);
				predicate = predicate.Swapped;
			}
			if (mLoop.IsInvariant(variant) || !mLoop.IsInvariant(bound))
				return false;
			if (isOr)
				predicate = predicate.Inverse;
			return true;
		}
		SameSignPredicate predicate1 = .(), predicate2 = .();
		Value variant1 = null, variant2 = null, bound1 = null, bound2 = null;
		if (!MatchCompare(first, ref predicate1, ref variant1, ref bound1) || !MatchCompare(second, ref predicate2, ref variant2, ref bound2))
			return false;
		let common = SameSignPredicate.Matching(predicate1, predicate2);
		if (!common.HasValue || (variant1 != variant2))
			return false;
		CmpPredicate predicate = common.Value.mPredicate;
		let useMin = predicate.IsLT || predicate.IsLE;
		let isSigned = predicate.IsSigned;

		let builder = PreheaderBuilder();
		defer delete builder;
		// In a select, the second bound may be poison without harm.
		if (inst.mOpcode == .Select)
			bound2 = builder.CreateFreeze(bound2, scope $"{bound2.Name}.fr");
		let bound = builder.CreateBinaryIntrinsic(isSigned ? (useMin ? .Smin : .Smax) : (useMin ? .Umin : .Umax), bound1, bound2, .(),
			scope $"invariant.{isSigned ? "s" : "u"}{useMin ? "min" : "max"}");
		if (isOr)
			predicate = predicate.Inverse;
		let result = scope FoldingBuilder(inst).CreateICmp(predicate, variant1, bound);
		Local.TakeName(result, inst);
		inst.ReplaceAllUsesWith(result);
		Erase(inst);
		let compare1 = (Instruction)first, compare2 = (Instruction)second;
		Local.SalvageDebugInfo(compare1);
		Local.SalvageDebugInfo(compare2);
		Erase(compare1);
		Erase(compare2);
		return true;
	}

	/// (p + variant) + invariant is (p + invariant) + variant.
	bool HoistGEP(Instruction inst)
	{
		let gep = inst as GetElementPtrInst;
		if ((gep == null) || gep.HasAllConstantIndices)
			return false;
		let source = gep.GetOperand(0) as GetElementPtrInst;
		if ((source == null) || !source.HasOneUse || !mLoop.Contains(source.mParent))
			return false;
		bool HasInvariantIndices(Instruction address)
		{
			for (int i = 1; i < address.NumOperands; i++)
			{
				if (!mLoop.IsInvariant(address.GetOperand(i)))
					return false;
			}
			return true;
		}
		let pointer = source.GetOperand(0);
		if (!mLoop.IsInvariant(pointer) || !HasInvariantIndices(gep) || HasInvariantIndices(source))
			return false;

		let sourceIndices = scope List<Value>(), indices = scope List<Value>();
		for (int i = 1; i < source.NumOperands; i++)
			sourceIndices.Add(source.GetOperand(i));
		for (int i = 1; i < gep.NumOperands; i++)
			indices.Add(gep.GetOperand(i));
		// Without negative offsets, the sums in between stay in bounds in either order.
		bool isInBounds = source.IsInBounds && gep.IsInBounds;
		for (let list in List<Value>[?](sourceIndices, indices))
		{
			for (let index in list)
				isInBounds = isInBounds && ValueTracking.IsKnownNonNegative(index, .(mLayout, mTree, mAssumptions, gep));
		}
		let flags = isInBounds ? (InstFlags.InBounds | .NUSW) : InstFlags.None;
		let builder = PreheaderBuilder();
		defer delete builder;
		let newSource = builder.GEP(gep.mSourceType, pointer, indices, "invariant.gep", flags);
		let result = scope FoldingBuilder(gep).GEP(source.mSourceType, newSource, sourceIndices, "gep", flags);
		gep.ReplaceAllUsesWith(result);
		Erase(gep);
		SalvageAndErase(source);
		return true;
	}

	/// Moves the invariant part of a sum to the other side of a comparison.
	bool HoistAddSub(Instruction inst)
	{
		SameSignPredicate matched = .();
		Value variant = null, invariant = null;
		if (!Match(inst, m_ICmp(ref matched, m_Value(ref variant), m_Value(ref invariant))))
			return false;
		var predicate = matched.mPredicate;
		if (mLoop.IsInvariant(variant))
		{
			Swap!(variant, invariant);
			predicate = predicate.Swapped;
		}
		if (mLoop.IsInvariant(variant) || !mLoop.IsInvariant(invariant) || !variant.HasOneUse)
			return false;
		return HoistAdd((.)inst, predicate, (.)variant, invariant) || HoistSub((.)inst, predicate, (.)variant, invariant);
	}

	/// x + c < d is x < d - c, if nothing overflows.
	bool HoistAdd(CmpInst compare, CmpPredicate predicate, Instruction sum, Value bound)
	{
		Value variant = null, invariant = null;
		let isSigned = predicate.IsSigned;
		if (!(isSigned ? Match(sum, m_NSWAdd(m_Value(ref variant), m_Value(ref invariant))) : Match(sum, m_NUWAdd(m_Value(ref variant), m_Value(ref invariant)))))
			return false;
		if (mLoop.IsInvariant(variant))
			Swap!(variant, invariant);
		if (mLoop.IsInvariant(variant) || !mLoop.IsInvariant(invariant))
			return false;
		let query = SimplifyQuery(mLayout, mTree, mAssumptions, compare);
		let overflow = isSigned ? ValueTracking.ComputeOverflowForSignedSub(bound, invariant, query)
			: ValueTracking.ComputeOverflowForUnsignedSub(bound, invariant, query);
		if (overflow != .NeverOverflows)
			return false;
		SetBound(compare, predicate, sum, variant, .Sub, bound, invariant);
		return true;
	}

	/// x - c < d is x < d + c, and c - x < d is x > c - d.
	bool HoistSub(CmpInst compare, CmpPredicate predicate, Instruction difference, Value bound)
	{
		Value variant = null, invariant = null;
		let isSigned = predicate.IsSigned;
		if (!(isSigned ? Match(difference, m_NSWSub(m_Value(ref variant), m_Value(ref invariant)))
			: Match(difference, m_NUWSub(m_Value(ref variant), m_Value(ref invariant)))))
			return false;
		let isVariantSubtracted = mLoop.IsInvariant(variant);
		var newPredicate = predicate;
		if (isVariantSubtracted)
		{
			Swap!(variant, invariant);
			newPredicate = predicate.Swapped;
		}
		if (mLoop.IsInvariant(variant) || !mLoop.IsInvariant(invariant))
			return false;
		let query = SimplifyQuery(mLayout, mTree, mAssumptions, compare);
		OverflowResult overflow;
		if (isVariantSubtracted)
			overflow = isSigned ? ValueTracking.ComputeOverflowForSignedSub(invariant, bound, query)
				: ValueTracking.ComputeOverflowForUnsignedSub(invariant, bound, query);
		else
			overflow = isSigned ? ValueTracking.ComputeOverflowForSignedAdd(invariant, bound, query)
				: ValueTracking.ComputeOverflowForUnsignedAdd(invariant, bound, query);
		if (overflow != .NeverOverflows)
			return false;
		SetBound(compare, newPredicate, difference, variant, isVariantSubtracted ? .Sub : .Add, invariant, bound);
		return true;
	}

	/// Compares variant with a new operation in the preheader instead of dead with something.
	void SetBound(CmpInst compare, CmpPredicate predicate, Instruction dead, Value variant, Opcode opcode, Value a, Value b)
	{
		let builder = PreheaderBuilder();
		defer delete builder;
		let bound = builder.Binary(opcode, a, b, "invariant.op", predicate.IsSigned ? .NSW : .NUW);
		compare.mPredicate = predicate;
		compare.SetOperand(0, variant);
		compare.SetOperand(1, bound);
		SalvageAndErase(dead);
	}

	static bool IsReassociable(Instruction inst, Opcode intOpcode, Opcode floatOpcode) =>
		(inst.mOpcode == intOpcode) || ((inst.mOpcode == floatOpcode) && inst.HasAllowReassoc && inst.HasNoSignedZeros);

	/// (a * c1 + b * c2) * c3 is a * (c1 * c3) + b * (c2 * c3).
	bool HoistMulAdd(Instruction inst)
	{
		if (!IsReassociable(inst, .Mul, .FMul))
			return false;
		var variant = inst.GetOperand(0), factor = inst.GetOperand(1);
		if (mLoop.IsInvariant(variant))
			Swap!(variant, factor);
		if (mLoop.IsInvariant(variant) || !mLoop.IsInvariant(factor))
			return false;

		bool IsBinary(Value value) => (value is Instruction) && ((Instruction)value).mOpcode.IsBinaryOp;
		let changes = scope List<(Instruction inst, int operand)>();
		let adds = scope List<Instruction>(), worklist = scope List<Instruction>();
		if (IsBinary(variant))
			worklist.Add((.)variant);
		while (!worklist.IsEmpty)
		{
			let operation = worklist.PopBack();
			if (!operation.HasOneUse)
				return false;
			if (IsReassociable(operation, .Add, .FAdd) && IsBinary(operation.GetOperand(0)) && IsBinary(operation.GetOperand(1)))
			{
				worklist.Add((.)operation.GetOperand(0));
				worklist.Add((.)operation.GetOperand(1));
				adds.Add(operation);
				continue;
			}
			if (!IsReassociable(operation, .Mul, .FMul) || mLoop.IsInvariant(operation))
				return false;
			if (mLoop.IsInvariant(operation.GetOperand(0)))
				changes.Add((operation, 0));
			else if (mLoop.IsInvariant(operation.GetOperand(1)))
				changes.Add((operation, 1));
			else
				return false;
			if (changes.Count > cMaxReassociations)
				return false;
		}
		if (changes.IsEmpty)
			return false;

		let isInt = inst.mType.IsIntOrIntVector;
		if (isInt)
		{
			for (let add in adds)
				add.DropPoisonGeneratingFlags();
		}
		let builder = PreheaderBuilder();
		defer delete builder;
		for (let (operation, index) in changes)
		{
			Value product;
			if (isInt)
			{
				product = builder.CreateMul(operation.GetOperand(index), factor, "factor.op.mul");
				operation.DropPoisonGeneratingFlags();
			}
			else
				product = builder.CreateFMulFMF(operation.GetOperand(index), factor, .(operation), "factor.op.fmul");
			let result = new Instruction(operation.mOpcode, operation.mType, (index == 0) ? product : operation.GetOperand(0),
				(index == 1) ? product : operation.GetOperand(1));
			result.InsertBefore(operation);
			operation.Func.mSymbols.SetName(result, scope $"{operation.Name}.reass");
			result.CopyIRFlags(operation);
			if (variant == operation)
				variant = result;
			operation.ReplaceAllUsesWith(result);
			Erase(operation);
		}
		inst.ReplaceAllUsesWith(variant);
		Erase(inst);
		return true;
	}

	/// (x op c1) op c2 is x op (c1 op c2).
	bool HoistAssociative(Instruction inst)
	{
		if (!inst.mOpcode.IsBinaryOp || !inst.IsAssociative)
			return false;
		let isRight = mLoop.IsInvariant(inst.GetOperand(0));
		let inner = inst.GetOperand(isRight ? 1 : 0) as Instruction;
		if ((inner == null) || (inner.mOpcode != inst.mOpcode) || !inner.IsAssociative || inner.HasNUsesOrMore(inner.mType.IsInteger ? 2 : 3))
			return false;
		var variant = inner.GetOperand(0), constant1 = inner.GetOperand(1);
		let constant2 = inst.GetOperand(isRight ? 0 : 1);
		if (mLoop.IsInvariant(variant) && !mLoop.IsInvariant(constant1))
			Swap!(variant, constant1);
		if (mLoop.IsInvariant(variant) || !mLoop.IsInvariant(constant1) || !mLoop.IsInvariant(constant2))
			return false;

		let builder = PreheaderBuilder();
		defer delete builder;
		let invariant = builder.Binary(inst.mOpcode, constant1, constant2, "invariant.op");
		let result = new Instruction(inst.mOpcode, inst.mType, variant, invariant);
		result.InsertBefore(inst);
		inst.Func.mSymbols.SetName(result, scope $"{inst.Name}.reass");
		if ((inst.mOpcode == .FAdd) || (inst.mOpcode == .FMul))
		{
			let flags = inst.mFlags & inner.mFlags & .FastMath;
			if (let operation = invariant as Instruction)
				operation.mFlags = flags;
			result.mFlags = flags;
		}
		else
		{
			OverflowTracking tracking = .();
			tracking.mAllKnownNonNegative = false;
			tracking.mAllKnownNonZero = false;
			tracking.MergeFlags(inst);
			tracking.MergeFlags(inner);
			if (let operation = invariant as Instruction)
				tracking.ApplyFlags(operation);
			tracking.ApplyFlags(result);
		}
		inst.ReplaceAllUsesWith(result);
		Erase(inst);
		if (!inner.HasUses)
			SalvageAndErase(inner);
		return true;
	}

	// Promotion

	/// A place for stores in an exit: in front of an instruction, and behind the access of the last store put there.
	struct ExitPlace
	{
		public BasicBlock mBlock;
		public Instruction mBefore;
		public MemoryAccess mAfter;
	}

	/// Loads before the loop and stores behind it instead of accesses in it.
	class Promoter : LoadAndStorePromoter
	{
		public LICMPass mPass;
		public Value mPointer;
		public List<ExitPlace> mExits;
		public List<Instruction> mAccesses;
		public MDNode mLocation;
		public uint64 mAlign;
		public bool mIsAtomic;
		public AAMDNodes mTags;
		/// Otherwise stores stay where they are.
		public bool mMoveStores;

		public this(List<Instruction> accesses, SSAUpdater updater) : base(accesses, updater)
		{
			mAccesses = accesses;
		}

		Value AddLCSSAPhi(Value value, BasicBlock block)
		{
			if (!mPass.NeedsLCSSAPhi(value, block))
				return value;
			let phi = new PHINode(value.mType);
			block.Insert(phi, block.mFirst, true);
			block.mFunc.mSymbols.SetName(phi, scope $"{value.Name}.lcssa");
			for (let pred in block.GetPredecessors(.. scope .()))
				phi.AddIncoming(value, pred);
			return phi;
		}

		protected override void DoExtraRewritesBeforeFinalDeletion()
		{
			if (!mMoveStores)
				return;
			MDNode id = null;
			for (var exit in ref mExits)
			{
				let block = exit.mBlock;
				let value = AddLCSSAPhi(mUpdater.GetValueInMiddleOfBlock(block), block);
				let pointer = AddLCSSAPhi(mPointer, block);
				let store = new MemoryInst(.Store, block.Context.VoidType, value, pointer) { mAlign = mAlign };
				if (mIsAtomic)
					store.mOrdering = .Unordered;
				block.Insert(store, exit.mBefore, true);
				store.DebugLoc = mLocation;
				if (@exit.Index == 0)
				{
					DebugInfo.MergeAssignIDs(store, params mAccesses);
					id = store.GetMetadata((.)MDKind.DIAssignID);
				}
				else if (id != null)
					store.SetMetadata((.)MDKind.DIAssignID, id);
				if (!mTags.IsEmpty)
					mTags.ApplyTo(store);
				let updater = mPass.mUpdater;
				let access = (exit.mAfter == null) ? updater.CreateInBlock(store, null, block, .Beginning) : updater.CreateAfter(store, null, exit.mAfter);
				exit.mAfter = access;
				updater.InsertDef((.)access, true);
			}
		}

		protected override void InstructionDeleted(Instruction inst)
		{
			mPass.mSafety.OnRemove(inst);
			mPass.mUpdater.Remove(inst);
		}

		protected override bool ShouldDelete(Instruction inst) => (inst.mOpcode != .Store) || mMoveStores;
	}

	bool Promote()
	{
		let exits = scope List<ExitPlace>();
		for (let block in mLoop.GetUniqueExitBlocks(.. scope .()))
		{
			if (block.Terminator.mOpcode == .CatchSwitch)
				return false;
			exits.Add(.() { mBlock = block, mBefore = block.FirstInsertionPoint });
		}
		bool changed = false;
		// Promoting a pointer may make what it points to promotable.
		while (true)
		{
			let candidates = scope List<(List<Value> pointers, bool hasOtherReads)>();
			defer
			{
				for (let candidate in candidates)
					delete candidate.pointers;
			}
			CollectCandidates(candidates);
			bool promoted = false;
			for (let (pointers, hasOtherReads) in candidates)
				promoted |= PromotePointers(pointers, hasOtherReads, exits);
			if (!promoted)
				break;
			changed = true;
		}
		if (changed)
			scope LCSSA(mTree, mLoops) { mEvolution = mEvolution }.FormRecursively(mLoop);
		return changed;
	}

	/// Sets of pointers to the same invariant location that nothing else in the loop writes.
	void CollectCandidates(List<(List<Value> pointers, bool hasOtherReads)> candidates)
	{
		let query = scope AAQuery(mAA);
		let tracker = scope AliasSetTracker(query);
		let others = scope List<Instruction>();
		for (let block in mLoop.mBlocks)
		{
			for (var access = mMemory.GetBlock(block)?.mFirst; access != null; access = access.mNext)
			{
				let useOrDef = access as MemoryUseOrDef;
				if (useOrDef == null)
					continue;
				let inst = useOrDef.mInst;
				let pointer = ((inst.mOpcode == .Load) || (inst.mOpcode == .Store)) ? ((MemoryInst)inst).Pointer : null;
				if ((pointer != null) && !(pointer is ConstantData) && !(pointer is UndefValue) && mLoop.IsInvariant(pointer))
					tracker.Add(inst);
				else
					others.Add(inst);
			}
		}
		for (let set in tracker.mSets)
		{
			if ((set.mForward != null) || !set.mAccess.IsMod || !set.mIsMustAlias)
				continue;
			bool hasOtherReads = false, isWritten = false;
			for (let inst in others)
			{
				let effect = set.GetModRefInfo(inst, query);
				hasOtherReads |= effect.IsRef;
				// With other reads only loads can be promoted.
				isWritten = effect.IsMod || (effect.IsRef && !set.mAccess.IsRef);
				if (isWritten)
					break;
			}
			if (isWritten)
				continue;
			let pointers = scope SetVector<Value>();
			for (let location in set.mLocations)
				pointers.Add(location.mPtr);
			let list = new List<Value>();
			for (let pointer in pointers)
				list.Add(pointer);
			candidates.Add((list, hasOtherReads));
		}
	}

	/// Whether a store may move behind the loop, where it is seen when the loop did not execute one.
	enum StoreSafety { Unknown, Safe, Unsafe }

	bool IsNotCapturedInLoop(Value object) =>
		!CaptureTracking.MayBeCapturedBefore(object, true, mLoop.Header.Terminator, mTree, false, .Provenance).Anything;

	bool IsNotVisibleOnUnwind(Value object) =>
		AAResults.IsNotVisibleOnUnwind(object, let requiresNoCapture) && (!requiresNoCapture || IsNotCapturedInLoop(object));

	bool PromotePointers(List<Value> pointers, bool hasOtherReads, List<ExitPlace> exits)
	{
		let pointer = pointers[0];
		StoreSafety safety = hasOtherReads ? .Unsafe : .Unknown;
		if ((safety == .Unknown) && mSafety.mAnyBlockMayThrow && !IsNotVisibleOnUnwind(ValueTracking.GetUnderlyingObject(pointer)))
			safety = .Unsafe;

		bool isDereferenceable = false, isStoreExecuted = false, isLoadExecuted = false, hasLoad = false;
		bool hasAtomic = false, hasPlain = false;
		uint64 align = 1;
		IRType type = null;
		AAMDNodes tags = default;
		let accesses = scope List<Instruction>();
		let end = mPreheader.Terminator;
		for (let each in pointers)
		{
			for (let use in each.Uses)
			{
				let access = use.mUser as MemoryInst;
				if ((access == null) || !mLoop.Contains(access.mParent))
					continue;
				if (access.mOpcode == .Load)
				{
					if (!access.IsUnordered)
						return false;
					hasLoad = true;
					isLoadExecuted = isLoadExecuted || mSafety.IsGuaranteedToExecute(access, mTree, mLoop);
					if ((!isDereferenceable || (access.mAlign > align)) && IsSafeToExecute(access))
					{
						isDereferenceable = true;
						align = Math.Max(align, access.mAlign);
					}
				}
				else if (access.mOpcode == .Store)
				{
					// The pointer itself is stored.
					if (use.OperandIndex != 1)
						continue;
					if (!access.IsUnordered)
						return false;
					if (mSafety.IsGuaranteedToExecute(access, mTree, mLoop))
					{
						isStoreExecuted = true;
						isDereferenceable = true;
						if (safety == .Unknown)
							safety = .Safe;
						align = Math.Max(align, access.mAlign);
					}
					if (safety == .Unknown)
					{
						bool dominatesExits = true;
						for (let exit in exits)
							dominatesExits &= mTree.Dominates(access.mParent, exit.mBlock);
						if (dominatesExits)
							safety = .Safe;
					}
					if (!isDereferenceable)
						isDereferenceable = Loads.IsDereferenceableAndAligned(access.Pointer, access.GetOperand(0).mType, access.mAlign, mLayout, end, mAssumptions, mTree);
				}
				else
					continue;
				hasAtomic |= access.IsAtomic;
				hasPlain |= !access.IsAtomic;
				let accessType = access.AccessType;
				if (type == null)
					type = accessType;
				else if (type != accessType)
					return false;
				if (accesses.IsEmpty)
					tags = AAMDNodes(access);
				else if (!tags.IsEmpty)
					tags = tags.Merge(AAMDNodes(access));
				accesses.Add(access);
			}
		}

		// Mixed ones are rare, and accesses that are too small for the alignment may not be possible at once.
		if (hasAtomic && (hasPlain || (align < mLayout.StoreSize(type))))
			return false;
		if (!isDereferenceable)
			return false;
		if (safety == .Unknown)
		{
			let object = ValueTracking.GetUnderlyingObject(pointer);
			if (AAResults.IsWritableObject(object, let onlyDereferenceable)
				&& (!onlyDereferenceable || Loads.IsDereferenceableAndAligned(pointer, type, 1, mLayout))
				&& AAResults.IsIdentifiedFunctionLocal(object) && IsNotCapturedInLoop(object))
				safety = .Safe;
		}
		if ((safety != .Safe) && !hasLoad)
			return false;

		MDNode location = accesses[0].DebugLoc;
		for (int i = 1; (i < accesses.Count) && (location != null); i++)
			location = DebugInfo.GetMergedLocation(location, accesses[i].DebugLoc);
		let updater = scope SSAUpdater(scope List<PHINode>());
		let promoter = scope Promoter(accesses, updater)
		{
			mPass = this, mPointer = pointer, mExits = exits, mLocation = location, mAlign = align, mIsAtomic = hasAtomic,
			mTags = isStoreExecuted ? tags : default, mMoveStores = safety == .Safe
		};
		MemoryInst firstLoad = null;
		if (hasLoad || !isStoreExecuted)
		{
			firstLoad = new MemoryInst(.Load, type, pointer) { mAlign = align };
			if (hasAtomic)
				firstLoad.mOrdering = .Unordered;
			firstLoad.InsertBefore(end);
			end.Func.mSymbols.SetName(firstLoad, scope $"{pointer.Name}.promoted");
			if (!tags.IsEmpty && isLoadExecuted)
				tags.ApplyTo(firstLoad);
			mUpdater.InsertUse((MemoryUse)mUpdater.CreateInBlock(firstLoad, null, mPreheader, .End), true);
			updater.AddAvailableValue(mPreheader, firstLoad);
		}
		else
			updater.AddAvailableValue(mPreheader, type.mContext.GetPoison(type));
		promoter.Run(accesses);
		if ((firstLoad != null) && !firstLoad.HasUses)
			Erase(firstLoad);
		return true;
	}
}

/// Which addresses cost nothing because loads and stores compute them.
static class AddressCost
{
	/// Targets other than x86 are treated like an unknown one, for which only plain pointers are free. That may be too
	/// high, but never too low.
	public static bool IsFree(GetElementPtrInst gep, DataLayout layout)
	{
		if (gep.mType.IsVector)
			return false;
		let global = gep.GetOperand(0).StripPointerCasts() as GlobalValue;
		var offset = APInt(layout.PointerBits(gep.GetOperand(0).mType.AddressSpace), 0);
		let terms = scope List<(Value index, APInt scale)>();
		let isKnown = GEPOperator.Match(gep, let op) && op.CollectOffset(layout, terms, ref offset);
		if (!isKnown || (terms.Count > 1) || (offset.SignificantBits > 64))
			return false;
		let scale = terms.IsEmpty ? 0 : terms[0].scale.SExtValue;
		let distance = offset.SExtValue;
		let triple = Triple(gep.Module.mTargetTriple);
		if (!triple.IsX86)
			return (global == null) && (distance == 0) && ((scale == 0) || (scale == 1));
		if ((distance < int32.MinValue) || (distance > int32.MaxValue))
			return false;
		// Other globals are reached through a table.
		if ((global != null) && (!triple.IsX86_64 || !triple.IsOSBinFormatELF || !global.mDSOLocal || (distance >= 16 * 1024 * 1024)))
			return false;
		switch (scale)
		{
		case 0, 1, 2, 4, 8: return true;
		// Needs the register for the base.
		case 3, 5, 9: return global != null;
		default: return false;
		}
	}
}
