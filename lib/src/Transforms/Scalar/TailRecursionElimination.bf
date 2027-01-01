// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/TailRecursionElimination.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// tailcallelim: marks calls as tail calls, and turns those of a function to itself into jumps to its start.
class TailCallElimPass : FunctionPass
{
	/// Whether calls that became jumps are no longer counted as entries
	bool mUpdatesCount;

	public this(bool updatesCount = true)
	{
		mUpdatesCount = updatesCount;
	}

	/// Which calls get to see the stack of the function, and where it becomes known to others.
	class LocalStackTracker
	{
		public HashSet<Instruction> mUsers = new .() ~ delete _;
		public HashSet<Instruction> mEscapes = new .() ~ delete _;

		public void Walk(Value root)
		{
			let work = scope List<Use*>();
			let seen = scope HashSet<Use*>();
			void AddUses(Value value)
			{
				for (let use in value.Uses)
				{
					if (seen.Add(use))
						work.Add(use);
				}
			}
			AddUses(root);
			while (!work.IsEmpty)
			{
				let use = work.PopBack();
				let inst = (Instruction)use.mUser;
				let index = use.OperandIndex;
				switch (inst.mOpcode)
				{
				case .Call, .Invoke:
					let call = (CallBase)inst;
					if ((index < call.mNumArgs) && call.ParamHasAttr(index, .ByVal))
						continue;
					let isKept = !call.IsDataOperand(index) || !call.DoesNotCapture(index);
					mUsers.Add(call);
					if (!isKept)
						continue;
					if (call.MayWriteMemory)
						mEscapes.Add(call);
				case .Load: continue;
				case .Store:
					if (index == 0)
						mEscapes.Add(inst);
					continue;
				case .BitCast, .GetElementPtr, .PHI, .Select, .AddrSpaceCast:
				default: mEscapes.Add(inst);
				}
				AddUses(inst);
			}
		}
	}

	static bool HasBundlesThatMatter(CallBase call)
	{
		if (call.mBundles == null)
			return false;
		for (let bundle in call.mBundles)
		{
			if ((bundle.mTag != "clang.arc.attachedcall") && (bundle.mTag != "ptrauth") && (bundle.mTag != "kcfi"))
				return true;
		}
		return false;
	}

	static bool MarkTails(IRFunction func)
	{
		let tracker = scope LocalStackTracker();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if ((let call = inst as CallBase) && call.HasFnAttr(.ReturnsTwice))
					return false;
			}
		}
		for (let argument in func.mArgs)
		{
			if (argument.HasByValAttr)
				tracker.Walk(argument);
		}
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst is AllocaInst)
					tracker.Walk(inst);
			}
		}
		bool changed = false;
		// Whether the stack has escaped on some path to a block.
		let escaped = scope Dictionary<BasicBlock, bool>();
		let workClean = scope List<BasicBlock>(), workEscaped = scope List<BasicBlock>();
		let deferred = scope List<CallBase>();
		var block = func.mFirst;
		bool isEscaped = false;
		while (block != null)
		{
			for (let inst in block.Instructions)
			{
				if (tracker.mEscapes.Contains(inst))
					isEscaped = true;
				let call = inst as CallBase;
				if ((inst.mOpcode != .Call) || (call.mTailKind == .Tail) || (call.mTailKind == .MustTail) || inst.IsDebugOrPseudoInst ||
					(inst.IntrinsicID == .Stackrestore))
					continue;
				if ((call.mTailKind == .NoTail) || HasBundlesThatMatter(call))
					continue;
				if (!call.MayReadMemory && !call.MayWriteMemory && (call.mNumArgs == 0))
				{
					call.mTailKind = .Tail;
					changed = true;
					continue;
				}
				if (!isEscaped && !tracker.mUsers.Contains(call))
					deferred.Add(call);
			}
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				if (escaped.TryGetValue(successor, let known) && (known || !isEscaped))
					continue;
				escaped[successor] = isEscaped;
				(isEscaped ? workEscaped : workClean).Add(successor);
			}
			block = null;
			isEscaped = !workEscaped.IsEmpty;
			if (isEscaped)
				block = workEscaped.PopBack();
			while ((block == null) && !workClean.IsEmpty)
			{
				let next = workClean.PopBack();
				if (!escaped[next])
					block = next;
			}
		}
		for (let call in deferred)
		{
			if (escaped.TryGetValue(call.mParent, let known) && known)
				continue;
			call.mTailKind = .Tail;
			changed = true;
		}
		return changed;
	}

	static bool CanMoveAbove(Instruction inst, CallBase call, AAResults aliases)
	{
		if (inst.IntrinsicID == .LifetimeEnd)
			return true;
		if (inst.MayHaveSideEffects)
			return false;
		if ((inst.mOpcode == .Load) && call.MayHaveSideEffects)
		{
			let load = (MemoryInst)inst;
			if (aliases.GetModRefInfo(call, MemoryLocation.Get(load)).IsMod ||
				!Loads.IsSafeToLoadUnconditionally(load.Pointer, load.mType, load.mAlign, load.DataLayout, load))
				return false;
		}
		for (int i < inst.NumOperands)
		{
			if (inst.GetOperand(i) == call)
				return false;
		}
		return true;
	}

	static Constant GetIdentity(Instruction inst) =>
		inst.IsBinaryOp ? ConstantExpr.BinOpIdentity(inst.mOpcode, inst.mType) : ConstantExpr.IntrinsicIdentity(inst.IntrinsicID, inst.mType);

	/// The operation can be computed on the way down instead of on the way back.
	static bool CanAccumulate(Instruction inst, CallBase call)
	{
		if (!inst.IsAssociative || !inst.IsCommutative)
			return false;
		if ((inst is CallBase) && (GetIdentity(inst) == null))
			return false;
		if ((inst.GetOperand(0) == call) == (inst.GetOperand(1) == call))
			return false;
		return inst.HasOneUse && (inst.UserBack.mOpcode == .Ret);
	}

	class Eliminator
	{
		readonly IRFunction mFunc;
		readonly Context mContext;
		readonly TargetTransformInfo mTarget;
		readonly AAResults mAliases;
		readonly BlockFrequencyInfo mFrequencies;
		readonly uint64 mEntryFrequency, mEntryCount;
		BasicBlock mHeader;
		List<PHINode> mArguments = new .() ~ delete _;
		/// The value to return and whether it is known already.
		PHINode mResult, mIsKnown;
		List<Instruction> mSelects = new .() ~ delete _;
		PHINode mAccumulator;
		Instruction mAccumulate;

		public this(IRFunction func, AnalysisManager analyses, bool updatesCount)
		{
			mFunc = func;
			mContext = func.mModule.mContext;
			mTarget = analyses.Get<TargetTransformInfo>(func);
			mAliases = analyses.Get<AAResults>(func);
			if (updatesCount && func.HasPositiveEntryCount)
			{
				mFrequencies = analyses.Get<BlockFrequencyInfo>(func);
				mEntryFrequency = mFrequencies[func.mFirst].mValue;
				mEntryCount = func.EntryCount.mValue.ZExtValue;
			}
		}

		CallBase FindCandidate(BasicBlock block)
		{
			let end = block.Terminator;
			CallBase call = null;
			for (var inst = end; inst != null; inst = inst.mPrev)
			{
				if ((inst.mOpcode == .Call) && (((CallBase)inst).CalledFunction == mFunc))
				{
					call = (CallBase)inst;
					break;
				}
			}
			if ((call == null) || ((call.mTailKind != .Tail) && (call.mTailKind != .MustTail)))
				return null;
			// double fabs(double f) { return __builtin_fabs(f); } calls an instruction, not itself.
			if ((block == mFunc.mFirst) && (block.mFirst == call) && (call.mNext == end) && !mTarget.IsLoweredToCall(mFunc))
			{
				if (call.mNumArgs != mFunc.mArgs.Count)
					return call;
				for (int i < call.mNumArgs)
				{
					if (call.GetOperand(i) != mFunc.mArgs[i])
						return call;
				}
				return null;
			}
			return call;
		}

		void CreateHeader()
		{
			mHeader = mFunc.mFirst;
			let entry = mFunc.AddBlock();
			BasicBlockUtils.MoveBefore(entry, mHeader);
			Local.TakeName(entry, mHeader);
			mFunc.mSymbols.SetName(mHeader, "tailrecurse");
			entry.Insert(new Instruction(.Br, mContext.VoidType, mHeader));
			let first = entry.mFirst;
			for (let inst in mHeader.Instructions)
			{
				if ((inst is AllocaInst) && (inst.GetOperand(0) is ConstantInt))
					inst.MoveTo(entry, first);
			}
			let before = mHeader.mFirst;
			for (let argument in mFunc.mArgs)
			{
				let phi = PHINode.Create(argument.mType, scope $"{argument.Name}.tr");
				mHeader.Insert(phi, before, true);
				argument.ReplaceAllUsesWith(phi);
				phi.AddIncoming(argument, entry);
				mArguments.Add(phi);
			}
			let type = mFunc.ReturnType;
			if (type.IsVoid)
				return;
			mResult = PHINode.Create(type, "ret.tr");
			mHeader.Insert(mResult, before, true);
			mIsKnown = PHINode.Create(mContext.Int1Type, "ret.known.tr");
			mHeader.Insert(mIsKnown, before, true);
			mResult.AddIncoming(mContext.GetPoison(type), entry);
			mIsKnown.AddIncoming(mContext.GetInt(mContext.Int1Type, 0), entry);
		}

		void InsertAccumulator(Instruction inst)
		{
			mAccumulate = inst;
			let preds = mHeader.GetPredecessors(.. scope .());
			mAccumulator = PHINode.Create(mFunc.ReturnType, "accumulator.tr");
			mHeader.Insert(mAccumulator, mHeader.mFirst, true);
			for (let pred in preds)
				mAccumulator.AddIncoming((pred == mFunc.mFirst) ? (Value)GetIdentity(inst) : mAccumulator, pred);
		}

		static IRType GetByValType(CallBase call, int index) =>
			(call.mAttributes.GetParam(index)?.Get(.ByVal) ?? call.CalledFunction.mAttributes.GetParam(index).Get(.ByVal)).mType;

		/// Arguments in memory are copied to a place of their own first, in case they depend on each other.
		void CopyToLocal(CallBase call, int index)
		{
			let type = GetByValType(call, index);
			let align = Math.Max(call.mAttributes.GetParam(index)?.Get(.Alignment)?.mInt ?? 1, 1);
			let actual = call.GetOperand(index);
			let alloca = new AllocaInst(mContext.GetPointer(mFunc.DataLayout.mAllocaAddressSpace), type, mContext.GetInt32(1), align);
			mFunc.mFirst.Insert(alloca, mFunc.mFirst.mFirst, true);
			if (actual.HasName)
				mFunc.mSymbols.SetName(alloca, scope $"{actual.Name}");
			let builder = scope FoldingBuilder(call);
			builder.MemTransfer("llvm.memcpy", alloca, align, actual, align, builder.GetInt64(mFunc.DataLayout.AllocSize(type)));
			call.SetOperand(index, alloca);
		}

		void CopyToArgument(CallBase call, int index)
		{
			let align = Math.Max(call.mAttributes.GetParam(index)?.Get(.Alignment)?.mInt ?? 1, 1);
			let builder = scope FoldingBuilder(call);
			builder.MemTransfer("llvm.memcpy", mFunc.mArgs[index], align, call.GetOperand(index), align,
				builder.GetInt64(mFunc.DataLayout.AllocSize(GetByValType(call, index))));
		}

		bool Eliminate(CallBase call)
		{
			let block = call.mParent;
			let ret = block.Terminator;
			Instruction accumulate = null;
			for (var inst = call.mNext; inst != ret; inst = inst.mNext)
			{
				if (CanMoveAbove(inst, call, mAliases))
					continue;
				if ((mAccumulator != null) || !CanAccumulate(inst, call))
					return false;
				accumulate = inst;
			}
			if (mHeader == null)
				CreateHeader();
			for (int i < call.mNumArgs)
			{
				if (call.ParamHasAttr(i, .ByVal))
					CopyToLocal(call, i);
			}
			for (int i < call.mNumArgs)
			{
				if (call.ParamHasAttr(i, .ByVal))
				{
					CopyToArgument(call, i);
					mFunc.RemoveParamAttr(i, .ReadOnly);
					mArguments[i].AddIncoming(mFunc.mArgs[i], block);
				}
				else
					mArguments[i].AddIncoming(call.GetOperand(i), block);
			}
			if (accumulate != null)
			{
				InsertAccumulator(accumulate);
				accumulate.SetOperand((accumulate.GetOperand(0) != call) ? 1 : 0, mAccumulator);
			}
			if (mResult != null)
			{
				let value = ret.GetOperand(0);
				if ((value == call) || (accumulate != null))
				{
					mResult.AddIncoming(mResult, block);
					mIsKnown.AddIncoming(mIsKnown, block);
				}
				else
				{
					let select = AddSelect(ret, value);
					select.DebugLoc = ret.DebugLoc;
					mResult.AddIncoming(select, block);
					mIsKnown.AddIncoming(mContext.GetInt(mContext.Int1Type, 1), block);
				}
				if (mAccumulator != null)
					mAccumulator.AddIncoming(accumulate ?? mAccumulator, block);
			}
			let branch = new Instruction(.Br, mContext.VoidType, mHeader);
			branch.InsertBefore(ret);
			branch.DebugLoc = call.DebugLoc;
			ret.EraseFromParent();
			call.EraseFromParent();
			if (mEntryFrequency != 0)
			{
				let relative = (double)mFrequencies[block].mValue / (double)mEntryFrequency;
				let subtracted = (uint64)Math.Round(relative * (double)mEntryCount, .AwayFromZero);
				let old = mFunc.EntryCount.mValue.ZExtValue;
				if (old > subtracted)
					InlineProfile.SetEntryCount(mFunc, old - subtracted);
			}
			return true;
		}

		Instruction AddSelect(Instruction ret, Value value)
		{
			let select = Instruction.CreateSelect(mIsKnown, mResult, value, "current.ret.tr");
			select.InsertBefore(ret);
			mSelects.Add(select);
			return select;
		}

		/// The operation once more, for the value that the innermost call returned.
		Instruction AddFinalAccumulate(Instruction before, Value value)
		{
			let copy = mAccumulate.Clone();
			copy.SetOperand((mAccumulate.GetOperand(0) == mAccumulator) ? 1 : 0, value);
			copy.InsertBefore(before);
			copy.SetName("accumulator.ret.tr");
			DebugInfo.DropLocation(copy);
			return copy;
		}

		public void Finish()
		{
			for (let phi in mArguments)
			{
				let value = InstructionSimplify.Simplify(phi, SimplifyQuery(mFunc.DataLayout));
				if (value != null)
				{
					phi.ReplaceAllUsesWith(value);
					phi.EraseFromParent();
				}
			}
			if (mResult == null)
				return;
			if (mSelects.IsEmpty)
			{
				for (let phi in PHINode[2](mResult, mIsKnown))
				{
					phi.ReplaceAllUsesWith(mContext.GetPoison(phi.mType));
					phi.EraseFromParent();
				}
				if (mAccumulator == null)
					return;
				for (let block in mFunc.Blocks)
				{
					let ret = block.Terminator;
					if (ret.mOpcode == .Ret)
						ret.SetOperand(0, AddFinalAccumulate(ret, ret.GetOperand(0)));
				}
				return;
			}
			for (let block in mFunc.Blocks)
			{
				let ret = block.Terminator;
				if (ret.mOpcode == .Ret)
					ret.SetOperand(0, AddSelect(ret, ret.GetOperand(0)));
			}
			if (mAccumulator == null)
				return;
			for (let select in mSelects)
				select.SetOperand(2, AddFinalAccumulate(select, select.GetOperand(2)));
		}

		public bool ProcessBlock(BasicBlock block, ref BasicBlock next)
		{
			let end = block.Terminator;
			if (end.mOpcode == .Br)
			{
				if (end.IsConditional)
					return false;
				let successor = end.GetSuccessor(0);
				var ret = successor.FirstNonPhi;
				while ((ret != null) && ret.IsDebugOrPseudoInst)
					ret = ret.mNext;
				if ((ret == null) || (ret.mOpcode != .Ret))
					return false;
				let call = FindCandidate(block);
				if (call == null)
					return false;
				BasicBlockUtils.FoldReturnIntoUncondBranch(ret, successor, block);
				if (!successor.HasPredecessors)
				{
					if (next == successor)
						next = successor.mNext;
					BasicBlockUtils.DeleteDeadBlocks(scope BasicBlock[](successor));
				}
				Eliminate(call);
				return true;
			}
			if (end.mOpcode != .Ret)
				return false;
			let call = FindCandidate(block);
			return (call != null) && Eliminate(call);
		}
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		if (func.GetFnAttribute("disable-tail-calls")?.mString == "true")
			return .All();
		bool changed = MarkTails(func);
		bool canEliminate = !func.mValueType.mVarArg;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
				canEliminate &= !(inst is AllocaInst) || ((AllocaInst)inst).IsStatic;
		}
		if (canEliminate)
		{
			let eliminator = scope Eliminator(func, analyses, mUpdatesCount);
			for (BasicBlock block = func.mFirst; block != null;)
			{
				var next = block.mNext;
				changed |= eliminator.ProcessBlock(block, ref next);
				block = next;
			}
			eliminator.Finish();
		}
		return changed ? .None() : .All();
	}
}
