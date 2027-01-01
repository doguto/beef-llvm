// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineOutliner.cpp and llvm/include/llvm/CodeGen/MachineOutliner.h without code generation data of other builds, remarks and
// the descriptions that debug information gives of the new functions
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Which functions the outliner takes code from.
enum OutlinerMode
{
	/// Only what the target wants, which is nothing for X86.
	Default,
	Always,
	/// Cold blocks, and without a profile what the target wants or nothing.
	OptimisticPGO,
	ConservativePGO,
	Never
}

enum OutliningType
{
	Legal,
	Illegal,
	/// Has no effect on whether others are legal.
	Invisible
}

/// Several instructions of a block that occur elsewhere as well.
class OutliningCandidate
{
	/// Of the numbers.
	public int mStart, mLength;
	public MachineInstr mFirst, mLast;
	/// How the target calls the new function, and the bytes for that.
	public int mCallKind, mCallCost;

	public int End => mStart + mLength - 1;
	public MachineBasicBlock Block => mFirst.mParent;
	public MachineFunction Func => mFirst.mParent.mFunc;
}

/// A function that can replace its candidates.
class OutlinedFunction
{
	public List<OutliningCandidate> mCandidates = new .() ~ DeleteContainerAndItems!(_);
	/// In bytes, of the instructions and of what the target adds.
	public int mSize, mFrameCost;
	public int mFrameKind;

	public int Cost
	{
		get
		{
			int result = mSize + mFrameCost;
			for (let candidate in mCandidates)
				result += candidate.mCallCost;
			return result;
		}
	}
	public int CostBefore => mCandidates.Count * mSize;
	public int Benefit => Math.Max(CostBefore - Cost, 0);
}

/// Replaces repeated sequences of instructions by calls of new functions. All instructions become numbers, in which a suffix tree finds repetitions.
class MachineOutliner
{
	/// For what is gone.
	const uint32 cRemoved = uint32.MaxValue;

	readonly Module mModule;
	readonly List<MachineFunction> mFunctions;
	readonly delegate MachineFunction(IRFunction source) mCreate;
	readonly OutlinerMode mMode;
	readonly AnalysisManager mAnalyses;
	/// How often this ran already.
	int mRound;

	/// Different for all instructions that cannot be outlined, so that these match nothing.
	uint32 mNextIllegal = (uint32)-3;
	uint32 mNextLegal;
	Dictionary<MachineInstrExpression, uint32> mNumberOf = new .() ~ delete _;
	List<uint32> mNumbers = new .() ~ delete _;
	/// By place in mNumbers.
	List<MachineInstr> mInsts = new .() ~ delete _;
	bool mWasIllegal;

	this(Module module, List<MachineFunction> functions, delegate MachineFunction(IRFunction source) create, OutlinerMode mode, AnalysisManager analyses, int round)
	{
		mModule = module;
		mFunctions = functions;
		mCreate = create;
		mMode = mode;
		mAnalyses = analyses;
		mRound = round;
	}

	/// Works on the functions of a module. create makes the machine function for a new function, and must keep it. New functions are added to the list.
	public static void Run(Module module, List<MachineFunction> functions, delegate MachineFunction(IRFunction source) create, OutlinerMode mode, AnalysisManager analyses)
	{
		for (int round = 0; round <= CodeGenTuning.sOutlinerReruns; round++)
		{
			let outliner = scope MachineOutliner(module, functions, create, mode, analyses, round);
			if (!outliner.Outline())
				break;
		}
	}

	// Numbers

	void AddBlock(MachineBasicBlock block, TargetInstrInfo instrInfo)
	{
		if (!instrInfo.IsSafeToOutlineFrom(block))
			return;
		let numbers = scope List<uint32>();
		let insts = scope List<MachineInstr>();
		bool followsLegal = false, hasRange = false;
		void AddIllegal(MachineInstr inst)
		{
			followsLegal = false;
			// One is enough between legal ones.
			if (mWasIllegal)
				return;
			mWasIllegal = true;
			insts.Add(inst);
			numbers.Add(mNextIllegal--);
		}
		for (let inst in block.Instructions)
		{
			switch (instrInfo.GetOutliningType(inst))
			{
			case .Illegal: AddIllegal(inst);
			case .Invisible: mWasIllegal = false;
			case .Legal:
				mWasIllegal = false;
				hasRange |= followsLegal;
				followsLegal = true;
				if (mNumberOf.TryAdd(.(inst), let key, let number))
					*number = mNextLegal++;
				insts.Add(inst);
				numbers.Add(*number);
			}
		}
		if (!hasRange)
			return;
		// Nothing goes over the end of the block.
		AddIllegal(null);
		mInsts.AddRange(insts);
		mNumbers.AddRange(numbers);
	}

	bool AllowsOutlining(MachineBasicBlock block, ProfileSummaryInfo profile, BlockFrequencyInfo frequencies)
	{
		if ((mMode != .OptimisticPGO) && (mMode != .ConservativePGO))
			return true;
		let func = block.mFunc;
		if (func.mSource.HasFnAttribute(.Cold))
			return true;
		if ((block.mSource != null) && (frequencies != null))
		{
			if (let count = frequencies.GetProfileCount(block.mSource))
				return profile.HasProfileSummary ? profile.IsColdCount(count) : (count == 0);
		}
		return (mMode == .OptimisticPGO) && func.mInstrInfo.ShouldOutlineByDefault(func);
	}

	void AddFunctions()
	{
		let usesProfile = (mMode == .OptimisticPGO) || (mMode == .ConservativePGO);
		let profile = scope ProfileSummaryInfo(mModule);
		for (let func in mFunctions)
		{
			let source = func.mSource;
			if (source.HasFnAttribute("nooutline") || ((mMode == .Default) && !func.mInstrInfo.ShouldOutlineByDefault(func)) ||
				!func.mInstrInfo.IsSafeToOutlineFrom(func, CodeGenTuning.sOutlinesFromLinkOnceODR))
				continue;
			let frequencies = (usesProfile && source.HasProfileData) ? mAnalyses.Get<BlockFrequencyInfo>(source) : null;
			for (let block in func.Blocks)
			{
				if ((block.mFirst == null) || (block.mFirst == block.mLast) || block.HasAddressTaken || !AllowsOutlining(block, profile, frequencies))
					continue;
				AddBlock(block, func.mInstrInfo);
			}
		}
	}

	// Candidates

	void FindCandidates(List<OutlinedFunction> result)
	{
		let tree = scope SuffixTree(mNumbers, CodeGenTuning.sOutlinerUsesLeafDescendants);
		tree.VisitRepeated(scope [&] (substring) =>
			{
				let starts = scope List<int>();
				starts.AddRange(substring.mStarts);
				starts.Sort();
				let outlined = new OutlinedFunction();
				for (let start in starts)
				{
					// They must not overlap.
					if (!outlined.mCandidates.IsEmpty && (start <= outlined.mCandidates.Back.End))
						continue;
					outlined.mCandidates.Add(new .() { mStart = start, mLength = substring.mLength, mFirst = mInsts[start], mLast = mInsts[start + substring.mLength - 1] });
				}
				if ((outlined.mCandidates.Count < 2) || !outlined.mCandidates[0].Func.mInstrInfo.GetOutliningInfo(outlined) || (outlined.mCandidates.Count < 2) ||
					(outlined.Benefit < CodeGenTuning.sOutlinerThreshold))
				{
					delete outlined;
					return;
				}
				result.Add(outlined);
			});
	}

	// New functions

	MachineFunction CreateFunction(OutlinedFunction outlined, int number)
	{
		let name = scope String("OUTLINED_FUNCTION_");
		if (mRound > 0)
			name.AppendF($"{mRound + 1}_");
		name.AppendF($"{number}");
		let context = mModule.mContext;
		let source = mModule.AddFunction(name, context.GetFunction(context.VoidType, scope IRType[0]), .Internal);
		source.mUnnamedAddr = .Global;
		source.AddFnAttr(.OptimizeForSize);
		source.AddFnAttr(.MinSize);
		let first = outlined.mCandidates[0];
		// All of the original functions have the features that the instructions need.
		for (let key in StringView[?]("target-features", "target-cpu"))
		{
			if (let value = first.Func.mSource.GetFnAttribute(key))
				source.AddFnAttr(key, value.mString);
		}
		// Without exceptions and unwind tables there is no unwind information.
		bool isNoUnwind = true;
		uint64 unwindTable = 0;
		for (let candidate in outlined.mCandidates)
		{
			let original = candidate.Func.mSource;
			isNoUnwind &= original.HasFnAttribute(.NoUnwind);
			if (let table = original.GetFnAttribute(.UWTable))
				unwindTable = Math.Max(unwindTable, table.mInt);
		}
		if (isNoUnwind)
			source.AddFnAttr(.NoUnwind);
		if (unwindTable != 0)
			source.AddFnAttr(.UWTable, unwindTable);
		source.AddBlock("entry").Insert(new Instruction(.Ret, context.VoidType));

		let func = mCreate(source);
		func.mIsOutlined = true;
		let block = func.AddBlock();
		let end = first.mLast.NextBundle;
		for (var inst = first.mFirst; inst != end; inst = inst.NextBundle)
		{
			if (inst.IsDebugInstr)
				continue;
			if (inst.IsCFIInstruction)
				CodeGenError.Fatal("outlining unwind information is not supported yet");
			let copy = func.mInstrInfo.Duplicate(block, null, inst);
			copy.DropMemOperands();
			copy.mDebugLoc = null;
		}
		func.SetProperty(.IsSSA, false);
		func.SetProperty(.NoPHIs);
		func.SetProperty(.NoVRegs);
		func.SetProperty(.TracksLiveness);
		func.mRegInfo.FreezeReservedRegs();

		let liveIns = scope LivePhysRegs(func.mRegisterInfo);
		for (let candidate in outlined.mCandidates)
		{
			let live = scope LivePhysRegs(func.mRegisterInfo);
			live.AddLiveOuts(candidate.Block);
			for (var inst = candidate.Block.LastBundle; ; inst = inst.PrevBundle)
			{
				live.StepBackward(inst);
				if (inst == candidate.mFirst)
					break;
			}
			for (let register in live)
				liveIns.Add(register);
		}
		liveIns.AddToLiveIns(block);
		func.mInstrInfo.BuildOutlinedFrame(block, outlined);
		return func;
	}

	/// Some registers with the order that a small set of upstream has: the order of the insertions, or that of the numbers after there were more than two.
	class RegisterSet
	{
		public List<Register> mRegisters = new .() ~ delete _;
		bool mIsSorted;

		public void Add(Register register)
		{
			if (mRegisters.Contains(register))
				return;
			mRegisters.Add(register);
			if (mRegisters.Count > 2)
				mIsSorted = true;
			if (mIsSorted)
				mRegisters.Sort(scope (a, b) => (int)a.mID <=> (int)b.mID);
		}

		public void Remove(Register register)
		{
			mRegisters.Remove(register);
			if (mRegisters.IsEmpty)
				mIsSorted = false;
		}
	}

	/// Tells at the call what the instructions read and write, with those of the call itself.
	static void AddRegisters(MachineInstr call, MachineInstr last)
	{
		let uses = scope RegisterSet(), defs = scope RegisterSet();
		let read = scope HashSet<Register>();
		for (var inst = last; ; inst = inst.PrevBundle)
		{
			read.Clear();
			for (let operand in ref inst.mOperands)
			{
				if (!operand.IsReg)
					continue;
				if (operand.IsDef)
				{
					defs.Add(operand.Reg);
					if (!read.Contains(operand.Reg))
						uses.Remove(operand.Reg);
				}
				else if (!operand.IsUndef)
				{
					uses.Add(operand.Reg);
					read.Add(operand.Reg);
				}
			}
			if (inst.IsCandidateForAdditionalCallInfo())
				inst.Func.EraseCallSite(inst);
			if (inst == call)
				break;
		}
		for (let register in defs.mRegisters)
			call.Def(register, .Implicit);
		for (let register in uses.mRegisters)
			call.Use(register, .Implicit);
	}

	bool Outline()
	{
		AddFunctions();
		if (mNumbers.IsEmpty)
			return false;
		let found = scope List<OutlinedFunction>();
		defer { ClearAndDeleteItems!(found); }
		FindCandidates(found);
		// Those that make the code the smallest compared to before come first.
		Algorithms.StableSort<OutlinedFunction>(found, scope (a, b) => a.CostBefore * b.Cost > b.CostBefore * a.Cost);
		int count = 0;
		for (let outlined in found)
		{
			for (int i = 0; i < outlined.mCandidates.Count;)
			{
				let candidate = outlined.mCandidates[i];
				bool isGone = false;
				for (int j = candidate.mStart; j <= candidate.End; j++)
					isGone |= mNumbers[j] == cRemoved;
				if (isGone)
				{
					delete candidate;
					outlined.mCandidates.RemoveAt(i);
				}
				else
					i++;
			}
			if (outlined.mCandidates.IsEmpty || (outlined.Benefit < CodeGenTuning.sOutlinerThreshold))
				continue;
			let func = CreateFunction(outlined, count++);
			mFunctions.Add(func);
			for (let candidate in outlined.mCandidates)
			{
				let block = candidate.Block;
				let call = func.mInstrInfo.InsertOutlinedCall(block, candidate.mFirst, func, candidate);
				if (block.mFunc.Has(.TracksLiveness))
					AddRegisters(call, candidate.mLast);
				block.Erase(candidate.mFirst, candidate.mLast.NextBundle);
				for (int i = candidate.mStart; i <= candidate.End; i++)
					mNumbers[i] = cRemoved;
			}
		}
		return count > 0;
	}
}
