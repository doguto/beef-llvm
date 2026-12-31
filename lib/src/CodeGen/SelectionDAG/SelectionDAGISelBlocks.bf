// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGISel.cpp (what goes through the blocks of a function)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension SelectionDAGISel
{
	public FunctionLoweringInfo mFuncInfo ~ delete _;
	public SelectionDAGBuilder mSDB ~ delete _;
	/// Stores of arguments that need no code, since the alloca is where the argument came.
	HashSet<Instruction> mElidedArgCopyInstrs = new .() ~ delete _;

	/// Emits what only the start of the function needs.
	protected virtual void EmitFunctionEntryCode()
	{
	}

	/// What SelectionDAGBuilder may ask about the function. The alias analysis is null without optimization, and with it null means less precise code.
	public struct Analyses
	{
		public TargetLibraryInfo mLibrary;
		public TargetTransformInfo mTransformInfo;
		public AssumptionCache mAssumptions;
		public AAResults mAliases;
		public BranchProbabilityInfo mProbabilities;
		public SSPLayoutInfo mStackProtector;
		/// Both are null without a profile.
		public ProfileSummaryInfo mProfile;
		public BlockFrequencyInfo mFrequencies;
	}

	ProfileSummaryInfo mProfile;
	BlockFrequencyInfo mFrequencies;

	/// Selects instructions for a whole function.
	public void RunOnMachineFunction(MachineFunction func, SelectionDAG dag, Analyses analyses)
	{
		let source = func.mSource;
		mStackProtector = analyses.mStackProtector;
		mProfile = analyses.mProfile;
		mFrequencies = analyses.mFrequencies;
		mStackCheck = default;
		SetFunction(func, dag);
		// Of the targets here, it is x86-64 that has them.
		func.mUseDebugInstrRef = (func.OptLevel != .None) && !source.HasFnAttribute(.OptimizeNone);
		delete mSDB;
		delete mFuncInfo;
		mFuncInfo = new .();
		mFuncInfo.mBPI = analyses.mProbabilities;
		dag.mLibInfo = analyses.mLibrary;
		dag.mFuncInfo = mFuncInfo;
		mFuncInfo.Set(func, dag);
		mSDB = new .(dag, mFuncInfo);
		mSDB.mAA = analyses.mAliases;
		mSDB.mAC = analyses.mAssumptions;
		mSDB.mLibInfo = analyses.mLibrary;
		mSDB.mTTI = analyses.mTransformInfo;
		func.mHasInlineAsm = false;

		SelectAllBasicBlocks();

		let registers = func.mRegInfo;
		for (let (from, first) in mFuncInfo.mRegFixups)
		{
			var to = first;
			while (mFuncInfo.mRegFixups.TryGetValue(to, let next))
				to = next;
			if (from.IsVirtual && to.IsVirtual)
				registers.ConstrainClass(to, registers.GetClass(from));
			// The new register lives longer than the kills say.
			if (!registers.IsUnused(to))
				registers.ClearKillFlags(from);
			registers.ReplaceRegister(from, to);
		}
		registers.EmitLiveInCopies(func.FirstBlock);

		for (var block = func.FirstBlock; block != null; block = block.mNext)
		{
			for (let inst in block.Instructions)
			{
				if ((inst.IsCall && !inst.IsReturn) || inst.IsStackAligningInlineAsm)
					func.mFrame.mHasCalls = true;
				if (inst.IsInlineAsm)
					func.mHasInlineAsm = true;
			}
		}
	}

	/// A tail call has to be the last thing, so moves uses that only keep values alive before it if they can go there.
	static void PreserveFakeUses(BasicBlock block)
	{
		let last = block.Terminator;
		if (last.mOpcode != .Ret)
			return;
		Instruction tailCall = null;
		let fakeUses = scope List<Instruction>();
		for (var inst = last.mPrev; inst != null; inst = inst.mPrev)
		{
			let call = inst as CallBase;
			if (call == null)
				continue;
			if (call.IsTailCall)
			{
				tailCall = call;
				break;
			}
			if (call.IntrinsicID == .FakeUse)
				fakeUses.Add(call);
		}
		if (tailCall == null)
			return;
		for (let inst in fakeUses.Reversed)
		{
			let used = inst.GetOperand(0) as Instruction;
			if ((used == null) || (used.mParent != block) || used.ComesBefore(tailCall))
				inst.MoveBefore(tailCall);
		}
	}

	/// Makes the graph of a block and its instructions. The nodes of arguments may be there already.
	void SelectBasicBlock(BasicBlock block)
	{
		mDAG.mNewNodesMustHaveLegalTypes = false;
		// Nothing after a tail call gets code.
		for (var inst = block.FirstNonPHI; (inst != null) && !mSDB.mHasTailCall; inst = inst.mNext)
		{
			if (!mElidedArgCopyInstrs.Contains(inst))
				mSDB.Visit(inst);
		}
		mDAG.SetRoot(mSDB.GetControlRoot());
		mSDB.Clear();
		CodeGenAndEmitDAG();
	}

	/// Emits what the builder has made besides the block itself, at the end of another block.
	void EmitPart()
	{
		mDAG.SetRoot(mSDB.GetRoot());
		mSDB.Clear();
		CodeGenAndEmitDAG();
	}

	void SetInsertPoint(MachineBasicBlock block)
	{
		mFuncInfo.mBlock = block;
		mFuncInfo.mInsertPoint = null;
	}

	/// Remembers what is known about the registers that other blocks use.
	void ComputeLiveOutVRegInfo()
	{
		let added = scope HashSet<SDNode>();
		let work = scope List<SDNode>();
		work.Add(mDAG.Root.mNode);
		added.Add(mDAG.Root.mNode);
		while (!work.IsEmpty)
		{
			let node = work.PopBack();
			for (int i < node.NumOperands)
			{
				if ((node[i].Type == MVT.Other) && added.Add(node[i].mNode))
					work.Add(node[i].mNode);
			}
			if (node.mOpcode != ISD.CopyToReg)
				continue;
			let register = ((RegisterSDNode)node[1].mNode).mRegister;
			let source = node[2];
			if (!register.IsVirtual || !source.Type.IsInteger)
				continue;
			let signBits = mDAG.ComputeNumSignBits(source);
			mFuncInfo.AddLiveOutRegInfo(register, signBits, mDAG.ComputeKnownBits(source));
		}
	}

	/// Gets every graph as the builder left it, with the block that it is for. If it returns true, no instructions are selected.
	public delegate bool(SelectionDAG dag, MachineBasicBlock block) mInspector;

	/// Goes from the graph of a block to machine instructions.
	void CodeGenAndEmitDAG()
	{
		if ((mInspector != null) && mInspector(mDAG, mFuncInfo.mBlock))
		{
			if (mOptLevel != .None)
				ComputeLiveOutVRegInfo();
			mDAG.Clear();
			return;
		}
		mDAG.mNewNodesMustHaveLegalTypes = false;
		mDAG.Combine(.BeforeLegalizeTypes, mSDB.mAA, mOptLevel);
		let changed = mDAG.LegalizeTypes();
		// Only allow creation of legal node types.
		mDAG.mNewNodesMustHaveLegalTypes = true;
		if (changed)
			mDAG.Combine(.AfterLegalizeTypes, mSDB.mAA, mOptLevel);
		if (mDAG.LegalizeVectors())
		{
			mDAG.LegalizeTypes();
			mDAG.Combine(.AfterLegalizeVectorOps, mSDB.mAA, mOptLevel);
		}
		mDAG.Legalize();
		mDAG.Combine(.AfterLegalizeDAG, mSDB.mAA, mOptLevel);
		if (mOptLevel != .None)
			ComputeLiveOutVRegInfo();
		DoInstructionSelection();
		let scheduler = scope ScheduleDAGRRList(mMF);
		scheduler.Run(mDAG, mFuncInfo.mBlock);
		// Pseudo instructions that need more blocks are expanded in a later pass, so the block stays the same.
		scheduler.EmitSchedule(mFuncInfo.mInsertPoint);
		mDAG.Clear();
	}

	/// The label and the copies of registers at the start of a landing pad.
	void PrepareEHLandingPad(LandingPadInst inst)
	{
		let block = mFuncInfo.mBlock;
		let pad = mMF.GetLandingPad(block);
		pad.mLabel = mMF.mContext.CreateTempSymbol();
		// Number 0 is for cleanups. Without any other clause, they need no number.
		if (inst.mCleanup && (inst.NumOperands != 0))
			pad.mTypeIDs.Add(0);
		// The actions form a chain that starts at the last clause.
		for (int i = inst.NumOperands - 1; i >= 0; i--)
		{
			let clause = (Constant)inst.GetOperand(i);
			if (!clause.mType.IsArray)
			{
				pad.mTypeIDs.Add(mMF.GetTypeID(clause.StripPointerCasts() as GlobalValue));
				continue;
			}
			let filter = scope List<int>();
			for (int j < (int)clause.mType.NumElements)
				filter.Add(mMF.GetTypeID(clause.GetElement(j).StripPointerCasts() as GlobalValue));
			pad.mTypeIDs.Add(mMF.GetFilterID(filter));
		}
		mMF.Build(block, mFuncInfo.mInsertPoint, TargetOpcode.EH_LABEL).Add(.Symbol(pad.mLabel));

		let personality = mMF.mSource.Personality;
		let regClass = mTLI.GetRegClassFor(mTLI.GetPointerTy(mDAG.mDataLayout));
		let pointer = mTLI.GetExceptionPointerRegister(personality);
		if (pointer.IsValid)
			mFuncInfo.mExceptionPointer = block.AddLiveInCopy(pointer.Physical, regClass);
		let selector = mTLI.GetExceptionSelectorRegister(personality);
		if (selector.IsValid)
			mFuncInfo.mExceptionSelector = block.AddLiveInCopy(selector.Physical, regClass);
	}

	bool IsForSize(BasicBlock block) => (mProfile != null) ? mProfile.ShouldOptimizeForSize(block, mFrequencies) : block.mFunc.HasOptSize;

	void SelectAllBasicBlocks()
	{
		let func = mMF.mSource;
		SetInsertPoint(mFuncInfo.GetBlock(func.mFirst));
		SetOptForSize(IsForSize(func.mFirst));
		// These nodes stay for the graph of the entry block.
		LowerArguments();

		let order = scope List<BasicBlock>(), predecessors = scope List<BasicBlock>();
		GraphUtils.GetReversePostOrder(func.mFirst, order);
		for (let block in order)
		{
			if (mOptLevel != .None)
			{
				// Without all predecessors, nothing is known about what comes in.
				bool isEachVisited = true;
				predecessors.Clear();
				block.GetPredecessors(predecessors);
				for (let predecessor in predecessors)
				{
					if (!mFuncInfo.mVisitedBlocks.Contains(predecessor))
					{
						isEachVisited = false;
						break;
					}
				}
				for (let phi in block.Phis)
				{
					if (isEachVisited)
						mFuncInfo.ComputePHILiveOutRegInfo(phi);
					else
						mFuncInfo.InvalidatePHILiveOutRegInfo(phi);
				}
				mFuncInfo.mVisitedBlocks.Add(block);
			}
			PreserveFakeUses(block);
			SetInsertPoint(mFuncInfo.GetBlock(block));
			SetOptForSize(IsForSize(block));
			mFuncInfo.mExceptionPointer = default;
			mFuncInfo.mExceptionSelector = default;
			if (block.IsEHPad)
				PrepareEHLandingPad((LandingPadInst)block.FirstNonPHI);
			if ((mStackProtector != null) && mStackProtector.ShouldEmitSDCheck(block))
				mStackCheck.Initialize(block, mFuncInfo.mBlock);
			SelectBasicBlock(block);
			FinishBasicBlock();
			mFuncInfo.mPHINodesToUpdate.Clear();
			mElidedArgCopyInstrs.Clear();
		}
		mStackProtector?.CopyToFrame(mMF.mFrame);
	}

	static void AddIncoming(MachineInstr phi, Register register, MachineBasicBlock block)
	{
		phi.Use(register).Block(block);
	}

	/// Emits the blocks that the builder left for later, and gives PHI nodes of successors their operands.
	void FinishBasicBlock()
	{
		let updates = mFuncInfo.mPHINodesToUpdate;
		for (let (phi, register) in updates)
		{
			if (mFuncInfo.mBlock.IsSuccessor(phi.mParent))
				AddIncoming(phi, register, mFuncInfo.mBlock);
		}
		EmitStackCheck();

		for (let test in mSDB.mSwitch.mBitTests)
		{
			// The builder does this if the header fits into the block of the switch.
			if (!test.mIsEmitted)
			{
				SetInsertPoint(test.mParent);
				mSDB.VisitBitTestHeader(test, test.mParent);
				EmitPart();
			}
			var unhandled = test.mProbability;
			let count = test.mCases.Count;
			for (int i < count)
			{
				let bits = test.mCases[i];
				unhandled = unhandled - bits.mProbability;
				SetInsertPoint(bits.mBlock);
				// If all values have a case, the last test is not needed: the one before goes to its target.
				let skipsLast = (test.mIsContiguousRange || test.mIsFallthroughUnreachable) && (i + 2 == count);
				let next = skipsLast ? test.mCases[i + 1].mTarget : ((i + 1 == count) ? test.mDefault : test.mCases[i + 1].mBlock);
				mSDB.VisitBitTestCase(test, next, unhandled, test.mRegister, bits, bits.mBlock);
				EmitPart();
				if (skipsLast)
				{
					test.mCases.PopBack();
					break;
				}
			}
			for (let (phi, register) in updates)
			{
				let block = phi.mParent;
				// The default block has the header, and the last test if not all values have a case, as predecessors.
				if (block == test.mDefault)
				{
					AddIncoming(phi, register, test.mParent);
					if (!test.mIsContiguousRange)
						AddIncoming(phi, register, test.mCases.Back.mBlock);
				}
				for (let bits in test.mCases)
				{
					if (bits.mBlock.IsSuccessor(block))
						AddIncoming(phi, register, bits.mBlock);
				}
			}
		}
		ClearAndDeleteItems!(mSDB.mSwitch.mBitTests);

		for (let table in mSDB.mSwitch.mJumpTables)
		{
			if (!table.mIsEmitted)
			{
				SetInsertPoint(table.mHeaderBlock);
				mSDB.VisitJumpTableHeader(table, table.mHeaderBlock);
				EmitPart();
			}
			SetInsertPoint(table.mBlock);
			mSDB.VisitJumpTable(table);
			EmitPart();
			for (let (phi, register) in updates)
			{
				let block = phi.mParent;
				if (block == table.mDefault)
					AddIncoming(phi, register, table.mHeaderBlock);
				if (mFuncInfo.mBlock.IsSuccessor(block))
					AddIncoming(phi, register, mFuncInfo.mBlock);
			}
		}
		ClearAndDeleteItems!(mSDB.mSwitch.mJumpTables);

		for (int i < mSDB.mSwitch.mCases.Count)
		{
			let test = mSDB.mSwitch.mCases[i];
			SetInsertPoint(test.mBlock);
			mSDB.VisitSwitchCase(test, test.mBlock);
			EmitPart();
			// The block may have been split, and a branch may have been folded.
			let block = mFuncInfo.mBlock;
			for (int j < ((test.mTrueBlock == test.mFalseBlock) ? 1 : 2))
			{
				let successor = (j == 0) ? test.mTrueBlock : test.mFalseBlock;
				mFuncInfo.mBlock = successor;
				if (!block.IsSuccessor(successor))
					continue;
				for (let (phi, register) in updates)
				{
					if (phi.mParent == successor)
						AddIncoming(phi, register, block);
				}
			}
		}
		mSDB.mSwitch.mCases.Clear();
	}
}
