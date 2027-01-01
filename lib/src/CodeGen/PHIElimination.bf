// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/PHIElimination.cpp and llvm/lib/CodeGen/PHIEliminationUtils.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// Replaces PHI instructions by copies in the predecessors and one at the start of the block. This ends SSA form.
class PHIElimination
{
	MachineFunction mFunc;
	MachineRegisterInfo mRegInfo;
	MachinePassManager mManager;
	LiveVariables mLiveVariables;
	/// How often PHI instructions read a register from a block, by the number of the block and the register.
	Dictionary<uint64, int32> mUseCount = new .() ~ delete _;
	/// Definitions of undefined values that may not be used any more, in the order in which they were found.
	SetVector<MachineInstr> mImplicitDefs = new .() ~ delete _;
	/// The register that lowered PHI instructions got, to use it again for identical ones.
	Dictionary<MachineInstrExpression, Register> mLowered = new .() ~ delete _;

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (manager.HasLiveIntervals)
		{
			manager.mError.Append("phi-node-elimination with live intervals is not supported yet");
			return;
		}
		scope Self() { mFunc = func, mRegInfo = func.mRegInfo, mManager = manager, mLiveVariables = manager.mLiveVariables }.Run();
	}

	void Run()
	{
		if (mLiveVariables != null)
			SplitEdges();
		mFunc.SetProperty(.IsSSA, false);
		if (mLiveVariables != null)
		{
			for (let block in mFunc.Blocks)
			{
				for (let phi in block.PHIs)
				{
					for (int i = 1; i < phi.NumOperands; i += 2)
					{
						if (!phi[i].IsUndef)
							mUseCount[Key(phi[i + 1].Block, phi[i].Reg)] = GetUseCount(phi[i + 1].Block, phi[i].Reg) + 1;
					}
				}
			}
		}
		for (let block in mFunc.Blocks)
			EliminatePHIs(block);
		for (let def in mImplicitDefs)
		{
			if (mRegInfo.HasNoUsesNoDebug(def[0].Reg))
				def.Erase();
		}
		for (let lowered in mLowered.Keys)
			delete lowered.mInst;
		mFunc.SetProperty(.NoPHIs);
	}

	static uint64 Key(MachineBasicBlock block, Register register) => ((uint64)block.mNumber << 32) | register.mID;
	int32 GetUseCount(MachineBasicBlock block, Register register) => mUseCount.TryGetValue(Key(block, register), let count) ? count : 0;

	/// Splits critical edges where that saves copies.
	void SplitEdges()
	{
		let count = mFunc.NumBlockIDs;
		let liveIns = new SparseBitVector[count];
		defer { DeleteContainerAndItems!(liveIns); }
		for (int i < count)
			liveIns[i] = new .();
		for (int i < mRegInfo.NumVirtual)
		{
			let register = Register.Virtual(i);
			let def = mRegInfo.GetVirtualDef(register);
			if (def == null)
				continue;
			let info = mLiveVariables[register];
			for (let number in info.mAliveBlocks)
				liveIns[number].Add(i);
			// The register comes into each block in which it ends, unless that is the one of the definition.
			if ((info.mKills.Count > 1) || (!info.mKills.IsEmpty && (info.mKills[0].mParent != def.mParent)))
			{
				for (let inst in info.mKills)
					liveIns[inst.mParent.mNumber].Add(i);
			}
		}
		let loops = mManager.mLoops;
		for (let block in mFunc.Blocks)
		{
			if (block.IsEmpty || !block.mFirst.IsPHI || block.mIsEHPad)
				continue;
			let loop = loops?.GetLoop(block);
			let isHeader = (loop != null) && (loop.Header == block);
			for (let phi in block.PHIs)
			{
				for (int i = 1; i < phi.NumOperands; i += 2)
				{
					let register = phi[i].Reg;
					let pred = phi[i + 1].Block;
					// Not a critical edge. The edge around a loop does not get a block, which would be one more jump for each iteration.
					if ((pred.mSuccessors.Count == 1) || (pred == block))
						continue;
					let predLoop = loops?.GetLoop(pred);
					if (isHeader && (predLoop == loop))
						continue;
					// The copy can end the register unless it is live after it.
					let isLiveOut = mLiveVariables.IsLiveOut(register, pred);
					if (!isLiveOut && !CodeGenTuning.sSplitsLiveOutPHIEdges)
						continue;
					// If the register comes into this block, it and the destination interfere anyway. A copy may still move out of a loop.
					var splits = isLiveOut && !mLiveVariables.IsLiveIn(register, block);
					if (!splits && (loop != predLoop))
						splits = (predLoop != null) && !predLoop.Contains(loop);
					if (splits)
						pred.SplitCriticalEdge(block, mManager, liveIns);
				}
			}
		}
	}

	void EliminatePHIs(MachineBasicBlock block)
	{
		if (block.IsEmpty || !block.mFirst.IsPHI)
			return;
		let lastPHI = block.GetPrevious(block.SkipPHIsAndLabels(block.mFirst));
		// If all predecessors have other successors, copies may be shared, as no edge could be split.
		bool isCritical = block.mPredecessors.Count >= 2;
		for (let pred in block.mPredecessors)
		{
			if (pred.mSuccessors.Count < 2)
			{
				isCritical = false;
				break;
			}
		}
		while ((block.mFirst != null) && block.mFirst.IsPHI)
			LowerPHI(block, lastPHI, isCritical);
	}

	bool IsImplicitlyDefined(Register register)
	{
		for (let def in mRegInfo.DefInstructions(register))
		{
			if (!def.IsImplicitDef)
				return false;
		}
		return true;
	}

	bool IsUndefined(MachineInstr phi)
	{
		for (int i = 1; i < phi.NumOperands; i += 2)
		{
			if (!IsImplicitlyDefined(phi[i].Reg) && !phi[i].IsUndef)
				return false;
		}
		return true;
	}

	/// The place in a block to copy a value for its successor.
	public static MachineInstr FindCopyPlace(MachineBasicBlock block, MachineBasicBlock successor, Register source)
	{
		bool jumpsFromAsm = false;
		if (successor.mIsInlineAsmBrIndirectTarget)
		{
			for (var inst = block.mLast; (inst != null) && !jumpsFromAsm; inst = inst.mPrev)
				jumpsFromAsm = inst.Opcode == TargetOpcode.INLINEASM_BR;
		}
		if (block.IsEmpty || (!successor.mIsEHPad && !jumpsFromAsm))
			return block.FirstTerminator;
		// The copy must be in front of what may jump, but after the definition.
		var place = block.mFirst;
		for (var inst = block.LastBundle; inst != null; inst = inst.PrevBundle)
		{
			if (inst.DefinesRegister(source, null))
			{
				place = inst.NextBundle;
				break;
			}
			if ((successor.mIsEHPad && inst.IsCall) || (inst.Opcode == TargetOpcode.INLINEASM_BR))
			{
				place = inst;
				break;
			}
		}
		return block.SkipPHIsAndLabels(place);
	}

	void LowerPHI(MachineBasicBlock block, MachineInstr lastPHI, bool isCritical)
	{
		// In front of the copies for PHI instructions before this one.
		let after = lastPHI.NextBundle;
		let phi = block.mFirst;
		block.Remove(phi);
		let dest = phi[0].Reg;
		let isDead = phi[0].IsDead;
		// The predecessors copy into a register, and this block copies from it to the destination. The coalescer removes most of that.
		Register incoming = .None;
		bool isReused = false, eliminatesNow = true;
		MachineInstr copy;
		if (IsUndefined(phi))
			copy = mFunc.Build(block, after, TargetOpcode.IMPLICIT_DEF, phi.mDebugLoc).Def(dest);
		else
		{
			if (isCritical && mLowered.TryGetValue(.(phi), let lowered))
			{
				incoming = lowered;
				isReused = true;
			}
			else
			{
				incoming = mRegInfo.CreateVirtual(mRegInfo.GetClass(dest));
				if (isCritical)
				{
					eliminatesNow = false;
					mLowered[.(phi)] = incoming;
				}
			}
			copy = mFunc.Build(block, after, TargetOpcode.COPY, phi.mDebugLoc).Def(dest).Use(incoming);
		}
		if (phi.mDebugInstrNum != 0)
			// Debug values refer to the value of the PHI. Store where it is.
			mFunc.mDebugPHIPositions.Add(phi.mDebugInstrNum, .() { mBlock = block, mRegister = incoming });

		if (mLiveVariables != null)
		{
			if (incoming.IsValid)
			{
				// The register ends at the last of the copies from it.
				var old = isReused ? mLiveVariables[incoming].FindKill(block) : null;
				if (old != null)
				{
					for (var inst = block.SkipPHIsAndLabels(block.mFirst); (inst != null) && (inst != copy); inst = inst.NextBundle)
					{
						if (inst == old)
						{
							mLiveVariables.RemoveKilled(incoming, old);
							old = null;
							break;
						}
					}
				}
				if (old == null)
					mLiveVariables.AddKilled(incoming, copy);
			}
			mLiveVariables.RemoveAllKilled(phi);
			if (isDead)
			{
				mLiveVariables.AddDead(dest, copy);
				mLiveVariables.RemoveDead(dest, phi);
			}
			for (int i = 1; i < phi.NumOperands; i += 2)
			{
				if (!phi[i].IsUndef)
					mUseCount[Key(phi[i + 1].Block, phi[i].Reg)]--;
			}
		}

		let done = scope HashSet<MachineBasicBlock>();
		for (int i = phi.NumOperands - 2; i > 0; i -= 2)
		{
			let source = phi[i].Reg;
			let isUndef = phi[i].IsUndef || IsImplicitlyDefined(source);
			let pred = phi[i + 1].Block;
			if (!done.Add(pred))
				continue;
			let place = FindCopyPlace(pred, block, source);
			MachineInstr sourceCopy = null;
			if (!isReused && incoming.IsValid)
			{
				if (isUndef)
				{
					sourceCopy = mFunc.Build(pred, place, TargetOpcode.IMPLICIT_DEF, phi.mDebugLoc).Def(incoming);
					let def = mRegInfo.GetVirtualDef(source);
					if ((def != null) && def.IsImplicitDef)
						mImplicitDefs.Add(def);
				}
				else
					sourceCopy = mFunc.Build(pred, place, TargetOpcode.COPY).Def(incoming).Use(source, phi[i].SubReg);
			}
			if ((mLiveVariables == null) || isUndef || (GetUseCount(pred, source) != 0) || mLiveVariables.IsLiveOut(source, pred))
				continue;
			// This was the last use in the block, so the value ends at the copy, or at a terminator that reads it.
			MachineInstr kill = null;
			for (var inst = place; inst != null; inst = inst.NextBundle)
			{
				if (inst.ReadsRegister(source, null))
					kill = inst;
			}
			if (kill == null)
			{
				kill = sourceCopy;
				if (kill == null)
				{
					// Another copy of the value, or its last use before.
					kill = pred.GetPrevious(place);
					while (kill.IsDebugInstr || !kill.ReadsRegister(source, null))
						kill = kill.PrevBundle;
				}
			}
			mLiveVariables.AddKilled(source, kill);
			mLiveVariables[source].mAliveBlocks.Remove(pred.mNumber);
		}
		if (eliminatesNow)
			delete phi;
	}
}
