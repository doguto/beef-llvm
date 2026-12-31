// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86CmovConversion.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;

namespace BeefLLVM.Target;

/// Turns conditional moves into branches: those that load, and those in innermost loops whose condition is ready late while their values are ready early.
class X86CmovConversion
{
	/// The cycles that a loop has to gain in each iteration.
	const int32 cGainThreshold = 4;

	struct Depth
	{
		public int32 mCycles;
		/// With the conditional moves as branches.
		public int32 mOptCycles;
	}

	readonly MachineFunction mFunc;
	readonly MachineRegisterInfo mRegInfo;
	readonly TargetInstrInfo mInstrInfo;
	readonly MachineLoopInfo mLoops;
	readonly TargetSchedModel mSchedModel ~ delete _;

	this(MachineFunction func, MachineLoopInfo loops)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mInstrInfo = func.mInstrInfo;
		mLoops = loops;
		mSchedModel = new .(func.mSubtarget);
	}

	static int GetCondition(MachineInstr inst)
	{
		switch (inst.Opcode)
		{
		case X86.CMOV16rm, X86.CMOV16rr, X86.CMOV32rm, X86.CMOV32rr, X86.CMOV64rm, X86.CMOV64rr, X86.CMOV16rm_ND, X86.CMOV16rr_ND, X86.CMOV32rm_ND, X86.CMOV32rr_ND,
			X86.CMOV64rm_ND, X86.CMOV64rr_ND:
			return X86InstrInfo.GetCondition(inst);
		default: return X86.COND_INVALID;
		}
	}

	bool IsWidened(Register register)
	{
		for (let use in mRegInfo.UseInstructions(register))
		{
			if (use.Opcode == TargetOpcode.SUBREG_TO_REG)
				return true;
		}
		return false;
	}

	/// Finds conditional moves in a row that have the same or the opposite condition.
	void Collect(List<MachineBasicBlock> blocks, List<List<MachineInstr>> groups, bool includesLoads)
	{
		for (let block in blocks)
		{
			var group = new List<MachineInstr>();
			int first = X86.COND_INVALID;
			int memory = X86.COND_INVALID;
			bool hasOther = false;
			bool skips = false;
			void Finish(ref List<MachineInstr> current, bool isLeftOut)
			{
				if (isLeftOut || current.IsEmpty)
					current.Clear();
				else
				{
					groups.Add(current);
					current = new .();
				}
			}
			for (let inst in block.Instructions)
			{
				if (inst.IsDebugInstr)
					continue;
				let condition = GetCondition(inst);
				if ((condition != X86.COND_INVALID) && !inst.HasFlag(.Unpredictable) && (includesLoads || !inst.MayLoad))
				{
					if (group.IsEmpty)
					{
						first = condition;
						memory = X86.COND_INVALID;
						hasOther = false;
						skips = false;
					}
					group.Add(inst);
					skips |= hasOther || ((condition != first) && (condition != X86InstrInfo.GetOppositeCondition(first)));
					// The loads all go to the same side.
					if (inst.MayLoad)
					{
						if (memory == X86.COND_INVALID)
							memory = condition;
						else
							skips |= condition != memory;
					}
					// A phi does not clear the upper half of the register.
					skips |= IsWidened(inst[0].Reg);
					continue;
				}
				if (group.IsEmpty)
					continue;
				hasOther = true;
				if (inst.DefinesRegister(X86.EFLAGS, null))
					Finish(ref group, skips);
			}
			Finish(ref group, skips);
			delete group;
		}
	}

	/// How late the result of a branch is, if one side is taken three times of four.
	static int32 GetOptDepth(int32 a, int32 b) => (.)Math.Max((a * 3 + b + 3) / 4, (b * 3 + a + 3) / 4);

	/// Removes the groups that are not worth it.
	void KeepProfitable(List<MachineBasicBlock> blocks, List<List<MachineInstr>> groups)
	{
		// Two iterations tell how much of the critical path goes from one to the next.
		Depth[2] loopDepths = default;
		let depths = scope Dictionary<MachineInstr, Depth>();
		let physicalDefs = scope Dictionary<Register, MachineInstr>();
		let virtualDefs = scope Dictionary<Register, MachineInstr>();
		let operandDefs = scope Dictionary<MachineOperand*, MachineInstr>();
		let moves = scope HashSet<MachineInstr>();
		for (let group in groups)
		{
			for (let inst in group)
				moves.Add(inst);
		}
		Depth GetDepth(MachineInstr inst, int operand) =>
			operandDefs.TryGetValue(&inst[operand], let def) ? depths.GetValueOrDefault(def) : default;

		for (int i < 2)
		{
			for (let block in blocks)
			{
				physicalDefs.Clear();
				for (let inst in block.Instructions)
				{
					if (inst.IsDebugInstr)
						continue;
					var depth = Depth();
					let isMove = moves.Contains(inst);
					for (let operand in ref inst.mOperands)
					{
						if (!operand.IsReg || !operand.IsUse)
							continue;
						if (!(operand.Reg.IsVirtual ? virtualDefs : physicalDefs).TryGetValue(operand.Reg, let def))
							continue;
						operandDefs[&operand] = def;
						let found = depths.GetValueOrDefault(def);
						depth.mCycles = Math.Max(depth.mCycles, found.mCycles);
						if (!isMove)
							depth.mOptCycles = Math.Max(depth.mOptCycles, found.mOptCycles);
					}
					if (isMove)
						depth.mOptCycles = GetOptDepth(GetDepth(inst, 1).mOptCycles, GetDepth(inst, 2).mOptCycles);
					for (let operand in ref inst.mOperands)
					{
						if (operand.IsReg && operand.IsDef)
							(operand.Reg.IsVirtual ? virtualDefs : physicalDefs)[operand.Reg] = inst;
					}
					let latency = mSchedModel.GetLatency(inst);
					depth.mCycles += latency;
					depth.mOptCycles += latency;
					depths[inst] = depth;
					loopDepths[i].mCycles = Math.Max(loopDepths[i].mCycles, depth.mCycles);
					loopDepths[i].mOptCycles = Math.Max(loopDepths[i].mOptCycles, depth.mOptCycles);
				}
			}
		}

		let gain = loopDepths[0].mCycles - loopDepths[0].mOptCycles;
		let laterGain = loopDepths[1].mCycles - loopDepths[1].mOptCycles;
		bool isWorth = false;
		if (laterGain >= cGainThreshold)
		{
			// The gain should be an eighth of the critical path, and half of its growth.
			if (laterGain == gain)
				isWorth = gain * 8 >= loopDepths[0].mCycles;
			else if (laterGain > gain)
				isWorth = ((laterGain - gain) * 2 >= loopDepths[1].mCycles - loopDepths[0].mCycles) && (laterGain * 8 >= loopDepths[1].mCycles);
		}
		let penalty = mSchedModel.mModel.mMispredictPenalty;
		bool IsGroupWorth(List<MachineInstr> group)
		{
			for (let inst in group)
			{
				// The load of an address is not worth a wrong prediction, as it delays less than that.
				let uses = mRegInfo.UseInstructions(inst[0].Reg);
				if (uses.IsSingle && ((uses.First.Opcode == X86.MOV64rm) || (uses.First.Opcode == X86.MOV32rm)))
					return false;
				let conditionCost = GetDepth(inst, 4).mCycles;
				let valueCost = GetOptDepth(GetDepth(inst, 1).mCycles, GetDepth(inst, 2).mCycles);
				if ((valueCost > conditionCost) || ((conditionCost - valueCost) * 4 < penalty))
					return false;
			}
			return true;
		}
		for (int i = groups.Count - 1; i >= 0; i--)
		{
			if (isWorth && IsGroupWorth(groups[i]))
				continue;
			delete groups[i];
			groups.RemoveAt(i);
		}
	}

	static bool AreFlagsLiveAfter(MachineInstr last)
	{
		if (last.KillsRegister(X86.EFLAGS, null))
			return false;
		for (var inst = last.NextBundle; inst != null; inst = inst.NextBundle)
		{
			if (inst.ReadsRegister(X86.EFLAGS, null))
				return true;
			if (inst.DefinesRegister(X86.EFLAGS, null))
				return false;
		}
		for (let successor in last.mParent.mSuccessors)
		{
			if (successor.IsLiveIn(X86.EFLAGS))
				return true;
		}
		return false;
	}

	static Register Resolve(Dictionary<Register, Register> renames, Register register)
	{
		var result = register;
		while (renames.TryGetValue(result, let next))
			result = next;
		return result;
	}

	void Convert(List<MachineInstr> group)
	{
		var first = group.Front;
		let last = group.Back;
		let block = first.mParent;
		// Debug instructions between the moves go behind them.
		let debugInsts = scope List<MachineInstr>();
		for (let inst in MachineBasicBlock.Range(first, last))
		{
			if (inst.IsDebugInstr)
				debugInsts.Add(inst);
		}
		for (let inst in debugInsts)
			block.Splice(last.NextBundle, block, inst, inst.NextBundle);

		let debugLoc = first.mDebugLoc;
		// The branch goes over the block where all loads are.
		var condition = GetCondition(first);
		var opposite = X86InstrInfo.GetOppositeCondition(condition);
		for (let inst in group)
		{
			if (inst.MayLoad && (GetCondition(inst) == condition))
			{
				Swap!(condition, opposite);
				break;
			}
		}
		let falseBlock = mFunc.CreateBlock(block.mSource);
		let sink = mFunc.CreateBlock(block.mSource);
		let next = block.mNext;
		mFunc.InsertBlock(falseBlock, next);
		mFunc.InsertBlock(sink, next);
		if (AreFlagsLiveAfter(last))
		{
			falseBlock.AddLiveIn(X86.EFLAGS);
			sink.AddLiveIn(X86.EFLAGS);
		}
		sink.Splice(null, block, last.NextBundle, null);
		sink.TransferSuccessorsAndUpdatePHIs(block);
		block.AddSuccessor(falseBlock);
		block.AddSuccessor(sink);
		mFunc.Build(block, null, X86.JCC_1, debugLoc).Block(sink).Imm(condition);
		let jump = block.mLast;
		falseBlock.AddSuccessor(sink);

		// Loads move into the block. They must not use results of the moves, which exist only behind it.
		let renames = scope Dictionary<Register, Register>();
		for (let inst in group)
		{
			let dest = inst[0].Reg;
			if (!inst.MayLoad)
			{
				renames[dest] = Resolve(renames, inst[(GetCondition(inst) == condition) ? 1 : 2].Reg);
				continue;
			}
			let loaded = mRegInfo.CreateVirtual(mRegInfo.GetClass(dest));
			let added = scope List<MachineInstr>();
			if (!mInstrInfo.UnfoldMemoryOperand(mFunc, inst, loaded, true, false, added))
				Runtime.FatalError("Should never fail to unfold a loading cmov!");
			let move = added.PopBack();
			block.Insert(move, inst);
			move.mDebugInstrNum = inst.mDebugInstrNum;
			for (let load in added)
			{
				falseBlock.Insert(load);
				for (var operand in ref load.mOperands)
				{
					if (operand.IsReg && operand.IsUse && renames.TryGetValue(operand.Reg, let renamed))
					{
						operand.Reg = renamed;
						operand.IsKill = false;
					}
				}
			}
			if (inst == first)
				first = move;
			block.Erase(inst);
			renames[move[0].Reg] = loaded;
		}

		// Phis read their values at the same time, so they must not use each other's results.
		let values = scope Dictionary<Register, (Register mFalse, Register mTrue)>();
		let place = sink.mFirst;
		for (let inst in MachineBasicBlock.Range(first, jump))
		{
			let dest = inst[0].Reg;
			var falseValue = inst[1].Reg;
			var trueValue = inst[2].Reg;
			if (GetCondition(inst) == opposite)
				Swap!(falseValue, trueValue);
			if (values.TryGetValue(falseValue, let falsePair))
				falseValue = falsePair.mFalse;
			if (values.TryGetValue(trueValue, let truePair))
				trueValue = truePair.mTrue;
			let phi = mFunc.Build(sink, place, TargetOpcode.PHI, debugLoc).Def(dest).Reg(falseValue).Block(falseBlock).Reg(trueValue).Block(block);
			phi.mDebugInstrNum = inst.mDebugInstrNum;
			values[dest] = (falseValue, trueValue);
		}
		mFunc.mProperties &= ~MachineFunctionProperties.NoPHIs;
		block.Erase(first, jump);

		let loop = mLoops.GetLoop(block);
		if (loop != null)
		{
			mLoops.AddBlock(falseBlock, loop);
			mLoops.AddBlock(sink, loop);
		}
	}

	void Run()
	{
		let groups = scope List<List<MachineInstr>>();
		defer
		{
			ClearAndDeleteItems!(groups);
		}
		let blocks = scope List<MachineBasicBlock>();
		for (let block in mFunc.Blocks)
			blocks.Add(block);
		Collect(blocks, groups, true);
		for (let group in groups)
		{
			for (let inst in group)
			{
				if (!inst.MayLoad && !CodeGenTuning.sConvertAllCMOV)
					continue;
				Convert(group);
				break;
			}
		}

		if (CodeGenTuning.sConvertAllCMOV)
			return;

		let loops = scope List<MachineLoop>();
		for (let loop in mLoops.mTopLevel)
			loops.Add(loop);
		for (int i = 0; i < loops.Count; i++)
		{
			for (let inner in loops[i].mSubLoops)
				loops.Add((.)inner);
			if (!loops[i].mSubLoops.IsEmpty)
				continue;
			ClearAndDeleteItems!(groups);
			Collect(loops[i].mBlocks, groups, false);
			if (groups.IsEmpty)
				continue;
			KeepProfitable(loops[i].mBlocks, groups);
			for (let group in groups)
				Convert(group);
		}
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!func.SkipsOptimizations && CodeGenTuning.sConvertCMOV)
			scope X86CmovConversion(func, manager.Loops).Run();
	}
}
