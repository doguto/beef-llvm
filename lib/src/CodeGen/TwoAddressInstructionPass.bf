// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/TwoAddressInstructionPass.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Puts operands that must be in the same register into one: A = B op C becomes A = B, A op= C. Commutes, moves or converts instructions
/// where that saves the copy. Also turns REG_SEQUENCE and INSERT_SUBREG into copies.
class TwoAddressInstructionPass
{
	/// How many copies to look through.
	const int cMaxDataFlowEdge = 3;
	/// How many instructions to look at before one is moved.
	const int cMaxVisited = 10;

	MachineFunction mFunc;
	TargetInstrInfo mInstrInfo;
	TargetRegisterInfo mRegisterInfo;
	MachineRegisterInfo mRegInfo;
	LiveVariables mLiveVariables;
	bool mOptimizes;
	MachineBasicBlock mBlock;

	/// How far instructions of the block that have been seen are from its start.
	Dictionary<MachineInstr, int> mDistance = new .() ~ delete _;
	/// Upstream uses the memory of a deleted instruction for the next new one, which then has the distance of the old one.
	/// These are the distances of deleted instructions, or -1.
	List<int> mFreedDistances = new .() ~ delete _;
	/// Copies that have been looked at.
	HashSet<MachineInstr> mProcessed = new .() ~ delete _;
	/// From virtual registers to where their value came from, which in the end is a physical register.
	Dictionary<Register, Register> mSources = new .() ~ delete _;
	/// From virtual registers to where their value goes.
	Dictionary<Register, Register> mDests = new .() ~ delete _;
	TiedOperandMap mTied = new .() ~ delete _;

	/// Pairs of a use and the definition it is tied to, by the register that is used. Goes through them in the order of upstream's hash table.
	class TiedOperandMap
	{
		const int cMaxBuckets = 64;
		Register[cMaxBuckets] mKeys;
		List<(int mUse, int mDef)>[cMaxBuckets] mPairs ~ { for (let list in _) delete list; };
		int mBuckets = 4;
		public int mCount;

		int Find(Register key)
		{
			int bucket = (int)(key.mID &* 37) & (mBuckets - 1);
			for (int step = 1; mKeys[bucket].IsValid && (mKeys[bucket] != key); step++)
				bucket = (bucket + step) & (mBuckets - 1);
			return bucket;
		}

		void Grow()
		{
			Runtime.Assert(mBuckets == 4, "instructions with that many tied operands are not supported yet");
			mBuckets = cMaxBuckets;
			Register[4] keys = ?;
			List<(int mUse, int mDef)>[4] pairs = ?;
			for (int i < 4)
			{
				keys[i] = mKeys[i];
				pairs[i] = mPairs[i];
				mKeys[i] = .None;
				mPairs[i] = null;
			}
			for (int i < 4)
			{
				if (!keys[i].IsValid)
				{
					delete pairs[i];
					continue;
				}
				let place = Find(keys[i]);
				mKeys[place] = keys[i];
				mPairs[place] = pairs[i];
			}
		}

		public void Add(Register key, int use, int def)
		{
			var bucket = Find(key);
			if (!mKeys[bucket].IsValid)
			{
				if ((mCount + 1) * 4 >= mBuckets * 3)
				{
					Grow();
					bucket = Find(key);
				}
				mKeys[bucket] = key;
				if (mPairs[bucket] == null)
					mPairs[bucket] = new .();
				mCount++;
			}
			mPairs[bucket].Add((use, def));
		}

		public void Clear()
		{
			if (mCount == 0)
				return;
			for (int i < mBuckets)
			{
				mKeys[i] = .None;
				mPairs[i]?.Clear();
			}
			mCount = 0;
		}

		public Enumerator GetEnumerator() => .(this);

		public struct Enumerator : IEnumerator<List<(int mUse, int mDef)>>
		{
			TiedOperandMap mMap;
			int mBucket = 0;

			public this(TiedOperandMap map)
			{
				mMap = map;
			}

			public Result<List<(int mUse, int mDef)>> GetNext() mut
			{
				while (mBucket < mMap.mBuckets)
				{
					let bucket = mBucket++;
					if (mMap.mKeys[bucket].IsValid)
						return mMap.mPairs[bucket];
				}
				return .Err;
			}
		}
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (manager.HasLiveIntervals)
		{
			manager.mError.Append("twoaddressinstruction with live intervals is not supported yet");
			return;
		}
		scope Self()
			{
				mFunc = func, mInstrInfo = func.mInstrInfo, mRegisterInfo = func.mRegisterInfo, mRegInfo = func.mRegInfo, mLiveVariables = manager.mLiveVariables,
				mOptimizes = !func.SkipsOptimizations && (func.OptLevel != .None)
			}.Run();
	}

	void Run()
	{
		mFunc.SetProperty(.IsSSA, false);
		mFunc.SetProperty(.TiedOpsRewritten);
		for (let block in mFunc.Blocks)
			RunOnBlock(block);
	}

	void RunOnBlock(MachineBasicBlock block)
	{
		mBlock = block;
		int distance = 0;
		mDistance.Clear();
		mFreedDistances.Clear();
		mSources.Clear();
		mDests.Clear();
		mProcessed.Clear();
		MachineInstr next;
		for (var inst = block.mFirst; inst != null; inst = next)
		{
			next = inst.NextBundle;
			if (inst.IsDebugInstr)
				continue;
			// Goes on with the first of the copies.
			if (inst.IsRegSequence)
				inst = EliminateRegSequence(inst);
			mDistance.TryAdd(inst, ++distance);
			ProcessCopy(inst);
			if (!CollectTiedOperands(inst))
			{
				RemoveClobberedSources(inst);
				continue;
			}
			bool isDone = false;
			if (mTied.mCount == 1)
			{
				for (let pairs in mTied)
				{
					// Several uses of the same register in different definitions need copies anyway.
					if (pairs.Count != 1)
						break;
					let (use, def) = pairs[0];
					if (inst[use].Reg != inst[def].Reg)
						// The instruction was replaced or moved, and next is where to go on.
						isDone = TryTransform(ref inst, ref next, use, def, ref distance, false);
				}
			}
			if (!isDone)
			{
				// Usually, a statepoint kills what is relocated, so that no copies are needed.
				if ((inst.Opcode == TargetOpcode.STATEPOINT) && ProcessStatepoint(inst))
				{
					mTied.Clear();
					RemoveClobberedSources(inst);
					continue;
				}
				for (let pairs in mTied)
					ProcessTiedPairs(inst, pairs, ref distance);
				if (inst.IsInsertSubreg)
				{
					// %reg = INSERT_SUBREG %reg, %subreg, subidx becomes %reg:subidx = COPY %subreg
					let subIndex = (int)inst[3].Imm;
					inst.RemoveOperand(3);
					inst[0].SubReg = subIndex;
					inst[0].IsUndef = inst[1].IsUndef;
					inst.RemoveOperand(1);
					inst.mDesc = mInstrInfo.Get(TargetOpcode.COPY);
				}
			}
			mTied.Clear();
			RemoveClobberedSources(inst);
		}
	}

	/// Has definitions use the register of what they are tied to. Returns whether that was possible for all of them. Those of the others need copies.
	bool ProcessStatepoint(MachineInstr inst)
	{
		bool needsCopy = false;
		for (let pairs in mTied)
		{
			if (pairs.Count != 1)
			{
				needsCopy = true;
				continue;
			}
			let (use, def) = pairs[0];
			let source = inst[use].Reg, dest = inst[def].Reg;
			if (source == dest)
				continue;
			// CodeGenPrepare can sink pointer compare past statepoint, which breaks assumption that statepoint kills tied-use register when in SSA form. Fall
			// back to generic tied register handling. Note that the kill flag does not work here, because it is set only on first register use in instruction and
			// for statepoint tied-use register will usually be found in preceeding deopt bundle.
			if (((mLiveVariables != null) && (mLiveVariables[source].FindKill(inst.mParent) != inst)) ||
				(mRegInfo.ConstrainClass(source, mRegInfo.GetClass(dest)) == null))
			{
				needsCopy = true;
				continue;
			}
			mRegInfo.ReplaceRegister(dest, source);
			if (mLiveVariables != null)
			{
				if (inst[use].IsKill)
					mLiveVariables.RemoveKilled(source, inst);
				// The information of the one may be moved when that of the other is made.
				let destInfo = mLiveVariables[dest];
				let sourceInfo = mLiveVariables[source];
				for (let block in destInfo.mAliveBlocks)
					sourceInfo.mAliveBlocks.Add(block);
				destInfo.mAliveBlocks.Clear();
				for (let kill in destInfo.mKills)
					mLiveVariables.AddKilled(source, kill);
			}
		}
		return !needsCopy;
	}

	/// A new instruction may have the distance of a deleted one.
	void OnCreated(MachineInstr inst)
	{
		if (mFreedDistances.IsEmpty)
			return;
		let distance = mFreedDistances.PopBack();
		if (distance >= 0)
			mDistance[inst] = distance;
	}

	void Erase(MachineInstr inst, bool keepsDistance = false)
	{
		int distance = -1;
		if (mDistance.TryGetValue(inst, let known) && keepsDistance)
			distance = known;
		mFreedDistances.Add(distance);
		mDistance.Remove(inst);
		mProcessed.Remove(inst);
		inst.Erase();
	}

	/// The only definition of a register in the block.
	MachineInstr GetSingleDef(Register register)
	{
		MachineInstr result = null;
		for (let def in mRegInfo.DefInstructions(register))
		{
			if ((def.mParent != mBlock) || def.IsDebugValue)
				continue;
			if (result == null)
				result = def;
			else if (result != def)
				return null;
		}
		return result;
	}

	/// Whether from is a copy of to, through some other copies at most.
	bool IsReversedCopyChain(Register from, Register to)
	{
		var register = from;
		for (int i < cMaxDataFlowEdge)
		{
			let def = GetSingleDef(register);
			if ((def == null) || !def.IsCopy)
				return false;
			register = def[1].Reg;
			if (register == to)
				return true;
		}
		return false;
	}

	/// Whether nothing uses the register between its last definition and the instruction at a distance. lastDef gets the distance of the definition,
	/// or 0 if the register comes into the block.
	bool HasNoUseAfterLastDef(Register register, int distance, out int lastDef)
	{
		lastDef = 0;
		int lastUse = distance;
		for (let operand in mRegInfo.Operands(register))
		{
			let inst = operand.mParent;
			if ((inst.mParent != mBlock) || inst.IsDebugValue)
				continue;
			if (!mDistance.TryGetValue(inst, let place))
				continue;
			if (operand.IsUse && (place < lastUse))
				lastUse = place;
			if (operand.IsDef && (place > lastDef))
				lastDef = place;
		}
		return !((lastUse > lastDef) && (lastUse < distance));
	}

	/// Whether an instruction copies a register, maybe into a part of another.
	static bool IsCopyToReg(MachineInstr inst, out Register source, out Register dest)
	{
		source = dest = .None;
		if (!inst.IsCopy && !inst.IsInsertSubreg && !inst.IsSubregToReg)
			return false;
		dest = inst[0].Reg;
		source = inst[inst.IsCopy ? 1 : 2].Reg;
		return true;
	}

	static bool IsPlainlyKilled(MachineInstr inst, Register register) => inst.KillsRegister(register, null);
	static bool IsPlainlyKilled(MachineOperand operand) => operand.IsKill || IsPlainlyKilled(operand.mParent, operand.Reg);

	/// Whether the value of a register ends at an instruction. If it is a copy of a value that lives on, it does not count as ending, as
	/// the coalescer will join both.
	bool IsKilled(MachineInstr inst, Register register, bool allowFalsePositives)
	{
		var user = inst;
		var current = register;
		while (true)
		{
			// Physical registers are not coalesced as freely.
			if (current.IsPhysical && (allowFalsePositives || mRegInfo.HasOneUse(current)))
				return true;
			if (!IsPlainlyKilled(user, current))
				return false;
			if (current.IsPhysical || !mRegInfo.HasOneDef(current))
				return true;
			user = mRegInfo.GetVirtualDef(current);
			if (!IsCopyToReg(user, let source, ?))
				return true;
			current = source;
		}
	}

	/// Whether an instruction uses the register in an operand that is tied, and to which register.
	static bool IsTwoAddressUse(MachineInstr inst, Register register, out Register dest)
	{
		dest = .None;
		for (int i < inst.NumOperands)
		{
			if (!inst[i].IsUse || (inst[i].Reg != register))
				continue;
			let def = inst.GetTiedDef(i);
			if (def >= 0)
			{
				dest = inst[def].Reg;
				return true;
			}
		}
		return false;
	}

	/// The use at which a register ends if all uses are in the block and that one is a copy or a tied operand.
	MachineInstr FindOnlyInterestingUse(Register register, ref bool seenCopy, out Register dest)
	{
		dest = .None;
		MachineInstr user = null;
		int index = 0;
		for (let operand in mRegInfo.UsesNoDebug(register))
		{
			if (operand.IsUndef)
				continue;
			if (operand.mParent.mParent != mBlock)
				return null;
			if (IsPlainlyKilled(operand.mParent, register))
			{
				user = operand.mParent;
				index = user.IndexOf(operand);
			}
		}
		if (user == null)
			return null;
		if (IsCopyToReg(user, ?, out dest))
		{
			seenCopy = true;
			return user;
		}
		if (IsTwoAddressUse(user, register, out dest))
			return user;
		if (user.IsCommutable)
		{
			int first = TargetInstrInfo.cAnyOperand, second = index;
			if (mInstrInfo.FindCommutedOperands(user, ref first, ref second) && user[first].IsUse && IsTwoAddressUse(user, user[first].Reg, out dest))
				return user;
		}
		return null;
	}

	/// The physical register to which a chain leads, or none.
	static Register GetMapped(Register register, Dictionary<Register, Register> map)
	{
		var current = register;
		while (current.IsVirtual)
		{
			if (!map.TryGetValue(current, let next))
				return .None;
			current = next;
		}
		return current;
	}

	bool AreCompatible(Register a, Register b) => (a == b) || (a.IsValid && b.IsValid && mRegisterInfo.Overlap(a, b));

	/// Forgets values from physical registers that the instruction changes.
	void RemoveClobberedSources(MachineInstr inst)
	{
		if (inst.IsCopy)
		{
			// A copy to the register that the value already has does not change it.
			let dest = inst[0].Reg;
			if (!dest.IsPhysical || AreCompatible(dest, GetMapped(inst[1].Reg, mSources)))
				return;
		}
		if (mSources.IsEmpty)
			return;
		let removed = scope List<Register>();
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsRegMask && !(operand.IsDef && operand.Reg.IsPhysical))
				continue;
			removed.Clear();
			for (let (register, source) in mSources)
			{
				if (source.IsPhysical && (operand.IsRegMask ? operand.Clobbers(source.Physical) : mRegisterInfo.Overlap(source, operand.Reg)))
					removed.Add(register);
			}
			for (let register in removed)
				mSources.Remove(register);
		}
	}

	bool OverlapsAny(List<Register> registers, Register register)
	{
		for (let candidate in registers)
		{
			if (mRegisterInfo.Overlap(candidate, register))
				return true;
		}
		return false;
	}

	/// Whether it is better to have c tied to a in place of b.
	bool IsProfitableToCommute(Register a, Register b, Register c, MachineInstr inst, int distance)
	{
		// The value of c must end here, or else there is a copy anyway.
		if (!mOptimizes || !IsPlainlyKilled(inst, c))
			return false;
		// Prefer the operand that comes from the physical register the result goes to.
		let toA = GetMapped(a, mDests);
		if (toA.IsValid)
		{
			let fromB = GetMapped(b, mSources), fromC = GetMapped(c, mSources);
			let fitsB = fromB.IsValid && AreCompatible(fromB, toA), fitsC = fromC.IsValid && AreCompatible(fromC, toA);
			if ((!fromB.IsValid && fitsC) || (fromB.IsValid && !fitsB && (!fromC.IsValid || fitsC)))
				return true;
			if ((!fromC.IsValid && fitsB) || (fromC.IsValid && !fitsC && (!fromB.IsValid || fitsB)))
				return false;
		}
		// With a use of c between its last definition and this instruction, a copy is needed if c is tied.
		if (!HasNoUseAfterLastDef(c, distance, let lastDefC))
			return false;
		if (!HasNoUseAfterLastDef(b, distance, let lastDefB))
			return true;
		// Prefer an operand that is a copy of the result of another iteration.
		if (IsReversedCopyChain(c, a))
			return true;
		if (IsReversedCopyChain(b, a))
			return false;
		if (mInstrInfo.HasCommutePreference(inst, let commutes))
			return commutes;
		// Tie the value that was defined last.
		return (lastDefB != 0) && (lastDefC != 0) && (lastDefC > lastDefB);
	}

	bool Commute(MachineInstr inst, int def, int b, int c)
	{
		let registerC = inst[c].Reg;
		let result = mInstrInfo.Commute(inst, false, b, c);
		if (result == null)
			return false;
		Runtime.Assert(result == inst);
		// The result now comes from where c did.
		let fromC = GetMapped(registerC, mSources);
		if (fromC.IsValid)
			mSources[inst[def].Reg] = fromC;
		return true;
	}

	/// Whether a copy between two different physical registers would remain.
	bool IsProfitableToConvert(Register a, Register b)
	{
		let fromB = GetMapped(b, mSources);
		if (!fromB.IsValid)
			return false;
		let toA = GetMapped(a, mDests);
		return toA.IsValid && !AreCompatible(fromB, toA);
	}

	bool ConvertToThreeAddress(ref MachineInstr inst, ref MachineInstr next, Register a, Register b, ref int distance)
	{
		let before = inst.PrevBundle;
		let after = inst.NextBundle;
		let converted = mInstrInfo.ConvertToThreeAddress(inst, mLiveVariables);
		if (converted == null)
			return false;
		for (var added = (before != null) ? before.NextBundle : mBlock.mFirst; added != after; added = added.NextBundle)
		{
			if (added != inst)
				OnCreated(added);
			mDistance.TryAdd(added, distance++);
		}
		if (converted != inst)
		{
			if (inst.mDebugInstrNum != 0)
			{
				static int32 FindDef(MachineInstr inst)
				{
					int i = 0;
					while (!inst[i].IsReg || !inst[i].IsDef)
						i++;
					return (.)i;
				}
				mFunc.AddDebugSubstitution((inst.mDebugInstrNum, FindDef(inst)), (mFunc.GetDebugInstrNum(converted), FindDef(converted)));
			}
			Erase(inst, true);
			distance--;
		}
		inst = converted;
		next = inst.NextBundle;
		mSources.Remove(a);
		mDests.Remove(b);
		return true;
	}

	/// Follows a register through copies and tied operands to a physical register, and remembers where the values go.
	void ScanUses(Register start)
	{
		let chain = scope List<Register>();
		var register = start;
		bool seenCopy = false;
		while (true)
		{
			let user = FindOnlyInterestingUse(register, ref seenCopy, let dest);
			// After a copy, instructions with tied operands also end a later walk that reaches them.
			if ((user == null) || (seenCopy && !mProcessed.Add(user)))
				break;
			// Seen before, so this goes around a loop.
			if (mDistance.ContainsKey(user))
				break;
			chain.Add(dest);
			if (dest.IsPhysical)
				break;
			mSources[dest] = register;
			register = dest;
		}
		if (chain.IsEmpty)
			return;
		var to = chain.PopBack();
		while (!chain.IsEmpty)
		{
			let from = chain.PopBack();
			mDests.TryAdd(from, to);
			to = from;
		}
		mDests.TryAdd(start, to);
	}

	/// Remembers copies from and to physical registers.
	void ProcessCopy(MachineInstr inst)
	{
		if (mProcessed.Contains(inst))
			return;
		if (!IsCopyToReg(inst, let source, let dest))
			return;
		if (dest.IsPhysical && !source.IsPhysical)
			mDests.TryAdd(source, dest);
		else if (!dest.IsPhysical && source.IsPhysical)
		{
			mSources.TryAdd(dest, source);
			ScanUses(dest);
		}
		mProcessed.Add(inst);
	}

	static bool IsBarrierToMoves(MachineInstr inst) => inst.HasUnmodeledSideEffects || inst.IsCall || inst.IsBranch || inst.IsTerminator;

	/// If the value ends at a later instruction in the block, moves this one there, so that it can take over the register.
	bool MoveBelowKill(MachineInstr inst, ref MachineInstr next, Register register)
	{
		if ((mLiveVariables == null) || !mDistance.ContainsKey(inst))
			return false;
		let kill = mLiveVariables[register].FindKill(mBlock);
		if ((kill == null) || (kill == inst) || kill.IsCopyLike || IsBarrierToMoves(kill))
			return false;
		// That would only move the problem.
		if (IsTwoAddressUse(kill, register, ?))
			return false;
		bool sawStore = true;
		if (!inst.IsSafeToMove(ref sawStore) || (mInstrInfo.GetInstrLatency(inst) > 1))
			return false;
		let uses = scope List<Register>(), kills = scope List<Register>(), defs = scope List<Register>();
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg || !operand.Reg.IsValid)
				continue;
			if (operand.IsDef)
				defs.Add(operand.Reg);
			else
			{
				uses.Add(operand.Reg);
				if ((operand.Reg != register) && IsPlainlyKilled(operand))
					kills.Add(operand.Reg);
			}
		}
		// Copies of the results move along.
		var end = inst.NextBundle;
		while (end != null)
		{
			end = MachineBasicBlock.SkipDebugForward(end);
			if ((end == null) || !end.IsCopy || !OverlapsAny(defs, end[1].Reg))
				break;
			defs.Add(end[0].Reg);
			end = end.NextBundle;
		}
		// Nothing in between may be in the way.
		int visited = 0;
		let place = kill.NextBundle;
		for (var other = end; other != place; other = other.NextBundle)
		{
			if (other.IsDebugOrPseudoInstr)
				continue;
			if ((visited++ > cMaxVisited) || IsBarrierToMoves(other))
				return false;
			for (let operand in ref other.mOperands)
			{
				if (!operand.IsReg || !operand.Reg.IsValid)
					continue;
				let otherReg = operand.Reg;
				if (operand.IsDef)
				{
					if (OverlapsAny(uses, otherReg) || (!operand.IsDead && OverlapsAny(defs, otherReg)))
						return false;
				}
				else
				{
					if (OverlapsAny(defs, otherReg))
						return false;
					let isKill = IsPlainlyKilled(operand);
					if ((otherReg != register) ? ((isKill && OverlapsAny(uses, otherReg)) || OverlapsAny(kills, otherReg)) : !isKill)
						return false;
				}
			}
		}
		// Debug values stay with the instruction.
		var first = inst;
		while ((first.PrevBundle != null) && first.PrevBundle.IsDebugInstr)
			first = first.PrevBundle;
		next = end;
		mBlock.Splice(place, mBlock, first, end);
		mDistance.Remove(inst);
		mLiveVariables.RemoveKilled(register, kill);
		mLiveVariables.AddKilled(register, inst);
		return true;
	}

	/// Whether an instruction that reads the register would have to wait for the definition if it came next.
	bool IsDefTooClose(Register register, int distance, MachineInstr inst)
	{
		for (let def in mRegInfo.DefInstructions(register))
		{
			if ((def.mParent != mBlock) || def.IsCopyLike)
				continue;
			// The instruction itself, or one below it.
			if (def == inst)
				return true;
			if (!mDistance.TryGetValue(def, let defDistance))
				return true;
			if (mInstrInfo.GetInstrLatency(def) > distance - defDistance)
				return true;
		}
		return false;
	}

	/// Moves the instruction at which the value ends in front of this one.
	bool MoveKillAbove(MachineInstr inst, ref MachineInstr next, Register register)
	{
		if (mLiveVariables == null)
			return false;
		if (!mDistance.TryGetValue(inst, let distance))
			return false;
		let kill = mLiveVariables[register].FindKill(mBlock);
		if ((kill == null) || (kill == inst) || kill.IsCopyLike || IsTwoAddressUse(kill, register, ?))
			return false;
		bool sawStore = true;
		if (!kill.IsSafeToMove(ref sawStore))
			return false;
		let uses = scope List<Register>(), kills = scope List<Register>(), defs = scope List<Register>(), liveDefs = scope List<Register>();
		for (let operand in ref kill.mOperands)
		{
			if (!operand.IsReg)
				continue;
			let killReg = operand.Reg;
			if (operand.IsUse)
			{
				if (!killReg.IsValid)
					continue;
				if (IsDefTooClose(killReg, distance, inst))
					return false;
				let isKill = IsPlainlyKilled(operand);
				if ((killReg == register) && !isKill)
					return false;
				uses.Add(killReg);
				if (isKill && (killReg != register))
					kills.Add(killReg);
			}
			else if (killReg.IsPhysical)
			{
				defs.Add(killReg);
				if (!operand.IsDead)
					liveDefs.Add(killReg);
			}
		}
		int visited = 0;
		let otherDefs = scope List<Register>();
		for (var other = inst; other != kill; other = other.NextBundle)
		{
			if (other.IsDebugOrPseudoInstr)
				continue;
			if ((visited++ > cMaxVisited) || IsBarrierToMoves(other))
				return false;
			otherDefs.Clear();
			for (let operand in ref other.mOperands)
			{
				if (!operand.IsReg || !operand.Reg.IsValid)
					continue;
				let otherReg = operand.Reg;
				if (!operand.IsUse)
				{
					otherDefs.Add(otherReg);
					continue;
				}
				if (OverlapsAny(defs, otherReg) || OverlapsAny(kills, otherReg))
					return false;
				if ((other != inst) && (otherReg == register) && !IsPlainlyKilled(operand))
					return false;
			}
			for (let otherReg in otherDefs)
			{
				if (OverlapsAny(uses, otherReg) || (otherReg.IsPhysical && OverlapsAny(liveDefs, otherReg)))
					return false;
				// What comes after reads the value that this instruction gives the register.
				while (defs.Remove(otherReg)) {}
			}
		}
		var place = inst;
		while ((place.PrevBundle != null) && place.PrevBundle.IsDebugInstr)
			place = place.PrevBundle;
		var from = kill;
		let end = kill.NextBundle;
		while (from.PrevBundle.IsDebugInstr)
			from = from.PrevBundle;
		mBlock.Splice(place, mBlock, from, end);
		// Go back to look at the moved instruction.
		next = place.PrevBundle;
		mDistance.Remove(inst);
		mLiveVariables.RemoveKilled(register, kill);
		mLiveVariables.AddKilled(register, inst);
		return true;
	}

	bool TryCommute(MachineInstr inst, int def, int baseUse, bool isBaseKilled, int distance)
	{
		if (!inst.IsCommutable)
			return false;
		bool changed = false;
		var isBaseKilled;
		let dest = inst[def].Reg;
		var baseReg = inst[baseUse].Reg;
		for (int other = inst.mDesc.mNumDefs; other < inst.mDesc.NumOperands; other++)
		{
			int first = baseUse, second = other;
			if ((other == baseUse) || !inst[other].IsReg || !mInstrInfo.FindCommutedOperands(inst, ref first, ref second))
				continue;
			let otherReg = inst[other].Reg;
			// If the other value ends here and this one does not, that saves the copy.
			let isOtherKilled = IsKilled(inst, otherReg, false);
			if (((!isBaseKilled && isOtherKilled) || IsProfitableToCommute(dest, baseReg, otherReg, inst, distance)) && Commute(inst, def, baseUse, other))
			{
				changed = true;
				baseReg = otherReg;
				isBaseKilled = isOtherKilled;
			}
		}
		return changed;
	}

	/// Tries to avoid the copy for a tied operand. Returns true if the instruction was moved or replaced and needs no copy now.
	bool TryTransform(ref MachineInstr current, ref MachineInstr next, int use, int def, ref int distance, bool onlyCommutes)
	{
		if (!mOptimizes)
			return false;
		let inst = current;
		let a = inst[def].Reg;
		var b = inst[use].Reg;
		var isKilled = IsKilled(inst, b, true);
		if (a.IsVirtual)
			ScanUses(a);
		let isCommuted = TryCommute(inst, def, use, isKilled, distance);
		let isConvertible = inst.IsConvertibleTo3Addr;
		if ((isCommuted && !isConvertible) || onlyCommutes)
			return false;
		if (!isCommuted && MoveBelowKill(inst, ref next, b))
			return true;
		if (isCommuted)
		{
			b = inst[use].Reg;
			isKilled = IsKilled(inst, b, true);
		}
		if (isConvertible && (!isKilled || IsProfitableToConvert(a, b)) && ConvertToThreeAddress(ref current, ref next, a, b, ref distance))
			return true;
		if (isCommuted)
			return false;
		if (MoveKillAbove(inst, ref next, b))
			return true;
		if (inst.MayLoad && !isKilled)
			TryUnfold(ref current, a, b, ref distance);
		return false;
	}

	/// If the instruction loads an operand, that one may be tied instead once it has a register.
	void TryUnfold(ref MachineInstr current, Register a, Register b, ref int distance)
	{
		let inst = current;
		let opcode = mInstrInfo.GetOpcodeAfterMemoryUnfold(inst.Opcode, true, false, let loadIndex);
		if ((opcode == 0) || (mInstrInfo.Get(opcode).mNumDefs != 1))
			return;
		let regClass = mRegisterInfo.GetAllocatableClass(mInstrInfo.GetRegClass(mInstrInfo.Get(opcode), loadIndex));
		let register = mRegInfo.CreateVirtual(regClass);
		let added = scope List<MachineInstr>();
		if (!mInstrInfo.UnfoldMemoryOperand(mFunc, inst, register, true, false, added))
			return;
		Runtime.Assert(added.Count == 2);
		let load = added[0], data = added[1];
		OnCreated(load);
		OnCreated(data);
		// The value that was loaded ends in the instruction.
		data.AddRegisterKilled(register, mRegisterInfo);
		mBlock.Insert(load, inst);
		mBlock.Insert(data, inst);
		mDistance.TryAdd(load, distance++);
		mDistance.TryAdd(data, distance);
		let newDef = data.FindDef(a, null);
		let newUse = data.FindUse(b, null);
		var position = data;
		var unused = inst;
		TryTransform(ref position, ref unused, newUse, newDef, ref distance, true);
		if (!data[newUse].IsKill)
		{
			// It did not help.
			Erase(load);
			Erase(data);
			distance--;
			return;
		}
		if (mLiveVariables != null)
		{
			for (let operand in ref inst.mOperands)
			{
				if (!operand.IsReg || !operand.Reg.IsVirtual)
					continue;
				if (operand.IsUse)
				{
					if (operand.IsKill)
						mLiveVariables.ReplaceKill(operand.Reg, inst, load.KillsRegister(operand.Reg, null) ? load : data);
				}
				else if (mLiveVariables.RemoveDead(operand.Reg, inst))
					mLiveVariables.AddDead(operand.Reg, data.RegisterDefIsDead(operand.Reg, null) ? data : load);
			}
			mLiveVariables.AddKilled(register, data);
		}
		Erase(inst);
		current = data;
	}

	/// Finds tied operands with different registers. Returns false if the instruction has no tied operands at all.
	bool CollectTiedOperands(MachineInstr inst)
	{
		bool any = false;
		for (int use < inst.NumOperands)
		{
			let def = inst[use].IsUse ? inst.GetTiedDef(use) : -1;
			if (def < 0)
				continue;
			any = true;
			let source = inst[use].Reg, dest = inst[def].Reg;
			if (source == dest)
				continue;
			Runtime.Assert(source.IsValid, "two address instruction invalid");
			if (inst[use].IsUndef && (inst[def].SubReg == 0))
			{
				// The value does not matter, so it can be in that register.
				if (dest.IsVirtual)
					mRegInfo.ConstrainClass(dest, mRegInfo.GetClass(source));
				inst[use].Reg = dest;
				inst[use].SubReg = 0;
				continue;
			}
			mTied.Add(source, use, def);
		}
		return any;
	}

	/// Copies a register in front of an instruction for each of the operands that use it and are tied.
	void ProcessTiedPairs(MachineInstr inst, List<(int mUse, int mDef)> pairs, ref int distance)
	{
		bool isEarlyClobber = false;
		for (let (use, def) in pairs)
			isEarlyClobber |= inst[def].IsEarlyClobber;
		bool removedKill = false, allCopied = true;
		Register lastCopied = .None, b = .None;
		int subB = 0;
		for (let (use, def) in pairs)
		{
			let a = inst[def].Reg;
			// The operand may have been changed since.
			b = inst[use].Reg;
			subB = inst[use].SubReg;
			if (a == b)
			{
				// Nothing to do, and the register cannot end here.
				allCopied = false;
				continue;
			}
			lastCopied = a;
			Runtime.Assert(b.IsVirtual, "cannot make instruction into two-address form");
			let copy = mFunc.Build(mBlock, inst, TargetOpcode.COPY, inst.mDebugLoc).Def(a).Use(b, subB);
			OnCreated(copy);
			mDistance.TryAdd(copy, distance);
			mDistance[inst] = ++distance;
			if (IsPlainlyKilled(inst[use]))
			{
				inst[use].IsKill = false;
				removedKill = true;
			}
			// If only a part is copied, the classes match already.
			if (a.IsVirtual && (subB == 0))
				mRegInfo.ConstrainClass(a, mRegInfo.GetClass(b));
			inst[use].Reg = a;
			inst[use].SubReg = 0;
			if (inst.IsBundle)
			{
				for (var inner = inst.mNext; (inner != null) && inner.IsBundledWithPred; inner = inner.mNext)
				{
					for (var operand in ref inner.mOperands)
					{
						if (operand.IsReg && (operand.Reg == b))
							operand.Reg = a;
					}
				}
			}
		}
		if (allCopied)
		{
			// Other operands can use the copy as well, and then the register ends at the copy.
			bool hasOtherUses = false;
			for (var operand in ref inst.mOperands)
			{
				if (!operand.IsUse || (operand.Reg != b))
					continue;
				if ((operand.SubReg == subB) && !isEarlyClobber)
				{
					if (IsPlainlyKilled(operand))
					{
						operand.IsKill = false;
						removedKill = true;
					}
					operand.Reg = lastCopied;
					operand.SubReg = 0;
				}
				else
					hasOtherUses = true;
			}
			if (removedKill && !hasOtherUses)
			{
				if ((mLiveVariables != null) && mLiveVariables[b].RemoveKill(inst))
					mLiveVariables.AddKilled(b, inst.PrevBundle);
				mSources[lastCopied] = b;
			}
		}
		else if (removedKill)
		{
			// Some tied uses of the register were not copied, so it still ends here.
			for (var operand in ref inst.mOperands)
			{
				if (operand.IsUse && (operand.Reg == b))
				{
					operand.IsKill = true;
					break;
				}
			}
		}
	}

	/// %dst = REG_SEQUENCE %v1, ssub0, %v2, ssub1 becomes undef %dst:ssub0 = COPY %v1, %dst:ssub1 = COPY %v2. Returns the first of them.
	MachineInstr EliminateRegSequence(MachineInstr inst)
	{
		let dest = inst[0].Reg;
		MachineInstr first = null;
		for (int i = 1; i < inst.NumOperands; i += 2)
		{
			let source = inst[i].Reg;
			// Nothing to insert.
			if (inst[i].IsUndef)
				continue;
			// The register ends at the last copy from it.
			var isKill = inst[i].IsKill;
			if (isKill)
			{
				for (int j = i + 2; j < inst.NumOperands; j += 2)
				{
					if (inst[j].Reg == source)
					{
						inst[j].IsKill = true;
						inst[i].IsKill = false;
						isKill = false;
						break;
					}
				}
			}
			let copy = mFunc.Build(mBlock, inst, TargetOpcode.COPY, inst.mDebugLoc).Def(dest, .None, (int)inst[i + 1].Imm).Add(inst[i]);
			OnCreated(copy);
			if (first == null)
			{
				copy[0].IsUndef = true;
				first = copy;
			}
			if ((mLiveVariables != null) && isKill && !source.IsPhysical)
				mLiveVariables.ReplaceKill(source, inst, copy);
		}
		if (first == null)
		{
			inst.mDesc = mInstrInfo.Get(TargetOpcode.IMPLICIT_DEF);
			for (int i = inst.NumOperands - 1; i > 0; i--)
				inst.RemoveOperand(i);
			return inst;
		}
		Erase(inst);
		return first;
	}
}
