// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DwarfDebug.cpp (the rows of line tables)
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension DwarfDebug
{
	void RecordSourceLine(uint32 line, uint32 column, MDNode scopeNode, uint8 flags, StringView comment = "")
	{
		StringView fileName = "";
		MCDwarfLoc loc = .() { mFileNum = 1, mLine = line, mColumn = (.)column, mFlags = flags };
		if (scopeNode != null)
		{
			let file = scopeNode.File;
			if (file != null)
				fileName = file.GetString("filename");
			if ((line != 0) && (Version >= 4) && scopeNode.Is("DILexicalBlockFile"))
				loc.mDiscriminator = (.)scopeNode.GetUInt("discriminator");
			loc.mFileNum = mInfoHolder.mUnits[mPrinter.mContext.mDwarfCompileUnitID].GetOrCreateSourceID(file);
		}
		Streamer.EmitDwarfLocDirective(loc, fileName, comment);
	}

	void RecordLocation(MDNode location, uint8 flags)
	{
		let comment = scope String();
		if (Streamer.IsVerboseAsm)
			AppendLocation(location, comment);
		RecordSourceLine(location.Line, location.Column, location.ScopeNode, flags, comment);
	}

	static void AppendLocation(MDNode location, String text)
	{
		let file = location.ScopeNode.File;
		if (file != null)
			text.Append(file.GetString("filename"));
		text.AppendF($":{location.Line}");
		if (location.Column != 0)
			text.AppendF($":{location.Column}");
		if (let inlinedAt = location.GetNode("inlinedAt"))
		{
			text.Append(" @[ ");
			AppendLocation(inlinedAt, text);
			text.Append(" ]");
		}
	}

	/// Whether two locations stand for the same place in the source.
	static bool IsSamePlace(MDNode a, MDNode b)
	{
		if (a == b)
			return true;
		return (a != null) && (b != null) && (a.Line == b.Line) && (a.Column == b.Column) && (a.ScopeNode == b.ScopeNode) &&
			(a.GetNode("inlinedAt") == b.GetNode("inlinedAt"));
	}

	public override void BeginInstruction(MachineInstr inst)
	{
		let func = mPrinter.mFunc;
		let subprogram = func.mSource.Subprogram;
		let hasDebugInfo = HasDebugInfo(func);
		// When describing calls, we need a label for the call instruction.
		if (hasDebugInfo && subprogram.HasFlag(DIFlags.cAllCallsDescribed) && inst.IsCandidateForAdditionalCallInfo(.Any))
		{
			// For tail calls, we need the address of the branch instruction for DW_AT_call_pc.
			if (func.mInstrInfo.IsTailCall(inst))
				RequestLabelBeforeInsn(inst);
			// For non-tail calls, we need the return address for the call for DW_AT_call_return_pc. Under GDB tuning, this information is needed for
			// tail calls as well.
			RequestLabelAfterInsn(inst);
		}
		base.BeginInstruction(inst);
		if ((mCurrentInst == null) || !hasDebugInfo)
			return;
		// Check if source location changes, but ignore DBG_VALUE and CFI locations. If the instruction is part of the function frame setup code, do not
		// emit any line record, as there is no correspondence with any user code.
		if (inst.IsMetaInstruction)
			return;

		void RecordLineZero()
		{
			// Preserve the file and column numbers, if we can, to save space in the encoded line table. Do not update mPrevInstLoc, it remembers the
			// last non-0 line.
			if (mPrevInstLoc != null)
				RecordSourceLine(0, mPrevInstLoc.Column, mPrevInstLoc.ScopeNode, 0);
			else
				RecordSourceLine(0, 0, null, 0);
		}
		// When we emit a line-0 record, we don't update mPrevInstLoc; so look at the last line number actually emitted, to see if it was line 0.
		let lastLine = mPrinter.mContext.mCurrentDwarfLoc.mLine;
		let isNewBlock = (mPrevInstBlock != null) && (mPrevInstBlock != inst.mParent);
		if (inst.mFlags.HasFlag(.FrameSetup))
		{
			// Prevent a loc from the previous block leaking into frame setup instrs.
			if ((lastLine != 0) && isNewBlock)
				RecordLineZero();
			return;
		}
		let location = inst.mDebugLoc;
		let line = (location != null) ? location.Line : 0;
		uint8 flags = 0;
		if (inst.mFlags.HasFlag(.FrameDestroy) && (location != null) && (inst.mParent != mEpilogueBlock))
		{
			mEpilogueBlock = inst.mParent;
			flags |= MCDwarfLoc.cEpilogueBegin;
		}
		// There may be a mixture of scopes using and not using Key Instructions. Not-Key-Instructions functions inlined into Key Instructions functions
		// should use not-key is_stmt handling. Key Instructions functions inlined into Not-Key-Instructions functions should use Key Instructions
		// is_stmt handling.
		let usesKeyInstructions = mOptions.mKeyInstructionsAreStmts && (location != null) &&
			location.ScopeNode.Subprogram.GetBool("keyInstructions");
		let isKey = usesKeyInstructions && (line != 0) && mKeyInstructions.Contains(inst);
		if ((location == null) && (inst == mPrologueEnd))
		{
			// In rare situations, we might want to place the end of the prologue somewhere that doesn't have a source location already. It should be in
			// the entry block.
			RecordSourceLine((.)subprogram.GetUInt("scopeLine"), 0, subprogram, MCDwarfLoc.cPrologueEnd | MCDwarfLoc.cIsStmt);
			return;
		}
		let isForced = mForcedStatements.Contains(inst);
		let isSameSection = (mPrevInstBlock == null) || (mPrevInstBlock.mSection == inst.mParent.mSection);
		if (isSameSection && !isForced && IsSamePlace(location, mPrevInstLoc))
		{
			// If we have an ongoing unspecified location, nothing to do here.
			if (location == null)
				return;
			// Skip this if the instruction is Key, else we might accidentally miss an is_stmt.
			if (!isKey)
			{
				// We have an explicit location, same as the previous location. But we might be coming back to it after a line 0 record.
				if (((lastLine == 0) && (line != 0)) || (flags != 0))
					// Reinstate the source location but not marked as a statement.
					RecordLocation(location, flags);
				return;
			}
		}
		if (location == null)
		{
			// We have an unspecified location, which might want to be line 0. If we have already emitted a line-0 record, don't repeat it.
			if (lastLine == 0)
				return;
			// If user said Don't Do That, don't do that.
			let unknownLocations = mOptions.mUnknownLocations;
			if (unknownLocations.HasValue && !unknownLocations.Value)
				return;
			// See if we have a reason to emit a line-0 record now. Reasons to emit a line-0 record include:
			// - User asked for it (UnknownLocations).
			// - Instruction has a label, so it's referenced from somewhere else, possibly debug information; we want it to have a source location.
			// - Instruction is at the top of a block; we don't want to inherit the location from the physically previous (maybe unrelated) block.
			if (unknownLocations.HasValue || (mPrevLabel != null) || isNewBlock)
				RecordLineZero();
			return;
		}
		// We have an explicit location, different from the previous location. Don't repeat a line-0 record, but otherwise emit the new location. (The new
		// location might be an explicit line 0, which we do emit.)
		if ((line == 0) && (lastLine == 0))
			return;
		if (inst == mPrologueEnd)
		{
			flags |= MCDwarfLoc.cPrologueEnd | MCDwarfLoc.cIsStmt;
			mPrologueEnd = null;
		}
		if (usesKeyInstructions)
		{
			if (isKey)
				flags |= MCDwarfLoc.cIsStmt;
		}
		else
		{
			// If the line changed, we call that a new statement; unless we went to line 0 and came back, in which case it is not a new statement.
			let oldLine = (mPrevInstLoc != null) ? mPrevInstLoc.Line : lastLine;
			if ((line != 0) && ((line != oldLine) || isForced))
				flags |= MCDwarfLoc.cIsStmt;
		}
		RecordLocation(location, flags);
		// If we're not at line 0, remember this location.
		if (line != 0)
			mPrevInstLoc = location;
	}

	/// Padding in front of a block belongs to no line.
	public void BeginCodeAlignment(MachineBasicBlock block)
	{
		if ((block.mAlign <= 1) || !HasDebugInfo(mPrinter.mFunc))
			return;
		var loc = mPrinter.mContext.mCurrentDwarfLoc;
		if (loc.mLine == 0)
			return;
		loc = .() { mFileNum = loc.mFileNum, mColumn = loc.mColumn };
		Streamer.EmitDwarfLocDirective(loc);
		MCDwarfLineEntry.Make(Streamer, Streamer.mCurrentSection);
	}

	static bool HasSanitizerPrefix(IRFunction func)
	{
		if (func.mMetadata == null)
			return false;
		for (let attachment in func.mMetadata)
		{
			if (attachment.mKind == (.)MDKind.FuncSanitize)
				return true;
		}
		return false;
	}

	/// Finds where the body of a function starts, or null if no place is good. isEmpty tells that nothing comes before that, so that a row for the start
	/// of the function would have no length.
	static MachineInstr FindPrologueEnd(MachineFunction func, out bool isEmpty)
	{
		let instrInfo = func.mInstrInfo;
		let source = func.mSource;
		let subprogram = source.Subprogram;
		MachineInstr nonTrivial = null;
		// Some instructions may be inserted into prologue after this function. Must keep prologue for these cases.
		isEmpty = (source.PrologueData == null) && !HasSanitizerPrefix(source);
		// Examine all the instructions at the start of the function. This doesn't necessarily mean just the entry block: unoptimised code can
		// fall-through into an initial loop, and it makes sense to put the initial breakpoint on the first instruction of such a loop. However, if we
		// pass branches, we're better off synthesising an early prologue_end.
		var block = func.FirstBlock;
		while (block.IsEmpty)
			block = block.mNext;
		var inst = block.mFirst;
		while (true)
		{
			if (!inst.IsMetaInstruction)
			{
				// Is this instruction trivial data shuffling or frame-setup?
				let isFrameSetup = inst.mFlags.HasFlag(.FrameSetup);
				// Scan forward to try to find a non-zero line number. The prologue_end marks the first breakpoint in the function after the frame setup,
				// and a compiler-generated line 0 location is not a meaningful breakpoint. If none is found, return the first location after the frame
				// setup.
				if (!isFrameSetup && (inst.mDebugLoc != null) && (inst.mDebugLoc.Line != 0))
					return inst;
				// Keep track of the first "non-trivial" instruction seen, i.e. anything that doesn't involve shuffling data around or is a frame-setup.
				if ((nonTrivial == null) && !isFrameSetup && !instrInfo.IsCopyInstr(inst) && !instrInfo.IsTriviallyReMaterializable(inst))
					nonTrivial = inst;
				isEmpty = false;
			}
			// In very rare scenarios function calls can have line zero, and we shouldn't step over such a call while trying to reach prologue_end. In these
			// extraordinary conditions, force the call to have the scope line and put prologue_end there. This isn't ideal, but signals that the call is
			// where execution in the function starts, and is less catastrophic than stepping over the call.
			if (inst.IsCall && (inst.mDebugLoc != null) && (inst.mDebugLoc.Line == 0))
			{
				inst.mDebugLoc = DebugInfo.GetLocation(subprogram.mContext, subprogram.GetUInt("scopeLine"), 0, subprogram, null);
				isEmpty = false;
				return inst;
			}
			if (inst.mNext != null)
			{
				inst = inst.mNext;
				continue;
			}
			// Some kind of "real" control flow is occurring, or we've already fallen through into a loop: the prologue is over.
			if (inst.IsTerminator || (block.mPredecessors.Count > 1))
				break;
			repeat
				block = block.mNext;
			while ((block != null) && block.IsEmpty);
			if (block == null)
				break;
			inst = block.mFirst;
		}
		// We couldn't find any source-location, suggesting all meaningful information got optimised away. Set the prologue_end to be the first
		// non-trivial instruction, which will get the scope line number. This is better than nothing. Only do this in the entry block, as we'll be giving
		// it the scope line for the function.
		if ((nonTrivial != null) && (nonTrivial.mParent == func.FirstBlock))
		{
			isEmpty = nonTrivial == func.FirstBlock.mFirst;
			return nonTrivial;
		}
		// If the entry path is empty, just don't have a prologue_end at all.
		return null;
	}

	/// Emits a row for the start of a function if needed, and returns where its body starts.
	MachineInstr EmitInitialLoc(MachineFunction func)
	{
		// Don't deal with functions that have no instructions.
		bool hasInstructions = false;
		for (let block in func.Blocks)
			hasInstructions |= !block.IsEmpty;
		if (!hasInstructions)
			return null;
		var prologueEnd = FindPrologueEnd(func, let isEmpty);
		// If the prolog is empty, no need to generate scope line for the proc. If there's nowhere to put a prologue_end flag, emit a scope line in case
		// there are simply no source locations anywhere in the function.
		if (isEmpty && (prologueEnd != null))
		{
			// Avoid trying to assign prologue_end to a line-zero location. Instructions with no DebugLoc at all are fine, they'll be given the scope line
			// nuumber.
			if ((prologueEnd.mDebugLoc == null) || (prologueEnd.mDebugLoc.Line != 0))
				return prologueEnd;
			prologueEnd = null;
		}
		// We'd like to list the prologue as "not statements" but GDB behaves poorly if we do that. Revisit this with caution/GDB (7.5+) testing.
		let subprogram = func.mSource.Subprogram;
		RecordSourceLine((.)subprogram.GetUInt("scopeLine"), 0, subprogram, MCDwarfLoc.cIsStmt);
		return prologueEnd;
	}

	struct AtomKey : IHashable
	{
		public MDNode mInlinedAt;
		public uint64 mGroup;

		public this(MDNode inlinedAt, uint64 group)
		{
			mInlinedAt = inlinedAt;
			mGroup = group;
		}

		public int GetHashCode() => (int)mGroup &* 31 &+ ((mInlinedAt != null) ? mInlinedAt.mId : 0);
		public static bool operator==(Self a, Self b) => (a.mInlinedAt == b.mInlinedAt) && (a.mGroup == b.mGroup);
	}

	class AtomCandidates
	{
		public uint64 mRank;
		public List<MachineInstr> mInsts = new .() ~ delete _;
	}

	/// Finds the instructions that a debugger should stop at, by the groups that locations name.
	void FindKeyInstructions(MachineFunction func)
	{
		mKeyInstructions.Clear();
		// The instructions with the highest precedence, that is the lowest rank, for each source atom
		let groups = scope Dictionary<AtomKey, AtomCandidates>();
		defer { for (let entry in groups) delete entry.value; }
		for (let block in func.Blocks)
		{
			// Rather than apply is_stmt directly to Key Instructions, we "float" is_stmt up to the 1st instruction with the same line number in a
			// contiguous block. That instruction is called the "buoy". The buoy gets reset if we encouner an instruction with an atom group.
			MachineInstr buoy = null;
			uint64 buoyAtom = 0;
			for (let inst in block.Instructions)
			{
				let location = inst.mDebugLoc;
				if (inst.IsMetaInstruction || (location == null) || (location.Line == 0))
					continue;
				// Reset the Buoy to this instruction if it has a different line number.
				if ((buoy == null) || (buoy.mDebugLoc.Line != location.Line))
				{
					buoy = inst;
					buoyAtom = 0;
				}
				let group = location.GetUInt("atomGroup"), rank = location.GetUInt("atomRank");
				// Call instructions are handled specially - we always mark them as key regardless of atom info.
				if (inst.IsCall || func.mInstrInfo.IsTailCall(inst))
				{
					mKeyInstructions.Add(buoy);
					// Avoid floating any future is_stmts up to the call.
					buoy = null;
					buoyAtom = 0;
				}
				if ((group == 0) || (rank == 0))
					continue;
				// Don't let is_stmts float past instructions from different source atoms.
				if ((buoyAtom != 0) && (buoyAtom != group))
				{
					buoy = inst;
					buoyAtom = group;
				}
				if (groups.TryAdd(.(location.GetNode("inlinedAt"), group), ?, var entry))
					*entry = new .();
				let candidates = *entry;
				// If we've seen other instructions in this group with higher precedence (lower nonzero rank), don't add this one as a candidate.
				if ((candidates.mRank != 0) && (candidates.mRank < rank))
					continue;
				// If we've seen other instructions in this group of lower precedence (higher rank), discard them all. Those of the same rank in this block
				// upstream means to discard as well, but only moves them to the end.
				if (candidates.mRank > rank)
					candidates.mInsts.Clear();
				if (buoy != null)
				{
					candidates.mInsts.Add(buoy);
					candidates.mRank = rank;
					buoyAtom = group;
				}
				else if (candidates.mInsts.IsEmpty)
					candidates.mRank = 0;
			}
		}
		for (let entry in groups)
		{
			for (let inst in entry.value.mInsts)
				mKeyInstructions.Add(inst);
		}
	}

	/// Finds the first instructions with a line in blocks that some way enters from another line.
	void FindForcedStatements(MachineFunction func)
	{
		mForcedStatements.Clear();
		let candidates = scope Dictionary<MachineBasicBlock, MachineInstr>();
		let predecessors = scope HashSet<MachineBasicBlock>();
		for (let block in func.Blocks)
		{
			if (block.mPredecessors.IsEmpty)
				continue;
			for (let inst in block.Instructions)
			{
				if ((inst.mDebugLoc == null) || (inst.mDebugLoc.Line == 0))
					continue;
				for (let predecessor in block.mPredecessors)
					predecessors.Add(predecessor);
				candidates.Add(block, inst);
				break;
			}
		}
		void CheckEdge(MachineBasicBlock successor, uint32 line)
		{
			if (!candidates.TryGetValue(successor, let inst) || (inst.mDebugLoc.Line == line))
				return;
			candidates.Remove(successor);
			mForcedStatements.Add(inst);
		}
		// For each predecessor, we examine the last line seen before each branch or logical fallthrough. We use analyzeBranch to handle cases where
		// different branches have different outgoing lines (i.e. if there are multiple branches that each have their own source location); otherwise we just
		// use the last line in the block.
		for (let block in predecessors)
		{
			var inst = block.mLast;
			MachineBasicBlock onlySuccessor = null;
			if (inst != null)
			{
				let condition = scope List<MachineOperand>();
				// For a conditional branch followed by unconditional branch where the unconditional branch has a DebugLoc, that loc is the outgoing loc to
				// the the false destination only; otherwise, both destinations share an outgoing loc.
				let isFailed = func.mInstrInfo.AnalyzeBranch(block, let target, let otherwise, condition);
				if (!isFailed && !condition.IsEmpty && (otherwise != null) && (inst.mDebugLoc != null) && (inst.mDebugLoc.Line != 0))
				{
					CheckEdge(otherwise, inst.mDebugLoc.Line);
					inst = inst.mPrev;
					onlySuccessor = target;
				}
			}
			// If we don't find an outgoing loc, this block will start with a line 0.
			uint32 lastLine = 0;
			for (; inst != null; inst = inst.mPrev)
			{
				if ((inst.mDebugLoc != null) && (inst.mDebugLoc.Line != 0))
				{
					lastLine = inst.mDebugLoc.Line;
					break;
				}
			}
			if (onlySuccessor != null)
			{
				CheckEdge(onlySuccessor, lastLine);
				continue;
			}
			for (let successor in block.mSuccessors)
				CheckEdge(successor, lastLine);
		}
	}
}
