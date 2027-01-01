// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineFunctionPrinterPass.cpp and the print functions of MachineFunction.cpp, MachineBasicBlock.cpp, MachineInstr.cpp,
// MachineOperand.cpp and MachineFrameInfo.cpp, and of llvm/lib/IR/PrintPasses.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Shows functions between passes, for -print-after and -print-before.
static class MachinePassPrinting
{
	/// The names of passes in options and in the text. Passes that are not here have no name in upstream, which does not print anything after them.
	static readonly (StringView mName, StringView mTitle)[?] sTitles = .(
		("RegUsageInfoCollector", "Register Usage Information Collector Pass"),
		("bb-path-cloning", "Basic Block Path Cloning"),
		("block-placement", "Branch Probability Basic Block Placement"),
		("branch-folder", "Control Flow Optimizer"),
		("break-false-deps", "BreakFalseDeps"),
		("CFGuardLongjmp", "Insert symbols at valid longjmp targets for /guard:cf"),
		("x86-avoid-trailing-call", "X86 avoid trailing call pass"),
		("cfi-instr-inserter", "Check CFA info and insert CFI instructions if needed"),
		("dead-mi-elimination", "Remove dead machine instructions"),
		("detect-dead-lanes", "Detect Dead Lanes"),
		("early-ifcvt", "Early If-Conversion"),
		("early-machinelicm", "Early Machine Loop Invariant Code Motion"),
		("early-tailduplication", "Early Tail Duplication"),
		("fentry-insert", "Insert fentry calls"),
		("finalize-isel", "Finalize ISel and expand pseudo-instructions"),
		("fixup-statepoint-caller-saved", "Fixup Statepoint Caller Saved"),
		("funclet-layout", "Contiguously Lay Out Funclets"),
		("gc-analysis", "Analyze Machine Code For Garbage Collection"),
		("gc-empty-basic-blocks", "Remove Empty Basic Blocks."),
		("greedy", "Greedy Register Allocator"),
		("implicit-null-checks", "Implicit null checks"),
		("init-undef", "Init Undef Pass"),
		("insert-code-prefetch", "Code Prefetch Inserter Pass"),
		("kcfi", "Insert KCFI indirect call checks"),
		("livedebugvalues", "Live DEBUG_VALUE analysis"),
		("livevars", "Live Variable Analysis"),
		("localstackalloc", "Local Stack Slot Allocation"),
		("lrshrink", "Live Range Shrink"),
		("machine-combiner", "Machine InstCombiner"),
		("machine-cp", "Machine Copy Propagation Pass"),
		("machine-cse", "Machine Common Subexpression Elimination"),
		("machine-function-splitter", "Machine Function Splitter Transformation"),
		("machine-latecleanup", "Machine Late Instructions Cleanup Pass"),
		("machine-outliner", "Machine Outliner"),
		("machine-sanmd", "Machine Sanitizer Binary Metadata"),
		("postmisched", "PostRA Machine Instruction Scheduler"),
		("machine-scheduler", "Machine Instruction Scheduler"),
		("machine-sink", "Machine code sinking"),
		("machinelicm", "Machine Loop Invariant Code Motion"),
		("opt-phis", "Optimize machine instruction PHIs"),
		("patchable-function", "Implement the 'patchable-function' attribute"),
		("peephole-opt", "Peephole Optimizations"),
		("phi-node-elimination", "Eliminate PHI nodes for register allocation"),
		("post-RA-sched", "Post RA top-down list latency scheduler"),
		("postra-machine-sink", "PostRA Machine Sink"),
		("postrapseudos", "Post-RA pseudo instruction expansion pass"),
		("processimpdefs", "Process Implicit Definitions"),
		("prologepilog", "Prologue/Epilogue Insertion & Frame Finalization"),
		("pseudo-probe-inserter", "Pseudo Probe Inserter"),
		("reg-usage-propagation", "Register Usage Information Propagation"),
		("regallocbasic", "Basic Register Allocator"),
		("regallocfast", "Fast Register Allocator"),
		("regallocscoringpass", "Register Allocation Pass Scoring"),
		("register-coalescer", "Register Coalescer"),
		("reg-usage-propagation", "Register Usage Information Propagation"),
		("RegUsageInfoCollector", "Register Usage Information Collector Pass"),
		("remove-loads-into-fake-uses", "Remove Loads Into Fake Uses"),
		("removeredundantdebugvalues", "Remove Redundant DEBUG_VALUE analysis"),
		("rename-independent-subregs", "Rename Disconnected Subregister Components"),
		("shrink-wrap", "Shrink Wrapping analysis"),
		("slotindexes", "Slot index numbering"),
		("stack-coloring", "Merge disjoint stack slots"),
		("stack-frame-layout", "Stack Frame Layout Analysis"),
		("stack-slot-coloring", "Stack Slot Coloring"),
		("stackmap-liveness", "StackMap Liveness Analysis"),
		("tailduplication", "Tail Duplication"),
		("tilepreconfig", "Tile Register Pre-configure"),
		("twoaddressinstruction", "Two-Address instruction pass"),
		("unpack-mi-bundles", "Unpack machine instruction bundles"),
		("unreachable-mbb-elimination", "Remove unreachable machine basic blocks"),
		("virtregrewriter", "Virtual Register Rewriter"),
		("x86-avoid-sfb", "X86 Avoid Store Forwarding Blocks"),
		("x86-cf-opt", "X86 Optimize Call Frame"),
		("x86-cmov-conversion", "X86 cmov Conversion"),
		("x86-compress-evex", "Compressing EVEX instrs when possible"),
		("x86-domain-reassignment", "X86 Domain Reassignment Pass"),
		("x86-dyn-alloca-expander", "X86 DynAlloca Expander"),
		("x86-execution-domain-fix", "X86 Execution Dependency Fix"),
		("x86-expand-pseudo", "X86 pseudo instruction expansion pass"),
		("x86-fast-pre-tile-config", "Fast Tile Register Preconfigure"),
		("x86-fast-tile-config", "Fast Tile Register Configure"),
		("x86-fixup-bw-insts", "X86 Byte/Word Instruction Fixup"),
		("x86-fixup-inst-tuning", "X86 Fixup Inst Tuning"),
		("x86-fixup-leas", "X86 LEA Fixup"),
		("x86-fixup-setcc", "X86 Fixup SetCC"),
		("x86-fixup-vector-constants", "X86 Fixup Vector Constants"),
		("x86-flags-copy-lowering", "X86 EFLAGS copy lowering"),
		("x86-fp-stackifier", "X86 FP Stackifier"),
		("x86-isel", "X86 DAG->DAG Instruction Selection"),
		("x86-lower-tile-copy", "X86 Lower Tile Copy"),
		("x86-lvi-load", "X86 Load Value Injection (LVI) Load Hardening"),
		("x86-lvi-ret", "X86 Load Value Injection (LVI) Ret-Hardening"),
		("x86-optimize-leas", "X86 LEA Optimize"),
		("x86-return-thunks", "X86 Return Thunks"),
		("x86-seses", "X86 Speculative Execution Side Effect Suppression"),
		("x86-slh", "X86 speculative load hardening"),
		("x86-suppress-apx-for-relocation", "X86 Suppress APX features for relocation"),
		("x86-tile-config", "Tile Register Configure"),
		("x86argumentstackrebase", "Argument Stack Rebase"),
		("xray-instrumentation", "Insert XRay ops"),
		("", ""));

	public static List<String> sBefore = new .() ~ DeleteContainerAndItems!(_);
	public static List<String> sAfter = new .() ~ DeleteContainerAndItems!(_);
	/// Names of the functions to print, or empty for all.
	public static List<String> sFunctions = new .() ~ DeleteContainerAndItems!(_);
	public static bool sBeforeAll, sAfterAll, sAfterSelection;
	/// Takes the text in place of the error output.
	public static String sOutput;

	public static StringView FindTitle(StringView pass)
	{
		var name = pass;
		// Variants of a pass have the same name in upstream.
		let bracket = name.IndexOf('<');
		if (bracket > 0)
			name = name.Substring(0, bracket);
		if (name.StartsWith("optional-"))
			name = name.Substring(9);
		if (name == "x86-argument-stack-rebase")
			name = "x86argumentstackrebase";
		for (let (known, title) in sTitles)
		{
			if (known == name)
				return title;
		}
		return "";
	}

	/// Returns false for passes that do not exist or do not work on machine code.
	public static bool Add(List<String> list, StringView passes)
	{
		for (let pass in passes.Split(','))
		{
			if (FindTitle(pass).IsEmpty)
				return false;
			list.Add(new .(pass));
		}
		return true;
	}

	public static void Print(MachineFunction func, StringView pass, bool isBefore, SlotIndexes indexes = null)
	{
		let title = FindTitle(pass);
		if (title.IsEmpty)
			return;
		bool isWanted = isBefore ? sBeforeAll : sAfterAll;
		for (let name in isBefore ? sBefore : sAfter)
			isWanted |= FindTitle(name) == title;
		if (!isWanted)
			return;
		PrintWithTitle(func, scope $"*** IR Dump {isBefore ? "Before" : "After"} {title} ({GetName(title)}) ***", indexes);
	}

	static StringView GetName(StringView title)
	{
		for (let (known, itsTitle) in sTitles)
		{
			if (itsTitle == title)
				return known;
		}
		return "";
	}

	/// Behind the selection of instructions, whatever did it.
	public static void PrintSelected(MachineFunction func)
	{
		Print(func, "x86-isel", false);
		if (sAfterSelection)
			PrintWithTitle(func, "After Instruction Selection", null);
	}

	static void PrintWithTitle(MachineFunction func, StringView title, SlotIndexes indexes)
	{
		if (!sFunctions.IsEmpty && !sFunctions.ContainsAlt(func.mSource.Name) && !sFunctions.ContainsAlt("*"))
			return;
		let text = scope String();
		text.Append("# ", title, ":\n");
		let ir = AsmWriter.ForModule(func.mSource.mModule);
		defer delete ir;
		ir.EnterFunction(func.mSource);
		scope MIRPrinter(func, ir, text).Dump(indexes);
		if (sOutput != null)
			sOutput.Append(text);
		else
			Console.Error.Write(text);
	}
}

extension MIRPrinter
{
	static readonly StringView[?] sProperties = .("IsSSA", "NoPHIs", "TracksLiveness", "NoVRegs", "FailedISel", "Legalized", "RegBankSelected", "Selected", "TiedOpsRewritten",
		"FailsVerification", "FailedRegAlloc", "TracksDebugUserValues");

	public void Dump(SlotIndexes indexes)
	{
		mIsDump = true;
		mOut.Append("# Machine code for function ", mFunc.mSource.Name, ": ");
		bool isFirst = true;
		for (int i < sProperties.Count)
		{
			if (!mFunc.Has((MachineFunctionProperties)(1 << i)))
				continue;
			mOut.Append(isFirst ? "" : ", ", sProperties[i]);
			isFirst = false;
		}
		mOut.Append('\n');
		DumpFrame();
		if ((mFunc.mJumpTables != null) && !mFunc.mJumpTables.mTables.IsEmpty)
		{
			mOut.Append("Jump Tables:\n");
			for (let table in mFunc.mJumpTables.mTables)
			{
				mOut.AppendF($"%jump-table.{@table.Index}:");
				for (let block in table)
				{
					mOut.Append(' ');
					block.PrintName(mOut);
				}
				mOut.Append('\n');
			}
			mOut.Append('\n');
		}
		if (!mFunc.mConstantPool.mEntries.IsEmpty)
		{
			mOut.Append("Constant Pool:\n");
			for (let entry in mFunc.mConstantPool.mEntries)
			{
				mOut.AppendF($"  cp#{@entry.Index}: ");
				mIR.WriteOperand(entry.mValue, false);
				mOut.AppendF($", align={entry.mAlign}\n");
			}
		}
		if (!mRegInfo.mLiveIns.IsEmpty)
		{
			mOut.Append("Function Live Ins: ");
			for (let liveIn in mRegInfo.mLiveIns)
			{
				if (@liveIn.Index > 0)
					mOut.Append(", ");
				mRegisterInfo.PrintRegister(liveIn.mPhysical, mOut);
				if (liveIn.mVirtual.IsValid)
				{
					mOut.Append(" in ");
					mRegisterInfo.PrintRegister(liveIn.mVirtual, mOut);
				}
			}
			mOut.Append('\n');
		}
		for (let block in mFunc.Blocks)
		{
			mOut.Append('\n');
			DumpBlock(block, indexes);
		}
		mOut.Append("\n# End machine code for function ", mFunc.mSource.Name, ".\n\n");
	}

	void DumpFrame()
	{
		let frame = mFunc.mFrame;
		if (frame.NumObjects == 0)
			return;
		mOut.Append("Frame Objects:\n");
		for (int index = -frame.NumFixedObjects; index < frame.NumObjects - frame.NumFixedObjects; index++)
		{
			let object = ref frame[index];
			mOut.AppendF($"  fi#{index}: ");
			if (object.mStackID != 0)
				mOut.AppendF($"id={object.mStackID} ");
			if (object.IsDead)
			{
				mOut.Append("dead\n");
				continue;
			}
			if (object.IsVariableSized)
				mOut.Append("variable sized");
			else
				mOut.AppendF($"size={object.mSize}");
			mOut.AppendF($", align={object.mAlign}");
			if (index < 0)
				mOut.Append(", fixed");
			if ((index < 0) || (object.mOffset != -1))
			{
				let offset = object.mOffset - mFunc.mFrameLowering.mLocalAreaOffset;
				mOut.Append(", at location [SP");
				if (offset > 0)
					mOut.Append('+');
				if (offset != 0)
					offset.ToString(mOut);
				mOut.Append(']');
			}
			mOut.Append('\n');
		}
		mOut.Append("save/restore points:\n");
		DumpPoints("save", frame.mSavePoints);
		DumpPoints("restore", frame.mRestorePoints);
	}

	void DumpPoints(StringView name, List<SaveRestorePoint> points)
	{
		mOut.Append(name, points.IsEmpty ? " points are empty\n" : " points:\n");
		for (let point in points)
		{
			point.mBlock.PrintName(mOut);
			mOut.Append('\n');
		}
	}

	void DumpIndex(SlotIndex index)
	{
		index.Entry.mIndex.ToString(mOut);
		mOut.Append("Berd"[index.Slot]);
	}

	void DumpBlock(MachineBasicBlock block, SlotIndexes indexes)
	{
		StringView margin = (indexes != null) ? "\t" : "";
		if (indexes != null)
			DumpIndex(indexes.GetStart(block));
		mOut.Append(margin);
		PrintBlockName(block);
		mOut.Append(":\n");
		void List(StringView title, List<MachineBasicBlock> blocks)
		{
			mOut.Append(margin, title);
			for (let other in blocks)
			{
				if (@other.Index > 0)
					mOut.Append(", ");
				other.PrintName(mOut);
			}
		}
		if (!block.mPredecessors.IsEmpty)
		{
			List("; predecessors: ", block.mPredecessors);
			mOut.Append('\n');
		}
		let successors = block.mSuccessors;
		if (!successors.IsEmpty)
		{
			if (!block.HasSuccessorProbabilities)
				List("  successors: ", successors);
			else
			{
				mOut.Append(margin, "  successors: ");
				for (let successor in successors)
				{
					successor.PrintName(mOut..Append((@successor.Index > 0) ? ", " : ""));
					mOut.AppendF($"(0x{block.GetSuccessorProbability(@successor.Index).Numerator:x8})");
				}
				mOut.Append("; ");
				for (let successor in successors)
				{
					successor.PrintName(mOut..Append((@successor.Index > 0) ? ", " : ""));
					// Rounded to a hundredth percent, half to even.
					let share = (double)block.GetSuccessorProbability(@successor.Index).Numerator / (double)(1u << 31);
					var hundredths = (int64)(share * 10000);
					let rest = share * 10000 - hundredths;
					if ((rest > 0.5) || ((rest == 0.5) && ((hundredths & 1) != 0)))
						hundredths++;
					mOut.AppendF($"({hundredths / 100}.{hundredths % 100:00}%)");
				}
			}
			mOut.Append('\n');
		}
		bool hasLiveIns = !block.mLiveIns.IsEmpty && mFunc.Has(.TracksLiveness);
		if (hasLiveIns)
		{
			mOut.Append(margin, "  liveins: ");
			for (let liveIn in block.mLiveIns)
			{
				if (@liveIn.Index > 0)
					mOut.Append(", ");
				mRegisterInfo.PrintRegister(liveIn.mRegister, mOut);
				if (liveIn.mLanes != LaneBitmask.MaxValue)
					mOut.AppendF($":0x{liveIn.mLanes:X16}");
			}
		}
		if (hasLiveIns || !successors.IsEmpty || !block.mPredecessors.IsEmpty)
			mOut.Append('\n');
		bool isInBundle = false;
		for (let inst in block.AllInstructions)
		{
			if (indexes != null)
			{
				if (indexes.HasIndex(inst))
					DumpIndex(indexes.GetIndex(inst));
				mOut.Append('\t');
			}
			if (isInBundle && !inst.IsInsideBundle)
			{
				mOut.Append("  }\n");
				isInBundle = false;
			}
			mOut.Append(isInBundle ? "    " : "  ");
			PrintInstr(inst);
			if (!isInBundle && inst.IsBundledWithSucc)
			{
				mOut.Append(" {");
				isInBundle = true;
			}
			mOut.Append('\n');
		}
		if (isInBundle)
			mOut.Append("  }\n");
		if (block.mIrrLoopHeaderWeight.HasValue)
			mOut.AppendF($"{margin}  ; Irreducible loop header weight: {block.mIrrLoopHeaderWeight.Value}\n");
	}

	void DumpAsmExtraInfo(int64 extra)
	{
		void Flag(int64 flag, StringView name)
		{
			if ((extra & flag) != 0)
				mOut.Append(" [", name, "]");
		}
		Flag(InlineAsmFlag.cExtraHasSideEffects, "sideeffect");
		Flag(InlineAsmFlag.cExtraMayLoad, "mayload");
		Flag(InlineAsmFlag.cExtraMayStore, "maystore");
		Flag(InlineAsmFlag.cExtraIsConvergent, "isconvergent");
		Flag(InlineAsmFlag.cExtraIsAlignStack, "alignstack");
		Flag(InlineAsmFlag.cExtraMayUnwind, "unwind");
		mOut.Append(((extra & InlineAsmFlag.cExtraIntelDialect) != 0) ? " [inteldialect]" : " [attdialect]");
	}

	/// Shows what the operands behind a flag are. Returns how many there are.
	int DumpAsmFlag(int64 value, int group)
	{
		let flag = InlineAsmFlag(value);
		mOut.AppendF($"${group}:[{flag.KindName}");
		if ((flag.mKind != .Imm) && !flag.IsMem && (flag.RegClass >= 0))
			mOut.Append(":", mRegisterInfo.GetRegClass(flag.RegClass).mName);
		if (flag.IsMem)
			mOut.Append(":", flag.MemConstraintName);
		if (!flag.IsMem && (flag.MatchedGroup >= 0))
			mOut.AppendF($" tiedto:${flag.MatchedGroup}");
		if (((flag.mKind == .RegUse) || flag.IsRegDef) && flag.MayBeFolded)
			mOut.Append(" foldable");
		mOut.Append(']');
		return flag.mCount;
	}

	/// Variables and labels in debug instructions appear with their names. Returns false for other operands.
	bool DumpDebugName(MachineInstr inst, int index, delegate void() separate)
	{
		if (!inst.IsDebugInstr || !inst[index].IsMetadata)
			return false;
		let node = inst[index].Metadata as MDNode;
		if ((node == null) || (!DebugInfo.IsKind(node, "DILocalVariable") && !DebugInfo.IsKind(node, "DILabel")))
			return false;
		// The text of the field has quotes.
		let name = node.GetField("name")?.mText;
		if ((name == null) || (name.Length <= 2))
			return false;
		separate();
		mOut.Append(DebugInfo.IsKind(node, "DILabel") ? "" : "!", name);
		return true;
	}

	/// The place in the source as a comment.
	void DumpDebugLoc(MachineInstr inst)
	{
		bool hasSemicolon = false;
		void Start()
		{
			mOut.Append(hasSemicolon ? " " : "; ");
			hasSemicolon = true;
		}
		if (inst.mDebugLoc != null)
		{
			Start();
			int depth = 0;
			for (var loc = inst.mDebugLoc; loc != null; loc = loc.GetField("inlinedAt")?.mNode as MDNode)
			{
				if (depth > 0)
					mOut.Append(" @[ ");
				depth++;
				let file = DebugInfo.GetNode(DebugInfo.GetNode(loc, "scope"), "file");
				let name = file?.GetField("filename")?.mText;
				if (name != null)
					mOut.Append(name.Substring(1, name.Length - 2));
				mOut.AppendF($":{DebugInfo.GetNumber(loc, "line")}");
				let column = DebugInfo.GetNumber(loc, "column");
				if (column != 0)
					mOut.AppendF($":{column}");
			}
			for (int i = 1; i < depth; i++)
				mOut.Append(" ]");
		}
		let isList = inst.Opcode == TargetOpcode.DBG_VALUE_LIST;
		let needed = isList ? 2 : inst.IsNonListDebugValue ? 4 : inst.IsDebugRef ? 3 : int.MaxValue;
		if (inst.NumOperands < needed)
			return;
		let variable = inst.DebugVariable;
		if (!variable.IsMetadata)
			return;
		Start();
		mOut.AppendF($"line no:{DebugInfo.GetNumber((MDNode)variable.Metadata, "line")}");
		if (!isList && inst.IsNonListDebugValue && inst[0].IsReg && inst[1].IsImm)
			mOut.Append(" indirect");
	}

	void DumpRegisterMask(uint8* mask)
	{
		// As many as upstream shows without -print-regmask-num-regs, which really is one more than its default.
		const int cMaxShown = 33;
		mOut.Append("<regmask");
		int count = 0;
		for (int i < mRegisterInfo.NumRegisters)
		{
			if (((mask[i >> 3] & (1 << (i & 7))) == 0) || (count++ >= cMaxShown))
				continue;
			mOut.Append(' ');
			mRegisterInfo.PrintRegister(Register((.)i), mOut);
		}
		if (count > cMaxShown)
			mOut.AppendF($" and {count - cMaxShown} more...");
		mOut.Append('>');
	}
}
