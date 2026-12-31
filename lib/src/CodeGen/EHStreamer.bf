// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/{EHStreamer,DwarfCFIException}.cpp: the tables that describe landing pads to the runtime
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// A block that the unwinder jumps to, with the calls that lead there.
class LandingPadInfo
{
	public MachineBasicBlock mBlock;
	/// The label at the start of the block, or null if the block was never generated.
	public MCSymbol mLabel;
	/// Pairs of labels around calls.
	public List<(MCSymbol mBegin, MCSymbol mEnd)> mRanges = new .() ~ delete _;
	/// What the landing pad reacts to: indices of types from 1, filters as negative numbers, and 0 for cleanups.
	public List<int> mTypeIDs = new .() ~ delete _;
}

/// Emits the unwind information of functions and the tables that lead exceptions to their handlers.
class EHStreamer
{
	struct CallSite
	{
		/// Null for the start of the function.
		public MCSymbol mBegin;
		/// Null for the end of the function.
		public MCSymbol mEnd;
		public LandingPadInfo mPad;
		public int mAction;
	}

	struct Action
	{
		public int mTypeID;
		public int mNextAction;
		public int mPrevious;
	}

	AsmPrinter mPrinter;
	MCStreamer mStreamer;
	MCContext mContext;
	TargetLoweringObjectFile mObjectFile;
	List<GlobalValue> mPersonalities = new .() ~ delete _;

	bool mHasFrame;
	/// The label of the current function's table, or null if it has none.
	MCSymbol mTable;

	public this(AsmPrinter printer)
	{
		mPrinter = printer;
		mStreamer = printer.mStreamer;
		mContext = printer.mContext;
		mObjectFile = printer.mObjectFile;
	}

	public void BeginFunction(MachineFunction func)
	{
		mTable = null;
		let source = func.mSource;
		let needsTable = AsmPrinter.NeedsUnwindTable(source);
		let personality = source.Personality?.StripPointerCasts() as GlobalValue;
		// If any landing pads survive, we need an EH table.
		let hasPersonality = (personality != null) && (!func.mLandingPads.IsEmpty || (!EHPersonality.Classify(personality).IsNoOpWithoutInvoke && needsTable));
		mHasFrame = hasPersonality || needsTable;
		if (!mHasFrame)
			return;
		mStreamer.EmitCFIStartProc();
		if (!hasPersonality)
			return;
		if (!mPersonalities.Contains(personality))
			mPersonalities.Add(personality);
		mStreamer.EmitCFIPersonality(mObjectFile.GetPersonalityReference(personality), mObjectFile.mPersonalityEncoding);
		mTable = mContext.CreateTempSymbol("exception");
		mStreamer.EmitCFILsda(mTable, mObjectFile.mLSDAEncoding);
	}

	/// Called behind the last instruction.
	public void EndFrame()
	{
		if (mHasFrame)
			mStreamer.EmitCFIEndProc();
	}

	public void EndFunction(MachineFunction func)
	{
		if (mTable == null)
			return;
		let pads = scope List<LandingPadInfo>();
		for (let pad in func.mLandingPads)
		{
			// If a landing-pad has an associated label, but the label wasn't ever emitted, then skip it. (This can occur if the landingpad's MBB was
			// deleted).
			if ((pad.mLabel != null) && pad.mLabel.IsDefined)
				pads.Add(pad);
		}
		// Sort the landing pads in order of their type ids. This is used to fold duplicate actions.
		for (int i = 1; i < pads.Count; i++)
		{
			for (int j = i; (j > 0) && (Compare(pads[j].mTypeIDs, pads[j - 1].mTypeIDs) < 0); j--)
				Swap!(pads[j], pads[j - 1]);
		}
		let actions = scope List<Action>();
		let firstActions = scope List<int>();
		ComputeActions(func, pads, actions, firstActions);
		let sites = scope List<CallSite>();
		ComputeCallSites(func, pads, firstActions, sites);
		EmitTable(func, actions, sites);
	}

	static int Compare(List<int> a, List<int> b)
	{
		for (int i < Math.Min(a.Count, b.Count))
		{
			if (a[i] != b[i])
				return a[i] <=> b[i];
		}
		return a.Count <=> b.Count;
	}

	static int GetSLEB128Size(int64 value)
	{
		var rest = value;
		int size = 0;
		while (true)
		{
			let low = rest & 0x7F;
			rest >>= 7;
			size++;
			if (((rest == 0) && ((low & 0x40) == 0)) || ((rest == -1) && ((low & 0x40) != 0)))
				return size;
		}
	}

	static int GetULEB128Size(uint64 value)
	{
		int size = 1;
		for (var rest = value >> 7; rest != 0; rest >>= 7)
			size++;
		return size;
	}

	/// Each landing pad has a chain of actions. Chains share their tails, and firstActions gives their offsets from 1.
	void ComputeActions(MachineFunction func, List<LandingPadInfo> pads, List<Action> actions, List<int> firstActions)
	{
		// Negative type identifiers in the table are offsets into the encoded filters.
		let filterOffsets = scope List<int>();
		int filterOffset = -1;
		for (let id in func.mFilterIDs)
		{
			filterOffsets.Add(filterOffset);
			filterOffset -= GetULEB128Size((.)id);
		}

		int firstAction = 0, totalSize = 0;
		LandingPadInfo last = null;
		for (let pad in pads)
		{
			let ids = pad.mTypeIDs;
			int numShared = 0;
			if (last != null)
			{
				while ((numShared < ids.Count) && (numShared < last.mTypeIDs.Count) && (ids[numShared] == last.mTypeIDs[numShared]))
					numShared++;
			}
			int siteSize = 0;
			if (numShared < ids.Count)
			{
				int entrySize = 0, previous = -1;
				if (numShared != 0)
				{
					previous = actions.Count - 1;
					entrySize = GetSLEB128Size(actions[previous].mNextAction) + GetSLEB128Size(actions[previous].mTypeID);
					for (int j = numShared; j != last.mTypeIDs.Count; j++)
					{
						entrySize -= GetSLEB128Size(actions[previous].mTypeID);
						entrySize += -actions[previous].mNextAction;
						previous = actions[previous].mPrevious;
					}
				}
				for (int j = numShared; j < ids.Count; j++)
				{
					let id = (ids[j] < 0) ? filterOffsets[-1 - ids[j]] : ids[j];
					let idSize = GetSLEB128Size(id);
					let next = (entrySize != 0) ? -(entrySize + idSize) : 0;
					entrySize = idSize + GetSLEB128Size(next);
					siteSize += entrySize;
					actions.Add(.() { mTypeID = id, mNextAction = next, mPrevious = previous });
					previous = actions.Count - 1;
				}
				firstAction = totalSize + siteSize - entrySize + 1;
			}
			firstActions.Add(firstAction);
			totalSize += siteSize;
			last = pad;
		}
	}

	/// Whether a call does not throw for sure.
	static bool CannotThrow(MachineInstr call)
	{
		bool isNoUnwind = false, hasCallee = false;
		for (let operand in ref call.mOperands)
		{
			if (!operand.IsGlobal)
				continue;
			let callee = operand.Global as IRFunction;
			if (callee == null)
				continue;
			// Be conservative. If we have more than one function operand for this call, then we can't make the assumption that it's the callee and not a
			// parameter to the call.
			if (hasCallee)
				return false;
			isNoUnwind = callee.HasFnAttribute(.NoUnwind);
			hasCallee = true;
		}
		return isNoUnwind;
	}

	/// Calls that may throw but have no landing pad need an entry too, or the runtime terminates the program.
	void ComputeCallSites(MachineFunction func, List<LandingPadInfo> pads, List<int> firstActions, List<CallSite> sites)
	{
		// Invokes and nounwind calls have entries in PadMap (due to being bracketed by try-range labels when lowered). Ordinary calls do not, so
		// appropriate try-ranges for them need to be deduced so we can put them in the LSDA.
		let ranges = scope Dictionary<MCSymbol, (int mPad, int mRange)>();
		for (let pad in pads)
		{
			for (let range in pad.mRanges)
			{
				// If we have deleted the code for a given invoke after registering it in the LandingPad label list, the associated symbols will not have
				// been emitted. In that case, ignore this callsite entry.
				if (range.mBegin.IsDefined)
					ranges[range.mBegin] = (@pad.Index, @range.Index);
			}
		}
		// The end label of the previous invoke or nounwind try-range.
		MCSymbol lastLabel = null;
		// Whether there is a potentially throwing instruction (eg. a call) between the end of the previous try-range and now, and whether the last
		// CallSite entry was for an invoke.
		bool mayThrow = false, previousIsInvoke = false;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.Opcode != TargetOpcode.EH_LABEL)
				{
					if (inst.IsCall && !CannotThrow(inst))
						mayThrow = true;
					continue;
				}
				// End of the previous try-range?
				let begin = inst[0].Symbol;
				if (begin == lastLabel)
					mayThrow = false;
				// Beginning of a new try-range?
				if (!ranges.TryGetValue(begin, let place))
					continue;
				let pad = pads[place.mPad];
				// For Dwarf and AIX exception handling (SjLj handling doesn't use this). If some instruction between the previous try-range and this one may
				// throw, create a call-site entry with no landing pad for the region between the try-ranges.
				if (mayThrow)
				{
					sites.Add(.() { mBegin = lastLabel, mEnd = begin });
					previousIsInvoke = false;
				}
				lastLabel = pad.mRanges[place.mRange].mEnd;
				let action = firstActions[place.mPad];
				// Try to merge with the previous call-site.
				if (previousIsInvoke && (sites.Back.mPad == pad) && (sites.Back.mAction == action))
				{
					sites[sites.Count - 1].mEnd = lastLabel;
					continue;
				}
				sites.Add(.() { mBegin = begin, mEnd = lastLabel, mPad = pad, mAction = action });
				previousIsInvoke = true;
			}
		}
		// If some instruction between the previous try-range and the end of the function may throw, create a call-site entry with no landing pad for the
		// region following the try-range.
		if (mayThrow)
			sites.Add(.() { mBegin = lastLabel });
	}

	void Comment(StringView text) => mStreamer.AddComment(text);

	/// Emits a DW_EH_PE_ constant.
	void EmitEncoding(int encoding, StringView description)
	{
		if (mStreamer.IsVerboseAsm)
		{
			let text = scope String();
			if (encoding == MCDwarf.DW_EH_PE_omit)
				text.Append(" omit");
			else if (encoding == MCDwarf.DW_EH_PE_absptr)
				text.Append(" absptr");
			else
			{
				if ((encoding & MCDwarf.DW_EH_PE_indirect) != 0)
					text.Append(" indirect");
				if ((encoding & 0x70) == MCDwarf.DW_EH_PE_pcrel)
					text.Append(" pcrel");
				switch (encoding & 15)
				{
				case MCDwarf.DW_EH_PE_uleb128: text.Append(" uleb128");
				case MCDwarf.DW_EH_PE_udata4: text.Append(" udata4");
				case MCDwarf.DW_EH_PE_udata8: text.Append(" udata8");
				case MCDwarf.DW_EH_PE_sdata4: text.Append(" sdata4");
				case MCDwarf.DW_EH_PE_sdata8: text.Append(" sdata8");
				default:
				}
			}
			Comment(scope $"{description} Encoding ={text}");
		}
		mStreamer.EmitInt8((.)encoding);
	}

	void EmitDifference(MCSymbol hi, MCSymbol lo) => mStreamer.EmitULEB128Value(MCBinaryExpr.CreateSub(hi, lo, mContext));

	static int GetEncodedSize(int encoding)
	{
		switch (encoding & 7)
		{
		case MCDwarf.DW_EH_PE_absptr, MCDwarf.DW_EH_PE_udata8: return 8;
		case MCDwarf.DW_EH_PE_udata4: return 4;
		default: Runtime.FatalError("Invalid encoded value.");
		}
	}

	/// Emits the landing pads and actions of a function, see "The LSDA" in the Itanium C++ ABI's exception handling supplement.
	void EmitTable(MachineFunction func, List<Action> actions, List<CallSite> sites)
	{
		let isVerbose = mStreamer.IsVerboseAsm;
		let hasTypes = !func.mTypeInfos.IsEmpty || !func.mFilterIDs.IsEmpty;
		let functionBegin = mPrinter.mFunctionBegin;
		mStreamer.SwitchSection(mObjectFile.GetLSDASection(func.mSource));
		mStreamer.EmitValueToAlignment(4);
		mStreamer.EmitLabel(mContext.GetOrCreateSymbol(scope $"GCC_except_table{func.mNumber}"));
		let sitesEnd = mContext.CreateTempSymbol("cst_end");
		let typeBase = hasTypes ? mContext.CreateTempSymbol("ttbase") : null;
		mStreamer.EmitLabel(mTable);
		EmitEncoding(MCDwarf.DW_EH_PE_omit, "@LPStart");
		EmitEncoding(hasTypes ? mObjectFile.mTypeEncoding : MCDwarf.DW_EH_PE_omit, "@TType");
		if (hasTypes)
		{
			// N.B.: There is a dependency loop between the size of the TTBase uleb128 here and the amount of padding before the aligned type table. The
			// assembler must sometimes pad this uleb128 or insert extra padding before the type table.
			let reference = mContext.CreateTempSymbol("ttbaseref");
			EmitDifference(typeBase, reference);
			mStreamer.EmitLabel(reference);
		}
		let sitesBegin = mContext.CreateTempSymbol("cst_begin");
		EmitEncoding(MCDwarf.DW_EH_PE_uleb128, "Call site");
		EmitDifference(sitesEnd, sitesBegin);
		mStreamer.EmitLabel(sitesBegin);
		for (let site in sites)
		{
			let begin = site.mBegin ?? functionBegin, end = site.mEnd ?? mPrinter.mFunctionEnd;
			// Offset of the call site relative to the start of the procedure.
			if (isVerbose)
				Comment(scope $">> Call Site {@site.Index + 1} <<");
			EmitDifference(begin, functionBegin);
			if (isVerbose)
				Comment(scope $"  Call between {begin.mName} and {end.mName}");
			EmitDifference(end, begin);
			// Offset of the landing pad relative to the start of the landing pad fragment.
			if (site.mPad == null)
			{
				Comment("    has no landing pad");
				mStreamer.EmitIntValue(0, 1);
			}
			else
			{
				if (isVerbose)
					Comment(scope $"    jumps to {site.mPad.mLabel.mName}");
				EmitDifference(site.mPad.mLabel, functionBegin);
			}
			// Offset of the first associated action record, relative to the start of the action table. This value is biased by 1 (1 indicates the start of
			// the action table), and 0 indicates that there are no actions.
			if (site.mAction == 0)
				Comment("  On action: cleanup");
			else if (isVerbose)
				Comment(scope $"  On action: {(site.mAction - 1) / 2 + 1}");
			mStreamer.EmitULEB128IntValue((.)site.mAction);
		}
		mStreamer.EmitLabel(sitesEnd);
		for (let action in actions)
		{
			if (isVerbose)
			{
				// Emit comments that decode the action table.
				Comment(scope $">> Action Record {@action.Index + 1} <<");
				if (action.mTypeID > 0)
					Comment(scope $"  Catch TypeInfo {action.mTypeID}");
				else if (action.mTypeID < 0)
					Comment(scope $"  Filter TypeInfo {action.mTypeID}");
				else
					Comment("  Cleanup");
			}
			// Used by the runtime to match the type of the thrown exception to the type of the catch clauses or the types in the exception specification.
			mStreamer.EmitSLEB128IntValue(action.mTypeID);
			// Self-relative signed displacement in bytes of the next action record, or 0 if there is no next action record.
			if (action.mPrevious == -1)
				Comment("  No further actions");
			else if (isVerbose)
				Comment(scope $"  Continue to action {action.mPrevious + 1}");
			mStreamer.EmitSLEB128IntValue(action.mNextAction);
		}
		if (hasTypes)
		{
			mStreamer.EmitValueToAlignment(4);
			EmitTypes(func, typeBase);
		}
		mStreamer.EmitValueToAlignment(4);
	}

	void EmitTypes(MachineFunction func, MCSymbol typeBase)
	{
		let isVerbose = mStreamer.IsVerboseAsm;
		// Emit the Catch TypeInfos.
		if (isVerbose && !func.mTypeInfos.IsEmpty)
		{
			Comment(">> Catch TypeInfos <<");
			mStreamer.AddBlankLine();
		}
		let size = GetEncodedSize(mObjectFile.mTypeEncoding);
		for (int i = func.mTypeInfos.Count - 1; i >= 0; i--)
		{
			if (isVerbose)
				Comment(scope $"TypeInfo {i + 1}");
			// Null stands for any type.
			if (func.mTypeInfos[i] == null)
				mStreamer.EmitIntValue(0, size);
			else
				mStreamer.EmitValue(mObjectFile.GetTypeReference(func.mTypeInfos[i], mStreamer), size);
		}
		mStreamer.EmitLabel(typeBase);
		// Emit the Exception Specifications.
		if (isVerbose && !func.mFilterIDs.IsEmpty)
		{
			Comment(">> Filter TypeInfos <<");
			mStreamer.AddBlankLine();
		}
		for (let id in func.mFilterIDs)
		{
			if (isVerbose && (id != 0))
				Comment(scope $"FilterInfo {-1 - @id.Index}");
			mStreamer.EmitULEB128IntValue((.)id);
		}
	}

	/// Emits the pointers to personality functions.
	public void EndModule()
	{
		if ((mObjectFile.mPersonalityEncoding & 0x80) != MCDwarf.DW_EH_PE_indirect)
			return;
		for (let personality in mPersonalities)
			mObjectFile.EmitPersonalityValue(mStreamer, mObjectFile.GetSymbol(personality));
	}
}
