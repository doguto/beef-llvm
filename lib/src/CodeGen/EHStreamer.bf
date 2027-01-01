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

	protected AsmPrinter mPrinter;
	protected MCStreamer mStreamer;
	protected MCContext mContext;
	protected TargetLoweringObjectFile mObjectFile;
	List<GlobalValue> mPersonalities = new .() ~ delete _;

	/// Whether functions register themselves with the unwinder. Then their tables list calls by number, and there is no frame information.
	bool IsSjLj => mPrinter.mMachine.mOptions.mExceptionModel == .SjLj;

	bool mHasFrame;
	bool mHasSections;
	/// The one of the current function if it needs a table, or null.
	protected GlobalValue mPersonality;
	/// The label of the table of each section.
	protected Dictionary<MBBSectionID, MCSymbol> mTables = new .() ~ delete _;

	/// The calls in a section, which have a table of their own.
	struct CallSiteRange
	{
		public MBBSectionID mSection;
		public int mFirst;
		/// Behind the last one.
		public int mEnd;
		/// Whether this has the landing pads.
		public bool mHasPads;
	}

	MCSymbol GetTable(MBBSectionID section)
	{
		if (!mTables.TryGetValue(section, var table))
		{
			table = mContext.CreateTempSymbol("exception");
			mTables[section] = table;
		}
		return table;
	}

	public this(AsmPrinter printer)
	{
		mPrinter = printer;
		mStreamer = printer.mStreamer;
		mContext = printer.mContext;
		mObjectFile = printer.mObjectFile;
	}

	public virtual void BeginFunction(MachineFunction func)
	{
		mPersonality = null;
		mTables.Clear();
		let source = func.mSource;
		let needsTable = AsmPrinter.NeedsUnwindTable(source);
		let personality = source.Personality?.StripPointerCasts() as GlobalValue;
		// If any landing pads survive, we need an EH table.
		let hasPersonality = (personality != null) && (!func.mLandingPads.IsEmpty || (!EHPersonality.Classify(personality).IsNoOpWithoutInvoke && needsTable));
		mHasFrame = !IsSjLj && (hasPersonality || (mPrinter.GetCFISection(source) != .None));
		if (hasPersonality)
		{
			mPersonality = personality;
			if (!IsSjLj && !mPersonalities.Contains(personality))
				mPersonalities.Add(personality);
		}
		if (mHasFrame)
			StartFrame((func.FirstBlock != null) ? func.FirstBlock.mSection : MBBSectionID(.Default));
	}

	void StartFrame(MBBSectionID section)
	{
		if (!mHasSections)
		{
			// If we don't say anything it implies `.cfi_sections .eh_frame`, so we chose not to be verbose in that case. And with
			// `ForceDwarfFrameSection`, we should always emit .debug_frame.
			if ((mPrinter.mCFISection == .Debug) || mPrinter.mMachine.mOptions.mForceDwarfFrameSection)
				mStreamer.EmitCFISections(mPrinter.mCFISection == .EH, true);
			mHasSections = true;
		}
		mStreamer.EmitCFIStartProc();
		if (mPersonality == null)
			return;
		mStreamer.EmitCFIPersonality(mObjectFile.GetPersonalityReference(mPersonality), mObjectFile.mPersonalityEncoding);
		mStreamer.EmitCFILsda(GetTable(section), mObjectFile.mLSDAEncoding);
	}

	/// Called at the start of a block with a section of its own.
	public virtual void BeginSection(MachineBasicBlock block)
	{
		if (mHasFrame)
			StartFrame(block.mSection);
	}

	/// Called behind the last instruction of each section.
	public virtual void BeginFunclet(MachineBasicBlock block)
	{
	}

	public virtual void EndFunclet()
	{
	}

	public virtual void EndFrame()
	{
		if (mHasFrame)
			mStreamer.EmitCFIEndProc();
	}

	public virtual void EndFunction(MachineFunction func)
	{
		if (mPersonality == null)
			return;
		let pads = scope List<LandingPadInfo>();
		for (let pad in func.mLandingPads)
		{
			// If a landing-pad has an associated label, but the label wasn't ever emitted, then skip it. (This can occur if the landingpad's MBB was
			// deleted).
			if ((pad.mLabel == null) || pad.mLabel.IsDefined)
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
		let ranges = scope List<CallSiteRange>();
		ComputeCallSites(func, pads, firstActions, sites, ranges);
		EmitTable(func, actions, sites, ranges);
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
	protected static bool CannotThrow(MachineInstr call)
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
	void ComputeCallSites(MachineFunction func, List<LandingPadInfo> pads, List<int> firstActions, List<CallSite> sites, List<CallSiteRange> parts)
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
			// We start a call-site range upon function entry and at the beginning of every basic block section.
			if (block.IsEntry || block.mIsBeginSection)
			{
				parts.Add(.() { mSection = block.mSection, mFirst = sites.Count });
				previousIsInvoke = false;
				mayThrow = false;
				lastLabel = null;
			}
			if (block.mIsEHPad)
				parts[parts.Count - 1].mHasPads = true;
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
				if (mayThrow && !IsSjLj)
				{
					sites.Add(.() { mBegin = lastLabel, mEnd = begin });
					previousIsInvoke = false;
				}
				lastLabel = pad.mRanges[place.mRange].mEnd;
				if (pad.mLabel == null)
				{
					// Leave a gap: the runtime ends the program there.
					previousIsInvoke = false;
					continue;
				}
				let action = firstActions[place.mPad];
				if (IsSjLj)
				{
					// SjLj EH must maintain the call sites in the order assigned to them by the SjLjPrepare pass.
					let number = func.mCallSiteBeginLabels[begin];
					while (sites.Count < number)
						sites.Add(default);
					sites[number - 1] = .() { mBegin = begin, mEnd = lastLabel, mPad = pad, mAction = action };
					previousIsInvoke = true;
					continue;
				}
				// Try to merge with the previous call-site.
				if (previousIsInvoke && (sites.Back.mPad == pad) && (sites.Back.mAction == action))
				{
					sites[sites.Count - 1].mEnd = lastLabel;
					continue;
				}
				sites.Add(.() { mBegin = begin, mEnd = lastLabel, mPad = pad, mAction = action });
				previousIsInvoke = true;
			}
			// We end the call-site range upon function exit and at the end of every basic block section.
			if ((block.mNext != null) && !block.mIsEndSection)
				continue;
			// If some instruction between the previous try-range and the end of the function may throw, create a call-site entry with no landing pad for the
			// region following the try-range.
			if (mayThrow && !IsSjLj)
			{
				sites.Add(.() { mBegin = lastLabel });
				mayThrow = false;
			}
			parts[parts.Count - 1].mEnd = sites.Count;
		}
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

	int GetEncodedSize(int encoding)
	{
		switch (encoding & 7)
		{
		case MCDwarf.DW_EH_PE_absptr: return mContext.mAsmInfo.mCodePointerSize;
		case MCDwarf.DW_EH_PE_udata8: return 8;
		case MCDwarf.DW_EH_PE_udata4: return 4;
		default: Runtime.FatalError("Invalid encoded value.");
		}
	}

	/// Emits the offset of the type table and the length of the call-site table, which the assembler computes.
	void EmitLengthsAsDifferences(MCSymbol typeBase, MCSymbol sitesEnd)
	{
		EmitEncoding((typeBase != null) ? mObjectFile.mTypeEncoding : MCDwarf.DW_EH_PE_omit, "@TType");
		if (typeBase != null)
		{
			// N.B.: There is a dependency loop between the size of the TTBase uleb128 here and the amount of padding before the aligned type table. The
			// assembler must sometimes pad this uleb128 or insert extra padding before the type table.
			let reference = mContext.CreateTempSymbol("ttbaseref");
			EmitDifference(typeBase, reference);
			mStreamer.EmitLabel(reference);
		}
		let sitesBegin = mContext.CreateTempSymbol("cst_begin");
		EmitEncoding(IsSjLj ? MCDwarf.DW_EH_PE_udata4 : MCDwarf.DW_EH_PE_uleb128, "Call site");
		EmitDifference(sitesEnd, sitesBegin);
		mStreamer.EmitLabel(sitesBegin);
	}

	/// The same for assemblers that cannot do that.
	void EmitComputedLengths(MachineFunction func, List<Action> actions, List<CallSite> sites)
	{
		var sitesSize = 0;
		// Each entry has 3 fields of 4 bytes, or its number, and the action.
		for (let site in sites)
			sitesSize += (IsSjLj ? GetULEB128Size((.)@site.Index) : 12) + GetULEB128Size((.)site.mAction);
		let hasTypes = HasTypes(func);
		EmitEncoding(hasTypes ? mObjectFile.mTypeEncoding : MCDwarf.DW_EH_PE_omit, "@TType");
		if (hasTypes)
		{
			var actionsSize = 0;
			for (let action in actions)
				actionsSize += GetSLEB128Size(action.mTypeID) + GetSLEB128Size(action.mNextAction);
			let sizeBeforeTypes = 1 + GetULEB128Size((.)sitesSize) + sitesSize + actionsSize;
			let size = sizeBeforeTypes + GetEncodedSize(mObjectFile.mTypeEncoding) * func.mTypeInfos.Count;
			let sizeBytes = GetULEB128Size((.)size);
			// The types start at a multiple of 4.
			let place = 2 + sizeBytes + sizeBeforeTypes;
			var alignedSize = size + (4 - place % 4) % 4;
			let alignedBytes = GetULEB128Size((.)alignedSize);
			// If the length itself takes a byte more, there is a byte less to fill.
			if (alignedBytes > sizeBytes)
				alignedSize--;
			mStreamer.EmitULEB128IntValue((.)alignedSize, alignedBytes);
		}
		EmitEncoding(MCDwarf.DW_EH_PE_udata4, "Call site");
		mStreamer.EmitULEB128IntValue((.)sitesSize);
	}

	static bool HasTypes(MachineFunction func) => !func.mTypeInfos.IsEmpty || !func.mFilterIDs.IsEmpty;

	/// Emits an offset in the table of call sites.
	void EmitSiteOffset(MCSymbol hi, MCSymbol lo)
	{
		if (CodeGenTuning.sUsesLEB128Directives)
			EmitDifference(hi, lo);
		else
			mStreamer.EmitAbsoluteSymbolDiff(hi, lo, 4);
	}

	/// Emits the table for the calls of a section. The start of the landing pads is null if it is that of the function, or if there are none.
	void EmitCallSites(MachineFunction func, List<Action> actions, CallSiteRange part, List<CallSite> sites, MCSymbol typeBase, MCSymbol sitesEnd, MCSymbol explicitPadBegin, MCSymbol padBegin)
	{
		let isVerbose = mStreamer.IsVerboseAsm;
		let range = mPrinter.GetSectionRange(part.mSection);
		let sectionBegin = range.mBegin, sectionEnd = range.mEnd;
		// The first range is already aligned due to the exception table alignment.
		if (part.mFirst != 0)
			mStreamer.EmitValueToAlignment(4);
		mStreamer.EmitLabel(GetTable(part.mSection));
		if (explicitPadBegin == null)
			EmitEncoding(MCDwarf.DW_EH_PE_omit, "@LPStart");
		else if (!mPrinter.mMachine.IsPositionIndependent)
		{
			// For non-PIC we can simply use the absolute value.
			EmitEncoding(MCDwarf.DW_EH_PE_absptr, "@LPStart");
			mStreamer.EmitSymbolValue(explicitPadBegin, mContext.mAsmInfo.mCodePointerSize);
		}
		else
		{
			EmitEncoding(MCDwarf.DW_EH_PE_pcrel, "@LPStart");
			let place = mContext.CreateTempSymbol();
			mStreamer.EmitLabel(place);
			mStreamer.EmitValue(MCBinaryExpr.CreateSub(explicitPadBegin, place, mContext), mContext.mAsmInfo.mCodePointerSize);
		}
		if (!CodeGenTuning.sUsesLEB128Directives)
			EmitComputedLengths(func, actions, sites);
		else
			EmitLengthsAsDifferences(typeBase, sitesEnd);
		for (int index = part.mFirst; index < part.mEnd; index++)
		{
			let site = sites[index];
			let begin = site.mBegin ?? sectionBegin, end = site.mEnd ?? sectionEnd;
			// Offset of the call site relative to the start of the procedure.
			if (isVerbose)
				Comment(scope $">> Call Site {index + 1} <<");
			EmitSiteOffset(begin, sectionBegin);
			if (isVerbose)
				Comment(scope $"  Call between {begin.mName} and {end.mName}");
			EmitSiteOffset(end, begin);
			// Offset of the landing pad relative to the start of the landing pad fragment.
			if (site.mPad == null)
			{
				Comment("    has no landing pad");
				mStreamer.EmitIntValue(0, CodeGenTuning.sUsesLEB128Directives ? 1 : 4);
			}
			else
			{
				if (isVerbose)
					Comment(scope $"    jumps to {site.mPad.mLabel.mName}");
				EmitSiteOffset(site.mPad.mLabel, padBegin);
			}
			// Offset of the first associated action record, relative to the start of the action table. This value is biased by 1 (1 indicates the start of
			// the action table), and 0 indicates that there are no actions.
			if (site.mAction == 0)
				Comment("  On action: cleanup");
			else if (isVerbose)
				Comment(scope $"  On action: {(site.mAction - 1) / 2 + 1}");
			mStreamer.EmitULEB128IntValue((.)site.mAction);
		}
	}

	/// Emits the table for the SjLj model.
	void EmitNumberedCallSites(MachineFunction func, List<Action> actions, List<CallSite> sites, MCSymbol typeBase, MCSymbol sitesEnd)
	{
		let isVerbose = mStreamer.IsVerboseAsm;
		mStreamer.EmitLabel(GetTable(func.FirstBlock.mSection));
		EmitEncoding(MCDwarf.DW_EH_PE_omit, "@LPStart");
		if (!CodeGenTuning.sUsesLEB128Directives)
			EmitComputedLengths(func, actions, sites);
		else
			EmitLengthsAsDifferences(typeBase, sitesEnd);
		for (let site in sites)
		{
			// Index of the call site entry.
			if (isVerbose)
			{
				Comment(scope $">> Call Site {@site.Index} <<");
				Comment(scope $"  On exception at call site {@site.Index}");
			}
			mStreamer.EmitULEB128IntValue((.)@site.Index);
			// Offset of the first associated action record, relative to the start of the action table. This value is biased by 1 (1 indicates the start of
			// the action table), and 0 indicates that there are no actions.
			if (site.mAction == 0)
				Comment("  Action: cleanup");
			else if (isVerbose)
				Comment(scope $"  Action: {(site.mAction - 1) / 2 + 1}");
			mStreamer.EmitULEB128IntValue((.)site.mAction);
		}
	}

	/// Emits the landing pads and actions of a function, see "The LSDA" in the Itanium C++ ABI's exception handling supplement.
	void EmitTable(MachineFunction func, List<Action> actions, List<CallSite> sites, List<CallSiteRange> parts)
	{
		let isVerbose = mStreamer.IsVerboseAsm;
		if (!CodeGenTuning.sUsesLEB128Directives && (parts.Count > 1))
			CodeGenError.Fatal("-fbasic-block-sections is not yet supported on platforms that do not have general LEB128 directive support.");
		let hasTypes = HasTypes(func);
		if (let section = mObjectFile.GetLSDASection(func.mSource))
			mStreamer.SwitchSection(section);
		mStreamer.EmitValueToAlignment(4);
		mStreamer.EmitLabel(mContext.GetOrCreateSymbol(scope $"GCC_except_table{func.mNumber}"));
		let sitesEnd = mContext.CreateTempSymbol((parts.Count > 1) ? "action_table_base" : "cst_end");
		let typeBase = hasTypes ? mContext.CreateTempSymbol("ttbase") : null;
		// All landing pads are in one section, whose start their offsets count from.
		int padPart = -1;
		for (let part in parts)
		{
			if (part.mHasPads)
				padPart = @part.Index;
		}
		let padBegin = (padPart >= 0) ? mPrinter.GetSectionRange(parts[padPart].mSection).mBegin : null;
		if (IsSjLj)
			EmitNumberedCallSites(func, actions, sites, typeBase, sitesEnd);
		else for (let part in parts)
			EmitCallSites(func, actions, part, sites, typeBase, sitesEnd, (parts.Count > 1) ? padBegin : null, padBegin);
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
			if (isVerbose && ((int32)id < 0))
				Comment(scope $"FilterInfo {-1 - @id.Index}");
			mStreamer.EmitULEB128IntValue((.)id);
		}
	}

	/// Emits the pointers to personality functions.
	public virtual void EndModule()
	{
		if ((mObjectFile.mPersonalityEncoding & 0x80) != MCDwarf.DW_EH_PE_indirect)
			return;
		for (let personality in mPersonalities)
			mObjectFile.EmitPersonalityValue(mStreamer, mObjectFile.GetSymbol(personality));
	}
}
