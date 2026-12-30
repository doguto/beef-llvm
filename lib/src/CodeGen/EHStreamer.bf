// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/{EHStreamer,DwarfCFIException}.cpp: the tables that describe landing pads to the runtime
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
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

	const int cPersonalityEncoding = MCDwarf.DW_EH_PE_indirect | MCDwarf.DW_EH_PE_pcrel | MCDwarf.DW_EH_PE_sdata4;
	const int cLSDAEncoding = MCDwarf.DW_EH_PE_pcrel | MCDwarf.DW_EH_PE_sdata4;
	const int cTypeEncoding = MCDwarf.DW_EH_PE_indirect | MCDwarf.DW_EH_PE_pcrel | MCDwarf.DW_EH_PE_sdata4;

	AsmPrinter mPrinter;
	MCStreamer mStreamer;
	MCContext mContext;
	List<GlobalValue> mPersonalities = new .() ~ delete _;
	/// Types that tables refer to through a pointer.
	List<GlobalValue> mStubs = new .() ~ delete _;

	MCSymbol mFunctionBegin;
	MCSymbol mTable;
	int mNumTables;

	public this(AsmPrinter printer)
	{
		mPrinter = printer;
		mStreamer = printer.mStreamer;
		mContext = printer.mContext;
	}

	/// Personalities that do nothing for functions without landing pads.
	static bool IsNoOpWithoutInvoke(StringView name)
	{
		switch (name)
		{
		case "__gnat_eh_personality", "__gxx_personality_v0", "__gxx_personality_seh0", "__gxx_personality_sj0", "__gcc_personality_v0",
			"__gcc_personality_seh0", "__gcc_personality_sj0", "__objc_personality_v0", "_except_handler3", "_except_handler4",
			"__C_specific_handler", "__CxxFrameHandler3", "ProcessCLRException", "rust_eh_personality", "__gxx_wasm_personality_v0":
			return true;
		default: return false;
		}
	}

	public void BeginFunction(MachineFunction func)
	{
		mTable = null;
		let source = func.mSource;
		let personality = source.Personality as GlobalValue;
		if (personality == null)
			return;
		let needsTable = !source.mAttributes.HasFn(.NoUnwind) || source.mAttributes.HasFn(.UWTable);
		if (func.mLandingPads.IsEmpty && (IsNoOpWithoutInvoke(personality.Name) || !needsTable))
			return;
		if (!mPersonalities.Contains(personality))
			mPersonalities.Add(personality);
		mStreamer.EmitCFIPersonality(GetPersonalityReference(personality), cPersonalityEncoding);
		mTable = mContext.CreateTempSymbol("exception");
		mStreamer.EmitCFILsda(mTable, cLSDAEncoding);
		mFunctionBegin = mContext.CreateTempSymbol("func_begin");
		mStreamer.EmitLabel(mFunctionBegin);
	}

	MCSymbol GetPersonalityReference(GlobalValue personality) => mContext.GetOrCreateSymbol(scope $"DW.ref.{mPrinter.GetSymbol(personality).mName}");

	public void EndFunction(MachineFunction func, MCSymbol end)
	{
		if (mTable == null)
			return;
		let pads = scope List<LandingPadInfo>();
		for (let pad in func.mLandingPads)
		{
			if (pad.mLabel != null)
				pads.Add(pad);
		}
		// Similar lists of types next to each other share more of their actions.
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
		EmitTable(func, end, actions, sites);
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

	static bool CannotThrow(MachineInstr call)
	{
		for (let operand in ref call.mOperands)
		{
			if (operand.mKind == .Global)
			{
				let callee = operand.Object as IRFunction;
				return (callee != null) && callee.mAttributes.HasFn(.NoUnwind);
			}
		}
		return false;
	}

	/// Calls that may throw but have no landing pad need an entry too, or the runtime terminates the program.
	void ComputeCallSites(MachineFunction func, List<LandingPadInfo> pads, List<int> firstActions, List<CallSite> sites)
	{
		let ranges = scope Dictionary<MCSymbol, (int mPad, int mRange)>();
		for (let pad in pads)
		{
			for (let range in pad.mRanges)
				ranges[range.mBegin] = (@pad.Index, @range.Index);
		}
		MCSymbol lastLabel = null;
		bool mayThrow = false, previousIsInvoke = false;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.Opcode != TargetOpcode.EH_LABEL)
				{
					if (inst.mDesc.IsCall && !CannotThrow(inst))
						mayThrow = true;
					continue;
				}
				let begin = (MCSymbol)inst[0].Object;
				if (begin == lastLabel)
					mayThrow = false;
				if (!ranges.TryGetValue(begin, let place))
					continue;
				let pad = pads[place.mPad];
				if (mayThrow)
				{
					sites.Add(.() { mBegin = lastLabel, mEnd = begin });
					previousIsInvoke = false;
				}
				lastLabel = pad.mRanges[place.mRange].mEnd;
				let action = firstActions[place.mPad];
				if (previousIsInvoke && (sites.Back.mPad == pad) && (sites.Back.mAction == action))
				{
					sites[sites.Count - 1].mEnd = lastLabel;
					continue;
				}
				sites.Add(.() { mBegin = begin, mEnd = lastLabel, mPad = pad, mAction = action });
				previousIsInvoke = true;
			}
		}
		if (mayThrow)
			sites.Add(.() { mBegin = lastLabel });
	}

	void EmitDifference(MCSymbol hi, MCSymbol lo) => mStreamer.EmitULEB128Value(MCBinaryExpr.CreateSub(hi, lo, mContext));

	void EmitTable(MachineFunction func, MCSymbol functionEnd, List<Action> actions, List<CallSite> sites)
	{
		let hasTypes = !func.mTypeInfos.IsEmpty || !func.mFilterIDs.IsEmpty;
		mStreamer.SwitchSection(mPrinter.mObjectFile.GetLSDASection(func.mSource));
		mStreamer.EmitValueToAlignment(4);
		mStreamer.EmitLabel(mContext.GetOrCreateSymbol(scope $"GCC_except_table{mNumTables++}"));
		mStreamer.EmitLabel(mTable);
		mStreamer.EmitInt8(MCDwarf.DW_EH_PE_omit);
		let sitesEnd = mContext.CreateTempSymbol("cst_end");
		MCSymbol typeBase = null;
		mStreamer.EmitInt8((.)(hasTypes ? cTypeEncoding : MCDwarf.DW_EH_PE_omit));
		if (hasTypes)
		{
			typeBase = mContext.CreateTempSymbol("ttbase");
			let reference = mContext.CreateTempSymbol("ttbaseref");
			EmitDifference(typeBase, reference);
			mStreamer.EmitLabel(reference);
		}
		let sitesBegin = mContext.CreateTempSymbol("cst_begin");
		mStreamer.EmitInt8(MCDwarf.DW_EH_PE_uleb128);
		EmitDifference(sitesEnd, sitesBegin);
		mStreamer.EmitLabel(sitesBegin);
		for (let site in sites)
		{
			let begin = site.mBegin ?? mFunctionBegin;
			EmitDifference(begin, mFunctionBegin);
			EmitDifference(site.mEnd ?? functionEnd, begin);
			if (site.mPad != null)
				EmitDifference(site.mPad.mLabel, mFunctionBegin);
			else
				mStreamer.EmitULEB128IntValue(0);
			mStreamer.EmitULEB128IntValue((.)site.mAction);
		}
		mStreamer.EmitLabel(sitesEnd);
		for (let action in actions)
		{
			mStreamer.EmitSLEB128IntValue(action.mTypeID);
			mStreamer.EmitSLEB128IntValue(action.mNextAction);
		}
		if (hasTypes)
		{
			mStreamer.EmitValueToAlignment(4);
			for (int i = func.mTypeInfos.Count - 1; i >= 0; i--)
				EmitTypeReference(func.mTypeInfos[i]);
			mStreamer.EmitLabel(typeBase);
			for (let id in func.mFilterIDs)
				mStreamer.EmitULEB128IntValue((.)id);
		}
		mStreamer.EmitValueToAlignment(4);
	}

	MCSymbol GetStub(GlobalValue global) =>
		mContext.GetOrCreateSymbol(scope $"{mContext.mAsmInfo.mPrivateGlobalPrefix}{mPrinter.GetSymbol(global).mName}.DW.stub");

	/// Null stands for any type.
	void EmitTypeReference(GlobalValue global)
	{
		if (global == null)
		{
			mStreamer.EmitInt32(0);
			return;
		}
		if (!mStubs.Contains(global))
			mStubs.Add(global);
		let here = mContext.CreateTempSymbol();
		mStreamer.EmitLabel(here);
		mStreamer.EmitAbsoluteSymbolDiff(GetStub(global), here, 4);
	}

	/// Emits the pointers that the tables of all functions refer to.
	public void EndModule()
	{
		if (!mStubs.IsEmpty)
		{
			mStreamer.SwitchSection(mContext.ObjectFileInfo.DataSection);
			mStreamer.EmitValueToAlignment(8);
			for (let global in mStubs)
			{
				mStreamer.EmitLabel(GetStub(global));
				mStreamer.EmitSymbolValue(mPrinter.GetSymbol(global), 8);
			}
		}
		for (let personality in mPersonalities)
		{
			let label = GetPersonalityReference(personality);
			mStreamer.EmitSymbolAttribute(label, .Hidden);
			mStreamer.EmitSymbolAttribute(label, .Weak);
			mStreamer.SwitchSection(mContext.GetELFSection(scope $".data.{label.mName}", ELF.SHT_PROGBITS, ELF.SHF_ALLOC | ELF.SHF_WRITE | ELF.SHF_GROUP, 0,
				label.mName, true));
			mStreamer.EmitValueToAlignment(8);
			mStreamer.EmitSymbolAttribute(label, .TypeObject);
			mStreamer.EmitELFSize(label, MCConstantExpr.Create(8, mContext));
			mStreamer.EmitLabel(label);
			mStreamer.EmitSymbolValue(mPrinter.GetSymbol(personality), 8);
		}
	}
}
