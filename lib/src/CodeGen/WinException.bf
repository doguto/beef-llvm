// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/WinException.cpp and llvm/lib/CodeGen/EHContGuardTargets.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Emits what the unwinder of Windows needs.
class WinException : EHStreamer
{
	/// Top-level state used to represent unwind to caller
	const int32 cNullState = -1;

	struct InvokeStateChange
	{
		/// EH label immediately after the last invoke in the previous state, or null if the previous state was the null state.
		public MCSymbol mPreviousEnd;
		/// EH label immediately before the first invoke in the new state, or null if the new state is the null state.
		public MCSymbol mNewStart;
		/// State of the invoke behind the start, or cNullState to indicate the presence of calls which may unwind to caller.
		public int32 mNewState;
	}

	/// Part of a method that a handler of CoreCLR protects.
	struct ClrClause
	{
		public MCSymbol mStart, mEnd;
		/// Index of handler protecting the protected region
		public int32 mState;
		/// Index of funclet enclosing the protected region
		public int32 mEnclosingState;
	}

	bool mEmitsMoves, mEmitsPersonality, mEmitsLSDA;
	/// The first block of the current function or funclet, or null if there is nothing to end.
	MachineBasicBlock mFuncletEntry;
	MCSection mTextSection;
	MachineFunction mFunc;
	EHPersonality mKind;
	/// The targets of exception handling in all functions, for the guard.
	List<MCSymbol> mEHContTargets = new .() ~ delete _;

	public this(AsmPrinter printer) : base(printer)
	{
	}

	bool UsesWindowsCFI => mContext.mAsmInfo.UsesWindowsCFI;
	StringView LinkageName => DwarfDebug.DropManglingEscape(mFunc.mSource.Name);

	public override void BeginFunction(MachineFunction func)
	{
		let source = func.mSource;
		mFunc = func;
		mEmitsMoves = false;
		mEmitsPersonality = false;
		mEmitsLSDA = false;
		mFuncletEntry = null;
		mTextSection = null;
		mPersonality = null;
		mTables.Clear();
		let needsTable = AsmPrinter.NeedsUnwindTable(source);
		mEmitsMoves = UsesWindowsCFI && needsTable && func.mHasWinCFI;
		let personality = source.Personality?.StripPointerCasts() as IRFunction;
		mKind = (source.Personality != null) ? EHPersonality.Classify(personality) : EHPersonality.Unknown;
		// If any landing pads survive, we need an EH table.
		mEmitsPersonality = ((source.Personality != null) && !mKind.IsNoOpWithoutInvoke && needsTable) ||
			((!func.mLandingPads.IsEmpty || func.mHasEHFunclets) && (personality != null));
		mEmitsLSDA = mEmitsPersonality;
		// If we're not using CFI, we don't want the CFI or the personality, but we might want EH tables if we had EH pads.
		if (!UsesWindowsCFI)
		{
			if ((mKind == .MSVC_X86SEH) && !func.mHasEHFunclets)
				// If this is 32-bit SEH and we don't have any funclets (really invokes), make sure we emit the parent offset label. Some unreferenced filter
				// functions may still refer to it.
				EmitEHRegistrationOffsetLabel();
			mEmitsLSDA = func.mHasEHFunclets;
			mEmitsPersonality = false;
			return;
		}
		mPersonality = personality;
		BeginFunclet(func.FirstBlock, mPrinter.CurrentFunctionSymbol);
	}

	public override void BeginSection(MachineBasicBlock block)
	{
	}

	public override void EndFrame()
	{
	}

	public override void EndFunction(MachineFunction func)
	{
		if (!mEmitsPersonality && !mEmitsMoves && !mEmitsLSDA)
			return;
		EndFuncletCore();
		// The end of the funclet has emitted the necessary .xdata tables for table-based SEH.
		if ((mKind == .MSVC_TableSEH) && func.mHasEHFunclets)
			return;
		if (mEmitsPersonality || mEmitsLSDA)
		{
			mStreamer.PushSection();
			// Just switch sections to the right xdata section.
			mStreamer.SwitchSection(mStreamer.GetAssociatedXDataSection(mStreamer.mCurrentSection));
			// Emit the tables appropriate to the personality function in use. If we don't recognize the personality, assume it uses an Itanium-style LSDA.
			switch (mKind)
			{
			case .MSVC_TableSEH: EmitCSpecificHandlerTable();
			case .MSVC_X86SEH: EmitExceptHandlerTable();
			case .MSVC_CXX: EmitCXXFrameHandler3Table();
			case .CoreCLR: EmitCLRExceptionTable();
			default: base.EndFunction(func);
			}
			mStreamer.PopSection();
		}
		AddEHContTargets();
	}

	void AddEHContTargets()
	{
		if (!mFunc.mHasEHContTarget || (mFunc.mSource.mModule.GetModuleFlag("ehcontguard") == null))
			return;
		for (let block in mFunc.Blocks)
		{
			if (block.mIsEHContTarget)
				mEHContTargets.Add(block.EHContSymbol);
		}
	}

	public override void EndModule()
	{
		for (let func in mPrinter.mModule.mFunctions)
		{
			if (func.HasFnAttribute("safeseh"))
				mStreamer.EmitCOFFSafeSEH(mObjectFile.GetSymbol(func));
		}
		if (mEHContTargets.IsEmpty)
			return;
		// Emit the symbol index of each ehcont target.
		mStreamer.SwitchSection(mContext.ObjectFileInfo.GEHContSection);
		for (let symbol in mEHContTargets)
			mStreamer.EmitCOFFSymbolIndex(symbol);
	}

	// Funclets

	/// Gives catches and cleanups a name based off of their parent function and the number of their first block.
	MCSymbol GetFuncletSymbol(MachineBasicBlock block)
	{
		if (block == null)
			return null;
		Runtime.Assert(block.mIsEHFuncletEntry);
		return mContext.GetOrCreateSymbol(scope $"?{block.mIsCleanupFuncletEntry ? "dtor" : "catch"}${block.mNumber}@?0?{LinkageName}@4HA");
	}

	public override void BeginFunclet(MachineBasicBlock block) => BeginFunclet(block, null);

	void BeginFunclet(MachineBasicBlock block, MCSymbol name)
	{
		mFuncletEntry = block;
		var symbol = name;
		// If a symbol was not provided for the funclet, invent one.
		if (symbol == null)
		{
			symbol = GetFuncletSymbol(block);
			// Describe our funclet symbol as a function with internal linkage.
			mStreamer.BeginCOFFSymbolDef(symbol);
			mStreamer.EmitCOFFSymbolStorageClass(3);
			mStreamer.EmitCOFFSymbolType(2 << 4);
			mStreamer.EndCOFFSymbolDef();
			// We want our funclet's entry point to be aligned such that no nops will be present after the label.
			mPrinter.EmitAlignment(Math.Max(mFunc.mAlign, block.mAlign), mFunc.mSource);
			// Now that we've emitted the alignment directive, point at our funclet.
			mStreamer.EmitLabel(symbol);
		}
		if (mEmitsMoves || mEmitsPersonality)
		{
			mTextSection = mStreamer.mCurrentSection;
			mStreamer.EmitWinCFIStartProc(symbol);
		}
		// Do not emit .seh_handler directives for cleanup funclets. This means that cleanup funclets cannot handle exceptions.
		if (mEmitsPersonality && !block.mIsCleanupFuncletEntry)
			mStreamer.EmitWinEHHandler(mObjectFile.GetSymbol(mPersonality), true, true);
	}

	public override void EndFunclet() => EndFuncletCore();

	void EndFuncletCore()
	{
		// No funclet to process? Great, we have nothing to do.
		if (mFuncletEntry == null)
			return;
		if (mEmitsMoves || mEmitsPersonality)
		{
			if ((mKind == .MSVC_CXX) && mEmitsPersonality && !mFuncletEntry.mIsCleanupFuncletEntry)
			{
				// Emit an UNWIND_INFO struct describing the prologue.
				mStreamer.EmitWinEHHandlerData();
				// If this is a C++ catch funclet (or the parent function), emit a reference to the LSDA for the parent function.
				mStreamer.EmitValue(GetReference(mContext.GetOrCreateSymbol(scope $"$cppxdata${LinkageName}")), 4);
			}
			else if ((mKind == .MSVC_TableSEH) && mFunc.mHasEHFunclets && !mFuncletEntry.mIsEHFuncletEntry)
			{
				mStreamer.EmitWinEHHandlerData();
				// If this is the parent function in Win64 SEH, emit the LSDA immediately following .seh_handlerdata.
				EmitCSpecificHandlerTable();
			}
			else if (mEmitsPersonality || mEmitsLSDA)
				// No further info is written to the .xdata section right here, but at the end of the function.
				mStreamer.EmitWinEHHandlerData();
			// Each funclet adds all targets of the function again.
			AddEHContTargets();
			// Switch back to the funclet start .text section now that we are done writing to .xdata, and emit an .seh_endproc directive to mark the end of
			// the function.
			mStreamer.SwitchSection(mTextSection);
			mStreamer.EmitWinCFIEndProc();
		}
		// Let's make sure we don't try to end the same funclet twice.
		mFuncletEntry = null;
	}

	// Expressions

	/// Relative to the image in 64-bit code.
	MCExpr GetReference(MCSymbol symbol) => (symbol == null) ? MCConstantExpr.Create(0, mContext) :
		MCSymbolRefExpr.Create(symbol, mContext, UsesWindowsCFI ? mObjectFile.mImageRelativeSpecifier : 0);

	MCExpr GetReference(GlobalValue value) => (value == null) ? MCConstantExpr.Create(0, mContext) : GetReference(mObjectFile.GetSymbol(value));

	MCExpr GetLabel(MCSymbol label) => MCSymbolRefExpr.Create(label, mContext, mObjectFile.mImageRelativeSpecifier);

	MCExpr GetOffsetPlusOne(MCSymbol symbol, MCSymbol from) =>
		MCBinaryExpr.CreateAdd(MCBinaryExpr.CreateSub(symbol, from, mContext), MCConstantExpr.Create(1, mContext), mContext);

	int64 GetFrameIndexOffset(int32 index)
	{
		let lowering = mFunc.mFrameLowering;
		if (UsesWindowsCFI)
			return lowering.GetFrameIndexReferencePreferSP(mFunc, index, ?, true);
		// For 32-bit, offsets should be relative to the end of the EH registration node. For 64-bit, it's relative to SP at the end of the prologue.
		return lowering.GetFrameIndexReference(mFunc, index, ?) + mFunc.mWinEHInfo.mEHRegNodeEndOffset;
	}

	void EmitInt32(StringView comment, int64 value)
	{
		mStreamer.AddComment(comment);
		mStreamer.EmitInt32((uint64)value);
	}

	void EmitValue(StringView comment, MCExpr value)
	{
		mStreamer.AddComment(comment);
		mStreamer.EmitValue(value, 4);
	}

	// States

	static MachineBasicBlock GetFuncletEnd(MachineBasicBlock start)
	{
		var end = start.mNext;
		while ((end != null) && !end.mIsEHFuncletEntry)
			end = end.mNext;
		return end;
	}

	/// Finds all the invoke state changes in a function or funclet. Changes to the null state are reported whenever a call that may unwind to caller is
	/// encountered. The start and end of the range are treated as being in the null state even if there's not an unwind-to-caller call before the first invoke
	/// or after the last one.
	void GetStateChanges(MachineBasicBlock start, MachineBasicBlock end, int32 baseState, List<InvokeStateChange> changes)
	{
		var state = baseState;
		// The end of the last invoke.
		MCSymbol currentEnd = null;
		bool isInInvoke = false;
		for (var block = start; block != end; block = block.mNext)
		{
			for (let inst in block.Instructions)
			{
				if (!isInInvoke && (state != baseState) && inst.IsCall && !CannotThrow(inst))
				{
					// Indicate a change of state to the null state. We don't have start/end EH labels handy but the caller won't expect them for null state
					// regions.
					changes.Add(.() { mPreviousEnd = currentEnd, mNewStart = null, mNewState = baseState });
					state = baseState;
					currentEnd = null;
					continue;
				}
				// All other state changes are at EH labels before/after invokes.
				if (!inst.IsEHLabel)
					continue;
				let label = inst[0].Symbol;
				if (label == currentEnd)
				{
					isInInvoke = false;
					continue;
				}
				// Ignore EH labels that aren't the ones inserted before an invoke.
				if (!mFunc.mWinEHInfo.mLabelToStateMap.TryGetValue(label, let entry))
					continue;
				isInInvoke = true;
				if (entry.mState != state)
					changes.Add(.() { mPreviousEnd = currentEnd, mNewStart = label, mNewState = entry.mState });
				state = entry.mState;
				currentEnd = entry.mEnd;
			}
		}
		// Iteration hit the end of the range. Indicate a transition back to the null state.
		if (state != baseState)
			changes.Add(.() { mPreviousEnd = currentEnd, mNewStart = null, mNewState = baseState });
	}

	// Structured exception handling

	/// Emits the language-specific data that __C_specific_handler expects. This handler lives in the x64 Microsoft C runtime and allows catching or cleaning up
	/// after faults with __try, __except, and __finally. The typeinfo values are not really RTTI data, but pointers to filter functions that return an integer
	/// (1, 0, or -1) indicating how to handle the exception. For __finally blocks and other cleanups, the landing pad label is zero, and the filter function is
	/// actually a cleanup handler with the same prototype.
	void EmitCSpecificHandlerTable()
	{
		// Emit a label assignment with the SEH frame offset so we can use it for llvm.eh.recoverfp.
		mStreamer.EmitAssignment(mContext.GetOrCreateParentFrameOffsetSymbol(LinkageName), MCConstantExpr.Create(mFunc.mWinEHInfo.mSEHSetFrameOffset, mContext));
		// Use the assembler to compute the number of table entries through label difference and division.
		let begin = mContext.CreateTempSymbol("lsda_begin");
		let end = mContext.CreateTempSymbol("lsda_end");
		EmitValue("Number of call sites", MCBinaryExpr.Create(.Div, MCBinaryExpr.CreateSub(end, begin, mContext), MCConstantExpr.Create(16, mContext), mContext));
		mStreamer.EmitLabel(begin);
		// Iterate over all the invoke try ranges. Unlike MSVC, LLVM currently only models exceptions from invokes. LLVM also allows arbitrary reordering of the
		// code, so our tables end up looking a bit different. Rather than trying to match MSVC's tables exactly, we emit a denormalized table. For each range
		// of invokes in the same state, we emit table entries for all the actions that would be taken in that state.
		let changes = scope List<InvokeStateChange>();
		GetStateChanges(mFunc.FirstBlock, GetFuncletEnd(mFunc.FirstBlock), cNullState, changes);
		MCSymbol lastStart = null;
		int32 lastState = -1;
		for (let change in changes)
		{
			// Emit all the actions for the state we just transitioned out of if it was not the null state
			if (lastState != -1)
				EmitSEHActionsForRange(lastStart, change.mPreviousEnd, lastState);
			lastStart = change.mNewStart;
			lastState = change.mNewState;
		}
		mStreamer.EmitLabel(end);
	}

	void EmitSEHActionsForRange(MCSymbol begin, MCSymbol end, int32 first)
	{
		var state = first;
		while (state != -1)
		{
			let entry = mFunc.mWinEHInfo.mSEHUnwindMap[state];
			let handler = entry.mHandler.mBlock;
			EmitValue("LabelStart", GetLabel(begin));
			EmitValue("LabelEnd", GetLabel(end));
			if (entry.mIsFinally)
			{
				EmitValue("FinallyFunclet", GetReference(GetFuncletSymbol(handler)));
				EmitValue("Null", MCConstantExpr.Create(0, mContext));
			}
			else
			{
				// For an except, the filter can be 1 (catch-all) or a function label.
				if (entry.mFilter != null)
					EmitValue("FilterFunction", GetReference(entry.mFilter));
				else
					EmitValue("CatchAll", MCConstantExpr.Create(1, mContext));
				EmitValue("ExceptionHandler", GetReference(handler.Symbol));
			}
			state = entry.mToState;
		}
	}

	void EmitEHRegistrationOffsetLabel()
	{
		// Outlined helpers called by the EH runtime need to know the offset of the EH registration in order to recover the parent frame pointer. Now that we
		// know we've code generated the parent, we can emit the label assignment that those helpers use to get the offset of the registration node.
		// Compute the parent frame offset. The EHRegNodeFrameIndex will be invalid if after optimization all invokes were eliminated. We still need to emit
		// the parent frame offset label, but it should be garbage and should never be used.
		int64 offset = 0;
		let index = (mFunc.mWinEHInfo != null) ? mFunc.mWinEHInfo.mEHRegNodeFrameIndex : WinEHFuncInfo.cNone;
		if (index != WinEHFuncInfo.cNone)
			offset = mFunc.mFrameLowering.GetFrameIndexReference(mFunc, index, ?);
		mStreamer.EmitAssignment(mContext.GetOrCreateParentFrameOffsetSymbol(LinkageName), MCConstantExpr.Create(offset, mContext));
	}

	/// Emits the language-specific data that _except_handler3 and 4 expect. This is functionally equivalent to the __C_specific_handler table, except it is
	/// indexed by state number instead of IP.
	void EmitExceptHandlerTable()
	{
		let info = mFunc.mWinEHInfo;
		EmitEHRegistrationOffsetLabel();
		// Emit the __ehtable label that we use for llvm.x86.seh.lsda.
		mStreamer.EmitValueToAlignment(4);
		mStreamer.EmitLabel(mContext.GetOrCreateLSDASymbol(LinkageName));
		int32 baseState = -1;
		if (PersonalityName == "_except_handler4")
		{
			// The LSDA for _except_handler4 starts with this struct, followed by the scope table:
			//     struct EH4ScopeTable {
			//         int32_t GSCookieOffset;
			//         int32_t GSCookieXOROffset;
			//         int32_t EHCookieOffset;
			//         int32_t EHCookieXOROffset;
			//         ScopeTableEntry ScopeRecord[];
			//     };
			// Offsets are %ebp relative. The GS cookie is present only if the function needs stack protection. GSCookieOffset = -2 means that GS cookie is not
			// used. The EH cookie is always present. Check the GS cookie.
			int64 guardOffset = -2;
			if (mFunc.mFrame.mStackProtectorIndex >= 0)
				guardOffset = mFunc.mFrameLowering.GetFrameIndexReference(mFunc, mFunc.mFrame.mStackProtectorIndex, ?);
			int64 cookieOffset = 9999;
			if (info.mEHGuardFrameIndex != WinEHFuncInfo.cNone)
				cookieOffset = mFunc.mFrameLowering.GetFrameIndexReference(mFunc, info.mEHGuardFrameIndex, ?);
			EmitInt32("GSCookieOffset", guardOffset);
			EmitInt32("GSCookieXOROffset", 0);
			EmitInt32("EHCookieOffset", cookieOffset);
			EmitInt32("EHCookieXOROffset", 0);
			baseState = -2;
		}
		for (let entry in info.mSEHUnwindMap)
		{
			let handler = entry.mHandler.mBlock;
			// -1 is usually the base state for "unwind to caller", but for _except_handler4 it's -2. Do that replacement here if necessary.
			EmitInt32("ToState", (entry.mToState == -1) ? baseState : entry.mToState);
			EmitValue(entry.mIsFinally ? "Null" : "FilterFunction", GetReference(entry.mFilter));
			EmitValue(entry.mIsFinally ? "FinallyFunclet" : "ExceptionHandler", GetReference(entry.mIsFinally ? GetFuncletSymbol(handler) : handler.Symbol));
		}
	}

	StringView PersonalityName => ((IRFunction)mFunc.mSource.Personality.StripPointerCasts()).Name;

	// C++

	void EmitCXXFrameHandler3Table()
	{
		let info = mFunc.mWinEHInfo;
		let name = LinkageName;
		let states = scope List<(MCExpr mIP, int32 mState)>();
		MCSymbol infoSymbol;
		if (mEmitsPersonality)
		{
			// If we're 64-bit, emit a pointer to the C++ EH data, and build a map from IPs to EH states.
			infoSymbol = mContext.GetOrCreateSymbol(scope $"$cppxdata${name}");
			ComputeIP2StateTable(states);
		}
		else
			infoSymbol = mContext.GetOrCreateLSDASymbol(name);
		let hasUnwindHelp = UsesWindowsCFI && (info.mUnwindHelpFrameIndex != WinEHFuncInfo.cNone);
		let unwindHelpOffset = hasUnwindHelp ? GetFrameIndexOffset(info.mUnwindHelpFrameIndex) : 0;
		let unwindMap = info.mCxxUnwindMap.IsEmpty ? null : mContext.GetOrCreateSymbol(scope $"$stateUnwindMap${name}");
		let tryMap = info.mTryBlockMap.IsEmpty ? null : mContext.GetOrCreateSymbol(scope $"$tryMap${name}");
		let stateMap = states.IsEmpty ? null : mContext.GetOrCreateSymbol(scope $"$ip2state${name}");
		// FuncInfo {
		//   uint32_t           MagicNumber
		//   int32_t            MaxState;
		//   UnwindMapEntry    *UnwindMap;
		//   uint32_t           NumTryBlocks;
		//   TryBlockMapEntry  *TryBlockMap;
		//   uint32_t           IPMapEntries; // always 0 for x86
		//   IPToStateMapEntry *IPToStateMap; // always 0 for x86
		//   uint32_t           UnwindHelp;   // non-x86 only
		//   ESTypeList        *ESTypeList;
		//   int32_t            EHFlags;
		// }
		// EHFlags & 1 -> Synchronous exceptions only, no async exceptions.
		// EHFlags & 2 -> ???
		// EHFlags & 4 -> The function is noexcept(true), unwinding can't continue.
		mStreamer.EmitValueToAlignment(4);
		mStreamer.EmitLabel(infoSymbol);
		EmitInt32("MagicNumber", 0x19930522);
		EmitInt32("MaxState", info.mCxxUnwindMap.Count);
		EmitValue("UnwindMap", GetReference(unwindMap));
		EmitInt32("NumTryBlocks", info.mTryBlockMap.Count);
		EmitValue("TryBlockMap", GetReference(tryMap));
		EmitInt32("IPMapEntries", states.Count);
		EmitValue("IPToStateXData", GetReference(stateMap));
		if (hasUnwindHelp)
			EmitInt32("UnwindHelp", unwindHelpOffset);
		EmitInt32("ESTypeList", 0);
		EmitInt32("EHFlags", (mFunc.mSource.mModule.GetModuleFlag("eh-asynch") != null) ? 0 : 1);
		// UnwindMapEntry {
		//   int32_t ToState;
		//   void  (*Action)();
		// };
		if (unwindMap != null)
		{
			mStreamer.EmitLabel(unwindMap);
			for (let entry in info.mCxxUnwindMap)
			{
				EmitInt32("ToState", entry.mToState);
				EmitValue("Action", GetReference(GetFuncletSymbol(entry.mCleanup.mBlock)));
			}
		}
		if (tryMap != null)
			EmitTryBlocks(tryMap);
		// IPToStateMapEntry {
		//   void   *IP;
		//   int32_t State;
		// };
		if (stateMap != null)
		{
			mStreamer.EmitLabel(stateMap);
			for (let entry in states)
			{
				EmitValue("IP", entry.mIP);
				EmitInt32("ToState", entry.mState);
			}
		}
	}

	void EmitTryBlocks(MCSymbol tryMap)
	{
		let info = mFunc.mWinEHInfo;
		let name = LinkageName;
		// TryBlockMap {
		//   int32_t      TryLow;
		//   int32_t      TryHigh;
		//   int32_t      CatchHigh;
		//   int32_t      NumCatches;
		//   HandlerType *HandlerArray;
		// };
		mStreamer.EmitLabel(tryMap);
		let handlerMaps = scope List<MCSymbol>();
		for (let entry in info.mTryBlockMap)
		{
			let handlers = entry.mHandlers.IsEmpty ? null : mContext.GetOrCreateSymbol(scope $"$handlerMap${handlerMaps.Count}${name}");
			handlerMaps.Add(handlers);
			EmitInt32("TryLow", entry.mTryLow);
			EmitInt32("TryHigh", entry.mTryHigh);
			EmitInt32("CatchHigh", entry.mCatchHigh);
			EmitInt32("NumCatches", entry.mHandlers.Count);
			EmitValue("HandlerArray", GetReference(handlers));
		}
		// All funclets use the same parent frame offset currently.
		let parentFrameOffset = mEmitsPersonality ? (int64)mFunc.mFrameLowering.GetWinEHParentFrameOffset(mFunc) : 0;
		for (let entry in info.mTryBlockMap)
		{
			if (entry.mHandlers.IsEmpty)
				continue;
			// HandlerType {
			//   int32_t         Adjectives;
			//   TypeDescriptor *Type;
			//   int32_t         CatchObjOffset;
			//   void          (*Handler)();
			//   int32_t         ParentFrameOffset; // x64 and AArch64 only
			// };
			mStreamer.EmitLabel(handlerMaps[@entry.Index]);
			for (let handler in entry.mHandlers)
			{
				// Get the frame escape label with the offset of the catch object. If the index is invalid, then there is no catch object, and we should emit an
				// offset of zero, indicating that no copy will occur.
				EmitInt32("Adjectives", handler.mAdjectives);
				EmitValue("Type", GetReference(handler.mTypeDescriptor));
				EmitValue("CatchObjOffset", MCConstantExpr.Create((handler.mCatchFrameIndex != WinEHFuncInfo.cNone) ? GetFrameIndexOffset(handler.mCatchFrameIndex) : 0, mContext));
				EmitValue("Handler", GetReference(GetFuncletSymbol(handler.mHandler.mBlock)));
				if (mEmitsPersonality)
					EmitInt32("ParentFrameOffset", parentFrameOffset);
			}
		}
	}

	void ComputeIP2StateTable(List<(MCExpr mIP, int32 mState)> table)
	{
		let changes = scope List<InvokeStateChange>();
		MachineBasicBlock end = null;
		for (var start = mFunc.FirstBlock; start != null; start = end)
		{
			// Find the end of the funclet
			end = GetFuncletEnd(start);
			// Don't emit ip2state entries for cleanup funclets. Any interesting exceptional actions in cleanups must be handled in a separate IR function.
			if (start.mIsCleanupFuncletEntry)
				continue;
			MCSymbol startLabel;
			int32 baseState;
			if (start == mFunc.FirstBlock)
			{
				baseState = cNullState;
				startLabel = mPrinter.mFunctionBegin;
			}
			else
			{
				baseState = mFunc.mWinEHInfo.mFuncletBaseStateMap[start.mSource.FirstNonPhi];
				startLabel = GetFuncletSymbol(start);
			}
			table.Add((GetReference(startLabel), baseState));
			changes.Clear();
			GetStateChanges(start, end, baseState, changes);
			for (let change in changes)
			{
				// Compute the label to report as the start of this entry; use the EH start label for the invoke if we have one, otherwise (this is a call which
				// may unwind to our caller and does not have an EH start label, so) use the previous end label.
				table.Add((GetLabel(change.mNewStart ?? change.mPreviousEnd), change.mNewState));
			}
		}
	}

	// CoreCLR

	int32 GetTryParent(int32 state) => mFunc.mWinEHInfo.mClrEHUnwindMap[state].mTryParentState;

	int GetTryRank(int32 first)
	{
		int rank = 0;
		for (var state = first; state != -1; state = GetTryParent(state))
			rank++;
		return rank;
	}

	int32 GetTryAncestor(int32 first, int32 second)
	{
		var left = first, right = second;
		var leftRank = GetTryRank(left);
		var rightRank = GetTryRank(right);
		while (leftRank < rightRank)
		{
			right = GetTryParent(right);
			rightRank--;
		}
		while (rightRank < leftRank)
		{
			left = GetTryParent(left);
			leftRank--;
		}
		while (left != right)
		{
			left = GetTryParent(left);
			right = GetTryParent(right);
		}
		return left;
	}

	void EmitCLRExceptionTable()
	{
		// CLR EH "states" are really just IDs that identify handlers/funclets; states, handlers, and funclets all have 1:1 mappings between them, and a
		// handler/funclet's "state" is its index in the unwind map.
		let info = mFunc.mWinEHInfo;
		let funcBegin = mPrinter.mFunctionBegin;
		let funcEnd = mPrinter.mFunctionEnd;
		let clauses = scope List<ClrClause>();
		// Build a map from handler MBBs to their corresponding states (i.e. their indices in the unwind map).
		let numStates = (int32)info.mClrEHUnwindMap.Count;
		let handlerStates = scope Dictionary<MachineBasicBlock, int32>();
		for (int32 state < numStates)
			handlerStates[info.mClrEHUnwindMap[state].mHandler.mBlock] = state;
		// Map the main function to the null state.
		handlerStates[mFunc.FirstBlock] = cNullState;

		// Write out a sentinel indicating the end of the standard (Windows) xdata and the start of the additional (CLR) info.
		mStreamer.EmitInt32(0xffffffff);
		// Write out the number of funclets
		mStreamer.EmitInt32((.)numStates);

		// Walk the machine blocks/instrs, computing and emitting a few things:
		// 1. Emit a list of the offsets to each handler entry, in lexical order.
		// 2. Compute a map (endSymbols) from each funclet to the symbol at its end.
		// 3. Compute the list of ClrClauses, in the required order (inner before outer, earlier before later; the order by which a forward scan with early
		//    termination will find the innermost enclosing clause covering a given address).
		// 4. A map (minClauses) from each handler index to the index of the outermost funclet/function which contains a try clause targeting the key handler.
		//    This will be used to determine IsDuplicate-ness when emitting ClrClauses. The null state is used to indicate that the top-level function contains a
		//    try clause targeting the key handler.
		// The start label and state of the clauses around the current one.
		let handlerStack = scope List<(MCSymbol mStart, int32 mState)>();
		let endSymbols = scope MCSymbol[numStates];
		let minClauses = scope int32[numStates];
		for (int i < numStates)
			minClauses[i] = numStates;
		let changes = scope List<InvokeStateChange>();
		MachineBasicBlock end = null;
		for (var start = mFunc.FirstBlock; start != null; start = end)
		{
			let funcletState = handlerStates[start];
			// Find the end of the funclet
			end = GetFuncletEnd(start);
			let endSymbol = (end != null) ? GetFuncletSymbol(end) : funcEnd;
			// Emit the function/funclet end and, if this is a funclet (and not the root function), record it in the map.
			mStreamer.EmitValue(MCBinaryExpr.CreateSub(endSymbol, funcBegin, mContext), 4);
			if (funcletState != cNullState)
				endSymbols[funcletState] = endSymbol;

			// Walk the state changes in this function/funclet and compute its clauses. Funclets always start in the null state.
			MCSymbol currentStart = null;
			int32 currentState = cNullState;
			changes.Clear();
			GetStateChanges(start, end, cNullState, changes);
			for (let change in changes)
			{
				// Close any try regions we're not still under
				let pendingState = GetTryAncestor(currentState, change.mNewState);
				while (currentState != pendingState)
				{
					// Close the pending clause
					clauses.Add(.() { mStart = currentStart, mEnd = change.mPreviousEnd, mState = currentState, mEnclosingState = funcletState });
					// Now the next-outer try region is current
					currentState = GetTryParent(currentState);
					// Pop the new start label from the handler stack if we've exited all inner try regions of the corresponding try region.
					if (handlerStack.Back.mState == currentState)
						currentStart = handlerStack.PopBack().mStart;
				}
				if (change.mNewState == currentState)
					continue;
				// For each clause we're starting, update the map so we can know which is the topmost funclet containing a clause targeting it.
				for (var entered = change.mNewState; entered != currentState; entered = GetTryParent(entered))
					minClauses[entered] = Math.Min(minClauses[entered], funcletState);
				// Save the previous current start/label on the stack and update to the newly-current start/state.
				handlerStack.Add((currentStart, currentState));
				currentStart = change.mNewStart;
				currentState = change.mNewState;
			}
		}

		// Now emit the clause info, starting with the number of clauses.
		mStreamer.EmitInt32((.)clauses.Count);
		for (let clause in clauses)
		{
			// Emit a CORINFO_EH_CLAUSE with the flags, TryOffset, TryLength (actually TryEndOffset), HandlerOffset, HandlerLength (actually HandlerEndOffset)
			// and the ClassToken for catch clauses or the FilterOffset for filter clauses.
			// Add 1 to the start/end of the EH clause; the IP associated with a call when the runtime does its scan is the IP of the next instruction (the one to
			// which control will return after the call), so we need to add 1 to the end of the clause to cover that offset. We also add 1 to the start of the
			// clause to make sure that the ranges reported for all clauses are disjoint.
			let entry = info.mClrEHUnwindMap[clause.mState];
			uint32 flags = 0;
			switch (entry.mHandlerType)
			{
			// Leaving bits 0-2 clear indicates catch.
			case .Catch:
			case .Filter: CodeGenError.Fatal(scope $"'{mFunc.mSource.Name}': filters of CoreCLR are not supported");
			case .Finally: flags = 2;
			case .Fault: flags = 4;
			}
			// This is a "duplicate" clause; the handler needs to be entered from a frame above the one holding the invoke.
			if (clause.mEnclosingState != minClauses[clause.mState])
				flags |= 8;
			mStreamer.EmitInt32(flags);
			// Write the clause start/end
			mStreamer.EmitValue(GetOffsetPlusOne(clause.mStart, funcBegin), 4);
			mStreamer.EmitValue(GetOffsetPlusOne(clause.mEnd, funcBegin), 4);
			// Write out the handler start/end
			mStreamer.EmitValue(MCBinaryExpr.CreateSub(GetFuncletSymbol(entry.mHandler.mBlock), funcBegin, mContext), 4);
			mStreamer.EmitValue(MCBinaryExpr.CreateSub(endSymbols[clause.mState], funcBegin, mContext), 4);
			// Write out the type token or filter offset
			mStreamer.EmitInt32(entry.mTypeToken);
		}
	}
}
