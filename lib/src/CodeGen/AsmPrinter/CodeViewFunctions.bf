// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/CodeViewDebug.cpp: functions, their variables and lines
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.DebugInfo;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension CodeViewDebug
{
	StringView GetFullFilepath(MDNode file)
	{
		if (mFilePaths.TryGetValue(file, let known))
			return known;
		let directory = file.GetString("directory"), filename = file.GetString("filename");
		let path = new String();
		mFilePaths[file] = path;
		// If this is a Unix-style path, just use it as is. Don't try to canonicalize it textually because one of the path components could be a symlink.
		if (directory.StartsWith('/') || filename.StartsWith('/'))
		{
			if (!filename.StartsWith('/'))
			{
				path.Append(directory);
				if (!path.EndsWith('/'))
					path.Append('/');
			}
			return path..Append(filename);
		}
		// Clang emits directory and relative filename info into the IR, but CodeView operates on full paths. We could change Clang to emit full paths too, but
		// that would increase the IR size and probably not needed for other users. For now, just concatenate and canonicalize the path here.
		if (filename.IndexOf(':') != 1)
			path.Append(directory, "\\");
		path.Append(filename);
		// Canonicalize the path. We have to do it textually because we may no longer have access the file in the filesystem. First, replace all slashes with
		// backslashes.
		path.Replace('/', '\\');
		// Remove all "\.\" with "\".
		int position = 0;
		while ((position = path.IndexOf("\\.\\", position)) != -1)
			path.Remove(position, 2);
		// Replace all "\XXX\..\" with "\". Don't try too hard though as the original path should be well-formatted, e.g. start with a drive letter, etc.
		position = 0;
		while ((position = path.IndexOf("\\..\\", position)) > 0)
		{
			let previous = path.Substring(0, position).LastIndexOf('\\');
			// Something's wrong if the path doesn't start with a slash.
			if (previous == -1)
				break;
			path.Remove(previous, position + 3 - previous);
			// The next ".." might be following the one we've just erased.
			position = previous;
		}
		// Remove all duplicate backslashes.
		position = 0;
		while ((position = path.IndexOf("\\\\", position)) != -1)
			path.Remove(position, 1);
		return path;
	}

	uint32 RecordFile(MDNode file)
	{
		let path = GetFullFilepath(file);
		if (mFileIDs.TryGetValue(path, let known))
			return known;
		let number = (uint32)mFileIDs.Count + 1;
		mFileIDs[path] = number;
		let checksum = scope List<uint8>();
		uint8 kind = 0;
		if (file.HasField("checksum"))
		{
			let digits = file.GetString("checksum");
			for (int i = 0; i + 1 < digits.Length; i += 2)
				checksum.Add(uint8.Parse(digits.Substring(i, 2), .HexNumber));
			switch (file.GetField("checksumkind").mText)
			{
			case "CSK_MD5": kind = 1;
			case "CSK_SHA1": kind = 2;
			case "CSK_SHA256": kind = 3;
			default: Runtime.FatalError("unknown kind of a checksum for CodeView");
			}
		}
		mStreamer.EmitCVFileDirective(number, path, checksum, kind);
		return number;
	}

	InlineSite GetInlineSite(MDNode inlinedAt, MDNode inlinee)
	{
		if (mCurrentFunction.mInlineSites.TryGetValue(inlinedAt, let known))
			return known;
		let site = new InlineSite();
		mCurrentFunction.mInlineSites[inlinedAt] = site;
		let outer = inlinedAt.GetNode("inlinedAt");
		let parent = (outer != null) ? GetInlineSite(outer, inlinedAt.ScopeNode.Subprogram).mID : mCurrentFunction.mID;
		site.mID = mNextFunctionID++;
		mStreamer.EmitCVInlineSiteIdDirective(site.mID, parent, .() { mFile = RecordFile(inlinedAt.File), mLine = inlinedAt.Line,
			mColumn = inlinedAt.Column }, null);
		site.mInlinee = inlinee;
		if (!mInlinedSubprograms.Contains(inlinee))
			mInlinedSubprograms.Add(inlinee);
		let index = GetFuncId(inlinee);
		if ((outer == null) && !mCurrentFunction.mInlinees.Contains(index))
			mCurrentFunction.mInlinees.Add(index);
		return site;
	}

	void RecordLocalVariable(LocalVariable variable, LexicalScope lexicalScope)
	{
		if (lexicalScope.mInlinedAt != null)
		{
			// This variable was inlined. Associate it with the InlineSite.
			GetInlineSite(lexicalScope.mInlinedAt, variable.mNode.ScopeNode.Subprogram).mLocals.Add(variable);
			return;
		}
		// This variable goes into the corresponding lexical scope.
		if (mScopeVariables.TryAdd(lexicalScope, ?, var list))
			*list = new .();
		(*list).Add(variable);
	}

	void RecordLocation(MDNode location) => RecordLocation(location.ScopeNode, location.Line, location.Column, location.GetNode("inlinedAt"));

	void RecordLocation(MDNode scopeNode, uint32 line, uint32 column, MDNode inlinedAt)
	{
		let place = InlinedEntity(scopeNode, inlinedAt);
		// Skip this location if it is the same as the previous one.
		if (mPreviousPlace.HasValue && (mPreviousPlace.Value == place) && (mPreviousLine == line) && (mPreviousColumn == column))
			return;
		// Skip this line if it is longer than the maximum we can record, or if it is one of the special numbers.
		if ((line > 0xffffff) || (line == 0xfeefee) || (line == 0xf00f00) || (column > 0xffff))
			return;
		let func = mCurrentFunction;
		func.mHasLineInfo = true;
		let file = scopeNode.File;
		if (!mPreviousPlace.HasValue || (mPreviousPlace.Value.mNode.File != file))
			func.mLastFileID = RecordFile(file);
		let fileID = func.mLastFileID;
		mPreviousPlace = place;
		mPreviousLine = line;
		mPreviousColumn = column;

		var functionID = func.mID;
		if (inlinedAt != null)
		{
			// If this location was actually inlined from somewhere else, give it the ID of the inline call site.
			functionID = GetInlineSite(inlinedAt, scopeNode.Subprogram).mID;
			// Ensure we have links in the tree of inline call sites.
			MDNode child = null;
			var childScope = scopeNode;
			var outer = inlinedAt;
			while (outer != null)
			{
				let site = GetInlineSite(outer, childScope.Subprogram);
				if ((child != null) && !site.mChildSites.Contains(child))
					site.mChildSites.Add(child);
				child = outer;
				childScope = child.ScopeNode;
				outer = child.GetNode("inlinedAt");
			}
			if (!func.mChildSites.Contains(child))
				func.mChildSites.Add(child);
		}
		mStreamer.EmitCVLocDirective(.() { mFunctionID = functionID, mFile = fileID, mLine = line, mColumn = column }, file.GetString("filename"), null);
	}

	/// Calls visit with the index of each jump table and the branch that uses it.
	void ForEachJumpTableBranch(MachineFunction func, delegate void(MachineInstr branch, int table) visit)
	{
		if ((func.mJumpTables == null) || func.mJumpTables.mTables.IsEmpty)
			return;
		for (var block = func.FirstBlock; block != null; block = block.mNext)
		{
			let last = block.FirstTerminator;
			if ((last == null) || !last.IsIndirectBranch)
				continue;
			// Search for the instruction that has the index of the jump table.
			for (var inst = block.mLast; inst != null; inst = inst.mPrev)
			{
				if (!inst.IsJumpTableDebugInfo)
					continue;
				visit(last, (int)inst[0].Imm);
				break;
			}
		}
	}

	protected override void BeginFunctionImpl(MachineFunction func)
	{
		let source = func.mSource;
		let frame = func.mFrame;
		let info = new FunctionInfo();
		mFunctions.Add(info);
		mCurrentFunction = info;
		info.mFunction = source;
		info.mID = mNextFunctionID++;
		info.mBegin = mPrinter.mFunctionBegin;
		// The S_FRAMEPROC record reports the stack size, and how many bytes of callee-saved registers were used. For targets that don't use a PUSH
		// instruction (AArch64), this will be zero.
		info.mSavedSize = frame.mCVBytesOfCalleeSavedRegisters;
		info.mFrameSize = (.)frame.mStackSize;
		info.mOffsetAdjustment = (.)frame.mOffsetAdjustment;
		// For this function S_FRAMEPROC record, figure out which codeview register will be the frame pointer.
		if (info.mFrameSize > 0)
		{
			if (!func.mFrameLowering.HasFP(func))
				info.mLocalFrameRegister = info.mParamFrameRegister = cStackPointer;
			else
			{
				info.mHasFramePointer = true;
				// If there is an FP, parameters are always relative to it. If the stack needs realignment, locals are relative to SP or VFRAME.
				info.mParamFrameRegister = cFramePointer;
				info.mLocalFrameRegister = func.mRegisterInfo.HasStackRealignment(func) ? cStackPointer : cFramePointer;
			}
		}
		info.mFrameOptions = GetFrameOptions(func, info);
		mStreamer.EmitCVFuncIdDirective(info.mID);

		// Find the end of the function prolog. First known non-DBG_VALUE and non-frame setup location marks the beginning of the function body.
		MDNode prologueEnd = null;
		bool isEmptyPrologue = true;
		for (var block = func.FirstBlock; block != null; block = block.mNext)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (inst.IsMetaInstruction)
					continue;
				if (!inst.mFlags.HasFlag(.FrameSetup) && (inst.mDebugLoc != null))
				{
					prologueEnd = inst.mDebugLoc;
					break;
				}
				isEmptyPrologue = false;
			}
		}
		// Record beginning of function if we have a non-empty prologue.
		if ((prologueEnd != null) && !isEmptyPrologue)
		{
			if (let subprogram = prologueEnd.InlinedAtScope.Subprogram)
				RecordLocation(subprogram, (.)subprogram.GetUInt("scopeLine"), 0, null);
		}
		// Find heap alloc sites and emit labels around them.
		for (var block = func.FirstBlock; block != null; block = block.mNext)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (inst.HeapAllocMarker == null)
					continue;
				RequestLabelBeforeInsn(inst);
				RequestLabelAfterInsn(inst);
			}
		}
		// Mark branches that may potentially be using jump tables with labels.
		ForEachJumpTableBranch(func, scope (branch, table) => RequestLabelBeforeInsn(branch));
	}

	uint32 GetFrameOptions(MachineFunction func, FunctionInfo info)
	{
		let source = func.mSource;
		uint32 options = 0;
		if (func.mFrame.mHasVariableSizedObjects)
			options |= 1;
		if (func.mExposesReturnsTwice)
			options |= 2;
		if (func.mHasInlineAsm)
			options |= 8;
		if (source.Personality != null)
			options |= EHPersonality.Classify(source.Personality).IsAsynchronous ? (uint32)0x40 : 0x10;
		if (source.HasFnAttribute(.InlineHint))
			options |= 0x20;
		if (source.HasFnAttribute(.Naked))
			options |= 0x80;
		let isStrict = source.HasFnAttribute(.StackProtectStrong) || source.HasFnAttribute(.StackProtectReq);
		if (func.mFrame.mStackProtectorIndex >= 0)
		{
			options |= 0x100;
			if (isStrict)
				options |= 0x1000;
		}
		else if (!isStrict && !source.HasFnAttribute(.StackProtect))
			// __declspec(safebuffers) disables stack guards.
			options |= 0x2000;
		options |= (info.mLocalFrameRegister << 14) | (info.mParamFrameRegister << 16);
		if ((mPrinter.mMachine.mOptLevel != .None) && !source.HasOptSize && !source.HasOptNone)
			options |= 0x100000;
		if (source.HasProfileData)
			options |= 0xc0000;
		return options;
	}

	public override void BeginInstruction(MachineInstr inst)
	{
		base.BeginInstruction(inst);
		// Ignore DBG_XXX instructions and function prologue.
		if ((mCurrentFunction == null) || inst.IsDebugInstr || inst.mFlags.HasFlag(.FrameSetup))
			return;
		// If the first instruction of a new MBB has no location, find the first instruction with a location and use that.
		var location = inst.mDebugLoc;
		if (((location == null) || (location.Line == 0)) && (inst.mParent != mPrevInstBlock))
		{
			for (var next = inst.mParent.mFirst; next != null; next = next.mNext)
			{
				if (next.IsDebugInstr)
					continue;
				location = next.mDebugLoc;
				if ((location != null) && (location.Line != 0))
					break;
			}
		}
		mPrevInstBlock = inst.mParent;
		// If we still don't have a debug location, don't record a location.
		if ((location != null) && (location.Line != 0))
			RecordLocation(location);
	}

	LocalVariable AddVariable(MDNode node)
	{
		let variable = new LocalVariable();
		variable.mNode = node;
		mVariables.Add(variable);
		return variable;
	}

	/// Those that are in one stack slot all the time
	void CollectFrameVariables(HashSet<InlinedEntity> processed)
	{
		let func = mPrinter.mFunc;
		for (let info in func.mVariables)
		{
			if (!info.mIsInStackSlot || (info.mVariable == null))
				continue;
			processed.Add(.(info.mVariable, info.mLocation.GetNode("inlinedAt")));
			let lexicalScope = mLexicalScopes.FindScope(info.mLocation);
			// If variable scope is not found then skip this variable.
			if (lexicalScope == null)
				continue;
			// If the variable has an attached offset expression, extract it.
			int64 expressionOffset = 0;
			bool isDereferenced = false;
			if (let expression = info.mExpression as MDNode)
			{
				let elements = DIExpr.GetElements(expression, .. scope .());
				// If there is one DW_OP_deref element, use offset of 0 and keep going.
				if ((elements.Count == 1) && (elements[0] == DIExpr.cDeref))
					isDereferenced = true;
				else if (!ExtractIfOffset(elements, out expressionOffset))
					continue;
			}
			// Get the frame register used and the offset.
			let offset = func.mFrameLowering.GetFrameIndexReference(func, info.mSlot, let register);
			let location = VariableLocation() { mInMemory = true, mDataOffset = (.)(offset + expressionOffset), mRegister = mPrinter.GetCodeViewRegNum(register) };
			let variable = AddVariable(info.mVariable);
			for (let range in lexicalScope.mRanges)
				variable.GetRanges(location).Add(.() { mBegin = GetLabelBeforeInsn(range.mFirst),
					mEnd = GetLabelAfterInsn(range.mLast) ?? mPrinter.mFunctionEnd });
			if (isDereferenced)
				variable.mUsesReferenceType = true;
			RecordLocalVariable(variable, lexicalScope);
		}
	}

	/// Whether an expression only adds a constant.
	static bool ExtractIfOffset(List<uint64> elements, out int64 offset)
	{
		offset = 0;
		if (elements.IsEmpty)
			return true;
		if ((elements.Count == 2) && (elements[0] == DIExpr.cPlusUconst))
		{
			offset = (.)elements[1];
			return true;
		}
		if ((elements.Count == 3) && (elements[0] == DIExpr.cConstu) && ((elements[2] == DIExpr.cPlus) || (elements[2] == DIExpr.cMinus)))
		{
			offset = (.)elements[1];
			if (elements[2] == DIExpr.cMinus)
				offset = -offset;
			return true;
		}
		return false;
	}

	/// A register, offsets from which to load, and the part of the variable that is there
	struct SimpleLocation
	{
		public Register mRegister;
		public int64[3] mLoads;
		public int mLoadCount;
		public DIFragment? mFragment;
	}

	/// Null for variables that need more than that. (DbgVariableLocation::extractFromMachineInstruction)
	static SimpleLocation? ExtractLocation(MachineInstr inst)
	{
		SimpleLocation result = .();
		// Variables calculated from multiple locations can't be represented here.
		let (first, end) = inst.DebugOperandRange;
		if ((end - first != 1) || !inst[first].IsReg)
			return null;
		result.mRegister = inst[first].Reg;
		// We only handle expressions generated by DIExpression::appendOffset, which doesn't require a full stack machine.
		int64 offset = 0;
		let elements = DIExpr.GetElements((MDNode)inst.DebugExpression.Metadata, .. scope .());
		int i = 0;
		// We can handle a DBG_VALUE_LIST iff it has exactly one location operand that appears exactly once at the start of the expression.
		if (inst.IsDebugValueList)
		{
			if (elements.IsEmpty || (elements[0] != DIExpr.cArg))
				return null;
			i = 2;
		}
		while (i < elements.Count)
		{
			switch (elements[i])
			{
			case DIExpr.cConstu:
				let value = (int32)elements[i + 1];
				i += 2;
				if (i == elements.Count)
					continue;
				if (elements[i] == DIExpr.cMinus)
					offset -= value;
				else if (elements[i] == DIExpr.cPlus)
					offset += value;
				else
					continue;
				i++;
			case DIExpr.cPlusUconst:
				offset += (int64)elements[i + 1];
				i += 2;
			case DIExpr.cFragment:
				result.mFragment = DIFragment(elements[i + 2], elements[i + 1]);
				i += 3;
			case DIExpr.cDeref:
				// More than two cannot be described anyway.
				if (result.mLoadCount == result.mLoads.Count)
					return null;
				result.mLoads[result.mLoadCount++] = offset;
				offset = 0;
				i++;
			default: return null;
			}
		}
		// Do one final implicit DW_OP_deref if this was an indirect DBG_VALUE instruction.
		if (inst.IsIndirectDebugValue)
		{
			if (result.mLoadCount == result.mLoads.Count)
				return null;
			result.mLoads[result.mLoadCount++] = offset;
		}
		return result;
	}

	void CalculateRanges(LocalVariable variable, List<DbgValueHistoryMap.Entry> entries)
	{
		for (let entry in entries)
		{
			if (!entry.IsDbgValue)
				continue;
			let inst = entry.mInst;
			let extracted = ExtractLocation(inst);
			if (!extracted.HasValue)
			{
				// When we don't have a location this is usually because LLVM has transformed it into a constant and we only have an llvm.dbg.value. We can't
				// represent these well in CodeView since S_LOCAL only works on registers and memory locations. Instead, we will pretend this to be a constant
				// value to at least have it show up in the debugger.
				let (first, end) = inst.DebugOperandRange;
				if ((first < end) && inst[first].IsImm)
					variable.mConstant = inst[first].Imm;
				continue;
			}
			var location = extracted.Value;
			// CodeView can only express variables in register and variables in memory at a constant offset from a register. However, for variables passed
			// indirectly by pointer, it is common for that pointer to be spilled to a stack location. For the special case of one offseted load followed by a
			// zero offset load (a pointer spilled to the stack), we change the type of the local variable from a value type to a reference type. This tricks the
			// debugger into doing the load for us.
			let endsInZero = (location.mLoadCount != 0) && (location.mLoads[location.mLoadCount - 1] == 0);
			if (variable.mUsesReferenceType)
			{
				// We're using a reference type. Drop the last zero offset load.
				if (!endsInZero)
					continue;
				location.mLoadCount--;
			}
			else if ((location.mLoadCount == 2) && endsInZero)
			{
				// This location can't be expressed without switching to a reference type. Start over using that.
				variable.mUsesReferenceType = true;
				variable.ClearRanges();
				CalculateRanges(variable, entries);
				return;
			}
			// We can only handle a register or an offseted load of a register.
			if (!location.mRegister.IsValid || (location.mLoadCount > 1))
				continue;
			// Codeview can only express byte-aligned offsets, ensure that we have a byte-boundaried location.
			if (location.mFragment.HasValue && (location.mFragment.Value.mOffset % 8 != 0))
				continue;
			VariableLocation place = .();
			place.mRegister = mPrinter.GetCodeViewRegNum(location.mRegister.Physical);
			place.mInMemory = location.mLoadCount != 0;
			place.mDataOffset = place.mInMemory ? (int32)location.mLoads[location.mLoadCount - 1] : 0;
			if (location.mFragment.HasValue)
			{
				place.mIsSubfield = true;
				place.mStructOffset = (uint32)(location.mFragment.Value.mOffset / 8) & 0x7fff;
			}
			// Compute the label range.
			let begin = GetLabelBeforeInsn(inst);
			MCSymbol end = mPrinter.mFunctionEnd;
			if (entry.mEndIndex != DbgValueHistoryMap.cNoEntry)
			{
				let ending = entries[entry.mEndIndex];
				end = ending.IsDbgValue ? GetLabelBeforeInsn(ending.mInst) : GetLabelAfterInsn(ending.mInst);
			}
			// If the last range end is our begin, just extend the last range. Otherwise make a new range.
			let ranges = variable.GetRanges(place);
			if (!ranges.IsEmpty && (ranges.Back.mEnd == begin))
				ranges[ranges.Count - 1].mEnd = end;
			else
				ranges.Add(.() { mBegin = begin, mEnd = end });
		}
	}

	void CollectVariables()
	{
		let processed = scope HashSet<InlinedEntity>();
		// Grab the variable info that was squirreled away in the MMI side-table.
		CollectFrameVariables(processed);
		for (let entry in mHistory.mVariables)
		{
			if (processed.Contains(entry.mEntity))
				continue;
			let node = entry.mEntity.mNode, inlinedAt = entry.mEntity.mInlinedAt;
			let lexicalScope = (inlinedAt != null) ? mLexicalScopes.FindInlinedScope(node.ScopeNode, inlinedAt) : mLexicalScopes.FindRegularScope(node.ScopeNode);
			// If variable scope is not found then skip this variable.
			if (lexicalScope == null)
				continue;
			let variable = AddVariable(node);
			CalculateRanges(variable, entry.mEntries);
			RecordLocalVariable(variable, lexicalScope);
		}
	}

	void CollectLexicalBlocks(LexicalScope lexicalScope, List<LexicalBlock> parentBlocks, List<LocalVariable> parentLocals, List<GlobalInfo> parentGlobals)
	{
		if (lexicalScope.mIsAbstract)
			return;
		let node = lexicalScope.mNode;
		let locals = mScopeVariables.TryGetValue(lexicalScope, let foundLocals) ? foundLocals : null;
		let globals = mScopeGlobals.TryGetValue(node, let foundGlobals) ? foundGlobals : null;
		// Ignore lexical scopes which do not contain variables, those which are not lexical blocks, and those that have more than one address range or lack an
		// end label. This last case can happen if the scope does not contain real instructions.
		if (((locals == null) && (globals == null)) || !node.Is("DILexicalBlock") || (lexicalScope.mRanges.Count != 1) ||
			(GetLabelAfterInsn(lexicalScope.mRanges[0].mLast) == null))
		{
			// This scope can be safely ignored and eliminating it will reduce the size of the debug information. Be sure to collect any variable and scope
			// information from the this scope or any of its children and collapse them into the parent scope.
			if (locals != null)
				parentLocals.AddRange(locals);
			if (globals != null)
				parentGlobals.AddRange(globals);
			for (let child in lexicalScope.mChildren)
				CollectLexicalBlocks(child, parentBlocks, parentLocals, parentGlobals);
			return;
		}
		// Create a new CodeView lexical block for this lexical scope. If we've seen this DILexicalBlock before then the scope tree is malformed and we can
		// handle this gracefully by not processing it a second time.
		if (mCurrentFunction.mLexicalBlocks.ContainsKey(node))
			return;
		let block = new LexicalBlock();
		mCurrentFunction.mLexicalBlocks[node] = block;
		let range = lexicalScope.mRanges[0];
		block.mBegin = GetLabelBeforeInsn(range.mFirst);
		block.mEnd = GetLabelAfterInsn(range.mLast);
		block.mName = node.Name;
		if (locals != null)
			block.mLocals.AddRange(locals);
		if (globals != null)
		{
			block.mGlobals.AddRange(globals);
			globals.Clear();
		}
		parentBlocks.Add(block);
		for (let child in lexicalScope.mChildren)
			CollectLexicalBlocks(child, block.mChildren, block.mLocals, block.mGlobals);
	}

	protected override void EndFunctionImpl(MachineFunction func)
	{
		let info = mCurrentFunction;
		mCurrentFunction = null;
		defer
		{
			mPreviousPlace = null;
			for (let entry in mScopeVariables)
				delete entry.value;
			mScopeVariables.Clear();
		}
		mCurrentFunction = info;
		CollectVariables();
		// Build the lexical block structure to emit for this routine.
		if (mLexicalScopes.mFunctionScope != null)
			CollectLexicalBlocks(mLexicalScopes.mFunctionScope, info.mChildBlocks, info.mLocals, info.mGlobals);
		mCurrentFunction = null;
		// Don't emit anything if we don't have any line tables. Thunks are compiler-generated and probably won't have source correlation.
		if (!info.mHasLineInfo && !func.mSource.Subprogram.HasFlag(cFlagThunk))
		{
			mFunctions.PopBack();
			delete info;
			return;
		}
		// Find heap alloc sites and add to list.
		for (var block = func.FirstBlock; block != null; block = block.mNext)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (let marker = inst.HeapAllocMarker)
					info.mHeapAllocSites.Add((GetLabelBeforeInsn(inst), GetLabelAfterInsn(inst), marker.IsType ? marker : null));
			}
		}
		ForEachJumpTableBranch(func, scope (branch, index) =>
			{
				let table = new JumpTableInfo();
				info.mJumpTables.Add(table);
				table.mBranch = GetLabelBeforeInsn(branch);
				table.mTable = func.GetJTISymbol(index);
				switch (func.mJumpTables.mKind)
				{
				case .BlockAddress: table.mEntrySize = 6; // Pointer
				case .Inline, .LabelDifference32, .LabelDifference64:
					table.mEntrySize = 4; // Int32
					table.mBase = ((MCSymbolRefExpr)mPrinter.GetPICJumpTableBaseExpr(index)).mSymbol;
				default: Runtime.FatalError("COFF does not have this kind of jump tables");
				}
				for (let target in func.mJumpTables.mTables[index])
					table.mCases.Add(target.Symbol);
			});
		info.mAnnotations.AddRange(func.mCodeViewAnnotations);
		info.mEnd = mPrinter.mFunctionEnd;
	}

	void EmitComment(StringView comment, uint64 value, int size = 4)
	{
		mStreamer.AddComment(comment);
		mStreamer.EmitIntValue(value, size);
	}

	void EmitSectionOffset(StringView comment, MCSymbol symbol, uint64 offset = 0)
	{
		mStreamer.AddComment(comment);
		mStreamer.EmitCOFFSecRel32(symbol, (.)offset);
	}

	void EmitSectionIndex(StringView comment, MCSymbol symbol)
	{
		mStreamer.AddComment(comment);
		mStreamer.EmitCOFFSectionIndex(symbol);
	}

	void EmitThunk(FunctionInfo info, MCSymbol symbol)
	{
		let name = DwarfDebug.DropManglingEscape(info.mFunction.Name);
		mStreamer.AddComment(scope $"Symbol subsection for {name}");
		let end = BeginSubsection(cSymbolsSubsection);
		let record = BeginRecord(cThunk32, "S_THUNK32");
		EmitComment("PtrParent", 0);
		EmitComment("PtrEnd", 0);
		EmitComment("PtrNext", 0);
		EmitSectionOffset("Thunk section relative address", symbol);
		EmitSectionIndex("Thunk section index", symbol);
		mStreamer.AddComment("Code size");
		mStreamer.EmitAbsoluteSymbolDiff(info.mEnd, symbol, 2);
		// Only the standard kind is supported.
		EmitComment("Ordinal", 0, 1);
		mStreamer.AddComment("Function name");
		EmitName(name);
		// Additional fields specific to the thunk ordinal would go here.
		EndRecord(record);
		// Local variables/inlined routines are purposely omitted here. The point of marking this as a thunk is so Visual Studio will NOT stop in this routine.
		EmitEndRecord(cProcIDEnd, "S_PROC_ID_END");
		EndSubsection(end);
	}

	void EmitFunctionInfo(FunctionInfo info)
	{
		let source = info.mFunction;
		let symbol = mPrinter.GetSymbol(source);
		// Switch to the to a comdat section, if appropriate.
		SwitchToDebugSection(symbol);
		let subprogram = source.Subprogram;
		SetCurrentSubprogram(subprogram);
		if (subprogram.HasFlag(cFlagThunk))
		{
			EmitThunk(info, symbol);
			return;
		}
		// If we have a display name, build the fully qualified name by walking the chain of scopes.
		let name = scope String();
		if (!subprogram.Name.IsEmpty)
			GetFullyQualifiedName(subprogram.ScopeNode, subprogram.Name, name);
		// If our DISubprogram name is empty, use the mangled name.
		if (name.IsEmpty)
			name.Append(DwarfDebug.DropManglingEscape(source.Name));
		// Emit FPO data, but only on 32-bit x86. No other platforms use it.
		mPrinter.EmitFPOData(symbol);
		// Emit a symbol subsection, required by VS2012+ to find function boundaries.
		mStreamer.AddComment(scope $"Symbol subsection for {name}");
		let end = BeginSubsection(cSymbolsSubsection);

		let isLocal = source.mLinkage.IsLocal;
		let procedure = BeginRecord(isLocal ? cLProc32ID : cGProc32ID, isLocal ? "S_LPROC32_ID" : "S_GPROC32_ID");
		// These fields are filled in by tools like CVPACK which run after the fact.
		EmitComment("PtrParent", 0);
		EmitComment("PtrEnd", 0);
		EmitComment("PtrNext", 0);
		// This is the important bit that tells the debugger where the function code is located and what's its size:
		mStreamer.AddComment("Code size");
		mStreamer.EmitAbsoluteSymbolDiff(info.mEnd, symbol, 4);
		EmitComment("Offset after prologue", 0);
		EmitComment("Offset before epilogue", 0);
		EmitComment("Function type index", GetFuncId(subprogram).mIndex);
		EmitSectionOffset("Function section relative address", symbol);
		EmitSectionIndex("Function section index", symbol);
		// The information about optimized code is there, and then the frame pointer, no return and no inlining
		EmitComment("Flags", 0x80 | (info.mHasFramePointer ? 1 : 0) | (source.HasFnAttribute(.NoReturn) ? 8 : 0) | (source.HasFnAttribute(.NoInline) ? 0x40 : 0), 1);
		// Emit the function display name as a null-terminated string.
		mStreamer.AddComment("Function name");
		// Truncate the name so we won't overflow the record length field.
		EmitName(name);
		EndRecord(procedure);

		let frame = BeginRecord(cFrameProc, "S_FRAMEPROC");
		// Subtract out the CSR size since MSVC excludes that and we include it.
		EmitComment("FrameSize", (.)(info.mFrameSize - info.mSavedSize));
		EmitComment("Padding", 0);
		EmitComment("Offset of padding", 0);
		EmitComment("Bytes of callee saved registers", (.)info.mSavedSize);
		EmitComment("Exception handler offset", 0);
		EmitComment("Exception handler section", 0, 2);
		EmitComment("Flags (defines frame register)", info.mFrameOptions);
		EndRecord(frame);

		EmitInlinees(info.mInlinees);
		EmitLocals(info, info.mLocals);
		for (let global in info.mGlobals)
			EmitGlobal(global);
		for (let block in info.mChildBlocks)
			EmitLexicalBlock(block, info);
		// Emit inlined call site information. Only emit functions inlined directly into the parent function. We'll emit the other sites recursively as part of
		// their parent inline site.
		for (let site in info.mChildSites)
			EmitInlineSite(info, info.mInlineSites[site]);

		for (let annotation in info.mAnnotations)
		{
			let record = BeginRecord(cAnnotation, "S_ANNOTATION");
			mStreamer.EmitCOFFSecRel32(annotation.label, 0);
			mStreamer.EmitCOFFSectionIndex(annotation.label);
			let strings = annotation.strings.mOperands;
			mStreamer.EmitInt16((.)strings.Count);
			for (let text in strings)
				// MDStrings are null terminated, so we can do EmitBytes and get the nice .asciz directive.
				mStreamer.EmitBytes(scope $"{((MDString)text).mString}\0");
			EndRecord(record);
		}

		for (let site in info.mHeapAllocSites)
		{
			let record = BeginRecord(cHeapAllocSite, "S_HEAPALLOCSITE");
			EmitSectionOffset("Call site offset", site.begin);
			EmitSectionIndex("Call site section index", site.begin);
			mStreamer.AddComment("Call instruction length");
			mStreamer.EmitAbsoluteSymbolDiff(site.end, site.begin, 2);
			EmitComment("Type index", GetCompleteTypeIndex(site.type).mIndex);
			EndRecord(record);
		}
		EmitUDTs(mLocalUDTs);
		EmitJumpTables(info);
		// We're done with this function.
		EmitEndRecord(cProcIDEnd, "S_PROC_ID_END");
		EndSubsection(end);
		// We have an assembler directive that takes care of the whole line table.
		mStreamer.EmitCVLinetableDirective(info.mID, symbol, info.mEnd);
	}

	void EmitLocals(FunctionInfo info, List<LocalVariable> locals)
	{
		// Get the sorted list of parameters and emit them first.
		let parameters = scope List<LocalVariable>();
		for (let variable in locals)
		{
			if (variable.mNode.IsParameter)
				parameters.Add(variable);
		}
		parameters.Sort(scope (a, b) => a.mNode.GetUInt("arg") <=> b.mNode.GetUInt("arg"));
		for (let variable in parameters)
			EmitLocal(info, variable);
		// Next emit all non-parameters in the order that we found them.
		for (let variable in locals)
		{
			if (variable.mNode.IsParameter)
				continue;
			if (variable.mConstant.HasValue)
				EmitConstant(variable.mNode.DeclaredType, variable.mConstant.Value, true, variable.mNode.Name);
			else
				EmitLocal(info, variable);
		}
	}

	/// What S_FRAMEPROC calls a register, if it is one that frames use.
	static uint32 GetFrameRegister(uint16 register)
	{
		switch (register)
		{
		case cVFrame, cRSP: return cStackPointer;
		case cEBP, cRBP: return cFramePointer;
		case cEBX, cR13: return cBasePointer;
		default: return cNoFrameRegister;
		}
	}

	void EmitLocal(FunctionInfo info, LocalVariable variable)
	{
		let node = variable.mNode;
		let isParameter = node.IsParameter;
		let record = BeginRecord(cLocal, "S_LOCAL");
		let type = node.DeclaredType;
		EmitComment("TypeIndex", (variable.mUsesReferenceType ? GetTypeIndexForReferenceTo(type) : GetCompleteTypeIndex(type)).mIndex);
		EmitComment("Flags", (isParameter ? 1 : 0) | (variable.mRanges.IsEmpty ? 0x100 : 0), 2);
		// Truncate the name so we won't overflow the record length field.
		EmitName(node.Name);
		EndRecord(record);

		// Calculate the on disk prefix of the appropriate def range record. The records and on disk formats are described in SymbolRecords.h.
		for (let entry in variable.mRanges)
		{
			let location = entry.location;
			MCCVDefRange description;
			if (!location.mInMemory)
				description = location.mIsSubfield ? .SubfieldRegister(location.mRegister, location.mStructOffset) : .Register(location.mRegister);
			else
			{
				var offset = location.mDataOffset;
				var register = location.mRegister;
				// 32-bit x86 call sequences often use PUSH instructions, which disrupt ESP-relative offsets. Use the virtual frame pointer, VFRAME or $T0,
				// instead. In frames without stack realignment, $T0 will be the CFA.
				if (register == cESP)
				{
					register = cVFrame;
					offset += info.mOffsetAdjustment;
				}
				// If we can use the chosen frame pointer for the frame and this isn't a sliced aggregate, use the smaller S_DEFRANGE_FRAMEPOINTER_REL record.
				// Otherwise, use S_DEFRANGE_REGISTER_REL.
				let frameRegister = GetFrameRegister(register);
				if (!location.mIsSubfield && (frameRegister != cNoFrameRegister) &&
					(frameRegister == (isParameter ? info.mParamFrameRegister : info.mLocalFrameRegister)))
					description = .FramePointerRel(offset);
				else
					description = .RegisterRel(register, location.mIsSubfield ? (uint16)(1 | (location.mStructOffset << 4)) : 0, offset);
			}
			mStreamer.EmitCVDefRangeDirective(entry.ranges, description);
		}
	}

	void EmitLexicalBlock(LexicalBlock block, FunctionInfo info)
	{
		let record = BeginRecord(cBlock32, "S_BLOCK32");
		EmitComment("PtrParent", 0);
		EmitComment("PtrEnd", 0);
		mStreamer.AddComment("Code size");
		mStreamer.EmitAbsoluteSymbolDiff(block.mEnd, block.mBegin, 4);
		EmitSectionOffset("Function section relative address", block.mBegin);
		EmitSectionIndex("Function section index", info.mBegin);
		mStreamer.AddComment("Lexical block name");
		EmitName(block.mName);
		EndRecord(record);
		// Emit variables local to this lexical block.
		EmitLocals(info, block.mLocals);
		for (let global in block.mGlobals)
			EmitGlobal(global);
		// Emit lexical blocks contained within this block.
		for (let child in block.mChildren)
			EmitLexicalBlock(child, info);
		// Close the lexical block scope.
		EmitEndRecord(cEnd, "S_END");
	}

	void EmitInlineSite(FunctionInfo info, InlineSite site)
	{
		let record = BeginRecord(cInlineSite, "S_INLINESITE");
		EmitComment("PtrParent", 0);
		EmitComment("PtrEnd", 0);
		EmitComment("Inlinee type index", mTypeIndices[.(site.mInlinee, null)].mIndex);
		mStreamer.EmitCVInlineLinetableDirective(site.mID, RecordFile(site.mInlinee.File), site.mInlinee.Line, info.mBegin, info.mEnd);
		EndRecord(record);
		EmitLocals(info, site.mLocals);
		// Recurse on child inlined call sites before closing the scope.
		for (let child in site.mChildSites)
			EmitInlineSite(info, info.mInlineSites[child]);
		// Close the scope.
		EmitEndRecord(cInlineSiteEnd, "S_INLINESITE_END");
	}

	void EmitInlinees(List<TypeIndex> inlinees)
	{
		// Divide the list of inlinees into chunks such that each chunk fits within one record.
		let chunkSize = (cMaxRecordLength - 6) / 4;
		inlinees.Sort(scope (a, b) => a.mIndex <=> b.mIndex);
		for (int i = 0; i < inlinees.Count; i += chunkSize)
		{
			let record = BeginRecord(cInlinees, "S_INLINEES");
			let count = Math.Min(chunkSize, inlinees.Count - i);
			EmitComment("Count", (.)count);
			for (int j < count)
				EmitComment("Inlinee", inlinees[i + j].mIndex);
			EndRecord(record);
		}
	}

	void EmitInlineeLines()
	{
		if (mInlinedSubprograms.IsEmpty)
			return;
		mStreamer.AddComment("Inlinee lines subsection");
		let end = BeginSubsection(cInlineeLinesSubsection);
		// We emit the checksum info for files. This is used by debuggers to determine if a pdb matches the source before loading it.
		EmitComment("Inlinee lines signature", 0);
		for (let subprogram in mInlinedSubprograms)
		{
			mStreamer.AddBlankLine();
			let file = RecordFile(subprogram.File);
			mStreamer.AddComment(scope $"Inlined function {subprogram.Name} starts at {subprogram.File.GetString("filename")}:{subprogram.Line}");
			mStreamer.AddBlankLine();
			EmitComment("Type index of inlined function", mTypeIndices[.(subprogram, null)].mIndex);
			mStreamer.AddComment("Offset into filechecksum table");
			mStreamer.EmitCVFileChecksumOffsetDirective(file);
			EmitComment("Starting line number", subprogram.Line);
		}
		EndSubsection(end);
	}

	void EmitJumpTables(FunctionInfo info)
	{
		// Emit S_LABEL32 records for each jump target
		for (let table in info.mJumpTables)
		{
			for (let target in table.mCases)
			{
				let record = BeginRecord(cLabel32, "S_LABEL32");
				EmitSectionOffset("Offset and segment", target);
				EmitComment("Flags", 0, 1);
				// Labels have no names in objects.
				EmitName((mStreamer is MCObjectStreamer) ? "" : target.mName);
				EndRecord(record);
			}
		}
		for (let table in info.mJumpTables)
		{
			let record = BeginRecord(cArmSwitchTable, "S_ARMSWITCHTABLE");
			if (table.mBase != null)
			{
				EmitSectionOffset("Base offset", table.mBase);
				EmitSectionIndex("Base section index", table.mBase);
			}
			else
			{
				EmitComment("Base offset", 0);
				EmitComment("Base section index", 0, 2);
			}
			EmitComment("Switch type", table.mEntrySize, 2);
			EmitSectionOffset("Branch offset", table.mBranch);
			EmitSectionOffset("Table offset", table.mTable);
			EmitSectionIndex("Branch section index", table.mBranch);
			EmitSectionIndex("Table section index", table.mTable);
			EmitComment("Entries count", (.)table.mCases.Count);
			EndRecord(record);
		}
	}

	void EmitHotPatchInformation()
	{
		MCSymbol end = null;
		for (let func in mPrinter.mModule.mFunctions)
		{
			if (func.IsDeclarationForLinker || !func.HasFnAttribute("marked_for_windows_hot_patching"))
				continue;
			if (end == null)
				end = BeginSubsection(cSymbolsSubsection);
			let record = BeginRecord(cHotPatchFunc, "S_HOTPATCHFUNC");
			EmitComment("Function", GetFuncId(func.Subprogram).mIndex);
			mStreamer.AddComment("Name");
			EmitName(func.Name);
			EndRecord(record);
		}
		if (end != null)
			EndSubsection(end);
	}

	void EmitBuildInfo()
	{
		// First, make LF_BUILDINFO. It's a sequence of strings with various bits of build info. The known prefix is:
		// - Absolute path of current directory
		// - Compiler path
		// - Main source file path, relative to CWD or absolute
		// - Type server PDB file
		// - Canonical compiler command line
		// If frontend and backend compilation are separated (think llc or LTO), it's not clear if the compiler path should refer to the executable for the
		// frontend or the backend. Leave it blank for now.
		let file = Units[0].GetNode("file");
		let directory = GetStringId(file.GetString("directory")), source = GetStringId(file.GetString("filename"));
		let empty = GetStringId("");
		let writer = scope TypeRecordWriter(LF.BUILDINFO);
		writer.U16(5);
		for (let argument in TypeIndex[?](directory, empty, source, empty, empty))
			writer.Index(argument);
		let index = mTypes.Insert(writer);
		// Make a new .debug$S subsection for the S_BUILDINFO record, which points from the module symbols into the type stream.
		let end = BeginSubsection(cSymbolsSubsection);
		let record = BeginRecord(cBuildInfo, "S_BUILDINFO");
		EmitComment("LF_BUILDINFO index", index.mIndex);
		EndRecord(record);
		EndSubsection(end);
	}

	void EmitUDTs(List<(String name, MDNode type)> types)
	{
		for (let entry in types)
		{
			let record = BeginRecord(cUDT, "S_UDT");
			EmitComment("Type", GetCompleteTypeIndex(entry.type).mIndex);
			EmitName(entry.name);
			EndRecord(record);
		}
	}

	void CollectGlobals(Module module)
	{
		let variables = scope Dictionary<MDNode, GlobalVariable>();
		for (let global in module.mGlobals)
		{
			if (global.mMetadata == null)
				continue;
			for (let attachment in global.mMetadata)
			{
				if (attachment.mKind == (.)MDKind.Dbg)
					variables[attachment.mNode] = global;
			}
		}
		for (let unit in Units)
		{
			for (let entry in unit.GetNodes("globals"))
			{
				let node = ((MDNode)entry).GetNode("var"), expression = ((MDNode)entry).GetNode("expr");
				// Don't emit string literals in CodeView, as the only useful parts are generally the filename and line number, which isn't possible to output in
				// CodeView. String literals should be the only unnamed GlobalVariable with debug info.
				if (node.Name.IsEmpty)
					continue;
				let elements = DIExpr.GetElements(expression, .. scope .());
				if ((elements.Count == 2) && (elements[0] == DIExpr.cPlusUconst))
					mGlobalOffsets.TryAdd(node, elements[1]);
				// Emit constant global variables in a global symbol section.
				if (!variables.TryGetValue((MDNode)entry, let variable))
				{
					if (DIExpr.IsConstant(elements).HasValue)
						mGlobals.Add(.() { mNode = node, mExpression = expression });
					continue;
				}
				if (variable.IsDeclarationForLinker)
					continue;
				let info = GlobalInfo() { mNode = node, mVariable = variable };
				let scopeNode = node.ScopeNode;
				if ((scopeNode != null) && scopeNode.IsLocalScope)
				{
					// Locate a global variable list for this scope, creating one if necessary.
					if (mScopeGlobals.TryAdd(scopeNode, ?, var list))
						*list = new .();
					(*list).Add(info);
				}
				else if (variable.mComdat != null)
					// Emit this global variable into a COMDAT section.
					mComdatGlobals.Add(info);
				else
					// Emit this global variable in a single global symbol section.
					mGlobals.Add(info);
			}
		}
	}

	void CollectGlobalTypes()
	{
		void Collect(List<GlobalInfo> globals)
		{
			for (let global in globals)
			{
				GetCompleteTypeIndex(global.mNode.DeclaredType);
				GetFullyQualifiedName(global.mNode.ScopeNode, global.mNode.Name, scope .());
			}
		}
		Collect(mGlobals);
		Collect(mComdatGlobals);
	}

	void EmitGlobals()
	{
		// First, emit all globals that are not in a comdat in a single symbol substream. MSVC doesn't like it if the substream is empty, so only open it if we
		// have at least one global to emit.
		SwitchToDebugSection(null);
		if (!mGlobals.IsEmpty || !mStaticConstMembers.IsEmpty)
		{
			mStreamer.AddComment("Symbol subsection for globals");
			let end = BeginSubsection(cSymbolsSubsection);
			for (let global in mGlobals)
				EmitGlobal(global);
			EmitStaticConstMembers();
			EndSubsection(end);
		}
		// Second, emit each global that is in a comdat into its own .debug$S section along with its own symbol substream.
		for (let global in mComdatGlobals)
		{
			mStreamer.AddComment(scope $"Symbol subsection for {DwarfDebug.DropManglingEscape(global.mVariable.Name)}");
			SwitchToDebugSection(mPrinter.GetSymbol(global.mVariable));
			let end = BeginSubsection(cSymbolsSubsection);
			EmitGlobal(global);
			EndSubsection(end);
		}
	}

	void EmitConstant(MDNode type, int64 value, bool isSigned, StringView name)
	{
		let record = BeginRecord(cConstant, "S_CONSTANT");
		EmitComment("Type", GetTypeIndex(type).mIndex);
		mStreamer.AddComment("Value");
		// Encoded integers shouldn't need more than 10 bytes.
		let data = scope List<uint8>();
		if (isSigned)
			TypeRecordWriter.WriteSigned(data, value);
		else
			TypeRecordWriter.WriteUnsigned(data, (.)value);
		mStreamer.EmitBinaryData(data);
		mStreamer.AddComment("Name");
		EmitName(name);
		EndRecord(record);
	}

	void EmitStaticConstMembers()
	{
		for (int i < mStaticConstMembers.Count)
		{
			let member = mStaticConstMembers[i];
			int64 value;
			bool isSigned = false;
			let constant = member.GetValue("extraData");
			if (let integer = constant as ConstantInt)
			{
				isSigned = !IsUnsignedDIType(member.BaseType);
				value = !isSigned ? (int64)integer.mValue.LimitedValue() : (integer.mValue.Width <= 64) ? integer.mValue.SExtValue : int64.MinValue;
			}
			else
				value = (int64)((ConstantFP)constant).mValue.mBits.LimitedValue();
			EmitConstant(member.BaseType, value, isSigned, GetFullyQualifiedName(member.ScopeNode, member.Name, .. scope .()));
		}
	}

	static bool IsFloatDIType(MDNode declaredType)
	{
		var type = declaredType;
		while (type.Is("DIDerivedType"))
		{
			switch (type.Tag)
			{
			case Dwarf.DW_TAG_pointer_type, Dwarf.DW_TAG_ptr_to_member_type, Dwarf.DW_TAG_reference_type, Dwarf.DW_TAG_rvalue_reference_type: return false;
			default: type = type.BaseType;
			}
		}
		return type.Is("DIBasicType") && (type.GetUInt("encoding") == Dwarf.DW_ATE_float);
	}

	void EmitGlobal(GlobalInfo global)
	{
		let node = global.mNode;
		var scopeNode = node.ScopeNode;
		// For static data members, get the scope from the declaration.
		if (let member = node.GetNode("declaration"))
			scopeNode = member.ScopeNode;
		// For static local variables and Fortran, the scoping portion is elided in its name so that we can reference the variable in the command line of the VS
		// debugger.
		let name = scope String();
		if (IsFortran || ((scopeNode != null) && scopeNode.IsLocalScope))
			name.Append(node.Name);
		else
			GetFullyQualifiedName(scopeNode, node.Name, name);
		if (global.mVariable == null)
		{
			let elements = DIExpr.GetElements(global.mExpression, .. scope .());
			// Use unsigned for floats.
			let isUnsigned = IsFloatDIType(node.DeclaredType) || IsUnsignedDIType(node.DeclaredType);
			EmitConstant(node.DeclaredType, (.)elements[1], !isUnsigned, name);
			return;
		}
		// DataSym record, see SymbolRecord.h for more info. Thread local data happens to have the same format as global data.
		let symbol = mPrinter.GetSymbol(global.mVariable);
		let isLocal = node.GetBool("isLocal");
		let isThreadLocal = global.mVariable.IsThreadLocal;
		let record = BeginRecord(isThreadLocal ? (isLocal ? cLThread32 : cGThread32) : (isLocal ? cLData32 : cGData32),
			isThreadLocal ? (isLocal ? "S_LTHREAD32" : "S_GTHREAD32") : (isLocal ? "S_LDATA32" : "S_GDATA32"));
		EmitComment("Type", GetCompleteTypeIndex(node.DeclaredType).mIndex);
		EmitSectionOffset("DataOffset", symbol, mGlobalOffsets.TryGetValue(node, let offset) ? offset : 0);
		EmitSectionIndex("Segment", symbol);
		mStreamer.AddComment("Name");
		EmitName(name, 12);
		EndRecord(record);
	}
}
