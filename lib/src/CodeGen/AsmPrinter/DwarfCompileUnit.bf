// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DwarfCompileUnit.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// A compile unit, or the skeleton of one whose contents are in a .dwo file.
class DwarfCompileUnit : DwarfUnit
{
	/// A base type that expressions refer to.
	public class BaseTypeRef
	{
		public uint64 mBitSize;
		public uint64 mEncoding;
		public DIE mDie;
	}

	/// Where a global variable is: the symbol, or null, and the expression, or null.
	public struct GlobalExpr
	{
		public GlobalVariable mVar;
		public MDNode mExpression;
	}

	public readonly bool mIsSkeleton;
	public bool mHasRangeLists;
	/// Set if this unit goes into a .dwo file.
	public DwarfCompileUnit mSkeleton;
	/// The start of the line table of the unit.
	public MCSymbol mLineTableStart;
	/// The start of the macros of the unit.
	public MCSymbol mMacroBeginLabel;
	public Dictionary<String, DIE> mGlobalNames = new .() ~ DeleteDictionaryAndKeys!(_);
	public Dictionary<String, DIE> mGlobalTypes = new .() ~ DeleteDictionaryAndKeys!(_);
	public List<RangeSpan> mRanges = new .() ~ delete _;
	/// What ranges and locations are relative to, or null.
	public MCSymbol mBaseAddress;
	/// Static variables, types and imports in subprograms of this unit.
	public List<MDNode> mDeferredLocalDecls = new .() ~ delete _;
	HashSet<MDNode> mDeferredSet = new .() ~ delete _;
	Dictionary<MDNode, DIE> mLexicalBlockDIEs = new .() ~ delete _;
	List<(MDNode mScope, DIE mDie)> mInlinedScopeDIEs = new .() ~ delete _;
	public List<BaseTypeRef> mExprRefedBaseTypes = new .() ~ DeleteContainerAndItems!(_);
	public uint64 mDWOId;
	MDNode mLastFile;
	uint32 mLastFileID;

	// For .dwo files, whose units share nothing
	Dictionary<MDNode, DIE> mOwnAbstractScopeDIEs = new .() ~ delete _;
	Dictionary<MDNode, DbgEntity> mOwnAbstractEntities = new .() ~ DeleteDictionaryAndValues!(_);
	HashSet<MDNode> mOwnFinalizedAbstractSubprograms = new .() ~ delete _;

	public this(int uniqueID, MDNode node, AsmPrinter printer, DwarfDebug debug, DwarfFile file, bool isSkeleton = false)
		: base((isSkeleton && (printer.DwarfVersion >= 5)) ? Dwarf.DW_TAG_skeleton_unit : Dwarf.DW_TAG_compile_unit, node, printer, debug, file, uniqueID)
	{
		mIsSkeleton = isSkeleton;
		InsertDIE(node, mUnitDie);
		mMacroBeginLabel = printer.mContext.CreateTempSymbol("cu_macro_begin");
	}

	public override DwarfCompileUnit CompileUnit => this;
	public override bool IsDwoUnit => mDebug.mHasSplitDwarf && (mSkeleton != null);
	bool OwnsAbstractScopes => IsDwoUnit && !mDebug.mShareAcrossDWOCUs;
	public Dictionary<MDNode, DIE> AbstractScopeDIEs => OwnsAbstractScopes ? mOwnAbstractScopeDIEs : mFile.mAbstractScopeDIEs;
	Dictionary<MDNode, DbgEntity> AbstractEntities => OwnsAbstractScopes ? mOwnAbstractEntities : mFile.mAbstractEntities;
	HashSet<MDNode> FinalizedAbstractSubprograms => OwnsAbstractScopes ? mOwnFinalizedAbstractSubprograms : mFile.mFinalizedAbstractSubprograms;

	DIE GetAbstractScopeDIE(MDNode node) => AbstractScopeDIEs.TryGetValue(node, let die) ? die : null;

	/// Whether only the inlined subroutines are described.
	public bool IncludeMinimalInlineScopes => (mEmissionKind == cEmissionLineTablesOnly) || (mDebug.mHasSplitDwarf && (mSkeleton == null));

	// Addresses

	public void AddLabelAddress(DIE die, uint32 attribute, MCSymbol label)
	{
		if (((mSkeleton != null) || !mDebug.mHasSplitDwarf) && (label != null))
			mDebug.AddArangeLabel(label, this);
		if ((!mDebug.mHasSplitDwarf || (mSkeleton == null)) && (Version < 5))
		{
			AddLocalLabelAddress(die, attribute, label);
			return;
		}
		let baseLabel = GetAddressBase(label);
		if ((baseLabel == null) || (baseLabel == label))
		{
			AddUInt(die, attribute, (Version >= 5) ? Dwarf.DW_FORM_addrx : Dwarf.DW_FORM_GNU_addr_index, mDebug.mAddressPool.GetIndex(label));
			return;
		}
		if (mDebug.mMinimizeAddr == .Expressions)
		{
			let block = mDebug.mArena.CreateBlock();
			AddPoolOpAddress(block, label);
			AddBlock(die, attribute, Dwarf.DW_FORM_exprloc, block);
		}
		else
			AddAttribute(die, attribute, Dwarf.DW_FORM_LLVM_addrx_offset, .AddrOffset, mDebug.mAddressPool.GetIndex(baseLabel), label, baseLabel);
	}

	public void AddLocalLabelAddress(DIE die, uint32 attribute, MCSymbol label)
	{
		if (label != null)
			AddLabel(die, attribute, Dwarf.DW_FORM_addr, label);
		else
			AddUInt(die, attribute, Dwarf.DW_FORM_addr, 0);
	}

	public override uint32 GetOrCreateSourceID(MDNode file)
	{
		// The directives of assembly do not tell units apart.
		let streamer = mPrinter.mStreamer;
		let unitID = streamer.HasRawTextSupport ? 0 : mUniqueID;
		if (file == null)
			return streamer.EmitDwarfFileDirective(0, "", "", null, null, unitID);
		if (mLastFile != file)
		{
			mLastFile = file;
			mLastFileID = streamer.EmitDwarfFileDirective(0, file.GetString("directory"), file.GetString("filename"), mDebug.GetMD5(file),
				DwarfDebug.GetSource(file), unitID);
		}
		return mLastFileID;
	}

	// Global variables

	public DIE GetOrCreateGlobalVariableDIE(MDNode variable, Span<GlobalExpr> expressions)
	{
		if (let die = GetDIE(variable))
			return die;
		var context = variable.ScopeNode;
		let type = variable.DeclaredType;
		let contextDie = ((context != null) && context.Is("DICommonBlock")) ? GetOrCreateCommonBlock(context, expressions) :
			GetOrCreateContextDIE(context);
		let die = CreateAndAddDIE(Dwarf.DW_TAG_variable, contextDie, variable);
		let isDefinition = variable.GetBool("isDefinition");
		if (let member = variable.GetNode("declaration"))
		{
			context = member.ScopeNode;
			AddDIEEntry(die, Dwarf.DW_AT_specification, GetOrCreateStaticMemberDIE(member));
			// A different type may tell more.
			if (type != member.BaseType)
				AddType(die, type);
		}
		else
		{
			if (!variable.Name.IsEmpty)
				AddString(die, Dwarf.DW_AT_name, variable.Name);
			if (type != null)
				AddType(die, type);
			if (!variable.GetBool("isLocal"))
				AddFlag(die, Dwarf.DW_AT_external);
			AddSourceLine(die, variable);
		}
		if (!isDefinition)
			AddFlag(die, Dwarf.DW_AT_declaration);
		else
			AddGlobalName(variable.Name, die, context);
		AddAnnotations(die, variable);
		if (variable.AlignInBytes != 0)
			AddUInt(die, Dwarf.DW_AT_alignment, Dwarf.DW_FORM_udata, variable.AlignInBytes);
		AddTemplateParams(die, variable.GetNodes("templateParams"));
		AddLocationAttribute(die, variable, expressions);
		return die;
	}

	void AddLocationAttribute(DIE die, MDNode variable, Span<GlobalExpr> expressions)
	{
		bool isInAccelTable = false;
		DIEDwarfExpression location = null;
		defer { delete location; }
		for (let global in expressions)
		{
			let elements = scope List<uint64>();
			bool? isSignedConstant = null;
			if (global.mExpression != null)
			{
				DIExpr.GetElements(global.mExpression, elements);
				isSignedConstant = DIExpr.IsConstant(elements);
			}
			if ((expressions.Length == 1) && isSignedConstant.HasValue)
			{
				isInAccelTable = true;
				AddConstantValue(die, !isSignedConstant.Value, elements[1]);
				break;
			}
			if (global.mVar == null)
			{
				if (!isSignedConstant.HasValue)
					continue;
			}
			// The address of what is imported needs a load.
			else if (global.mVar.mDLLStorage == .Import)
				continue;
			if (location == null)
			{
				isInAccelTable = true;
				location = new .(mPrinter, this, mDebug.mArena.CreateLoc());
			}
			if (global.mExpression != null)
				location.AddFragmentOffset(global.mExpression);
			if (global.mVar != null)
				AddGlobalAddress(location.mBlock, global.mVar);
			// Variables with symbols are in memory.
			if (location.IsUnknownLocation)
				location.SetMemoryLocationKind();
			location.AddExpression(scope .(global.mExpression));
		}
		if (location != null)
			AddBlock(die, Dwarf.DW_AT_location, location.Finish());
		let linkageName = variable.LinkageName;
		if (mDebug.mUseAllLinkageNames)
			AddLinkageName(die, linkageName);
		if (isInAccelTable)
		{
			mDebug.AddAccelName(this, variable.Name, die);
			if (!linkageName.IsEmpty && (variable.Name != linkageName) && mDebug.mUseAllLinkageNames)
				mDebug.AddAccelName(this, linkageName, die);
		}
	}

	void AddGlobalAddress(DIEBlock block, GlobalVariable global)
	{
		let symbol = mPrinter.GetSymbol(global);
		if (global.mThreadLocal == .None)
		{
			mDebug.AddArangeLabel(symbol, this);
			AddOpAddress(block, symbol);
			return;
		}
		if (mPrinter.mMachine.mOptions.mEmulatedTLS)
			return;
		if (!mDebug.mHasSplitDwarf)
		{
			// The offset in the thread-local block of the module, and then an operation that looks up the address
			let isSmall = mPrinter.mContext.mAsmInfo.mCodePointerSize == 4;
			AddOp(block, isSmall ? Dwarf.DW_OP_const4u : Dwarf.DW_OP_const8u);
			AddAttribute(block, 0, isSmall ? Dwarf.DW_FORM_data4 : Dwarf.DW_FORM_data8, .Expr, 0, mPrinter.mObjectFile.GetDebugThreadLocalSymbol(symbol));
		}
		else
		{
			AddOp(block, Dwarf.DW_OP_GNU_const_index);
			AddUInt(block, Dwarf.DW_FORM_udata, mDebug.mAddressPool.GetIndex(symbol, true));
		}
		AddOp(block, mDebug.mUseGNUTLSOpcode ? Dwarf.DW_OP_GNU_push_tls_address : Dwarf.DW_OP_form_tls_address);
	}

	DIE GetOrCreateCommonBlock(MDNode node, Span<GlobalExpr> expressions)
	{
		if (let die = GetDIE(node))
			return die;
		let die = CreateAndAddDIE(Dwarf.DW_TAG_common_block, GetOrCreateContextDIE(node.ScopeNode), node);
		let name = node.Name.IsEmpty ? "_BLNK_" : node.Name;
		AddString(die, Dwarf.DW_AT_name, name);
		AddGlobalName(name, die, node.ScopeNode);
		if (node.File != null)
			AddSourceLine(die, node);
		if (let variable = node.GetNode("declaration"))
			AddLocationAttribute(die, variable, expressions);
		return die;
	}

	// Ranges

	public void AddRange(RangeSpan range)
	{
		mDebug.InsertSectionLabel(range.mBegin);
		let previous = mDebug.mPreviousUnit;
		mDebug.mPreviousUnit = this;
		if (mRanges.IsEmpty || (previous != this) || (mRanges.Back.mEnd.Section != range.mEnd.Section))
		{
			// The sequence in the line table ends with the range.
			if (previous != null)
				mDebug.TerminateLineTable(previous);
			mRanges.Add(range);
			return;
		}
		mRanges[mRanges.Count - 1].mEnd = range.mEnd;
	}

	MCSymbol LineSectionStart => mPrinter.mContext.ObjectFileInfo.DwarfLineSection.mBegin;

	public void InitStmtList()
	{
		if (IsDebugDirectivesOnly)
			return;
		mLineTableStart = mDebug.mUseSectionsAsReferences ? LineSectionStart : mPrinter.mStreamer.GetDwarfLineTableSymbol(mUniqueID);
		AddSectionLabel(mUnitDie, Dwarf.DW_AT_stmt_list, mLineTableStart);
	}

	public void ApplyStmtList(DIE die) => AddSectionLabel(die, Dwarf.DW_AT_stmt_list, mLineTableStart);

	public void AttachLowHighPC(DIE die, MCSymbol begin, MCSymbol end)
	{
		AddLabelAddress(die, Dwarf.DW_AT_low_pc, begin);
		if (Version >= 4)
			AddLabelDelta(die, Dwarf.DW_AT_high_pc, end, begin);
		else
			AddLabelAddress(die, Dwarf.DW_AT_high_pc, end);
	}

	public void AttachRangesOrLowHighPC(DIE die, List<RangeSpan> ranges)
	{
		if (!mDebug.mUseRangesSection || ((ranges.Count == 1) &&
			(!mDebug.AlwaysUseRanges(this) || (mDebug.GetSectionLabel(ranges[0].mBegin.Section) == ranges[0].mBegin))))
			AttachLowHighPC(die, ranges[0].mBegin, ranges.Back.mEnd);
		else
			AddScopeRangeList(die, ranges);
	}

	void AttachRangesOrLowHighPC(DIE die, List<LexicalScope.InsnRange> ranges)
	{
		let spans = scope List<RangeSpan>();
		for (let range in ranges)
		{
			let begin = mDebug.GetLabelBeforeInsn(range.mFirst), end = mDebug.GetLabelAfterInsn(range.mLast);
			let first = range.mFirst.mParent, last = range.mLast.mParent;
			// For each section of basic blocks, the begin and end label must be added to the list.
			for (var block = first;; block = block.mNext)
			{
				let isLast = block.mSection == last.mSection;
				if (isLast || block.mIsEndSection)
				{
					let section = mPrinter.GetSectionRange(block);
					spans.Add(.((block.mSection == first.mSection) ? begin : section.mBegin, isLast ? end : section.mEnd));
				}
				if (isLast)
					break;
			}
		}
		AttachRangesOrLowHighPC(die, spans);
	}

	public void AddScopeRangeList(DIE die, List<RangeSpan> ranges)
	{
		mHasRangeLists = true;
		let file = ((Version < 5) && (mSkeleton != null)) ? mSkeleton.mFile : mFile;
		let index = file.AddRange(mSkeleton ?? this, ranges);
		if (Version >= 5)
		{
			AddUInt(die, Dwarf.DW_AT_ranges, Dwarf.DW_FORM_rnglistx, (.)index);
			return;
		}
		let label = file.mRangeLists[index].mLabel;
		// In .dwo files the offsets are relative to DW_AT_GNU_ranges_base.
		if (IsDwoUnit)
			AddSectionDelta(die, Dwarf.DW_AT_ranges, label, mPrinter.mContext.ObjectFileInfo.DwarfRangesSection.mBegin);
		else
			AddSectionLabel(die, Dwarf.DW_AT_ranges, label);
	}

	// Subprograms and scopes

	/// Completes the entry of the current function.
	public DIE UpdateSubprogramScopeDIE(MDNode subprogram, IRFunction func, MCSymbol lineTableLabel)
	{
		let die = GetOrCreateSubprogramDIE(subprogram, func, IncludeMinimalInlineScopes);
		let ranges = scope List<RangeSpan>();
		for (let range in mPrinter.mSectionRanges)
			ranges.Add(.(range.mBegin, range.mEnd));
		AttachRangesOrLowHighPC(die, ranges);
		let machineFunc = mPrinter.mFunc;
		if (mDebug.mHasAppleExtensionAttributes && !AsmPrinter.KeepsFramePointer(machineFunc))
			AddFlag(die, Dwarf.DW_AT_APPLE_omit_frame_ptr);
		if (mDebug.mOptions.mEmitFuncLineTableOffsets && (lineTableLabel != null))
			AddSectionLabel(die, Dwarf.DW_AT_LLVM_stmt_sequence, lineTableLabel);
		if (!IncludeMinimalInlineScopes)
		{
			let cfaOffset = machineFunc.mFrameLowering.GetDwarfFrameBaseCFA(machineFunc);
			if (cfaOffset.HasValue)
			{
				let block = mDebug.mArena.CreateLoc();
				AddOp(block, Dwarf.DW_OP_call_frame_cfa);
				let offset = cfaOffset.Value;
				if (offset != 0)
				{
					AddOp(block, Dwarf.DW_OP_consts);
					AddSInt(block, 0, Dwarf.DW_FORM_sdata, offset);
					AddOp(block, Dwarf.DW_OP_plus);
				}
				AddBlock(die, Dwarf.DW_AT_frame_base, block);
			}
			else
				AddAddress(die, Dwarf.DW_AT_frame_base, .(machineFunc.mRegisterInfo.GetFrameRegister(machineFunc)));
		}
		mDebug.AddSubprogramNames(this, subprogram, die);
		return die;
	}

	void ConstructScopeDIE(LexicalScope lexicalScope, DIE parent)
	{
		// Inlined subprograms
		if ((lexicalScope.mParent != null) && lexicalScope.mNode.Is("DISubprogram"))
		{
			CreateAndAddScopeChildren(lexicalScope, ConstructInlinedScopeDIE(lexicalScope, parent));
			return;
		}
		if (mDebug.IsLexicalScopeDIENull(lexicalScope))
			return;
		let die = ConstructLexicalScopeDIE(lexicalScope);
		parent.AddChild(die);
		CreateAndAddScopeChildren(lexicalScope, die);
	}

	DIE ConstructInlinedScopeDIE(LexicalScope lexicalScope, DIE parent)
	{
		let subprogram = lexicalScope.mNode.Subprogram;
		let origin = GetAbstractScopeDIE(subprogram);
		if (origin == null)
			Runtime.FatalError(scope $"no abstract entry for the inlined subprogram {subprogram.Name}");
		let die = parent.AddChild(mDebug.mArena.CreateDIE(Dwarf.DW_TAG_inlined_subroutine));
		AddDIEEntry(die, Dwarf.DW_AT_abstract_origin, origin);
		AttachRangesOrLowHighPC(die, lexicalScope.mRanges);
		let location = lexicalScope.mInlinedAt;
		AddUInt(die, Dwarf.DW_AT_call_file, GetOrCreateSourceID(location.File));
		AddUInt(die, Dwarf.DW_AT_call_line, location.Line);
		if (location.Column != 0)
			AddUInt(die, Dwarf.DW_AT_call_column, location.Column);
		if ((location.Discriminator != 0) && (Version >= 4))
			AddUInt(die, Dwarf.DW_AT_GNU_discriminator, location.Discriminator);
		mDebug.AddSubprogramNames(this, subprogram, die);
		return die;
	}

	DIE ConstructLexicalScopeDIE(LexicalScope lexicalScope)
	{
		let node = lexicalScope.mNode;
		let die = mDebug.mArena.CreateDIE(Dwarf.DW_TAG_lexical_block);
		if (lexicalScope.mIsAbstract)
		{
			AbstractScopeDIEs[node] = die;
			return die;
		}
		if (lexicalScope.mInlinedAt == null)
			mLexicalBlockDIEs[node] = die;
		else
			mInlinedScopeDIEs.Add((node, die));
		AttachRangesOrLowHighPC(die, lexicalScope.mRanges);
		return die;
	}

	/// Returns the entry of the object pointer if it is among the children, or null.
	DIE CreateAndAddScopeChildren(LexicalScope lexicalScope, DIE die)
	{
		DIE objectPointer = null;
		if (mFile.mScopeVariables.TryGetValue(lexicalScope, let vars))
		{
			for (let variable in vars.mArgs)
				AddVariableChild(die, variable, lexicalScope, ref objectPointer);
			let sorted = scope List<DbgVariable>();
			SortLocalVars(vars.mLocals, sorted);
			for (let variable in sorted)
				AddVariableChild(die, variable, lexicalScope, ref objectPointer);
		}
		if (mFile.mScopeLabels.TryGetValue(lexicalScope, let labels))
		{
			for (let label in labels)
			{
				let labelDie = die.AddChild(mDebug.mArena.CreateDIE(label.Tag));
				InsertDIE(label.mEntity, labelDie);
				label.mDie = labelDie;
				if (lexicalScope.mIsAbstract)
					ApplyLabelAttributes(label, labelDie);
			}
		}
		if (!IncludeMinimalInlineScopes && (lexicalScope.mInlinedAt == null))
		{
			if (let decls = mDebug.GetLocalDecls(lexicalScope.mNode))
			{
				for (let decl in decls)
				{
					if (mDeferredSet.Add(decl))
						mDeferredLocalDecls.Add(decl);
				}
			}
		}
		for (let child in lexicalScope.mChildren)
		{
			// The children of a block with nothing else in it belong to its parent.
			if (IsSkippedScope(child))
				CreateAndAddScopeChildren(child, die);
			else
				ConstructScopeDIE(child, die);
		}
		return objectPointer;
	}

	bool IsSkippedScope(LexicalScope lexicalScope)
	{
		if (lexicalScope.mNode.Is("DISubprogram") || mFile.mScopeVariables.ContainsKey(lexicalScope))
			return false;
		return IncludeMinimalInlineScopes || (mDebug.GetLocalDecls(lexicalScope.mNode) == null);
	}

	void AddVariableChild(DIE parent, DbgVariable variable, LexicalScope lexicalScope, ref DIE objectPointer)
	{
		let die = ConstructVariableDIE(variable, lexicalScope.mIsAbstract);
		parent.AddChild(die);
		if (variable.IsObjectPointer)
			objectPointer = die;
	}

	/// The variables that the bounds of the type of a variable refer to.
	static void AddDependencies(DbgVariable variable, List<MDNode> dependencies)
	{
		let type = variable.Type;
		if ((type == null) || !type.Is("DICompositeType") || (type.Tag != Dwarf.DW_TAG_array_type))
			return;
		void Check(MDNode node, StringView field)
		{
			let dependency = node.GetNode(field);
			if ((dependency != null) && dependency.IsVariable)
				dependencies.Add(dependency);
		}
		Check(type, "dataLocation");
		Check(type, "associated");
		Check(type, "allocated");
		for (let element in type.GetNodes("elements"))
		{
			let node = element as MDNode;
			if ((node == null) || (!node.Is("DISubrange") && !node.Is("DIGenericSubrange")))
				continue;
			Check(node, "count");
			Check(node, "lowerBound");
			Check(node, "upperBound");
			Check(node, "stride");
		}
	}

	/// Puts variables behind those that their types refer to.
	static void SortLocalVars(List<DbgVariable> input, List<DbgVariable> result)
	{
		let byNode = scope Dictionary<MDNode, DbgVariable>();
		let work = scope List<(DbgVariable mVariable, bool mIsDone)>();
		for (int i = input.Count - 1; i >= 0; i--)
		{
			byNode.TryAdd(input[i].mEntity, input[i]);
			work.Add((input[i], false));
		}
		let visited = scope HashSet<DbgVariable>();
		let visiting = scope HashSet<DbgVariable>();
		let dependencies = scope List<MDNode>();
		while (!work.IsEmpty)
		{
			let (variable, isDone) = work.PopBack();
			if (visited.Contains(variable))
				continue;
			if (isDone)
			{
				visited.Add(variable);
				result.Add(variable);
				continue;
			}
			if (!visiting.Add(variable))
				return;
			work.Add((variable, true));
			dependencies.Clear();
			AddDependencies(variable, dependencies);
			for (let dependency in dependencies)
			{
				if (byNode.TryGetValue(dependency, let other))
					work.Add((other, false));
			}
		}
	}

	public DIE ConstructSubprogramScopeDIE(MDNode subprogram, IRFunction func, LexicalScope lexicalScope, MCSymbol lineTableLabel)
	{
		let die = UpdateSubprogramScopeDIE(subprogram, func, lineTableLabel);
		if (lexicalScope != null)
		{
			if (let objectPointer = CreateAndAddScopeChildren(lexicalScope, die))
				AddDIEEntry(die, Dwarf.DW_AT_object_pointer, objectPointer);
		}
		// A null at the end of several types stands for variable arguments.
		let types = subprogram.DeclaredType.GetNodes("types");
		if ((types.Length > 1) && (types[types.Length - 1] == null) && !IncludeMinimalInlineScopes)
			die.AddChild(mDebug.mArena.CreateDIE(Dwarf.DW_TAG_unspecified_parameters));
		return die;
	}

	public DIE GetOrCreateAbstractSubprogramDIE(MDNode subprogram)
	{
		if (let die = GetAbstractScopeDIE(subprogram))
			return die;
		let (contextDie, contextUnit) = GetOrCreateAbstractSubprogramContextDIE(subprogram);
		return CreateAbstractSubprogramDIE(subprogram, contextDie, contextUnit);
	}

	DIE CreateAbstractSubprogramDIE(MDNode subprogram, DIE contextDie, DwarfCompileUnit unit)
	{
		// Lookups of the node must not find the abstract entry.
		let die = unit.CreateAndAddDIE(Dwarf.DW_TAG_subprogram, contextDie);
		unit.AbstractScopeDIEs[subprogram] = die;
		unit.ApplySubprogramAttributesToDefinition(subprogram, die);
		if (Version <= 4)
			unit.AddSInt(die, Dwarf.DW_AT_inline, Dwarf.DW_INL_inlined);
		else
			unit.AddSInt(die, Dwarf.DW_AT_inline, Dwarf.DW_FORM_implicit_const, Dwarf.DW_INL_inlined);
		return die;
	}

	(DIE, DwarfCompileUnit) GetOrCreateAbstractSubprogramContextDIE(MDNode subprogram)
	{
		let isMinimal = IncludeMinimalInlineScopes;
		let ignoreScope = ShouldPlaceInUnitDIE(subprogram, isMinimal);
		let contextDie = GetOrCreateSubprogramContextDIE(subprogram, ignoreScope);
		if ((subprogram.GetNode("declaration") != null) && !isMinimal)
			GetOrCreateSubprogramDIE(subprogram.GetNode("declaration"), null);
		// The scope may be in another unit.
		return (contextDie, ignoreScope ? this : mDebug.LookupUnit(contextDie.UnitDie));
	}

	public void ConstructAbstractSubprogramScopeDIE(LexicalScope lexicalScope)
	{
		let subprogram = lexicalScope.mNode;
		if (!FinalizedAbstractSubprograms.Add(subprogram))
			return;
		let (contextDie, unit) = GetOrCreateAbstractSubprogramContextDIE(subprogram);
		let die = GetAbstractScopeDIE(subprogram) ?? CreateAbstractSubprogramDIE(subprogram, contextDie, unit);
		if (let objectPointer = unit.CreateAndAddScopeChildren(lexicalScope, die))
			unit.AddDIEEntry(die, Dwarf.DW_AT_object_pointer, objectPointer);
	}

	// Variables

	DIE ConstructVariableDIE(DbgVariable variable, bool isAbstract)
	{
		let die = mDebug.mArena.CreateDIE(variable.Tag);
		InsertDIE(variable.mEntity, die);
		variable.mDie = die;
		// The other variables get the common attributes later.
		if (isAbstract)
		{
			ApplyCommonVariableAttributes(variable, die);
			return die;
		}
		switch (variable.mKind)
		{
		case .None:
		case .Single:
			ApplySingleLocation(variable, die);
		case .Multi:
			AddAttribute(die, Dwarf.DW_AT_location, (Version >= 5) ? Dwarf.DW_FORM_loclistx : mDebug.SectionOffsetForm, .LocList, (.)variable.mListIndex);
			if (variable.mListTagOffset.HasValue)
				AddUInt(die, Dwarf.DW_AT_LLVM_tag_offset, Dwarf.DW_FORM_data1, variable.mListTagOffset.Value);
		case .FrameIndex:
			let expression = CreateExpression!();
			let func = mPrinter.mFunc;
			for (let fragment in variable.mFrameIndices)
			{
				var offset = func.mFrameLowering.GetFrameIndexReference(func, fragment.mFrameIndex, let register);
				expression.AddFragmentOffset(fragment.mExpression);
				let elements = scope List<uint64>();
				DIExpr.AppendOffset(elements, offset);
				if (fragment.mExpression != null)
				{
					let rest = scope List<uint64>();
					DIExpr.GetElements(fragment.mExpression, rest);
					elements.AddRange(rest);
				}
				let cursor = scope DIExpressionCursor((Span<uint64>)elements);
				expression.SetMemoryLocationKind();
				expression.AddMachineRegExpression(func.mRegisterInfo, cursor, register);
				expression.AddExpression(cursor);
			}
			FinishExpression(die, Dwarf.DW_AT_location, expression);
		case .EntryValue:
			let expression = CreateExpression!();
			for (let value in variable.mEntryValues)
			{
				expression.AddFragmentOffset(value.mExpression);
				let elements = scope List<uint64>();
				DIExpr.GetSingleLocationElements(value.mExpression, elements);
				let cursor = scope DIExpressionCursor((Span<uint64>)elements);
				expression.BeginEntryValueExpression(cursor);
				expression.AddMachineRegExpression(mPrinter.mFunc.mRegisterInfo, cursor, value.mRegister);
				expression.AddExpression(cursor);
			}
			AddBlock(die, Dwarf.DW_AT_location, expression.Finish());
		}
		return die;
	}

	mixin CreateExpression()
	{
		scope:mixin DIEDwarfExpression(mPrinter, this, mDebug.mArena.CreateLoc())
	}

	void FinishExpression(DIE die, uint32 attribute, DIEDwarfExpression expression)
	{
		AddBlock(die, attribute, expression.Finish());
		if (expression.mTagOffset.HasValue)
			AddUInt(die, Dwarf.DW_AT_LLVM_tag_offset, Dwarf.DW_FORM_data1, expression.mTagOffset.Value);
	}

	void ApplySingleLocation(DbgVariable variable, DIE die)
	{
		let value = variable.mValue;
		if (!value.mIsVariadic)
		{
			let entry = value.mEntries[0];
			switch (entry.mKind)
			{
			case .Location:
				if (variable.mExpression != null)
					AddComplexAddress(variable.mExpression, die, Dwarf.DW_AT_location, entry.mLocation);
				else
					AddAddress(die, Dwarf.DW_AT_location, entry.mLocation);
			case .Integer:
				if (variable.mExpression != null)
				{
					let expression = CreateExpression!();
					expression.AddFragmentOffset(variable.mExpression);
					expression.AddUnsignedConstant((uint64)entry.mInteger);
					expression.AddExpression(scope .(variable.mExpression));
					FinishExpression(die, Dwarf.DW_AT_location, expression);
				}
				else
					AddConstantValue(die, DwarfDebug.IsUnsignedDIType(variable.Type), (uint64)entry.mInteger);
			case .ConstantFP, .ConstantInt:
				AddConstantValue(die, entry.mConstant, variable.Type);
			case .TargetIndex:
				Runtime.FatalError("target indices are not locations of variables on this target");
			}
			return;
		}
		if (!value.IsDefined)
			return;
		let expression = CreateExpression!();
		expression.AddFragmentOffset(variable.mExpression);
		let registerInfo = mPrinter.mFunc.mRegisterInfo;
		if (!expression.AddExpression(scope .(variable.mExpression), scope [&](index, cursor) =>
			{
				let entry = value.mEntries[index];
				return DwarfDebug.AddLocEntry(entry, expression, registerInfo, cursor);
			}))
			return;
		FinishExpression(die, Dwarf.DW_AT_location, expression);
	}

	void ApplyCommonVariableAttributes(DbgVariable variable, DIE die)
	{
		if (!variable.Name.IsEmpty)
			AddString(die, Dwarf.DW_AT_name, variable.Name);
		if (variable.mEntity.AlignInBytes != 0)
			AddUInt(die, Dwarf.DW_AT_alignment, Dwarf.DW_FORM_udata, variable.mEntity.AlignInBytes);
		AddAnnotations(die, variable.mEntity);
		AddSourceLine(die, variable.mEntity);
		AddType(die, variable.Type);
		if (variable.IsArtificial)
			AddFlag(die, Dwarf.DW_AT_artificial);
	}

	void ApplyLabelAttributes(DbgLabel label, DIE die)
	{
		if (!label.Name.IsEmpty)
			AddString(die, Dwarf.DW_AT_name, label.Name);
		AddSourceLine(die, label.mEntity);
		if (label.mEntity.GetBool("isArtificial"))
			AddFlag(die, Dwarf.DW_AT_artificial);
		if (label.mEntity.HasField("coroSuspendIdx"))
			AddUInt(die, Dwarf.DW_AT_LLVM_coro_suspend_idx, label.mEntity.GetUInt("coroSuspendIdx"));
	}

	void AddLocationWithExpression(DIE die, uint32 attribute, MachineLocation location, Span<uint64> elements)
	{
		let expression = CreateExpression!();
		if (location.mIsIndirect)
			expression.SetMemoryLocationKind();
		let cursor = scope DIExpressionCursor(elements);
		if (!expression.AddMachineRegExpression(mPrinter.mFunc.mRegisterInfo, cursor, location.mRegister))
			return;
		expression.AddExpression(cursor);
		FinishExpression(die, attribute, expression);
	}

	void AddAddress(DIE die, uint32 attribute, MachineLocation location) => AddLocationWithExpression(die, attribute, location, default);

	/// The memory at a register plus an offset.
	void AddMemoryLocation(DIE die, uint32 attribute, MachineLocation location, int64 offset)
	{
		let elements = scope List<uint64>();
		DIExpr.AppendOffset(elements, offset);
		AddLocationWithExpression(die, attribute, location, elements);
	}

	void AddComplexAddress(MDNode node, DIE die, uint32 attribute, MachineLocation location)
	{
		let expression = CreateExpression!();
		expression.AddFragmentOffset(node);
		expression.SetLocation(location, node);
		let cursor = scope DIExpressionCursor(node);
		if (DIExpr.IsEntryValue(node))
			expression.BeginEntryValueExpression(cursor);
		if (!expression.AddMachineRegExpression(mPrinter.mFunc.mRegisterInfo, cursor, location.mRegister))
			return;
		expression.AddExpression(cursor);
		FinishExpression(die, attribute, expression);
	}

	// Call sites

	/// Whether an extension of GNU has to stand for features of DWARF 5.
	public bool UseGNUAnalogForDwarf5Feature => (Version <= 4) && !mDebug.TuneForLLDB;

	uint32 GetDwarf5OrGNUTag(uint32 tag)
	{
		if (!UseGNUAnalogForDwarf5Feature)
			return tag;
		return (tag == Dwarf.DW_TAG_call_site) ? Dwarf.DW_TAG_GNU_call_site : Dwarf.DW_TAG_GNU_call_site_parameter;
	}

	public uint32 GetDwarf5OrGNUAttribute(uint32 attribute)
	{
		if (!UseGNUAnalogForDwarf5Feature)
			return attribute;
		switch (attribute)
		{
		case Dwarf.DW_AT_call_all_calls: return Dwarf.DW_AT_GNU_all_call_sites;
		case Dwarf.DW_AT_call_target: return Dwarf.DW_AT_GNU_call_site_target;
		case Dwarf.DW_AT_call_target_clobbered: return Dwarf.DW_AT_GNU_call_site_target_clobbered;
		case Dwarf.DW_AT_call_origin: return Dwarf.DW_AT_abstract_origin;
		case Dwarf.DW_AT_call_return_pc: return Dwarf.DW_AT_low_pc;
		case Dwarf.DW_AT_call_value: return Dwarf.DW_AT_GNU_call_site_value;
		case Dwarf.DW_AT_call_tail_call: return Dwarf.DW_AT_GNU_tail_call;
		default: Runtime.FatalError(scope $"{Dwarf.AttributeName(attribute)} has no counterpart before DWARF 5");
		}
	}

	public uint64 GetDwarf5OrGNULocationAtom(uint64 op)
	{
		if (!UseGNUAnalogForDwarf5Feature)
			return op;
		if (op != Dwarf.DW_OP_entry_value)
			Runtime.FatalError("an operation has no counterpart before DWARF 5");
		return Dwarf.DW_OP_GNU_entry_value;
	}

	/// An indirect call has a target, a direct one callee.
	public DIE ConstructCallSiteEntryDIE(DIE parent, MDNode callee, IRFunction calleeFunc, bool isTail, MCSymbol returnLabel, MCSymbol callLabel,
		MachineLocation target, int64 offset, MDNode allocatedType)
	{
		let die = CreateAndAddDIE(GetDwarf5OrGNUTag(Dwarf.DW_TAG_call_site), parent);
		if (target.mRegister.IsValid)
		{
			let func = mPrinter.mFunc;
			let attribute = GetDwarf5OrGNUAttribute(func.mRegisterInfo.IsCalleeSavedPhysReg(target.mRegister.Physical, func) ?
				Dwarf.DW_AT_call_target : Dwarf.DW_AT_call_target_clobbered);
			if (target.mIsIndirect)
				AddMemoryLocation(die, attribute, target, offset);
			else
				AddAddress(die, attribute, target);
		}
		else if (callee != null)
		{
			let calleeDie = GetOrCreateSubprogramDIE(callee, calleeFunc);
			if (mDebug.mAddLinkageNamesToCallOrigins && !callee.IsDefinition && !calleeDie.HasAttribute(Dwarf.DW_AT_linkage_name))
				AddLinkageName(calleeDie, callee.LinkageName);
			AddDIEEntry(die, GetDwarf5OrGNUAttribute(Dwarf.DW_AT_call_origin), calleeDie);
		}
		if (isTail)
		{
			AddFlag(die, GetDwarf5OrGNUAttribute(Dwarf.DW_AT_call_tail_call));
			// GDB finds the branch by the return address of version 4.
			if (!UseGNUAnalogForDwarf5Feature)
				AddLabelAddress(die, Dwarf.DW_AT_call_pc, callLabel);
		}
		if (!isTail || UseGNUAnalogForDwarf5Feature)
			AddLabelAddress(die, GetDwarf5OrGNUAttribute(Dwarf.DW_AT_call_return_pc), returnLabel);
		if (allocatedType != null)
			AddType(die, allocatedType, Dwarf.DW_AT_LLVM_alloc_type);
		return die;
	}

	public void ConstructCallSiteParameterDIEs(DIE callSite, List<DbgCallSiteParam> parameters)
	{
		for (let parameter in parameters)
		{
			let die = mDebug.mArena.CreateDIE(GetDwarf5OrGNUTag(Dwarf.DW_TAG_call_site_parameter));
			AddAddress(die, Dwarf.DW_AT_location, .(parameter.mRegister));
			let expression = CreateExpression!();
			expression.mIsParameterValue = true;
			DwarfDebug.EmitDebugLocValue(mPrinter, null, parameter.mValue, expression);
			AddBlock(die, GetDwarf5OrGNUAttribute(Dwarf.DW_AT_call_value), expression.Finish());
			callSite.AddChild(die);
		}
	}

	// Imported entities

	DIE ConstructImportedEntityDIE(MDNode node)
	{
		let die = mDebug.mArena.CreateDIE(node.Tag);
		InsertDIE(node, die);
		let entity = node.GetNode("entity");
		DIE entityDie;
		if (entity.Is("DISubprogram"))
			entityDie = GetAbstractScopeDIE(entity) ?? GetOrCreateSubprogramDIE(entity, null);
		else if (entity.Is("DINamespace") || entity.Is("DIModule") || entity.IsType)
			entityDie = GetOrCreateContextDIE(entity);
		else if (entity.Is("DIGlobalVariable"))
			entityDie = GetOrCreateGlobalVariableDIE(entity, default);
		else if (entity.Is("DIImportedEntity"))
			entityDie = GetOrCreateImportedEntityDIE(entity);
		else
			entityDie = GetDIE(entity);
		if (entityDie == null)
			Runtime.FatalError("no entry for an imported entity");
		AddSourceLine(die, node);
		AddDIEEntry(die, Dwarf.DW_AT_import, entityDie);
		if (!node.Name.IsEmpty)
		{
			AddString(die, Dwarf.DW_AT_name, node.Name);
			mDebug.AddAccelNamespace(this, node.Name, die);
		}
		for (let element in node.GetNodes("elements"))
		{
			if (element != null)
				die.AddChild(ConstructImportedEntityDIE((MDNode)element));
		}
		return die;
	}

	public DIE GetOrCreateImportedEntityDIE(MDNode node)
	{
		if (let die = GetDIE(node))
			return die;
		let context = GetOrCreateContextDIE(node.ScopeNode);
		return context.AddChild(ConstructImportedEntityDIE(node));
	}

	// The end of the module

	public void FinishSubprogramDefinition(MDNode subprogram)
	{
		let die = GetDIE(subprogram);
		if (die == null)
			return;
		if (let origin = GetAbstractScopeDIE(subprogram))
			AddDIEEntry(die, Dwarf.DW_AT_abstract_origin, origin);
		else
			ApplySubprogramAttributesToDefinition(subprogram, die);
	}

	public void FinishEntityDefinition(DbgEntity entity)
	{
		let abstractEntity = GetExistingAbstractEntity(entity.mEntity);
		let die = entity.mDie;
		let label = entity as DbgLabel;
		if (abstractEntity?.mDie != null)
			AddDIEEntry(die, Dwarf.DW_AT_abstract_origin, abstractEntity.mDie);
		else if (label != null)
			ApplyLabelAttributes(label, die);
		else
			ApplyCommonVariableAttributes((DbgVariable)entity, die);
		if (label?.mSymbol == null)
			return;
		AddLabelAddress(die, Dwarf.DW_AT_low_pc, label.mSymbol);
		if (!label.Name.IsEmpty)
			mDebug.AddAccelName(this, label.Name, die);
	}

	public void AttachLexicalScopesAbstractOrigins()
	{
		for (let (node, die) in mLexicalBlockDIEs)
		{
			if (let origin = GetAbstractScopeDIE(node))
				AddDIEEntry(die, Dwarf.DW_AT_abstract_origin, origin);
		}
		for (let (node, die) in mInlinedScopeDIEs)
		{
			if (let origin = GetAbstractScopeDIE(node))
				AddDIEEntry(die, Dwarf.DW_AT_abstract_origin, origin);
		}
	}

	public DbgEntity GetExistingAbstractEntity(MDNode node) => AbstractEntities.TryGetValue(node, let entity) ? entity : null;

	public void CreateAbstractEntity(MDNode node, LexicalScope lexicalScope)
	{
		if (node.Is("DILocalVariable"))
		{
			let variable = new DbgVariable(node, null);
			AbstractEntities[node] = variable;
			mFile.AddScopeVariable(lexicalScope, variable);
		}
		else if (node.Is("DILabel"))
		{
			let label = new DbgLabel(node, null);
			AbstractEntities[node] = label;
			mFile.AddScopeLabel(lexicalScope, label);
		}
	}

	public override int HeaderSize
	{
		get
		{
			// The ID of the .dwo file
			let hasID = (Version >= 5) && ((mSkeleton != null) || mDebug.mHasSplitDwarf);
			return base.HeaderSize + (hasID ? 8 : 0);
		}
	}

	public override void EmitHeader(bool useOffsets)
	{
		// The offsets of units in .dwo files are not used.
		if ((mSkeleton == null) && !mDebug.mUseSectionsAsReferences)
		{
			mBeginLabel = mPrinter.mContext.CreateTempSymbol("cu_begin");
			mPrinter.mStreamer.EmitLabel(mBeginLabel);
		}
		let type = (mSkeleton != null) ? Dwarf.DW_UT_split_compile : mDebug.mHasSplitDwarf ? Dwarf.DW_UT_skeleton : Dwarf.DW_UT_compile;
		EmitCommonHeader(useOffsets, (.)type);
		if ((Version >= 5) && (type != Dwarf.DW_UT_compile))
			mPrinter.mStreamer.EmitInt64(mDWOId);
	}

	public bool HasDwarfPubSections
	{
		get
		{
			switch (mNameTableKind)
			{
			case .None, .Apple: return false;
			case .GNU: return true;
			case .Default:
				return mDebug.TuneForGDB && !IncludeMinimalInlineScopes && !IsDebugDirectivesOnly && (mDebug.mAccelTableKind != .Apple) && (Version < 5);
			}
		}
	}

	void AddGlobal(Dictionary<String, DIE> globals, MDNode context, StringView name, DIE die, bool replaces)
	{
		if (!HasDwarfPubSections)
			return;
		let key = scope String();
		AppendParentContext(context, key);
		key.Append(name);
		if (globals.TryAddAlt(StringView(key), let keyPtr, let valuePtr))
		{
			*keyPtr = new .(key);
			*valuePtr = die;
		}
		else if (replaces)
			*valuePtr = die;
	}

	public override void AddGlobalName(StringView name, DIE die, MDNode context) => AddGlobal(mGlobalNames, context, name, die, true);
	protected override void AddGlobalTypeName(MDNode type, DIE die, MDNode context) => AddGlobal(mGlobalTypes, context, type.Name, die, true);
	// An entry in the unit itself is better than none, which is what these stand for.
	public void AddGlobalNameForTypeUnit(StringView name, MDNode context) => AddGlobal(mGlobalNames, context, name, mUnitDie, false);
	public void AddGlobalTypeForTypeUnit(MDNode type, MDNode context) => AddGlobal(mGlobalTypes, context, type.Name, mUnitDie, false);

	public void ApplySubprogramAttributesToDefinition(MDNode subprogram, DIE die)
	{
		let context = (subprogram.GetNode("declaration") ?? subprogram).ScopeNode;
		ApplySubprogramAttributes(subprogram, die, IncludeMinimalInlineScopes);
		AddGlobalName(subprogram.Name, die, context);
	}

	protected override void FinishNonUnitTypeDIE(DIE die, MDNode type) => ConstructCompositeType(die, type);

	public void AddAddrTableBase() =>
		AddSectionLabel(mUnitDie, (Version >= 5) ? Dwarf.DW_AT_addr_base : Dwarf.DW_AT_GNU_addr_base, mDebug.mAddressPool.mBaseSymbol);

	/// Puts the base types of expressions first so that their offsets are small.
	public void CreateBaseTypeDIEs()
	{
		for (int i = mExprRefedBaseTypes.Count - 1; i >= 0; i--)
		{
			let type = mExprRefedBaseTypes[i];
			type.mDie = mUnitDie.AddChildFront(mDebug.mArena.CreateDIE(Dwarf.DW_TAG_base_type));
			AddString(type.mDie, Dwarf.DW_AT_name, scope $"{Dwarf.Name(DwarfNames.cEncoding, (.)type.mEncoding)}_{type.mBitSize}");
			AddUInt(type.mDie, Dwarf.DW_AT_encoding, Dwarf.DW_FORM_data1, type.mEncoding);
			AddUInt(type.mDie, Dwarf.DW_AT_byte_size, (type.mBitSize + 7) / 8);
		}
	}

	public override DIE GetOrCreateContextDIE(MDNode context)
	{
		if ((context == null) || !context.IsLocalScope)
			return base.GetOrCreateContextDIE(context);
		let node = context.NonLexicalBlockFileScope;
		if (node.Is("DILexicalBlock"))
		{
			if (AbstractScopeDIEs.ContainsKey(node.Subprogram))
				return GetAbstractScopeDIE(node);
			return mLexicalBlockDIEs.TryGetValue(node, let die) ? die : null;
		}
		return GetAbstractScopeDIE(node) ?? base.GetOrCreateContextDIE(node);
	}

	public override DIE GetOrCreateSubprogramDIE(MDNode subprogram, IRFunction func, bool isMinimal = false)
	{
		var func;
		if ((func == null) && subprogram.IsDefinition)
		{
			func = mDebug.mLexicalScopes.GetFunction(subprogram);
			// Without a function it only exists inlined, maybe into another unit.
			if (func == null)
				return mDebug.GetOrCreateAbstractSubprogramUnit(subprogram, this).GetOrCreateAbstractSubprogramDIE(subprogram);
		}
		return base.GetOrCreateSubprogramDIE(subprogram, func, isMinimal);
	}
}
