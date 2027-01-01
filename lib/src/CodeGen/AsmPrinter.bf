// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/AsmPrinter.cpp, for ELF
using System;
using System.Collections;
using System.IO;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;
using BeefLLVM.TargetParser;

namespace BeefLLVM.CodeGen;

/// Writes a module to a streamer: first Begin, then EmitFunction for functions after they went through all passes, then Finish.
abstract class AsmPrinter
{
	public readonly Module mModule;
	public readonly TargetMachine mMachine;
	public readonly MCContext mContext;
	public readonly MCStreamer mStreamer;
	protected readonly DataLayout mLayout;
	public readonly TargetLoweringObjectFile mObjectFile ~ delete _;
	/// Whether the streamer wants comments.
	protected readonly bool mIsVerbose;
	EHStreamer mExceptions ~ delete _;
	protected StackMaps mStackMaps = new .(this) ~ delete _;
	Dictionary<BasicBlock, MCSymbol> mBlockSymbols = new .() ~ delete _;

	// The current function

	public MachineFunction mFunc;
	/// Whether there are functions with and without split stacks. The linker has to know.
	bool mHasSplitStack, mHasNoSplitStack;
	protected MCSymbol mFunctionSymbol;
	public MachineFunction CurrentFunction => mFunc;
	public MCSymbol CurrentFunctionSymbol => mFunctionSymbol;
	/// Where offsets into the function are counted from.
	public MCSymbol CurrentFunctionSymbolForSize => mFunctionSymbol;
	/// A label at the start, if something refers to it.
	public MCSymbol mFunctionBegin;
	public MCSymbol mFunctionEnd;
	/// The parts of the function that are in sections of their own, the one with the entry first.
	public List<BlockSectionRange> mSectionRanges = new .() ~ delete _;
	/// The symbol that this module uses for a function that others may not replace, or null.
	MCSymbol mFunctionLocal;
	MachineDominatorTree mDominators ~ delete _;
	MachineLoopInfo mLoops ~ delete _;

	protected this(Module module, TargetMachine machine, MCStreamer streamer)
	{
		mModule = module;
		mMachine = machine;
		mStreamer = streamer;
		mContext = streamer.mContext;
		mLayout = module.mDataLayout;
		mIsVerbose = streamer.IsVerboseAsm;
		mObjectFile = new .(mContext, module, machine);
		mExceptions = (machine.mOptions.mExceptionModel == .WinEH) ? new WinException(this) : new EHStreamer(this);
		if (module.GetModuleFlag("cfguard") is ConstantInt)
			mControlFlowGuard = new .(this);
	}

	/// Where the instructions that unwind functions go.
	public enum CFISection
	{
		None, EH, Debug
	}
	/// What the functions of the module need at least.
	public CFISection mCFISection;

	protected abstract void EmitInstruction(MachineInstr inst);
	/// Assembles source in the current section.
	protected abstract void ParseAssembly(StringView source, bool isIntel);
	/// Sends assembly to the streamer, as it is if another assembler reads the output.
	protected void EmitAssembly(StringView source, bool isIntel)
	{
		if (mMachine.mOptions.mUsesIntegratedAssembler || (mStreamer.Assembler != null))
			ParseAssembly(source, isIntel);
		else
			mStreamer.EmitRawText(source);
	}
	/// Prints a register or an immediate the way modifier asks for, 0 if there is none. Fails if they do not fit.
	protected abstract Result<void> PrintAsmOperand(MachineInstr inst, int operand, char8 modifier, String text);
	protected abstract Result<void> PrintAsmMemoryOperand(MachineInstr inst, int operand, char8 modifier, String text);
	/// What stands for a function in the procedure linkage table.
	protected abstract uint16 PLTSpecifier { get; }
	/// What stands for an entry of the global offset table, relative to the program counter.
	protected abstract uint16 GOTPCRelSpecifier { get; }

	/// For what a target has at the start of each file.
	protected virtual void EmitStartOfFile()
	{
	}
	protected virtual void EmitEndOfFile()
	{
	}
	/// For what a target has in front of everything else of a function.
	protected virtual void EmitFunctionDefinition()
	{
	}
	/// For what a target has behind inline assembly.
	protected virtual void EmitInlineAsmEnd(MachineInstr inst)
	{
	}
	/// For what a target has behind a block. Overrides have to call EndBlockSection.
	protected virtual void EmitBlockEnd(MachineBasicBlock block) => EndBlockSection(block);
	/// Explains constants that an instruction loads.
	protected virtual void EmitTargetComments(MachineInstr inst)
	{
	}

	public void ReportError(StringView message) => mContext.ReportError(message);
	protected void Comment(StringView text) => mStreamer.AddComment(text);

	// Symbols

	public MCSymbol GetSymbol(GlobalValue global) => mObjectFile.GetSymbol(global);

	/// The symbol for references from this module. A local one saves the linker work where no other definition can win.
	public MCSymbol GetSymbolPreferLocal(GlobalValue global)
	{
		// On ELF, use .Lfoo$local if GV is a non-interposable GlobalObject with an exact definition (intersection of GlobalValue::hasExactDefinition()
		// and !isInterposable()). These linkages include: external, appending, internal, private. It may be profitable to use a local alias for
		// external. The assembler would otherwise be conservative and assume a global default visibility symbol can be interposable, even if the code
		// generator already assumed it.
		if (!IsCOFF && CanBenefitFromLocalAlias(global) && (mMachine.mRelocModel != .Static) && (mModule.GetModuleFlag("PIE Level") == null) && global.mDSOLocal)
			return mObjectFile.GetSymbolWithSuffix(global, "$local");
		return GetSymbol(global);
	}

	static bool CanBenefitFromLocalAlias(GlobalValue global)
	{
		// See the comments on isDeduplicateComdat: a comdat that the linker may drop has to keep its symbols global.
		let object = global.AliaseeObject;
		let comdat = object?.mComdat;
		let isIFunc = ((global as GlobalIndirect)?.mIsIFunc).GetValueOrDefault();
		return (global.mVisibility == .Default) && (global.mLinkage == .External) && !global.IsDeclaration && !isIFunc &&
			((comdat == null) || (comdat.mSelection == "nodeduplicate"));
	}

	/// The label of a block whose address is taken.
	public MCSymbol GetBlockAddressSymbol(BasicBlock block)
	{
		if (!mBlockSymbols.TryGetValue(block, var symbol))
		{
			symbol = mContext.CreateNamedTempSymbol();
			mBlockSymbols[block] = symbol;
		}
		return symbol;
	}

	StringView PrivatePrefix => mContext.mAsmInfo.mPrivateGlobalPrefix;
	public MCSymbol GetConstantSymbol(int index)
	{
		if (mContext.mAsmInfo.mHasCOFFComdatConstants)
		{
			let entry = mFunc.mConstantPool.mEntries[index];
			var alignment = entry.mAlign;
			if (let symbol = mObjectFile.GetConstantSection(entry.mValue, ref alignment).mGroup)
			{
				if (symbol.IsUndefined)
					mStreamer.EmitSymbolAttribute(symbol, .Global);
				return symbol;
			}
		}
		return mContext.GetOrCreateSymbol(scope $"{PrivatePrefix}CPI{mFunc.mNumber}_{index}");
	}

	static bool IsAddressTaken(BasicBlock block)
	{
		for (let use in block.Uses)
		{
			if (use.mUser is BlockAddress)
				return true;
		}
		return false;
	}

	void EmitVisibility(MCSymbol symbol, Visibility visibility)
	{
		// COFF has no visibility. Not even a mention of the symbol may remain of it.
		if (IsCOFF)
			return;
		switch (visibility)
		{
		case .Default:
		case .Hidden: mStreamer.EmitSymbolAttribute(symbol, .Hidden);
		case .Protected: mStreamer.EmitSymbolAttribute(symbol, .Protected);
		}
	}

	protected abstract void EmitNops(int count);
	/// The type for checks of indirect calls, in front of the function.
	protected abstract void EmitKCFIType();

	protected void EmitLinkage(GlobalValue global, MCSymbol symbol)
	{
		switch (global.mLinkage)
		{
		case .Common, .LinkOnceAny, .LinkOnceODR, .WeakAny, .WeakODR:
			// In COFF files the section that the symbol was assigned to handles linkonce.
			mStreamer.EmitSymbolAttribute(symbol, (IsCOFF && (global.ObjectComdat != null)) ? .Global : .Weak);
		case .External: mStreamer.EmitSymbolAttribute(symbol, .Global);
		case .Private, .Internal:
		default: Runtime.FatalError(scope $"'{global.Name}' is not a definition");
		}
	}

	/// Aligns to at least alignment, and to what object asks for if there is one.
	public void EmitAlignment(uint64 alignment, GlobalObject object = null, int maxBytes = 0)
	{
		let total = (object != null) ? mObjectFile.GetAlign(object, alignment) : alignment;
		if (total <= 1)
			return;
		if (mStreamer.mCurrentSection.IsText)
			mStreamer.EmitCodeAlignment(total, (.)maxBytes);
		else
			mStreamer.EmitValueToAlignment(total);
	}

	// Module

	public void Begin()
	{
		mContext.SetTarget(.(mMachine.mTriple), mMachine.mCodeModel == .Large);
		mStreamer.InitSections();
		// The type of a section is that of its first use, and upstream starts with this one.
		if (!IsCOFF)
			mContext.GetELFSection(".eh_frame", mContext.mUnwindType, ELF.SHF_ALLOC);
		EmitStartOfFile();
		let name = mModule.mSourceFileName;
		let slash = name.LastIndexOf('/');
		mStreamer.EmitFileDirective((slash < 0) ? name : name.Substring(slash + 1));
		BeginGCMetadata();
		if (!mModule.mInlineAsm.IsEmpty)
		{
			Comment("Start of file scope inline assembly");
			mStreamer.AddBlankLine();
			EmitAssembly(scope $"{mModule.mInlineAsm}\n", mContext.mAsmInfo.mAssemblerDialect == 1);
			Comment("End of file scope inline assembly");
			mStreamer.AddBlankLine();
		}
		mHasDebugInfo = HasDebugInfo(mModule);
		if (mMachine.mOptions.mExceptionModel != .WinEH) for (let func in mModule.mFunctions)
		{
			let section = GetCFISection(func);
			if (section != .None)
				mCFISection = section;
			// If any function needs .eh_frame, the module needs it.
			if (section == .EH)
				break;
		}
		// On Windows, emit minimal CodeView compiler info even when debug info is disabled.
		let triple = Triple(mModule.mTargetTriple);
		if (triple.IsWindows || (triple.IsUEFI && (GetModuleFlag("CodeView") != 0)))
		{
			MDNode first = null, unit = null;
			for (let node in mModule.mNamedMetadata)
			{
				if (node.mName != "llvm.dbg.cu")
					continue;
				for (let operand in node.mOperands)
				{
					if (first == null)
						first = operand;
					if ((unit == null) && (operand.GetUInt("emissionKind") != 0))
						unit = operand;
				}
			}
			if (first != null)
			{
				mCodeViewDebug = new .(this, unit ?? first);
				mCodeViewDebug.BeginModule(mModule);
			}
		}
		if (!mHasDebugInfo)
			return;
		// A module with CodeView only is for Windows.
		if ((GetModuleFlag("CodeView") != 0) && (GetModuleFlag("Dwarf Version") == 0))
			return;
		mDwarfDebug = new .(this);
		mDwarfDebug.BeginModule(mModule);
	}

	/// What the Objective-C runtime wants to know about the module.
	void EmitObjCImageInfo()
	{
		let section = mModule.GetModuleFlagMetadata("Objective-C Image Info Section") as MDString;
		if ((section == null) || section.mString.IsEmpty)
			return;
		uint64 flags = GetModuleFlag("Swift ABI Version") << 8 | GetModuleFlag("Swift Major Version") << 24 | GetModuleFlag("Swift Minor Version") << 16;
		for (let name in StringView[?]("Objective-C Garbage Collection", "Objective-C GC Only", "Objective-C Is Simulated", "Objective-C Class Properties",
			"Objective-C Image Swift Version"))
			flags |= GetModuleFlag(name);
		mStreamer.SwitchSection(IsCOFF ? mContext.GetCOFFSection(section.mString, COFF.IMAGE_SCN_CNT_INITIALIZED_DATA | COFF.IMAGE_SCN_MEM_READ) :
			mContext.GetELFSection(section.mString, ELF.SHT_PROGBITS, ELF.SHF_ALLOC));
		mStreamer.EmitLabel(mContext.GetOrCreateSymbol("OBJC_IMAGE_INFO"));
		mStreamer.EmitInt32((.)GetModuleFlag("Objective-C Image Info Version"));
		mStreamer.EmitInt32((.)flags);
		mStreamer.AddBlankLine();
	}

	bool mHasDebugInfo;

	uint64 GetModuleFlag(StringView name) => (mModule.GetModuleFlag(name) as ConstantInt)?.ZExtValue ?? 0;

	/// Whether a compile unit wants debug information.
	public static bool HasDebugInfo(Module module)
	{
		for (let node in module.mNamedMetadata)
		{
			if (node.mName != "llvm.dbg.cu")
				continue;
			for (let unit in node.mOperands)
			{
				if (unit.GetUInt("emissionKind") != 0)
					return true;
			}
		}
		return false;
	}

	public CFISection GetCFISection(IRFunction func)
	{
		// Ignore functions that won't get emitted.
		if (func.IsDeclaration || (func.mLinkage == .AvailableExternally))
			return .None;
		if ((mMachine.mOptions.mExceptionModel == .DwarfCFI) && NeedsUnwindTable(func))
			return .EH;
		return (mHasDebugInfo || mMachine.mOptions.mForceDwarfFrameSection) ? .Debug : .None;
	}

	public NamedMDNode GetNamedMetadata(StringView name)
	{
		for (let named in mModule.mNamedMetadata)
		{
			if (named.mName == name)
				return named;
		}
		return null;
	}

	public void Finish()
	{
		mFunc = null;
		ComputeGOTEquivalents();
		for (let global in mModule.mGlobals)
			EmitGlobalVariable(global);
		EmitGOTEquivalents();
		for (let func in mModule.mFunctions)
		{
			if (func.IsDeclaration || (func.mLinkage == .AvailableExternally))
			{
				if (!func.IsIntrinsic)
					EmitVisibility(GetSymbol(func), func.mVisibility);
			}
		}
		EmitModuleMetadata();
		if (!mObjectFile.mStubs.IsEmpty)
		{
			mStreamer.SwitchSection(mContext.ObjectFileInfo.DataSection);
			EmitAlignment((.)mContext.mAsmInfo.mCodePointerSize);
			mObjectFile.mStubs.Sort(scope (a, b) => StringView(a.mStub.mName) <=> StringView(b.mStub.mName));
			for (let stub in mObjectFile.mStubs)
			{
				mStreamer.EmitLabel(stub.mStub);
				mStreamer.EmitSymbolValue(stub.mTarget, mContext.mAsmInfo.mCodePointerSize);
			}
		}
		if (IsCOFF)
			EmitCOFFStubs();
		mStackMaps.Serialize();
		EmitAliases();
		for (let ifunc in mModule.mIFuncs)
			EmitIFunc(ifunc);
		mCodeViewDebug?.EndModule();
		mDwarfDebug?.EndModule();
		mExceptions.EndModule();
		mControlFlowGuard?.EndModule();
		for (let func in mModule.mFunctions)
			EmitExternalWeak(func);
		for (let global in mModule.mGlobals)
			EmitExternalWeak(global);
		FinishGCMetadata();
		let idents = IsCOFF ? null : GetNamedMetadata("llvm.ident");
		if (idents != null)
		{
			for (let node in idents.mOperands)
				mStreamer.EmitIdent(((MDString)node.mOperands[0]).mString);
		}
		let commandLines = GetNamedMetadata("llvm.commandline");
		if ((commandLines != null) && !commandLines.mOperands.IsEmpty)
		{
			mStreamer.PushSection();
			mStreamer.SwitchSection(mObjectFile.CommandLineSection);
			mStreamer.EmitZeros(1);
			for (let node in commandLines.mOperands)
			{
				mStreamer.EmitBytes(((MDString)node.mOperands[0]).mString);
				mStreamer.EmitZeros(1);
			}
			mStreamer.PopSection();
		}
		if (mHasSplitStack && !IsCOFF)
		{
			mStreamer.SwitchSection(mContext.GetELFSection(".note.GNU-split-stack", ELF.SHT_PROGBITS, 0));
			if (mHasNoSplitStack)
				mStreamer.SwitchSection(mContext.GetELFSection(".note.GNU-no-split-stack", ELF.SHT_PROGBITS, 0));
		}
		// If we don't have any trampolines, then we don't require stack memory to be executable. Some targets have a directive to declare this.
		let trampoline = mModule.GetNamed("llvm.init.trampoline");
		let isExecutable = (trampoline != null) && trampoline.HasUses;
		// Solaris doesn't know/doesn't care about .note.GNU-stack sections, so don't emit them.
		if (!mModule.mTargetTriple.Contains("solaris") && !IsCOFF)
			mStreamer.SwitchSection(isExecutable ? mContext.GetELFSection(".note.GNU-stack", ELF.SHT_PROGBITS, ELF.SHF_EXECINSTR) :
				mContext.ObjectFileInfo.StackSection);
		if (mMachine.mOptions.mEmitAddrsig)
			EmitAddrsig();
		EmitPartitions();
		EmitEndOfFile();
		mStreamer.Finish();
	}

	/// Lists the symbols whose addresses matter, so that the linker can merge the others.
	void EmitAddrsig()
	{
		mStreamer.EmitAddrsig();
		void Emit(GlobalValue global)
		{
			if (global.HasUses && (global.mThreadLocal == .None) && (global.mDLLStorage != .Import) && !global.Name.StartsWith("llvm.") &&
				(global.mUnnamedAddr == .None))
				mStreamer.EmitAddrsigSymbol(GetSymbol(global));
		}
		for (let func in mModule.mFunctions)
			Emit(func);
		for (let global in mModule.mGlobals)
			Emit(global);
		for (let alias in mModule.mAliases)
			Emit(alias);
		for (let ifunc in mModule.mIFuncs)
			Emit(ifunc);
	}

	/// Lists the symbols that the linker puts into other files than the main one.
	void EmitPartitions()
	{
		void EmitPartition(GlobalValue global)
		{
			if (global.IsDeclaration || (global.mLinkage == .AvailableExternally))
				return;
			if ((global.mPartition == null) || global.mPartition.IsEmpty || (global.mVisibility != .Default))
				return;
			mStreamer.SwitchSection(mContext.GetELFSection(".llvm_sympart", ELF.SHT_LLVM_SYMPART, 0, 0, "", false, ++mNumPartitions));
			mStreamer.EmitBytes(global.mPartition);
			mStreamer.EmitZeros(1);
			mStreamer.EmitValue(MCSymbolRefExpr.Create(GetSymbol(global), mContext), mContext.mAsmInfo.mCodePointerSize);
		}
		for (let func in mModule.mFunctions)
			EmitPartition(func);
		for (let global in mModule.mGlobals)
			EmitPartition(global);
		for (let alias in mModule.mAliases)
			EmitPartition(alias);
		for (let ifunc in mModule.mIFuncs)
			EmitPartition(ifunc);
	}
	uint32 mNumPartitions;

	/// Emits what the module tells the linker.
	void EmitModuleMetadata()
	{
		let options = GetNamedMetadata("llvm.linker.options");
		if (IsCOFF)
			mObjectFile.EmitLinkerDirectives(mStreamer, mModule, options);
		else if (options != null)
		{
			mStreamer.SwitchSection(mContext.GetELFSection(".linker-options", ELF.SHT_LLVM_LINKER_OPTIONS, ELF.SHF_EXCLUDE));
			for (let node in options.mOperands)
			{
				if (node.mOperands.Count != 2)
					CodeGenError.Fatal("invalid llvm.linker.options");
				for (let option in node.mOperands)
				{
					mStreamer.EmitBytes(((MDString)option).mString);
					mStreamer.EmitInt8(0);
				}
			}
		}
		let libraries = GetNamedMetadata("llvm.dependent-libraries");
		if ((libraries != null) && !IsCOFF)
		{
			mStreamer.SwitchSection(mContext.GetELFSection(".deplibs", ELF.SHT_LLVM_DEPENDENT_LIBRARIES, ELF.SHF_MERGE | ELF.SHF_STRINGS, 1));
			for (let node in libraries.mOperands)
			{
				mStreamer.EmitBytes(((MDString)node.mOperands[0]).mString);
				mStreamer.EmitInt8(0);
			}
		}
		EmitPseudoProbeDescriptors();
		if (GetNamedMetadata("llvm.stats") != null)
			CodeGenError.Fatal("output for the metadata !llvm.stats is not supported yet");
		EmitObjCImageInfo();
		let profile = mModule.GetModuleFlagMetadata("CG Profile") as MDNode;
		if (profile == null)
			return;
		for (let edge in profile.mOperands)
		{
			MCSymbol Function(int index)
			{
				let value = ((MDNode)edge).mOperands[index] as ValueAsMetadata;
				return (value != null) ? GetSymbol((GlobalValue)value.Value.StripPointerCasts()) : null;
			}
			let from = Function(0), to = Function(1);
			// Skip null functions. This can happen if functions are dead stripped after the CGProfile pass has been run.
			if ((from != null) && (to != null))
				mStreamer.EmitCGProfileEntry(from, to, ((ConstantInt)((ValueAsMetadata)((MDNode)edge).mOperands[2]).Value).ZExtValue);
		}
	}

	void EmitExternalWeak(GlobalValue global)
	{
		if (global.mLinkage == .ExternalWeak)
			mStreamer.EmitSymbolAttribute(GetSymbol(global), .Weak);
	}

	// Constants with nothing but the address of another global can go into the global offset table

	struct GOTEquivalent
	{
		public GlobalVariable mVariable;
		public MCSymbol mSymbol;
		public int mNumUses;
	}
	List<GOTEquivalent> mGOTEquivalents = new .() ~ delete _;

	int FindGOTEquivalent(MCSymbol symbol)
	{
		for (let equivalent in ref mGOTEquivalents)
		{
			if (equivalent.mSymbol == symbol)
				return @equivalent.Index;
		}
		return -1;
	}

	/// How many global variables have a constant in their value.
	static int CountVariableUses(Constant constant, ref bool hasOtherUsers)
	{
		if (constant == null)
		{
			hasOtherUsers = true;
			return 0;
		}
		if (constant is GlobalVariable)
			return 1;
		int count = 0;
		for (let use in constant.Uses)
			count += CountVariableUses(use.mUser as Constant, ref hasOtherUsers);
		return count;
	}

	void ComputeGOTEquivalents()
	{
		for (let global in mModule.mGlobals)
		{
			// Global GOT equivalents are unnamed private globals with a constant pointer initializer to another global symbol. They must point to a
			// GlobalVariable or Function, i.e., as GlobalValue.
			let isDiscardable = global.mLinkage.IsLocal || (global.mLinkage == .LinkOnceAny) || (global.mLinkage == .LinkOnceODR) ||
				(global.mLinkage == .AvailableExternally);
			if ((global.mUnnamedAddr != .Global) || !global.mIsConstant || !isDiscardable || !(global.Initializer is GlobalValue))
				continue;
			int numUses = 0;
			bool hasOtherUsers = false;
			for (let use in global.Uses)
				numUses += CountVariableUses(use.mUser as Constant, ref hasOtherUsers);
			// Is it a candidate? It is only if there is at least one use in a variable.
			if (numUses == 0)
				continue;
			// If non-global variables use it, we still need to emit it.
			if (hasOtherUsers)
				numUses++;
			mGOTEquivalents.Add(.() { mVariable = global, mSymbol = GetSymbol(global), mNumUses = numUses });
		}
	}

	/// Emits those that something still refers to.
	void EmitGOTEquivalents()
	{
		let failed = scope List<GlobalVariable>();
		for (let equivalent in mGOTEquivalents)
		{
			if (equivalent.mNumUses != 0)
				failed.Add(equivalent.mVariable);
		}
		mGOTEquivalents.Clear();
		for (let global in failed)
			EmitGlobalVariable(global);
	}

	/// The distance from a place at offset in the variable user to a pointer that is itself in no other table becomes the distance to the entry of the
	/// global offset table.
	MCExpr UseGOTEntry(MCExpr expr, Constant user, uint64 offset)
	{
		// The global @foo below illustrates a global that uses a got equivalent.
		//
		//  @bar = global i32 42
		//  @gotequiv = private unnamed_addr constant ptr @bar
		//  @foo = i32 trunc (i64 sub (i64 ptrtoint (ptr @gotequiv to i64),
		//                             i64 ptrtoint (ptr @foo to i64))
		//                    to i32)
		if (mGOTEquivalents.IsEmpty)
			return expr;
		if (!expr.EvaluateAsRelocatable(let value, null) || value.IsAbsolute || (value.mAddSym == null))
			return expr;
		let index = FindGOTEquivalent(value.mAddSym);
		let global = user as GlobalValue;
		if ((index < 0) || (global == null) || (value.mSubSym == null) || (GetSymbol(global) != value.mSubSym))
			return expr;
		var equivalent = ref mGOTEquivalents[index];
		if (equivalent.mNumUses > 0)
			equivalent.mNumUses--;
		let target = MCSymbolRefExpr.Create(GetSymbol((GlobalValue)equivalent.mVariable.Initializer), mContext, GOTPCRelSpecifier);
		return MCBinaryExpr.CreateAdd(target, MCConstantExpr.Create((int64)offset &+ value.mConstant, mContext), mContext);
	}

	// Globals

	void EmitGlobalVariable(GlobalVariable global)
	{
		if ((global.mThreadLocal != .None) && mMachine.mOptions.mEmulatedTLS)
			return;
		if (global.Initializer != null)
		{
			if (EmitSpecialGlobal(global))
				return;
			// Skip the emission of global equivalents. The symbol can be emitted later on in case it is needed.
			if (FindGOTEquivalent(GetSymbol(global)) >= 0)
				return;
			CommentName(global);
		}
		let symbol = GetSymbol(global);
		EmitVisibility(symbol, global.mVisibility);
		if (global.Initializer == null)
			return;
		symbol.RedefineIfPossible();
		if (symbol.IsDefined || symbol.IsVariable)
			ReportError(scope $"symbol '{symbol.mName}' is already defined");
		mStreamer.EmitSymbolAttribute(symbol, .TypeObject);
		let kind = mObjectFile.GetKind(global);
		let size = mLayout.AllocSize(global.mValueType);
		let alignment = mObjectFile.GetAlign(global);
		mDwarfDebug?.SetSymbolSize(symbol, (.)size);
		if (kind == .Common)
		{
			mStreamer.EmitCommonSymbol(symbol, Math.Max(size, 1), alignment);
			return;
		}
		let section = mObjectFile.GetSection(global, kind);
		if ((kind == .BSSLocal) && (section == mContext.ObjectFileInfo.BSSSection))
		{
			mStreamer.EmitLocalCommonSymbol(symbol, Math.Max(size, 1), alignment);
			return;
		}
		mStreamer.SwitchSection(section);
		EmitLinkage(global, symbol);
		EmitAlignment(alignment, global);
		mStreamer.EmitLabel(symbol);
		let local = GetSymbolPreferLocal(global);
		if (local != symbol)
			mStreamer.EmitLabel(local);
		EmitConstant(global.Initializer);
		mStreamer.EmitELFSize(symbol, MCConstantExpr.Create((.)size, mContext));
		mStreamer.AddBlankLine();
	}

	void CommentName(Value value)
	{
		if (mIsVerbose)
			Comment(AsmWriter.PrintOperand(value, .. scope .(), false));
	}

	/// Handles variables that only tell the compiler something.
	bool EmitSpecialGlobal(GlobalVariable global)
	{
		if ((global.Name == "llvm.used") || ((global.mSection != null) && (global.mSection == "llvm.metadata")) || (global.mLinkage == .AvailableExternally))
			return true;
		if (global.mLinkage != .Appending)
			return false;
		if (global.Name == "llvm.global_ctors")
			EmitStructors(global.Initializer, true);
		else if (global.Name == "llvm.global_dtors")
			EmitStructors(global.Initializer, false);
		else
			CodeGenError.Fatal(scope $"unknown special variable with appending linkage: {global.Name}");
		return true;
	}

	void EmitStructors(Constant list, bool isConstructor)
	{
		let structors = scope List<(int mPriority, Constant mFunc, GlobalValue mKey)>();
		if (let array = list as ConstantAggregate)
		{
			for (int i < array.NumOperands)
			{
				let entry = array.GetOperand(i) as ConstantAggregate;
				// Found a null terminator, skip the rest.
				if ((entry == null) || entry.GetElement(1).IsNullValue)
					break;
				let priority = entry.GetElement(0) as ConstantInt;
				// Malformed.
				if (priority == null)
					continue;
				structors.Add(((int)priority.mValue.LimitedValue(65535), entry.GetElement(1), entry.GetElement(2).StripPointerCasts() as GlobalValue));
			}
		}
		// Emit the function pointers in the target-specific order. Equal priorities keep their order.
		for (int i = 1; i < structors.Count; i++)
		{
			for (int j = i; (j > 0) && (structors[j - 1].mPriority > structors[j].mPriority); j--)
				Swap!(structors[j - 1], structors[j]);
		}
		for (int i < structors.Count)
		{
			let structor = structors[mMachine.mOptions.mUseInitArray ? i : structors.Count - 1 - i];
			MCSymbol key = null;
			if (structor.mKey != null)
			{
				// If the associated variable is not defined in this module (it might be available_externally, or have been an available_externally
				// definition that was dropped by the EliminateAvailableExternally pass), some other TU will provide its dynamic initializer.
				if (structor.mKey.IsDeclaration || (structor.mKey.mLinkage == .AvailableExternally))
					continue;
				key = GetSymbol(structor.mKey);
			}
			mStreamer.SwitchSection(mObjectFile.GetStructorSection(isConstructor, structor.mPriority, key));
			if (mStreamer.mCurrentSection != mStreamer.mPreviousSection)
				EmitAlignment((.)mContext.mAsmInfo.mCodePointerSize);
			EmitConstant(structor.mFunc);
		}
	}

	/// The assembler does not have forward references between aliases, so an alias comes after the ones that its target has.
	void EmitAliases()
	{
		let visited = scope HashSet<GlobalIndirect>();
		let stack = scope List<GlobalIndirect>();
		for (let alias in mModule.mAliases)
		{
			if (alias.mLinkage == .AvailableExternally)
				continue;
			for (var current = alias; current != null; current = current.Target.StripInBoundsConstantOffsets() as GlobalIndirect)
			{
				if (current.mIsIFunc || !visited.Add(current))
					break;
				stack.Add(current);
			}
			while (!stack.IsEmpty)
				EmitAlias(stack.PopBack());
		}
	}

	void EmitIndirectLinkage(GlobalIndirect indirect, MCSymbol symbol)
	{
		if (indirect.mLinkage == .External)
			mStreamer.EmitSymbolAttribute(symbol, .Global);
		else if (!indirect.mLinkage.IsLocal)
			mStreamer.EmitSymbolAttribute(symbol, .Weak);
	}

	void EmitTarget(GlobalIndirect indirect, MCSymbol symbol)
	{
		let target = LowerConstant(indirect.Target);
		mStreamer.EmitAssignment(symbol, target);
		let local = GetSymbolPreferLocal(indirect);
		if (local != symbol)
			mStreamer.EmitAssignment(local, target);
	}

	void EmitAlias(GlobalIndirect alias)
	{
		let symbol = GetSymbol(alias);
		EmitIndirectLinkage(alias, symbol);
		// Set the symbol type to function if the alias has a function type. This affects codegen when the aliasee is not a function.
		if (alias.mValueType.IsFunction || (alias.Target.StripPointerCasts() is IRFunction))
		{
			mStreamer.EmitSymbolAttribute(symbol, .TypeFunction);
			if (IsCOFF)
				mStreamer.EmitCOFFFunctionDef(symbol, alias.mLinkage.IsLocal);
		}
		EmitVisibility(symbol, alias.mVisibility);
		EmitTarget(alias, symbol);
		// If the aliasee does not correspond to a symbol in the output, i.e. the alias is not of an object or the aliased object is private, then set
		// the size of the alias symbol from the type of the alias. We don't do this in other situations as the alias and aliasee having differing
		// types but same size may be intentional.
		let object = alias.AliaseeObject;
		if (alias.mValueType.IsSized && ((object == null) || (object.mLinkage == .Private)))
			mStreamer.EmitELFSize(symbol, MCConstantExpr.Create((.)mLayout.AllocSize(alias.mValueType), mContext));
	}

	void EmitIFunc(GlobalIndirect ifunc)
	{
		let symbol = GetSymbol(ifunc);
		EmitIndirectLinkage(ifunc, symbol);
		mStreamer.EmitSymbolAttribute(symbol, .TypeIndFunction);
		EmitVisibility(symbol, ifunc.mVisibility);
		EmitTarget(ifunc, symbol);
	}
}
