// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Instrumentation/GCOVProfiling.cpp
using System;
using System.Collections;
using System.IO;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Instrumentation;

/// The numbers of a .gcno file
class GCOVWriter
{
	public List<uint8> mBytes = new .() ~ delete _;
	bool mIsBig;

	public this(bool isBig) { mIsBig = isBig; }

	public void Write(uint32 number)
	{
		for (int i < 4)
			mBytes.Add((uint8)(number >> (mIsBig ? 24 - 8 * i : 8 * i)));
	}

	/// The size in words, with that of the length in front
	public static uint32 CountWords(StringView text) => (.)(text.Length / 4 + 2);

	public void Write(StringView text)
	{
		Write(CountWords(text) - 1);
		mBytes.AddRange(Span<uint8>((uint8*)text.Ptr, text.Length));
		for (int i < 4 - text.Length % 4)
			mBytes.Add(0);
	}
}

/// A block with the lines of its instructions, grouped by file
class GCOVBlock
{
	public class Lines
	{
		public String mFile ~ delete _;
		public List<uint32> mNumbers = new .() ~ delete _;
	}

	public uint32 mNumber;
	public List<(uint32 mTarget, uint32 mFlags)> mEdges = new .() ~ delete _;
	List<Lines> mLines = new .() ~ DeleteContainerAndItems!(_);

	public this(uint32 number) { mNumber = number; }

	public void AddLine(StringView file, uint32 line)
	{
		if (mLines.IsEmpty || (mLines.Back.mFile != file))
			mLines.Add(new .() { mFile = new .(file) });
		mLines.Back.mNumbers.Add(line);
	}

	public void WriteEdges(GCOVWriter writer)
	{
		if (mEdges.IsEmpty)
			return;
		writer.Write(0x01430000);
		writer.Write((uint32)mEdges.Count * 2 + 1);
		writer.Write(mNumber);
		for (let edge in mEdges)
		{
			writer.Write(edge.mTarget);
			writer.Write(edge.mFlags);
		}
	}

	public void WriteLines(GCOVWriter writer)
	{
		uint32 length = 3;
		for (let lines in mLines)
			length += 1 + GCOVWriter.CountWords(lines.mFile) + (.)lines.mNumbers.Count;
		writer.Write(0x01450000);
		writer.Write(length);
		writer.Write(mNumber);
		for (let lines in mLines)
		{
			writer.Write(0);
			writer.Write(lines.mFile);
			for (let number in lines.mNumbers)
				writer.Write(number);
		}
		writer.Write(0);
		writer.Write(0);
	}
}

class GCOVFunction
{
	const uint32 cIsOnTree = 1;

	public MDNode mSubprogram;
	public uint32 mIdent, mEndLine, mChecksum;
	public GCOVBlock mEntry = new .(0) ~ delete _;
	/// In the order of the function
	public List<GCOVBlock> mBlocks = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<BasicBlock, GCOVBlock> mNumbering = new .() ~ delete _;

	public this(IRFunction func, uint32 ident, uint32 endLine)
	{
		mSubprogram = func.Subprogram;
		mIdent = ident;
		mEndLine = endLine;
		for (let block in func.Blocks)
		{
			let info = new GCOVBlock((.)mBlocks.Count + 2);
			mBlocks.Add(info);
			mNumbering[block] = info;
		}
		mChecksum = (.)Hashing.HashString(scope $"{Name}{Line}");
	}

	public StringView Name
	{
		get
		{
			StringView linkageName = mSubprogram.GetString("linkageName");
			return linkageName.IsEmpty ? mSubprogram.GetString("name") : linkageName;
		}
	}

	public uint32 Line => (.)DebugInfo.GetNumber(mSubprogram, "line");
	public bool IsArtificial => mSubprogram.IsArtificial;
	public GCOVBlock this[BasicBlock block] => mNumbering[block];
	/// The number of the block an edge comes from, or goes to
	public uint32 GetSource(CFGEdge edge) => (edge.mSource != null) ? mNumbering[edge.mSource].mNumber : 0;
	public uint32 GetTarget(CFGEdge edge) => (edge.mDest != null) ? mNumbering[edge.mDest].mNumber : 1;

	public void AddEdge(CFGEdge edge, bool isCounted) =>
		((edge.mSource != null) ? mNumbering[edge.mSource] : mEntry).mEdges.Add((GetTarget(edge), isCounted ? 0 : cIsOnTree));

	public void Write(GCOVWriter writer, uint32 stamp)
	{
		let file = GCOVProfilerPass.GetFileName(mSubprogram, .. scope .());
		writer.Write(0x01000000);
		writer.Write(3 + GCOVWriter.CountWords(Name) + 1 + GCOVWriter.CountWords(file) + 4);
		writer.Write(mIdent);
		writer.Write(mChecksum);
		writer.Write(stamp);
		writer.Write(Name);
		writer.Write(IsArtificial ? 1 : 0);
		writer.Write(file);
		writer.Write(Line);
		writer.Write(0);
		writer.Write(mEndLine);
		writer.Write(0);

		writer.Write(0x01410000);
		writer.Write(1);
		writer.Write((uint32)mBlocks.Count + 2);
		mEntry.WriteEdges(writer);
		for (let block in mBlocks)
			block.WriteEdges(writer);
		for (let block in mBlocks)
			block.WriteLines(writer);
	}
}

/// insert-gcov-profiling: counts the edges of functions with debug information for gcov. Writes the .gcno file, which says what the counters mean; the
/// program itself writes the .gcda file.
class GCOVProfilerPass : ModulePass
{
	public static readonly String[?] cOptions = .("gcov-atomic-counter", "default-gcov-version");

	Module mModule;
	Context mContext;
	AnalysisManager mAnalyses;
	/// As the files have it on big endian machines
	String mVersion = new .() ~ delete _;
	List<GCOVFunction> mFunctions = new .() ~ DeleteContainerAndItems!(_);
	List<GlobalVariable> mCounters = new .() ~ delete _;
	List<uint32> mStamps = new .() ~ delete _;
	/// Blocks that end behind a call that replaces the program
	HashSet<BasicBlock> mExecBlocks = new .() ~ delete _;

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		mModule = module;
		mContext = module.mContext;
		mAnalyses = analyses;
		StringView version = "0000";
		if (PGOOptions.TryGet(analyses, "default-gcov-version", let given))
			version = given;
		if (version.Length != 4)
			Runtime.FatalError(scope $"Invalid -default-gcov-version: {version}");
		NamedMDNode units = null;
		for (let named in module.mNamedMetadata)
		{
			if (named.mName == "llvm.dbg.cu")
				units = named;
		}
		if (units == null)
			return PreservedAnalyses.All();
		let triple = scope Triple(module.mTargetTriple);
		if (triple.IsAIX)
		{
			analyses.ReportUnsupported("gcov profiling for XCOFF");
			return PreservedAnalyses.All();
		}

		// Older formats than that of GCC 11 are not written.
		let first = version[0];
		let number = (first >= 'A') ? (first - 'A') * 100 + (version[1] - '0') * 10 + (version[2] - '0') : (first - '0') * 10 + (version[2] - '0');
		mVersion.Set((number < 111) ? "B11*" : version);
		let countsAll = AddFlushes();
		bool isFirst = true;
		for (let unit in units.mOperands)
		{
			if (DebugInfo.GetNumber(unit, "dwoId") != 0)
				continue;
			InstrumentUnit(unit, countsAll, isFirst);
			if (isFirst)
				AddConstructor(units);
			isFirst = false;
		}
		return PreservedAnalyses.None();
	}

	/// The path of a scope's file, as it is if that exists
	public static void GetFileName(MDNode scopeNode, String result)
	{
		let file = scopeNode.Is("DIFile") ? scopeNode : scopeNode.GetNode("file");
		StringView name = file?.GetString("filename") ?? "";
		if (!File.Exists(name) && !Directory.Exists(name))
			result.Append(file?.GetString("directory") ?? "");
		SysPath.Append(result, name);
	}

	/// Where the .gcno or .gcda file of a unit goes
	void GetOutputName(MDNode unit, StringView fileExtension, String result)
	{
		void ReplaceExtension()
		{
			let dot = result.LastIndexOf('.');
			if (dot > result.LastIndexOf('/'))
				result.RemoveToEnd(dot);
			result.Append(fileExtension);
		}
		for (let named in mModule.mNamedMetadata)
		{
			if (named.mName != "llvm.gcov")
				continue;
			for (let node in named.mOperands)
			{
				let count = node.mOperands.Count;
				if (((count != 2) && (count != 3)) || (node.mOperands[count - 1] != unit))
					continue;
				let notes = node.mOperands[0] as MDString, data = node.mOperands[1] as MDString;
				if ((notes == null) || ((count == 3) && (data == null)))
					continue;
				if (count == 3)
				{
					result.Append((fileExtension == ".gcno") ? notes.mString : data.mString);
					return;
				}
				result.Append(notes.mString);
				ReplaceExtension();
				return;
			}
		}
		result.Append(unit.GetNode("file")?.GetString("filename") ?? "");
		ReplaceExtension();
		let name = scope String(SysPath.FileName(result));
		result.Clear();
		Directory.GetCurrentDirectory(result);
		SysPath.Append(result, name);
	}

	IRFunction GetFunction(StringView name, IRType result, Span<IRType> args) =>
		mModule.GetFunction(name) ?? mModule.AddFunction(name, mContext.GetFunction(result, args));

	/// A runtime function of which some arguments are numbers of 32 bits
	IRFunction GetFunction(StringView name, TargetLibraryInfo library, Span<IRType> args, Span<int> numbers)
	{
		let isNew = mModule.GetFunction(name) == null;
		let func = GetFunction(name, mContext.VoidType, args);
		if (isNew)
			MarkNumbers(library, numbers, scope (index, kind) => func.AddParamAttr(index, kind));
		return func;
	}

	static void MarkNumbers(TargetLibraryInfo library, Span<int> numbers, delegate void(int index, AttrKind kind) mark)
	{
		let kind = library.GetExtAttrForI32Param(false);
		if (!kind.HasValue)
			return;
		for (let index in numbers)
			mark(index, kind.Value);
	}

	/// The counts must be written before another program takes over, and a forked process must start with new ones. Returns whether there is such a call.
	bool AddFlushes()
	{
		let forks = scope List<CallBase>(), execs = scope List<CallBase>();
		TargetLibraryInfo library = null;
		for (let func in mModule.mFunctions)
		{
			if (library == null)
				library = mAnalyses.Get<TargetLibraryInfo>(func);
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					let call = inst as CallBase;
					if ((call == null) || (call.mOpcode != .Call) || (call.CalledFunction == null))
						continue;
					if (!library.GetLibFunc(call.CalledFunction, let known))
						continue;
					switch (known)
					{
					case .Fork: forks.Add(call);
					case .Execl, .Execle, .Execlp, .Execv, .Execvp, .Execve, .Execvpe, .ExecvP: execs.Add(call);
					default:
					}
				}
			}
		}
		for (let call in forks)
		{
			let isNew = mModule.GetFunction("__gcov_fork") == null;
			let fork = GetFunction("__gcov_fork", mContext.Int32Type, .());
			if (isNew)
			{
				if (let kind = library.GetExtAttrForI32Return(true))
					fork.AddRetAttr(kind);
			}
			call.SetCallee(fork);
			let block = call.mParent;
			BasicBlockUtils.SplitBasicBlock(call.mNext);
			block.Terminator.DebugLoc = call.DebugLoc;
		}
		for (let call in execs)
		{
			let block = call.mParent, next = call.mNext;
			scope FoldingBuilder(call).Call(GetFunction("llvm_writeout_files", mContext.VoidType, .()), .());
			// This runs only if the other program can't be started.
			scope FoldingBuilder(next).Call(GetFunction("llvm_reset_counters", mContext.VoidType, .()), .()).DebugLoc = call.DebugLoc;
			mExecBlocks.Add(block);
			BasicBlockUtils.SplitBasicBlock(next);
			block.Terminator.DebugLoc = call.DebugLoc;
		}
		return !forks.IsEmpty || !execs.IsEmpty;
	}

	/// The block where an edge can be counted, if it needs that
	BasicBlock GetCountedBlock(CFGSpanningTree tree, CFGEdge edge)
	{
		BasicBlock OrNull(BasicBlock block) => (block.FirstInsertionPoint == null) ? null : block;

		if (edge.mInTree || edge.mRemoved)
			return null;
		if (edge.mSource == null)
			return edge.mDest;
		if (edge.mDest == null)
			return edge.mSource;
		let terminator = edge.mSource.Terminator;
		if ((terminator.NumSuccessors <= 1) && !mExecBlocks.Contains(edge.mSource))
			return OrNull(edge.mSource);
		if (!edge.mIsCritical)
			return OrNull(edge.mDest);
		if (terminator.mOpcode == .IndirectBr)
			return null;
		let block = CriticalEdges.Split(terminator, PGOFunctionPlan.GetSuccessorNumber(terminator, edge.mDest), .(null, null));
		if (block == null)
			return null;
		tree.Add(edge.mSource, block, 0);
		tree.Add(block, edge.mDest, 0).mInTree = true;
		edge.mRemoved = true;
		return OrNull(block);
	}

	static uint32 FindLine(IRFunction func)
	{
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if ((inst.DebugLoc != null) && (DebugInfo.GetNumber(inst.DebugLoc, "line") != 0))
					return (.)DebugInfo.GetNumber(inst.DebugLoc, "line");
			}
		}
		return 0;
	}

	void InstrumentUnit(MDNode unit, bool countsAll, bool addsCounters)
	{
		let targets = scope List<uint8>();
		uint32 ident = 0;
		let funcs = scope List<IRFunction>();
		for (let func in mModule.mFunctions)
			funcs.Add(func);
		for (let func in funcs)
		{
			if (func.Subprogram == null)
				continue;
			let endLine = FindLine(func);
			if ((endLine == 0) || ((func.Personality != null) && EHPersonality.Classify(func.Personality).IsScoped) ||
				func.HasFnAttribute(.NoProfile) || func.HasFnAttribute(.SkipProfile))
				continue;
			InstrumentFunction(func, ident++, endLine, countsAll, addsCounters, targets);
		}
		var checksum = JamCRC();
		checksum.Update(targets);
		let stamp = checksum.mCRC;
		mStamps.Add(stamp);

		let isBig = mModule.mDataLayout.mBigEndian;
		let writer = scope GCOVWriter(isBig);
		// Both words are numbers in the order of the machine.
		for (let word in StringView[?]("gcno", mVersion))
		{
			for (int i < 4)
				writer.mBytes.Add((uint8)word[isBig ? i : 3 - i]);
		}
		writer.Write(stamp);
		writer.Write(".");
		writer.Write(0);
		for (let info in mFunctions)
			info.Write(writer, stamp);
		writer.Write(0);
		writer.Write(0);
		let path = GetOutputName(unit, ".gcno", .. scope .());
		if (File.WriteAll(path, writer.mBytes) case .Err)
			mAnalyses.ReportUnsupported("failed to open coverage notes file for writing");
	}

	void InstrumentFunction(IRFunction func, uint32 ident, uint32 endLine, bool countsAll, bool addsCounters, List<uint8> targets)
	{
		let probabilities = mAnalyses.Get<BranchProbabilityInfo>(func);
		let frequencies = mAnalyses.Get<BlockFrequencyInfo>(func);
		CriticalEdges.SplitIndirectBr(func, false, probabilities, frequencies);
		let tree = scope CFGSpanningTree(func, false, false, probabilities, frequencies, mAnalyses.Get<LoopInfo>(func));
		let places = scope Dictionary<CFGEdge, BasicBlock>();
		let edgeCount = tree.mEdges.Count;
		for (int i < edgeCount)
		{
			let edge = tree.mEdges[i];
			// Calls that don't return make the counts of other edges wrong.
			if (countsAll)
				edge.mInTree = false;
			if (let place = GetCountedBlock(tree, edge))
				places[edge] = place;
		}
		let info = new GCOVFunction(func, ident, endLine);
		mFunctions.Add(info);

		let counted = scope List<CFGEdge>(), others = scope List<CFGEdge>();
		for (let edge in tree.mEdges)
		{
			if (edge.mRemoved)
				continue;
			if (places.ContainsKey(edge))
				counted.Add(edge);
			else if (edge.mInTree)
				others.Add(edge);
		}
		uint64 Key(CFGEdge edge) => ((uint64)info.GetSource(edge) << 32) | info.GetTarget(edge);
		Algorithms.StableSort(counted, scope (a, b) => Key(a) < Key(b));
		for (let edge in counted)
			info.AddEdge(edge, true);
		for (let edge in others)
			info.AddEdge(edge, false);

		AddLines(func, info);
		for (let block in info.mBlocks)
		{
			for (let edge in block.mEdges)
			{
				var target = edge.mTarget;
				repeat
				{
					targets.Add((uint8)target);
					target >>= 8;
				}
				while (target > 0);
			}
		}
		if (addsCounters)
			AddCounters(counted, places);
	}

	static void AddLines(IRFunction func, GCOVFunction info)
	{
		var line = info.Line;
		// The lines of a function that the compiler made up would be confusing.
		if (!info.IsArtificial)
			info.mBlocks[0].AddLine(GetFileName(info.mSubprogram, .. scope .()), line);
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let location = inst.DebugLoc;
				if (location == null)
					continue;
				let current = (uint32)DebugInfo.GetNumber(location, "line");
				if ((current == 0) || (current == line) || (location.GetField("isImplicitCode") != null))
					continue;
				line = current;
				let scopeNode = location.GetNode("scope");
				if (DebugInfo.GetSubprogram(scopeNode) == info.mSubprogram)
					info[block].AddLine(GetFileName(scopeNode, .. scope .()), line);
			}
			line = 0;
		}
	}

	void AddCounters(List<CFGEdge> edges, Dictionary<CFGEdge, BasicBlock> places)
	{
		let wide = mContext.Int64Type;
		let type = mContext.GetArray(wide, (.)edges.Count);
		let counters = mModule.AddGlobal("__llvm_gcov_ctr", type, false, .Internal, Constant.NullValue(type));
		mCounters.Add(counters);
		let isAtomic = PGOOptions.Is(mAnalyses, "gcov-atomic-counter");
		void Hide(Instruction inst) => inst.SetMetadata((.)MDKind.NoSanitize, mContext.GetTuple());

		for (let edge in edges)
		{
			let builder = scope FoldingBuilder(mContext);
			builder.SetInsertPoint(places[edge].FirstInsertionPoint, true);
			let address = builder.GEP(type, counters, scope Value[](builder.GetInt64(0), builder.GetInt64((.)@edge.Index)), "", .InBounds | .NUSW);
			if (isAtomic)
			{
				Hide(builder.CreateAtomic(.Add, address, builder.GetInt64(1), .Monotonic));
				continue;
			}
			let old = builder.CreateLoad(wide, address, "gcov_ctr");
			Hide(old);
			Hide(builder.CreateStore(builder.CreateAdd(old, builder.GetInt64(1)), address));
		}
	}

	IRFunction CreateFunction(StringView name)
	{
		let func = ModuleUtils.CreateWithDefaultAttributes(mModule, name, mContext.GetFunction(mContext.VoidType, .()), .Internal);
		func.mUnnamedAddr = .Global;
		func.AddFnAttr(.NoUnwind);
		ModuleUtils.SetKCFIType(mModule, func, "_ZTSFvvE");
		return func;
	}

	/// The empty function with a given name, or a new one
	IRFunction OpenFunction(StringView name)
	{
		let func = mModule.GetFunction(name) ?? CreateFunction(name);
		func.AddFnAttr(.NoInline);
		return func;
	}

	BasicBlock AddBlock(IRFunction func, StringView name)
	{
		let block = new BasicBlock(mContext);
		func.Insert(block, null);
		func.mSymbols.SetName(block, name);
		return block;
	}

	/// The runtime learns about the functions that write and reset the counters before main runs.
	void AddConstructor(NamedMDNode units)
	{
		let writeout = AddWriteout(units);
		let reset = AddReset();
		let init = CreateFunction("__llvm_gcov_init");
		init.AddFnAttr(.NoInline);
		let builder = scope FoldingBuilder(mContext);
		builder.SetInsertPoint(AddBlock(init, "entry"));
		let pointer = mContext.GetPointer();
		builder.Call(GetFunction("llvm_gcov_init", mContext.VoidType, scope IRType[](pointer, pointer)), scope Value[](writeout, reset));
		builder.Insert(new Instruction(.Ret, mContext.VoidType));
		ModuleUtils.AppendToGlobalCtors(mModule, init, 0);
	}

	IRFunction AddReset()
	{
		let func = OpenFunction("__llvm_gcov_reset");
		let builder = scope FoldingBuilder(mContext);
		builder.SetInsertPoint(AddBlock(func, "entry"));
		for (let counters in mCounters)
		{
			builder.CreateMemSet(counters, mContext.GetInt(mContext.Int8Type, 0), builder.GetInt64(counters.mValueType.NumElements * 8), 0);
		}
		builder.Insert(new Instruction(.Ret, mContext.VoidType));
		return func;
	}

	IRType CreateStruct(StringView name, params Span<IRType> fields)
	{
		let type = mContext.CreateStruct(name);
		type.SetBody(fields, false);
		return type;
	}

	GlobalVariable AddTable(StringView name, IRType element, List<Constant> items)
	{
		let type = mContext.GetArray(element, (.)items.Count);
		let table = mModule.AddGlobal(name, type, true, .Internal, mContext.GetAggregate(type, items));
		table.mUnnamedAddr = .Global;
		return table;
	}

	/// The function that writes the .gcda files: two loops over tables of files and their functions
	IRFunction AddWriteout(NamedMDNode units)
	{
		let func = OpenFunction("__llvm_gcov_writeout");
		let entry = AddBlock(func, "entry");
		let builder = scope FoldingBuilder(mContext);
		builder.SetInsertPoint(entry);
		let library = mAnalyses.Get<TargetLibraryInfo>(func);
		let narrow = mContext.Int32Type, pointer = mContext.GetPointer(), none = mContext.VoidType;
		let startFile = GetFunction("llvm_gcda_start_file", library, scope IRType[](pointer, narrow, narrow), scope int[](1, 2));
		let emitFunction = GetFunction("llvm_gcda_emit_function", library, scope IRType[](narrow, narrow, narrow), scope int[](0, 1, 2));
		let emitArcs = GetFunction("llvm_gcda_emit_arcs", library, scope IRType[](narrow, pointer), scope int[](0));
		let summary = GetFunction("llvm_gcda_summary_info", none, .());
		let endFile = GetFunction("llvm_gcda_end_file", none, .());

		let startArgs = CreateStruct("start_file_args_ty", pointer, narrow, narrow);
		let functionArgs = CreateStruct("emit_function_args_ty", narrow, narrow, narrow);
		let arcsArgs = CreateStruct("emit_arcs_args_ty", narrow, pointer);
		let fileInfo = CreateStruct("file_info", startArgs, narrow, pointer, pointer);

		let files = scope List<Constant>();
		for (let unit in units.mOperands)
		{
			if (DebugInfo.GetNumber(unit, "dwoId") != 0)
				continue;
			let index = @unit.Index;
			// Only the first unit has been numbered at this point, and it has all the functions.
			let stamp = builder.GetInt32((index < mStamps.Count) ? mStamps[index] : 0);
			uint32 version = 0;
			for (let char in mVersion.RawChars)
				version = (version << 8) | (uint32)char;
			let name = builder.CreateGlobalString(GetOutputName(unit, ".gcda", .. scope .()));
			let start = mContext.GetAggregate(startArgs, scope Constant[](name, builder.GetInt32(version), stamp));
			let functions = scope List<Constant>(), arcs = scope List<Constant>();
			for (let counters in mCounters)
			{
				let number = @counters.Index;
				functions.Add(mContext.GetAggregate(functionArgs,
					scope Constant[](builder.GetInt32((.)number), builder.GetInt32(mFunctions[number].mChecksum), stamp)));
				arcs.Add(mContext.GetAggregate(arcsArgs, scope Constant[](builder.GetInt32(counters.mValueType.NumElements), counters)));
			}
			let functionTable = AddTable(scope $"__llvm_internal_gcov_emit_function_args.{index}", functionArgs, functions);
			let arcsTable = AddTable(scope $"__llvm_internal_gcov_emit_arcs_args.{index}", arcsArgs, arcs);
			files.Add(mContext.GetAggregate(fileInfo, scope Constant[](start, builder.GetInt32((.)mCounters.Count), functionTable, arcsTable)));
		}
		let fileTable = AddTable("__llvm_internal_gcov_emit_file_info", fileInfo, files);

		let fileLoop = AddBlock(func, "file.loop.header"), counterLoop = AddBlock(func, "counter.loop.header");
		let latch = AddBlock(func, "file.loop.latch"), exit = AddBlock(func, "exit");
		builder.Br(fileLoop);

		Value Field(IRType type, Value address, int index, StringView name = "") =>
			builder.GEP(type, address, scope Value[](builder.GetInt32(0), builder.GetInt32((.)index)), name, .InBounds | .NUSW | .NUW);
		Value LoadField(IRType type, Value address, int index, StringView name) =>
			builder.CreateLoad(type.GetTypeAtIndex((.)index), Field(type, address, index), name);

		builder.SetInsertPoint(fileLoop);
		let file = builder.Phi(narrow, "file_idx");
		file.AddIncoming(builder.GetInt32(0), entry);
		let fileAddress = builder.CreateInBoundsGEP(fileTable.mValueType, fileTable, scope Value[](builder.GetInt32(0), file));
		let startAddress = Field(fileInfo, fileAddress, 0, "start_file_args");
		let path = LoadField(startArgs, startAddress, 0, "filename");
		let version = LoadField(startArgs, startAddress, 1, "version");
		let fileStamp = LoadField(startArgs, startAddress, 2, "stamp");
		let startCall = builder.Call(startFile, scope Value[](path, version, fileStamp));
		MarkNumbers(library, scope int[](2), scope (index, kind) => startCall.AddParamAttr(index, kind));
		let count = LoadField(fileInfo, fileAddress, 1, "num_ctrs");
		let functionsAddress = LoadField(fileInfo, fileAddress, 2, "emit_function_args");
		let arcsAddress = LoadField(fileInfo, fileAddress, 3, "emit_arcs_args");
		builder.CreateCondBr(builder.CreateICmpSLT(builder.GetInt32(0), count), counterLoop, latch);

		builder.SetInsertPoint(counterLoop);
		let counter = builder.Phi(narrow, "ctr_idx");
		counter.AddIncoming(builder.GetInt32(0), fileLoop);
		let functionAddress = builder.CreateInBoundsGEP(functionArgs, functionsAddress, scope Value[](counter));
		let ident = LoadField(functionArgs, functionAddress, 0, "ident");
		let checksum = LoadField(functionArgs, functionAddress, 1, "func_checkssum");
		let graphChecksum = LoadField(functionArgs, functionAddress, 2, "cfg_checksum");
		let functionCall = builder.Call(emitFunction, scope Value[](ident, checksum, graphChecksum));
		MarkNumbers(library, scope int[](0, 1, 2), scope (index, kind) => functionCall.AddParamAttr(index, kind));
		let arcAddress = builder.CreateInBoundsGEP(arcsArgs, arcsAddress, scope Value[](counter));
		let counterCount = LoadField(arcsArgs, arcAddress, 0, "num_counters");
		let counterAddress = LoadField(arcsArgs, arcAddress, 1, "counters");
		let arcsCall = builder.Call(emitArcs, scope Value[](counterCount, counterAddress));
		MarkNumbers(library, scope int[](0), scope (index, kind) => arcsCall.AddParamAttr(index, kind));
		let nextCounter = builder.CreateAdd(counter, builder.GetInt32(1));
		builder.CreateCondBr(builder.CreateICmpSLT(nextCounter, count), counterLoop, latch);
		counter.AddIncoming(nextCounter, counterLoop);

		builder.SetInsertPoint(latch);
		builder.Call(summary, .());
		builder.Call(endFile, .());
		let nextFile = builder.CreateAdd(file, builder.GetInt32(1), "next_file_idx");
		builder.CreateCondBr(builder.CreateICmpSLT(nextFile, builder.GetInt32((.)files.Count)), fileLoop, exit);
		file.AddIncoming(nextFile, latch);

		builder.SetInsertPoint(exit);
		builder.Insert(new Instruction(.Ret, mContext.VoidType));
		return func;
	}
}
