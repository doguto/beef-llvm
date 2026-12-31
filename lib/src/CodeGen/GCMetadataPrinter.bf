// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/{ErlangGCPrinter,OcamlGCPrinter}.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Writes the tables with which a garbage collector finds the roots in the frames.
extension AsmPrinter
{
	/// What is known of the functions that are done.
	Dictionary<IRFunction, GCFunctionInfo> mGCInfos = new .() ~ DeleteDictionaryAndValues!(_);

	/// The strategies of the module that have tables, in the order of their first functions.
	void FindGCStrategies(List<StringView> result)
	{
		for (let func in mModule.mFunctions)
		{
			if (!func.IsDeclaration && (func.mGC != null) && GCStrategy.UsesMetadata(func.mGC) && !result.Contains(func.mGC))
				result.Add(func.mGC);
		}
	}

	void BeginGCMetadata()
	{
		let strategies = FindGCStrategies(.. scope .());
		if (!strategies.Contains("ocaml"))
			return;
		mStreamer.SwitchSection(mContext.ObjectFileInfo.TextSection);
		EmitCamlGlobal("code_begin");
		mStreamer.SwitchSection(mContext.ObjectFileInfo.DataSection);
		EmitCamlGlobal("data_begin");
	}

	void FinishGCMetadata()
	{
		let strategies = FindGCStrategies(.. scope .());
		// Functions that are not written have a record without anything.
		for (let func in mModule.mFunctions)
		{
			if (!func.IsDeclaration && (func.mGC != null) && !mGCInfos.ContainsKey(func))
				mGCInfos[func] = new .();
		}
		for (int i = strategies.Count - 1; i >= 0; i--)
		{
			if (strategies[i] == "ocaml")
				FinishOcaml();
			else
				FinishErlang();
		}
	}

	void EmitCamlGlobal(StringView id)
	{
		let dot = mModule.mIdentifier.IndexOf('.');
		let name = scope $"{(dot < 0) ? (StringView)mModule.mIdentifier : mModule.mIdentifier.Substring(0, dot)}__";
		// Capitalize the first letter of the module name.
		name[0] = name[0].ToUpper;
		let symbol = mContext.GetOrCreateSymbol(scope $"caml{name}{id}");
		mStreamer.EmitSymbolAttribute(symbol, .Global);
		mStreamer.EmitLabel(symbol);
	}

	/// A compact GC layout. For each function: int16_t PointCount; void *SafePointAddress[PointCount]; int16_t StackFrameSize (in words); int16_t StackArity;
	/// int16_t LiveCount; int16_t LiveOffsets[LiveCount];
	void FinishErlang()
	{
		// Put this in a custom .note section.
		mStreamer.SwitchSection(mContext.GetELFSection(".note.gc", ELF.SHT_PROGBITS, 0));
		for (let func in mModule.mFunctions)
		{
			if (func.IsDeclaration || (func.mGC == null) || (func.mGC != "erlang"))
				continue;
			let info = mGCInfos[func];
			EmitAlignment(8);
			Comment("safe point count");
			mStreamer.EmitInt16((.)info.mSafePoints.Count);
			for (let label in info.mSafePoints)
			{
				Comment("safe point address");
				mStreamer.EmitSymbolValue(label, 4);
			}
			// Stack information never change in safe points! Only print info from the first call-site.
			Comment("stack frame size (in words)");
			mStreamer.EmitInt16((uint64)(int64)(int32)(info.mFrameSize / 8));
			// The number of stacked arguments.
			Comment("stack arity");
			mStreamer.EmitInt16((.)Math.Max(func.mArgs.Count - 6, 0));
			Comment("live root count");
			mStreamer.EmitInt16((.)info.mRoots.Count);
			for (let root in info.mRoots)
			{
				Comment("stack index (offset / wordsize)");
				mStreamer.EmitInt16((.)(root.offset / 8));
			}
		}
	}

	/// The ocaml frametable format is thus: uint16_t NumDescriptors, then for each, aligned: void *ReturnAddress; uint16_t FrameSize; uint16_t NumLiveOffsets;
	/// uint16_t LiveOffsets[NumLiveOffsets].
	void FinishOcaml()
	{
		let text = mContext.ObjectFileInfo.TextSection, data = mContext.ObjectFileInfo.DataSection;
		mStreamer.SwitchSection(text);
		EmitCamlGlobal("code_end");
		mStreamer.SwitchSection(data);
		EmitCamlGlobal("data_end");
		mStreamer.EmitIntValue(0, 8);
		mStreamer.SwitchSection(data);
		EmitCamlGlobal("frametable");
		let functions = scope List<IRFunction>();
		int count = 0;
		for (let func in mModule.mFunctions)
		{
			if (func.IsDeclaration || (func.mGC == null) || (func.mGC != "ocaml"))
				continue;
			functions.Add(func);
			count += mGCInfos[func].mSafePoints.Count;
		}
		if (count >= 1 << 16)
			CodeGenError.Fatal(" Too much descriptor for ocaml GC");
		mStreamer.EmitInt16((.)count);
		EmitAlignment(8);
		for (let func in functions)
		{
			let info = mGCInfos[func];
			if (info.mFrameSize >= 1 << 16)
				CodeGenError.Fatal(scope $"Function '{func.Name}' is too large for the ocaml GC! Frame size {info.mFrameSize}>= 65536.");
			Comment(scope $"live roots for {func.Name}");
			mStreamer.AddBlankLine();
			for (let label in info.mSafePoints)
			{
				if (info.mRoots.Count >= 1 << 16)
					CodeGenError.Fatal(scope $"Function '{func.Name}' is too large for the ocaml GC! Live root count {info.mRoots.Count} >= 65536.");
				mStreamer.EmitSymbolValue(label, 8);
				mStreamer.EmitInt16((.)info.mFrameSize);
				mStreamer.EmitInt16((.)info.mRoots.Count);
				for (let root in info.mRoots)
				{
					if ((root.offset < 0) || (root.offset >= 1 << 16))
						CodeGenError.Fatal("GC root stack offset is outside of fixed stack frame and out of range for ocaml GC!");
					mStreamer.EmitInt16((.)root.offset);
				}
				EmitAlignment(8);
			}
		}
	}
}
