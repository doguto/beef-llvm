// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of TargetLoweringObjectFileCOFF in llvm/lib/CodeGen/TargetLoweringObjectFileImpl.cpp and of the options for the linker in llvm/lib/IR/Mangler.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.TargetParser;

namespace BeefLLVM.CodeGen;

/// What is different for the object files of Windows.
extension TargetLoweringObjectFile
{
	const uint32 cReadOnlyCOFF = COFF.IMAGE_SCN_CNT_INITIALIZED_DATA | COFF.IMAGE_SCN_MEM_READ;

	static uint32 GetCOFFSectionFlags(SectionKind kind)
	{
		if (kind == .Exclude)
			return COFF.IMAGE_SCN_LNK_REMOVE | COFF.IMAGE_SCN_MEM_DISCARDABLE;
		if (kind == .Text)
			return COFF.IMAGE_SCN_MEM_EXECUTE | COFF.IMAGE_SCN_MEM_READ | COFF.IMAGE_SCN_CNT_CODE;
		if (kind.IsBSS)
			return COFF.IMAGE_SCN_CNT_UNINITIALIZED_DATA | COFF.IMAGE_SCN_MEM_READ | COFF.IMAGE_SCN_MEM_WRITE;
		if (!kind.IsThreadLocal && (kind.IsReadOnly || (kind == .ReadOnlyWithRel)))
			return cReadOnlyCOFF;
		return cReadOnlyCOFF | COFF.IMAGE_SCN_MEM_WRITE;
	}

	static StringView GetCOFFSectionName(SectionKind kind)
	{
		if (kind == .Text)
			return ".text";
		if (kind.IsBSS)
			return ".bss";
		if (kind.IsThreadLocal)
			return ".tls$";
		return (kind.IsReadOnly || (kind == .ReadOnlyWithRel)) ? ".rdata" : ".data";
	}

	/// The global whose symbol decides which of several definitions the linker takes.
	static GlobalValue GetComdatKey(GlobalObject object)
	{
		let comdat = object.mComdat;
		let key = object.mModule.GetNamed(comdat.mName);
		if (key == null)
			CodeGenError.Fatal(scope $"Associative COMDAT symbol '{comdat.mName}' does not exist.");
		if (key.AliaseeObject?.mComdat != comdat)
			CodeGenError.Fatal(scope $"Associative COMDAT symbol '{comdat.mName}' is not a key for its COMDAT.");
		return key;
	}

	static uint32 GetCOFFSelection(GlobalObject object)
	{
		if (object.mComdat == null)
			return 0;
		if (GetComdatKey(object).AliaseeObject != object)
			return COFF.IMAGE_COMDAT_SELECT_ASSOCIATIVE;
		switch (object.mComdat.mSelection)
		{
		case "exactmatch": return COFF.IMAGE_COMDAT_SELECT_EXACT_MATCH;
		case "largest": return COFF.IMAGE_COMDAT_SELECT_LARGEST;
		case "nodeduplicate": return COFF.IMAGE_COMDAT_SELECT_NODUPLICATES;
		case "samesize": return COFF.IMAGE_COMDAT_SELECT_SAME_SIZE;
		default: return COFF.IMAGE_COMDAT_SELECT_ANY;
		}
	}

	MCSection GetCOFFSection(GlobalObject object, SectionKind kind)
	{
		let explicitName = GetExplicitSection(object, kind);
		if (!explicitName.IsEmpty)
		{
			var flags = GetCOFFSectionFlags(kind);
			switch (explicitName)
			{
			case ".lcovmap$M", ".lcovfun$M", ".lcovd", ".lcovn", ".llvmbc", ".llvmcmd": flags = COFF.IMAGE_SCN_MEM_DISCARDABLE;
			}
			uint32 selection = 0;
			StringView comdat = "";
			if (object.mComdat != null)
			{
				selection = GetCOFFSelection(object);
				let key = (selection == COFF.IMAGE_COMDAT_SELECT_ASSOCIATIVE) ? GetComdatKey(object) : object;
				if (key.mLinkage != .Private)
				{
					comdat = GetSymbol(key).mName;
					flags |= COFF.IMAGE_SCN_LNK_COMDAT;
				}
				else
					selection = 0;
			}
			return mContext.GetCOFFSection(explicitName, flags, comdat, selection);
		}

		// If we have -ffunction-sections then we should emit the global value to a uniqued section specifically for it.
		let isUnique = (kind == .Text) ? mMachine.mOptions.mFunctionSections : mMachine.mOptions.mDataSections;
		if ((isUnique && (kind != .Common)) || (object.mComdat != null))
		{
			let name = scope String(GetCOFFSectionName(kind));
			let flags = GetCOFFSectionFlags(kind) | COFF.IMAGE_SCN_LNK_COMDAT;
			var selection = GetCOFFSelection(object);
			if (selection == 0)
				selection = COFF.IMAGE_COMDAT_SELECT_NODUPLICATES;
			let key = (object.mComdat != null) ? GetComdatKey(object) : object;
			let uniqueID = isUnique ? mNextCOFFUniqueID++ : MCSection.cNonUniqueID;
			if (key.mLinkage == .Private)
			{
				let symbol = scope String();
				Mangler.AppendName(symbol, object, mLayout, GetUnnamedNumber(object), false);
				return mContext.GetCOFFSection(name, flags, symbol, selection, uniqueID);
			}
			if (object is IRFunction)
			{
				if (let node = GetMetadata(object, .SectionPrefix))
					name.AppendF($"${((MDString)node.mOperands[1]).mString}");
			}
			// Append "$symbol" to the section name *before* IR-level mangling is applied when targetting mingw. This is what GCC does, and the ld.bfd COFF
			// linker will not properly handle comdats otherwise.
			if (Triple(mMachine.mTriple).IsCygMing)
				name.AppendF($"${key.Name}");
			return mContext.GetCOFFSection(name, flags, GetSymbol(key).mName, selection, uniqueID);
		}
		let info = mContext.ObjectFileInfo;
		if (kind == .Text)
			return info.TextSection;
		if (kind.IsThreadLocal)
			return info.TLSDataSection;
		if (kind.IsReadOnly || (kind == .ReadOnlyWithRel))
			return info.ReadOnlySection;
		// Note: we claim that common symbols are put in BSSSection, but they are really emitted with the magic .comm directive, which creates a symbol table
		// entry but not a section.
		return (kind.IsBSS || (kind == .Common)) ? info.BSSSection : info.DataSection;
	}

	MCSection GetCOFFJumpTableSection(IRFunction func)
	{
		// If the function can be removed, produce a unique section so that the table doesn't prevent the removal.
		if ((!mMachine.mOptions.mFunctionSections && (func.mComdat == null)) || (func.mLinkage == .Private))
			return mContext.ObjectFileInfo.ReadOnlySection;
		return mContext.GetCOFFSection(".rdata", cReadOnlyCOFF | COFF.IMAGE_SCN_LNK_COMDAT, GetSymbol(func).mName, COFF.IMAGE_COMDAT_SELECT_ASSOCIATIVE,
			mNextCOFFUniqueID++);
	}

	MCSection GetCOFFStructorSection(bool isConstructor, int priority, MCSymbol key)
	{
		let name = scope String();
		var flags = cReadOnlyCOFF;
		let triple = Triple(mMachine.mTriple);
		if (triple.IsWindowsMSVC || triple.IsWindowsItanium)
		{
			// If the priority is the default, use .CRT$XCU, possibly associative. Otherwise, we need to compute a new section name. Low priorities should
			// run earlier. The linker will sort sections ASCII-betically, and we need a string that sorts between .CRT$XCA and .CRT$XCU. In the general
			// case, we make a name like ".CRT$XCT12345", since that runs before .CRT$XCU. Really low priorities need to sort before 'L', since the CRT uses
			// that internally, so we use ".CRT$XCA00001" for them. We have a contract with the frontend that "init_seg(compiler)" corresponds to priority
			// 200 and "init_seg(lib)" corresponds to priority 400, and those respectively use 'C' and 'L' without the priority suffix. Priorities between
			// 200 and 400 use 'C' with the priority as a suffix.
			if (priority == 65535)
				name.Append(isConstructor ? ".CRT$XCU" : ".CRT$XTX");
			else
			{
				name.Append(isConstructor ? ".CRT$XC" : ".CRT$XT");
				name.Append((priority < 200) ? 'A' : ((priority < 400) ? 'C' : ((priority == 400) ? 'L' : 'T')));
				if ((priority != 200) && (priority != 400))
					name.AppendF($"{priority:D5}");
			}
		}
		else
		{
			flags |= COFF.IMAGE_SCN_MEM_WRITE;
			name.Append(isConstructor ? ".ctors" : ".dtors");
			if (priority != 65535)
				name.AppendF($".{65535 - priority:D5}");
		}
		return mContext.GetAssociativeCOFFSection(mContext.GetCOFFSection(name, flags), key, 0);
	}

	// Constants

	static void AppendHex(String strBuffer, APInt value)
	{
		let digits = value.ToString(.. scope String(), 16, false);
		digits.ToLower();
		strBuffer.Append('0', value.Width / 8 * 2 - digits.Length);
		strBuffer.Append(digits);
	}

	void AppendHex(String strBuffer, Constant constant)
	{
		if ((constant is UndefValue) || (constant is PoisonValue))
			strBuffer.Append('0', (int)mLayout.SizeInBits(constant.mType) / 8 * 2);
		else if (let number = constant as ConstantFP)
			AppendHex(strBuffer, number.mValue.mBits);
		else if (let integer = constant as ConstantInt)
			AppendHex(strBuffer, integer.mValue);
		else
		{
			for (int i = (int)constant.mType.NumElements - 1; i >= 0; i--)
				AppendHex(strBuffer, constant.GetAggregateElement(i));
		}
	}

	/// Constants with the same bits get the same symbol in all files, as Microsoft's compiler names them. May increase the alignment.
	MCSection GetCOFFConstantSection(Constant constant, ref uint64 alignment)
	{
		if (GetRelocationInfo(constant) != .None)
			return mContext.ObjectFileInfo.DataSection;
		let size = mLayout.AllocSize(constant.mType);
		if (mContext.mAsmInfo.mHasCOFFComdatConstants && GetKindForSize(size).IsMergeableConst && (alignment <= size))
		{
			let name = scope String((size <= 8) ? "__real@" : ((size == 16) ? "__xmm@" : "__ymm@"));
			AppendHex(name, constant);
			alignment = size;
			return mContext.GetCOFFSection(".rdata", cReadOnlyCOFF | COFF.IMAGE_SCN_LNK_COMDAT, name, COFF.IMAGE_COMDAT_SELECT_ANY);
		}
		return mContext.ObjectFileInfo.ReadOnlySection;
	}

	/// A distance to the start of the program, or null if the difference is something else.
	public MCExpr LowerRelativeReference(GlobalValue left, GlobalValue right, int64 addend)
	{
		if (!mContext.IsCOFF || Triple(mMachine.mTriple).IsCygMing || (left.mType.AddressSpace != 0) || (right.mType.AddressSpace != 0))
			return null;
		// Both ptrtoint instructions must wrap global objects: Only global variables are eligible for image relative relocations. The subtrahend refers to
		// the special symbol __ImageBase, a GlobalVariable. We expect __ImageBase to be a global variable without a section, externally defined.
		let start = right as GlobalVariable;
		if (!(left is GlobalObject) || (start == null) || (left.mThreadLocal != .None) || (start.mThreadLocal != .None) || (start.Name != "__ImageBase") ||
			(start.mLinkage != .External) || (start.Initializer != null) || HasSection(start))
			return null;
		let reference = MCSymbolRefExpr.Create(GetSymbol(left), mContext, mImageRelativeSpecifier);
		return (addend == 0) ? reference : MCBinaryExpr.CreateAdd(reference, MCConstantExpr.Create(addend, mContext), mContext);
	}

	// Options for the linker

	static bool NeedsQuotes(StringView name)
	{
		for (let c in name.RawChars)
		{
			if (!c.IsLetterOrDigit && (c != '_') && (c != '@') && (c != '#'))
				return true;
		}
		return false;
	}

	/// The name of a symbol without the character that all of them start with.
	void AppendNameForGNU(String strBuffer, GlobalValue global)
	{
		let name = Mangler.AppendName(.. scope .(), global, mLayout, GetUnnamedNumber(global));
		strBuffer.Append((name[0] == mLayout.GlobalPrefix) ? name.Substring(1) : name);
	}

	void AppendLinkerFlags(String flags, GlobalValue global)
	{
		let triple = Triple(mMachine.mTriple);
		let quote = NeedsQuotes(global.Name) ? "\"" : "";
		let isMicrosoft = triple.IsWindowsMSVC || triple.IsUEFI;
		if ((global.mDLLStorage == .Export) && !global.IsDeclaration)
		{
			flags.Append(isMicrosoft ? " /EXPORT:" : " -export:", quote);
			if (triple.IsCygMing)
				AppendNameForGNU(flags, global);
			else
				Mangler.AppendName(flags, global, mLayout, GetUnnamedNumber(global));
			flags.Append(quote);
			if (!global.mValueType.IsFunction)
				flags.Append(isMicrosoft ? ",DATA" : ",data");
		}
		if ((global.mVisibility == .Hidden) && !global.IsDeclaration && triple.IsCygMing)
		{
			flags.Append(" -exclude-symbols:", quote);
			AppendNameForGNU(flags, global);
			flags.Append(quote);
		}
	}

	/// Tells the linker which symbols to export and to keep.
	public void EmitLinkerDirectives(MCStreamer streamer, Module module, NamedMDNode options)
	{
		let section = mContext.ObjectFileInfo.DrectveSection;
		if (options != null)
		{
			// Emit the linker options to the linker .drectve section. According to the spec, this section is a space-separated string containing flags for
			// linker.
			streamer.SwitchSection(section);
			for (let node in options.mOperands)
			{
				for (let option in node.mOperands)
					// Lead with a space for consistency with our dllexport implementation.
					streamer.EmitBytes(scope $" {((MDString)option).mString}");
			}
		}
		void Emit(StringView flags)
		{
			if (flags.IsEmpty)
				return;
			streamer.SwitchSection(section);
			streamer.EmitBytes(flags);
		}
		for (let func in module.mFunctions)
			Emit(AppendLinkerFlags(.. scope .(), func));
		for (let global in module.mGlobals)
			Emit(AppendLinkerFlags(.. scope .(), global));
		for (let alias in module.mAliases)
			Emit(AppendLinkerFlags(.. scope .(), alias));
		for (let ifunc in module.mIFuncs)
			Emit(AppendLinkerFlags(.. scope .(), ifunc));
		let used = module.GetNamed("llvm.used") as GlobalVariable;
		if ((used == null) || !Triple(mMachine.mTriple).IsWindowsMSVC)
			return;
		let list = used.Initializer;
		for (int i < list.NumOperands)
		{
			let global = list.GetOperand(i).StripPointerCasts() as GlobalValue;
			// Global symbols with internal or private linkage are not visible to the linker, and thus would cause an error when the linker tried to preserve
			// the symbol due to the `/include:` directive.
			if ((global == null) || global.mLinkage.IsLocal)
				continue;
			let quote = NeedsQuotes(global.Name) ? "\"" : "";
			let flags = scope String(" /INCLUDE:", quote);
			Mangler.AppendName(flags, global, mLayout, GetUnnamedNumber(global));
			Emit(flags..Append(quote));
		}
	}
}
