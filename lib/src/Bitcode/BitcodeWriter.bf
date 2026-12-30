// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Bitcode/Writer/BitcodeWriter.cpp: the file and the module block. Functions and metadata are in the other
// BitcodeWriter files.
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.Bitstream;
using BeefLLVM.IR;
using BeefLLVM.TargetParser;

namespace BeefLLVM.Bitcode;

/// The names of globals and other strings that the records of a file point into.
class StringTable
{
	public List<uint8> mData = new .() ~ delete _;
	Dictionary<StringView, int> mOffsets = new .() ~ delete _;

	/// The string must outlive the table.
	public int Add(StringView text)
	{
		if (mOffsets.TryAdd(text, mData.Count))
			mData.AddRange(.((uint8*)text.Ptr, text.Length));
		return mOffsets[text];
	}
}

/// Numbers that stand for enum values in records.
static class BitcodeEncoding
{
	/// By Linkage.
	public const uint8[?] cLinkages = .(0, 12, 18, 19, 16, 17, 2, 3, 9, 7, 8);
	/// By RMWOperation.
	public const uint8[?] cRMWOperations = .(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 15, 16, 17, 18);
	/// From Opcode.Trunc on.
	public const uint8[?] cCasts = .(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12);
	/// From Opcode.Add on. Integer and floating-point operations share numbers.
	public const uint8[?] cBinaryOps = .(0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 6, 6, 7, 8, 9, 10, 11, 12);
	public const StringView[?] cComdatKinds = .("", "any", "exactmatch", "largest", "nodeduplicate", "samesize");
	public const StringView[?] cCodeModels = .("", "tiny", "small", "kernel", "medium", "large");
	/// Bundle tags with fixed numbers.
	public const StringView[?] cBundleTags = .("deopt", "funclet", "gc-transition", "cfguardtarget", "preallocated", "gc-live",
		"clang.arc.attachedcall", "ptrauth", "kcfi", "convergencectrl", "align", "deactivation-symbol");
	/// Synchronization scopes with fixed numbers.
	public const StringView[?] cSyncScopes = .("singlethread", "");
	public const uint32 cSystemScope = 1;

	/// The flags of fast-math operations, from InstFlags.Reassoc on.
	public const uint8[?] cFastMath = .(128, 2, 4, 8, 16, 32, 64);

	public const String cProducer = "LLVM22.1.8";
	public const uint32 cEpoch = 0;

	/// Version 1 of the memory attribute, which tells it from numbers with fewer locations.
	public const uint64 cMemoryVersion = 1;

	/// Which entry of one of the tables above has a code; -1 for none.
	public static int IndexOf(Span<uint8> codes, uint64 code)
	{
		for (int i < codes.Length)
		{
			if (codes[i] == code)
				return i;
		}
		return -1;
	}

	/// 0 when unspecified.
	public static uint32 Align(uint64 align)
	{
		uint32 result = 0;
		for (var left = align; left != 0; left >>= 1)
			result++;
		return result;
	}

	public static uint64 Signed(uint64 value) => ((int64)value >= 0) ? value << 1 : ((0 &- value) << 1) | 1;
	public static uint32 UnnamedAddr(UnnamedAddr value) => (value == .None) ? 0 : (value == .Local) ? 2 : 1;
}

/// Writes a module as bitcode.
class BitcodeWriter
{
	Module mModule;
	Context mContext;
	BitstreamWriter mStream;
	ValueEnumerator mValues ~ delete _;
	StringTable mStrings;
	List<uint64> mRecord = new .() ~ delete _;
	/// Position of the identification block, which offsets are relative to.
	uint64 mStart;
	uint64 mSymtabOffsetPosition;
	Dictionary<IRFunction, uint64> mFunctionPositions = new .() ~ delete _;

	this(Module module, BitstreamWriter stream, StringTable strings, bool preserveUseListOrder)
	{
		mModule = module;
		mContext = module.mContext;
		mStream = stream;
		mStrings = strings;
		mValues = new .(module, preserveUseListOrder);
	}

	/// Appends the whole file, with a wrapper header if the target's tools expect one.
	public static void Write(Module module, List<uint8> output, bool preserveUseListOrder = false)
	{
		let buffer = scope List<uint8>();
		let stream = scope BitstreamWriter(buffer);
		for (let c in uint8[?](0x42, 0x43, 0xC0, 0xDE))
			stream.Emit(c, 8);
		let strings = scope StringTable();
		scope BitcodeWriter(module, stream, strings, preserveUseListOrder).WriteModule();
		WriteBlob(stream, BlockId.cStrtab, strings.mData);

		let triple = Triple(module.mTargetTriple);
		if (!triple.IsMachO)
		{
			output.AddRange(buffer);
			return;
		}
		let start = output.Count;
		for (let word in uint32[?](BitCodes.cWrapperMagic, 0, (uint32)BitCodes.cWrapperSize, (uint32)buffer.Count, GetMachOCpu(triple)))
		{
			for (int i < 4)
				output.Add((uint8)(word >> (i * 8)));
		}
		output.AddRange(buffer);
		while (((output.Count - start) & 15) != 0)
			output.Add(0);
	}

	static uint32 GetMachOCpu(Triple triple)
	{
		const uint32 c64Bit = 0x01000000;
		if (triple.IsX86_64)
			return c64Bit | 7;
		if (triple.IsX86_32)
			return 7;
		if (triple.IsPPC64)
			return c64Bit | 18;
		if (triple.IsPPC)
			return 18;
		return (triple.IsARM || triple.IsThumb) ? 12 : uint32.MaxValue;
	}

	/// A block of one record that holds only bytes.
	static void WriteBlob(BitstreamWriter stream, uint32 block, Span<uint8> bytes)
	{
		stream.EnterBlock(block, 3);
		stream.EmitRecord(1, default, stream.AddAbbrev(new .(.Literal(1), .Blob)), bytes);
		stream.ExitBlock();
	}

	/// Writes mRecord and empties it.
	void Emit(uint32 code, int abbrev = 0)
	{
		mStream.EmitRecord(code, mRecord, abbrev);
		mRecord.Clear();
	}

	enum StringEncoding
	{
		Char6,
		SevenBits,
		EightBits
	}

	static StringEncoding GetEncoding(StringView text)
	{
		bool isChar6 = true;
		for (let c in text.RawChars)
		{
			isChar6 &= BitCodes.IsChar6(c);
			if ((uint8)c >= 128)
				return .EightBits;
		}
		return isChar6 ? .Char6 : .SevenBits;
	}

	/// Upstream sign-extends the characters of most strings, to 32 or 64 bits.
	void AddChars(StringView text, bool isWide = true)
	{
		for (let c in text.RawChars)
			mRecord.Add(isWide ? (uint64)(int64)(int8)c : (uint32)(int32)(int8)c);
	}

	void AddBytes(StringView text)
	{
		for (let c in text.RawChars)
			mRecord.Add((uint8)c);
	}

	/// The abbreviation is for char6 strings only.
	void WriteString(uint32 code, StringView text, int char6Abbrev = 0)
	{
		AddChars(text, false);
		Emit(code, (GetEncoding(text) == .Char6) ? char6Abbrev : 0);
	}

	void WriteModule()
	{
		mStart = mStream.Position;
		mStream.EnterBlock(BlockId.cIdentification, 5);
		WriteString(IdentificationCode.cString, BitcodeEncoding.cProducer,
			mStream.AddAbbrev(new .(.Literal(IdentificationCode.cString), .Array, .Char6)));
		mRecord.Add(BitcodeEncoding.cEpoch);
		Emit(IdentificationCode.cEpoch, mStream.AddAbbrev(new .(.Literal(IdentificationCode.cEpoch), .VBR(6))));
		mStream.ExitBlock();

		mStream.EnterBlock(BlockId.cModule, 3);
		mRecord.Add(2);
		Emit(ModuleCode.cVersion);
		WriteBlockInfo();
		WriteTypes();
		WriteAttributes();
		for (let comdat in mValues.mComdats)
		{
			AddName(comdat.mName);
			mRecord.Add((uint64)BitcodeEncoding.cComdatKinds.IndexOf(comdat.mSelection));
			Emit(ModuleCode.cComdat);
		}
		WriteModuleInfo();
		for (let entry in mValues.mValues)
		{
			if (entry.mValue is GlobalValue)
				continue;
			WriteConstants(@entry.Index, mValues.mValues.Count, true);
			break;
		}
		WriteMetadataKinds();
		WriteModuleMetadata();
		WriteUseLists(null);
		WriteTagNames();
		for (let func in mModule.mFunctions)
		{
			if (!func.IsDeclaration)
				WriteFunction(func);
		}
		WriteFunctionOffsets();
		mStream.ExitBlock();
	}

	/// Offsets count 32 bit words, from one word before the identification block.
	uint32 WordOffset(uint64 position) => (uint32)((position - mStart) / 32 + 1);

	const int cEntry8Abbrev = 4, cEntry7Abbrev = 5, cEntry6Abbrev = 6, cBlockEntry6Abbrev = 7;
	const int cSetTypeAbbrev = 4, cIntegerAbbrev = 5, cCastExprAbbrev = 6;
	const int cLoadAbbrev = 4, cStoreAbbrev = 5, cUnopAbbrev = 6, cUnopFlagsAbbrev = 7, cBinopAbbrev = 8, cBinopFlagsAbbrev = 9, cCastAbbrev = 10,
		cCastFlagsAbbrev = 11, cRetVoidAbbrev = 12, cRetValueAbbrev = 13, cBrAbbrev = 14, cCondBrAbbrev = 15, cUnreachableAbbrev = 16, cGepAbbrev = 17,
		cCmpAbbrev = 18, cCmpFlagsAbbrev = 19, cDebugValueAbbrev = 20, cDebugLocAbbrev = 21;

	/// Abbreviations for blocks that occur more than once, numbered as in the constants above.
	void WriteBlockInfo()
	{
		mStream.EnterBlockInfoBlock();
		AbbrevOp type = .Fixed((uint64)mValues.TypeIdWidth);
		AbbrevOp value = .VBR(6);
		void Add(uint32 block, params Span<AbbrevOp> ops) => mStream.AddBlockInfoAbbrev(block, new .(params ops));

		Add(BlockId.cValueSymtab, .Fixed(3), .VBR(8), .Array, .Fixed(8));
		Add(BlockId.cValueSymtab, .Literal(SymtabCode.cEntry), .VBR(8), .Array, .Fixed(7));
		Add(BlockId.cValueSymtab, .Literal(SymtabCode.cEntry), .VBR(8), .Array, .Char6);
		Add(BlockId.cValueSymtab, .Literal(SymtabCode.cBbentry), .VBR(8), .Array, .Char6);

		Add(BlockId.cConstants, .Literal(ConstantCode.cSettype), type);
		Add(BlockId.cConstants, .Literal(ConstantCode.cInteger), .VBR(8));
		Add(BlockId.cConstants, .Literal(ConstantCode.cCeCast), .Fixed(4), type, .VBR(8));
		Add(BlockId.cConstants, .Literal(ConstantCode.cNull));

		Add(BlockId.cFunction, .Literal(FunctionCode.cInstLoad), value, type, .VBR(4), .Fixed(1));
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstStore), value, value, .VBR(4), .Fixed(1));
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstUnop), value, .Fixed(4));
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstUnop), value, .Fixed(4), .Fixed(8));
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstBinop), value, value, .Fixed(4));
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstBinop), value, value, .Fixed(4), .Fixed(8));
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstCast), value, type, .Fixed(4));
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstCast), value, type, .Fixed(4), .Fixed(8));
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstRet));
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstRet), value);
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstBr), value);
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstBr), value, value, value);
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstUnreachable));
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstGep), .Fixed(3), type, .Array, value);
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstCmp2), value, value, .Fixed(6));
		Add(BlockId.cFunction, .Literal(FunctionCode.cInstCmp2), value, value, .Fixed(6), .Fixed(8));
		Add(BlockId.cFunction, .Literal(FunctionCode.cDebugRecordValueSimple), .VBR(7), .VBR(7), .VBR(7), value);
		Add(BlockId.cFunction, .Literal(FunctionCode.cDebugLoc), .VBR(6), .VBR(8), .VBR(6), .VBR(6), .Fixed(1), .VBR(6), .VBR(3));
		mStream.ExitBlock();
	}

	void AddType(IRType type) => mRecord.Add((uint64)mValues.GetTypeId(type));

	void WriteTypes()
	{
		mStream.EnterBlock(BlockId.cType, 4);
		AbbrevOp type = .Fixed((uint64)mValues.TypeIdWidth);
		let pointerAbbrev = mStream.AddAbbrev(new .(.Literal(TypeRecordCode.cOpaquePointer), .Literal(0)));
		let functionAbbrev = mStream.AddAbbrev(new .(.Literal(TypeRecordCode.cFunction), .Fixed(1), .Array, type));
		let literalAbbrev = mStream.AddAbbrev(new .(.Literal(TypeRecordCode.cStructAnon), .Fixed(1), .Array, type));
		let nameAbbrev = mStream.AddAbbrev(new .(.Literal(TypeRecordCode.cStructName), .Array, .Char6));
		let namedAbbrev = mStream.AddAbbrev(new .(.Literal(TypeRecordCode.cStructNamed), .Fixed(1), .Array, type));
		let arrayAbbrev = mStream.AddAbbrev(new .(.Literal(TypeRecordCode.cArray), .VBR(8), type));
		mRecord.Add((uint64)mValues.mTypes.Count);
		Emit(TypeRecordCode.cNumentry);
		for (let entry in mValues.mTypes)
		{
			uint32 code;
			int abbrev = 0;
			switch (entry.mKind)
			{
			case .Void: code = TypeRecordCode.cVoid;
			case .Half: code = TypeRecordCode.cHalf;
			case .BFloat: code = TypeRecordCode.cBfloat;
			case .Float: code = TypeRecordCode.cFloat;
			case .Double: code = TypeRecordCode.cDouble;
			case .X86FP80: code = TypeRecordCode.cX86Fp80;
			case .FP128: code = TypeRecordCode.cFp128;
			case .PPCFP128: code = TypeRecordCode.cPpcFp128;
			case .Label: code = TypeRecordCode.cLabel;
			case .Metadata: code = TypeRecordCode.cMetadata;
			case .X86AMX: code = TypeRecordCode.cX86Amx;
			case .Token: code = TypeRecordCode.cToken;
			case .Integer:
				code = TypeRecordCode.cInteger;
				mRecord.Add(entry.mNumber);
			case .Pointer:
				code = TypeRecordCode.cOpaquePointer;
				mRecord.Add(entry.mNumber);
				abbrev = (entry.mNumber == 0) ? pointerAbbrev : 0;
			case .Function:
				code = TypeRecordCode.cFunction;
				abbrev = functionAbbrev;
				mRecord.Add(entry.mVarArg ? 1 : 0);
				for (let part in entry.mContained)
					AddType(part);
			case .Struct:
				if (entry.mName != null)
					WriteString(TypeRecordCode.cStructName, entry.mName, nameAbbrev);
				code = entry.mLiteral ? TypeRecordCode.cStructAnon : entry.mOpaque ? TypeRecordCode.cOpaque : TypeRecordCode.cStructNamed;
				abbrev = entry.mLiteral ? literalAbbrev : entry.mOpaque ? 0 : namedAbbrev;
				mRecord.Add(entry.mPacked ? 1 : 0);
				for (let part in entry.mContained)
					AddType(part);
			case .Array:
				code = TypeRecordCode.cArray;
				abbrev = arrayAbbrev;
				mRecord.Add(entry.mNumber);
				AddType(entry.ElementType);
			case .FixedVector, .ScalableVector:
				code = TypeRecordCode.cVector;
				mRecord.Add(entry.mNumber);
				AddType(entry.ElementType);
				if (entry.IsScalableVector)
					mRecord.Add(1);
			case .TargetExt:
				WriteString(TypeRecordCode.cStructName, entry.mName, nameAbbrev);
				code = TypeRecordCode.cTargetType;
				mRecord.Add((uint64)entry.mContained.Count);
				for (let part in entry.mContained)
					AddType(part);
				for (let number in entry.mIntParams)
					mRecord.Add(number);
			}
			Emit(code, abbrev);
		}
		mStream.ExitBlock();
	}

	/// The words that are not zero, but at least one.
	void AddWords(APInt value)
	{
		for (int i < ActiveWords(value))
			mRecord.Add(BitcodeEncoding.Signed(value.GetWord(i)));
	}

	static int ActiveWords(APInt value) => Math.Max((value.ActiveBits + 63) / 64, 1);

	void AddRange(APInt low, APInt high, bool withWidth)
	{
		if (withWidth)
			mRecord.Add((uint64)low.Width);
		if (low.Width > 64)
		{
			mRecord.Add((uint64)ActiveWords(low) | ((uint64)ActiveWords(high) << 32));
			AddWords(low);
			AddWords(high);
			return;
		}
		mRecord.Add(BitcodeEncoding.Signed((uint64)low.SExtValue));
		mRecord.Add(BitcodeEncoding.Signed((uint64)high.SExtValue));
	}

	void WriteAttributes()
	{
		if (!mValues.mGroups.IsEmpty)
		{
			mStream.EnterBlock(BlockId.cParamattrGroup, 3);
			for (let group in mValues.mGroups)
			{
				mRecord.Add((uint64)mValues.GetGroupId(group));
				mRecord.Add(group.mIndex);
				for (let attr in group.mSet.mAttrs)
					AddAttribute(attr);
				Emit(AttributeCode.cGrpCodeEntry);
			}
			mStream.ExitBlock();
		}
		if (mValues.mAttributeLists.IsEmpty)
			return;
		mStream.EnterBlock(BlockId.cParamattr, 3);
		for (let list in mValues.mAttributeLists)
		{
			let groups = scope List<ValueEnumerator.AttributeGroup>();
			ValueEnumerator.GetGroups(list, groups);
			for (let group in groups)
				mRecord.Add((uint64)mValues.GetGroupId(group));
			Emit(AttributeCode.cCodeEntry);
		}
		mStream.ExitBlock();
	}

	void AddAttribute(IRAttribute attr)
	{
		if (attr.mKind == .String)
		{
			mRecord.Add(attr.mString.IsEmpty ? 3 : 4);
			AddChars(attr.mKey);
			mRecord.Add(0);
			if (!attr.mString.IsEmpty)
			{
				AddChars(attr.mString);
				mRecord.Add(0);
			}
			return;
		}
		let code = AttributeKindCode.cCodes[(int)attr.mKind];
		if (attr.mKind.IsFlag)
		{
			mRecord.Add(0);
			mRecord.Add(code);
		}
		else if (attr.mKind.IsTypeAttr)
		{
			mRecord.Add((attr.mType != null) ? 6 : 5);
			mRecord.Add(code);
			if (attr.mType != null)
				AddType(attr.mType);
		}
		else if (attr.mKind == .Range)
		{
			mRecord.Add(7);
			mRecord.Add(code);
			AddRange(attr.mBounds[0], attr.mBounds[1], true);
		}
		else if (attr.mKind == .Initializes)
		{
			mRecord.Add(8);
			mRecord.Add(code);
			mRecord.Add((uint64)attr.mBounds.Count / 2);
			mRecord.Add((uint64)attr.mBounds[0].Width);
			for (int i = 0; i < attr.mBounds.Count; i += 2)
				AddRange(attr.mBounds[i], attr.mBounds[i + 1], false);
		}
		else
		{
			mRecord.Add(1);
			mRecord.Add(code);
			var number = attr.mInt;
			switch (attr.mKind)
			{
			case .Memory: number |= BitcodeEncoding.cMemoryVersion << 56;
			// Here the components for other uses come first, there the ones for the return value.
			case .Captures: number = (number >> 4) | ((number & 15) << 4);
			case .VScaleRange:
				if ((uint32)number == IRAttribute.cAbsent)
					number &= ~(uint64)uint32.MaxValue;
			default:
			}
			mRecord.Add(number);
		}
	}

	void AddName(StringView name)
	{
		mRecord.Add((uint64)mStrings.Add(name));
		mRecord.Add((uint64)name.Length);
	}

	/// The number plus one, or 0 without a constant.
	void AddOptionalValue(Value value) => mRecord.Add((value != null) ? (uint64)mValues.GetValueId(mValues.Lower(value)) + 1 : 0);
	void AddFlag(bool flag) => mRecord.Add(flag ? 1 : 0);
	void AddLinkage(GlobalValue global) => mRecord.Add(BitcodeEncoding.cLinkages[(int)global.mLinkage]);

	void WriteModuleInfo()
	{
		if (!mModule.mTargetTriple.IsEmpty)
			WriteString(ModuleCode.cTriple, mModule.mTargetTriple);
		if (!mModule.mDataLayout.mText.IsEmpty)
			WriteString(ModuleCode.cDatalayout, mModule.mDataLayout.mText);
		if (!mModule.mInlineAsm.IsEmpty)
			WriteString(ModuleCode.cAsm, mModule.mInlineAsm);

		// Sections and garbage collectors are numbered from one.
		let sections = scope Dictionary<StringView, int>();
		let collectors = scope Dictionary<StringView, int>();
		void Number(Dictionary<StringView, int> numbers, uint32 code, String name)
		{
			if ((name != null) && !name.IsEmpty && numbers.TryAdd(name, numbers.Count + 1))
				WriteString(code, name);
		}
		int GetNumber(Dictionary<StringView, int> numbers, String name) => ((name != null) && !name.IsEmpty) ? numbers[name] : 0;

		uint64 maxAlign = 0;
		int maxType = 0;
		for (let global in mModule.mGlobals)
		{
			maxAlign = Math.Max(maxAlign, global.mAlign);
			maxType = Math.Max(maxType, mValues.GetTypeId(global.mValueType));
			Number(sections, ModuleCode.cSectionname, global.mSection);
		}
		for (let func in mModule.mFunctions)
		{
			Number(sections, ModuleCode.cSectionname, func.mSection);
			Number(collectors, ModuleCode.cGcname, func.mGC);
		}

		int globalAbbrev = 0;
		if (!mModule.mGlobals.IsEmpty)
		{
			static AbbrevOp UpTo(int max) => .Fixed((uint64)ValueEnumerator.Log2Ceil((uint64)max + 1));
			globalAbbrev = mStream.AddAbbrev(new .(.Literal(ModuleCode.cGlobalvar), .VBR(8), .VBR(8), UpTo(maxType), .VBR(6), .VBR(6), .Fixed(5),
				(maxAlign == 0) ? .Literal(0) : UpTo(BitcodeEncoding.Align(maxAlign)), sections.IsEmpty ? .Literal(0) : UpTo(sections.Count)));
		}

		let encoding = GetEncoding(mModule.mSourceFileName);
		let fileAbbrev = mStream.AddAbbrev(new .(.Literal(ModuleCode.cSourceFilename), .Array,
			(encoding == .Char6) ? .Char6 : .Fixed((encoding == .SevenBits) ? 7 : 8)));
		AddBytes(mModule.mSourceFileName);
		Emit(ModuleCode.cSourceFilename, fileAbbrev);

		for (let global in mModule.mGlobals)
		{
			AddName(global.Name);
			AddType(global.mValueType);
			mRecord.Add(((uint64)global.mType.AddressSpace << 2) | 2 | (global.mIsConstant ? 1 : 0));
			AddOptionalValue(global.Initializer);
			AddLinkage(global);
			mRecord.Add(BitcodeEncoding.Align(global.mAlign));
			mRecord.Add((uint64)GetNumber(sections, global.mSection));
			let sanitizer = (global.mNoSanitizeAddress ? 1 : 0) | (global.mNoSanitizeHWAddress ? 2 : 0) | (global.mSanitizeMemtag ? 4 : 0) |
				(global.mSanitizeAddressDynInit ? 8 : 0);
			let hasPartition = (global.mPartition != null) && !global.mPartition.IsEmpty;
			if ((global.mThreadLocal == .None) && (global.mVisibility == .Default) && (global.mUnnamedAddr == .None) && !global.mExternallyInitialized &&
				(global.mDLLStorage == .Default) && (global.mComdat == null) && (global.mAttributes == null) && !global.mDSOLocal && !hasPartition &&
				(sanitizer == 0) && (global.mCodeModel == null))
			{
				Emit(ModuleCode.cGlobalvar, globalAbbrev);
				continue;
			}
			mRecord.Add((uint64)global.mVisibility);
			mRecord.Add((uint64)global.mThreadLocal);
			mRecord.Add(BitcodeEncoding.UnnamedAddr(global.mUnnamedAddr));
			AddFlag(global.mExternallyInitialized);
			mRecord.Add((uint64)global.mDLLStorage);
			mRecord.Add((global.mComdat != null) ? (uint64)mValues.GetComdatId(global.mComdat) : 0);
			let attributes = scope AttributeList();
			attributes.mFn = global.mAttributes;
			mRecord.Add((uint64)mValues.GetAttributeListId(attributes));
			AddFlag(global.mDSOLocal);
			AddName(hasPartition ? global.mPartition : "");
			mRecord.Add((uint64)sanitizer);
			mRecord.Add((global.mCodeModel != null) ? (uint64)BitcodeEncoding.cCodeModels.IndexOf(global.mCodeModel) : 0);
			Emit(ModuleCode.cGlobalvar);
		}

		for (let func in mModule.mFunctions)
		{
			AddName(func.Name);
			AddType(func.mValueType);
			mRecord.Add(func.mCallingConv);
			AddFlag(func.IsDeclaration);
			AddLinkage(func);
			mRecord.Add((uint64)mValues.GetAttributeListId(func.mAttributes));
			mRecord.Add(BitcodeEncoding.Align(func.mAlign));
			mRecord.Add((uint64)GetNumber(sections, func.mSection));
			mRecord.Add((uint64)func.mVisibility);
			mRecord.Add((uint64)GetNumber(collectors, func.mGC));
			mRecord.Add(BitcodeEncoding.UnnamedAddr(func.mUnnamedAddr));
			AddOptionalValue(func.PrologueData);
			mRecord.Add((uint64)func.mDLLStorage);
			mRecord.Add((func.mComdat != null) ? (uint64)mValues.GetComdatId(func.mComdat) : 0);
			AddOptionalValue(func.PrefixData);
			AddOptionalValue(func.Personality);
			AddFlag(func.mDSOLocal);
			mRecord.Add((uint64)func.mType.AddressSpace);
			AddName((func.mPartition != null) ? func.mPartition : "");
			Emit(ModuleCode.cFunction);
		}

		for (let globals in List<GlobalIndirect>[?](mModule.mAliases, mModule.mIFuncs))
		{
			for (let global in globals)
			{
				AddName(global.Name);
				AddType(global.mValueType);
				mRecord.Add((uint64)global.mType.AddressSpace);
				mRecord.Add((uint64)mValues.GetValueId(global.Target));
				AddLinkage(global);
				mRecord.Add((uint64)global.mVisibility);
				if (!global.mIsIFunc)
				{
					mRecord.Add((uint64)global.mDLLStorage);
					mRecord.Add((uint64)global.mThreadLocal);
					mRecord.Add(BitcodeEncoding.UnnamedAddr(global.mUnnamedAddr));
				}
				AddFlag(global.mDSOLocal);
				AddName((global.mPartition != null) ? global.mPartition : "");
				Emit(global.mIsIFunc ? ModuleCode.cIfunc : ModuleCode.cAlias);
			}
		}

		// The offset of the function table is filled in once the table is written.
		mRecord.Add(0);
		Emit(ModuleCode.cVstoffset, mStream.AddAbbrev(new .(.Literal(ModuleCode.cVstoffset), .Fixed(32))));
		mSymtabOffsetPosition = mStream.Position - 32;
	}

	/// Names of bundle tags and synchronization scopes, in the order of their numbers.
	List<StringView> mBundleTags = new .() ~ delete _;
	List<StringView> mSyncScopes = new .() ~ delete _;

	void WriteTagNames()
	{
		mBundleTags.AddRange(BitcodeEncoding.cBundleTags);
		mSyncScopes.AddRange(BitcodeEncoding.cSyncScopes);
		for (let func in mModule.mFunctions)
		{
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					if (let call = inst as CallBase)
					{
						if (call.mBundles == null)
							continue;
						for (let bundle in call.mBundles)
						{
							if (!mBundleTags.Contains(bundle.mTag))
								mBundleTags.Add(bundle.mTag);
						}
					}
					else if (let memory = inst as MemoryInst)
					{
						if ((memory.mSyncScope != null) && !mSyncScopes.Contains(memory.mSyncScope))
							mSyncScopes.Add(memory.mSyncScope);
					}
				}
			}
		}
		mStream.EnterBlock(BlockId.cOperandBundleTags, 3);
		for (let tag in mBundleTags)
		{
			AddChars(tag);
			Emit(1);
		}
		mStream.ExitBlock();
		mStream.EnterBlock(BlockId.cSyncScopeNames, 2);
		for (let name in mSyncScopes)
		{
			AddChars(name);
			Emit(1);
		}
		mStream.ExitBlock();
	}

	/// Tells readers where to find the functions.
	void WriteFunctionOffsets()
	{
		mStream.Backpatch(mSymtabOffsetPosition, WordOffset(mStream.Position));
		mStream.EnterBlock(BlockId.cValueSymtab, 4);
		let abbrev = mStream.AddAbbrev(new .(.Literal(SymtabCode.cFnentry), .VBR(8), .VBR(8)));
		for (let func in mModule.mFunctions)
		{
			if (func.IsDeclaration)
				continue;
			mRecord.Add((uint64)mValues.GetValueId(func));
			mRecord.Add(WordOffset(mFunctionPositions[func]));
			Emit(SymtabCode.cFnentry, abbrev);
		}
		mStream.ExitBlock();
	}

	/// The orders for one function, or for the module when func is null.
	void WriteUseLists(IRFunction func)
	{
		let orders = mValues.mUseListOrders;
		if (orders.IsEmpty || (orders.Back.mFunc != func))
			return;
		mStream.EnterBlock(BlockId.cUselist, 3);
		while (!orders.IsEmpty && (orders.Back.mFunc == func))
		{
			let order = orders.PopBack();
			for (let index in order.mShuffle)
				mRecord.Add(index);
			mRecord.Add((uint64)mValues.GetValueId(order.mValue));
			Emit((order.mValue is BasicBlock) ? UseListCode.cBb : UseListCode.cDefault);
			delete order.mShuffle;
		}
		mStream.ExitBlock();
	}
}
