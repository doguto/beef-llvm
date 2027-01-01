// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Bitcode/Reader/BitcodeReader.cpp: the file, types, attributes and the module block. Constants, functions
// and metadata are in the other reader files.
//
// Files of this version and those older ones that differ only in ways noted below are read. The rest, mostly files from before
// opaque pointers, is refused by name.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Bitstream;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Bitcode;

/// Reads a module from bitcode. Errors are kept in the stream, whose reads all fail from then on.
class BitcodeReader
{
	BitstreamReader mStream;
	Module mModule;
	Context mContext;
	Span<uint8> mStrtab;
	List<uint64> mRecord = new .() ~ delete _;
	/// The next element of mRecord for the Take functions.
	int mNext;

	List<IRType> mTypes = new .() ~ delete _;
	Dictionary<uint64, (uint32 mIndex, AttributeSet mSet)> mGroups = new .() ~ delete _;
	/// Numbered from one in records; zero stands for no attributes.
	List<AttributeList> mAttributeLists = new .() ~ DeleteContainerAndItems!(_);
	List<Comdat> mComdats = new .() ~ delete _;
	List<String> mSections = new .() ~ DeleteContainerAndItems!(_);
	List<String> mCollectors = new .() ~ DeleteContainerAndItems!(_);
	List<String> mBundleTags = new .() ~ DeleteContainerAndItems!(_);
	List<String> mSyncScopes = new .() ~ DeleteContainerAndItems!(_);

	/// By number: globals, constants, and in a function its arguments, constants and instructions.
	List<Value> mValues = new .() ~ delete _;

	enum GlobalPart
	{
		Initializer,
		Prologue,
		Prefix,
		Personality,
		Target
	}

	/// Constants that belong to globals but are numbered after them.
	struct PendingPart
	{
		public GlobalValue mGlobal;
		public GlobalPart mPart;
		public uint64 mId;
	}
	List<PendingPart> mPendingParts = new .() ~ delete _;

	/// Functions with a body in the order of the bodies, and where those are.
	List<IRFunction> mDefined = new .() ~ delete _;
	List<int> mBodies = new .() ~ delete _;

	/// Takes the place of the data layout in the file, if not empty.
	TargetLayout mTargetLayout;

	this(Context context, Module module, Span<uint8> data)
	{
		mContext = context;
		mModule = module;
		mStream = new .(data);
	}

	public ~this()
	{
		delete mStream;
	}

	/// Whether a file is bitcode, possibly behind a wrapper header.
	public static bool IsBitcode(Span<uint8> data)
	{
		return (data.Length >= 4) && ((GetWord(data, 0) == cMagic) || (GetWord(data, 0) == BitCodes.cWrapperMagic));
	}

	const uint32 cMagic = 0xDEC04342;
	const uint32 cX86Interrupt = 83;

	static uint32 GetWord(Span<uint8> data, int offset) =>
		(uint32)data[offset] | ((uint32)data[offset + 1] << 8) | ((uint32)data[offset + 2] << 16) | ((uint32)data[offset + 3] << 24);

	/// Reads a file into a new module of context. On failure the error reads "name: message". On success it holds warnings, if any.
	/// A data layout takes the place of the one in the file.
	public static Result<Module> Parse(Context context, Span<uint8> data, StringView name, String error, TargetLayout targetLayout = null)
	{
		var data;
		Result<Module> Fail(StringView message)
		{
			error.AppendF($"{name}: {message}");
			return .Err;
		}
		if ((data.Length >= BitCodes.cWrapperSize) && (GetWord(data, 0) == BitCodes.cWrapperMagic))
		{
			let offset = (uint64)GetWord(data, 8);
			let size = (uint64)GetWord(data, 12);
			if (offset + size > (uint64)data.Length)
				return Fail("Invalid bitcode wrapper header");
			data = data.Slice((int)offset, (int)size);
		}
		if ((data.Length < 4) || ((data.Length & 3) != 0) || (GetWord(data, 0) != cMagic))
			return Fail("Invalid bitcode signature");

		let module = new Module(context, name);
		let reader = scope BitcodeReader(context, module, data);
		reader.mTargetLayout = targetLayout;
		reader.ReadFile();
		if (!reader.mStream.Failed)
		{
			let upgrade = scope AutoUpgrade(module);
			reader.Finish(upgrade);
			if (upgrade.mError.IsEmpty)
			{
				error.Set(upgrade.mWarning);
				return module;
			}
			reader.Fail(upgrade.mError);
		}
		reader.Abandon();
		return Fail(reader.mStream.mError);
	}

	bool Failed => mStream.Failed;
	void Fail(StringView message) => mStream.Fail(message);
	void Unsupported(StringView what) => mStream.Fail(scope $"{what} not supported yet");

	// Records

	/// Goes to the next record of a block and reads it into mRecord. False at the block's end and after an error.
	bool NextRecord(out uint32 code, bool skipBlocks = true)
	{
		code = 0;
		mRecord.Clear();
		mNext = 0;
		if (mStream.Advance(skipBlocks) case .Record(let abbrev))
		{
			code = mStream.ReadRecord(abbrev, mRecord);
			return !Failed;
		}
		return false;
	}

	bool HasMore => mNext < mRecord.Count;

	uint64 Take()
	{
		if (mNext < mRecord.Count)
			return mRecord[mNext++];
		Fail("Invalid record");
		return 0;
	}

	/// Missing elements at the end of a record are zero.
	uint64 TakeOptional() => HasMore ? mRecord[mNext++] : 0;

	/// The rest of the record as characters.
	void TakeText(String strBuffer)
	{
		while (HasMore)
			strBuffer.Append((char8)mRecord[mNext++]);
	}

	/// The number of an element with a sign in bit 0.
	static uint64 DecodeSigned(uint64 value) => ((value & 1) == 0) ? value >> 1 : (value == 1) ? (uint64)1 << 63 : 0 &- (value >> 1);

	/// Null after an error.
	IRType GetType(uint64 id)
	{
		// Only files with typed pointers refer to types that come later.
		if (id < (uint64)mTypes.Count)
			return mTypes[(int)id];
		Fail("Invalid type");
		return null;
	}

	IRType TakeType() => GetType(Take());

	/// The integer of width bits in count elements.
	APInt TakeWide(uint64 count, int width)
	{
		if (count > (uint64)(mRecord.Count - mNext))
		{
			Fail("Invalid record");
			return .Zero(width);
		}
		let words = scope List<uint64>();
		for (uint64 i < count)
			words.Add(DecodeSigned(Take()));
		return .(width, words);
	}

	StringView TakeName()
	{
		let offset = Take();
		let size = Take();
		if ((offset > (uint64)mStrtab.Length) || (size > (uint64)mStrtab.Length - offset))
		{
			Fail("Invalid record");
			return "";
		}
		return .((char8*)mStrtab.Ptr + (int)offset, (int)size);
	}

	// The file

	void ReadFile()
	{
		mStream.Read(32);
		int modulePosition = -1;
		// Padding may follow the last block.
		while (!Failed && (mStream.Position + 64 <= mStream.BitCount))
		{
			if (!(mStream.Advance() case .SubBlock(let id)))
			{
				Fail("Malformed block");
				return;
			}
			switch (id)
			{
			case BlockId.cIdentification: ReadIdentification();
			case BlockId.cModule:
				if (modulePosition >= 0)
				{
					Unsupported("more than one module in a file is");
					return;
				}
				modulePosition = mStream.Position;
				mStream.SkipBlock();
			case BlockId.cStrtab: ReadStrtab();
			default: mStream.SkipBlock();
			}
		}
		if (Failed)
			return;
		if (modulePosition < 0)
		{
			Fail("Expected a module");
			return;
		}
		mStream.JumpTo(modulePosition);
		ReadModule();
		if (!Failed && (mBodies.Count != mDefined.Count))
			Fail((mBodies.Count < mDefined.Count) ? "Could not find function in stream" : "Insufficient function protos");
		for (let position in mBodies)
		{
			if (Failed)
				return;
			mStream.JumpTo(position);
			ReadFunction(mDefined[@position.Index]);
		}
		CheckBlockAddresses();
	}

	void ReadIdentification()
	{
		mStream.EnterBlock(BlockId.cIdentification);
		while (NextRecord(let code))
		{
			if ((code == IdentificationCode.cEpoch) && (Take() != BitcodeEncoding.cEpoch))
				Fail("Incompatible epoch: Bitcode of another format version");
		}
	}

	void ReadStrtab()
	{
		mStream.EnterBlock(BlockId.cStrtab);
		while (true)
		{
			mRecord.Clear();
			Span<uint8> blob = default;
			if (!(mStream.Advance(true) case .Record(let abbrev)))
				return;
			if (mStream.ReadRecord(abbrev, mRecord, &blob) == 1)
				mStrtab = blob;
		}
	}

	// The module

	void ReadModule()
	{
		mStream.EnterBlock(BlockId.cModule);
		let layout = scope String();
		bool hasLayout = false;
		/// Later records depend on the layout, which the triple may complete.
		void ResolveLayout()
		{
			if (hasLayout)
				return;
			hasLayout = true;
			if (mTargetLayout == null)
				AutoUpgrade.UpgradeDataLayout(mModule.mTargetTriple, layout);
			else
				mTargetLayout(mModule.mTargetTriple, layout..Clear());
			let error = scope String();
			if (mModule.mDataLayout.Parse(layout, error) case .Err)
				Fail(error);
		}

		while (true)
		{
			mRecord.Clear();
			mNext = 0;
			switch (mStream.Advance())
			{
			case .Error: return;
			case .EndBlock:
				ResolveLayout();
				// There is no block of constants when these are all globals.
				ResolveParts();
				return;
			case .SubBlock(let id):
				switch (id)
				{
				case BitCodes.cBlockInfoBlock: mStream.ReadBlockInfo();
				case BlockId.cParamattr: ReadAttributes();
				case BlockId.cParamattrGroup: ReadAttributeGroups();
				case BlockId.cType: ReadTypes();
				case BlockId.cConstants:
					ReadConstants();
					ResolveParts();
				case BlockId.cMetadata: ReadMetadata();
				case BlockId.cMetadataKind: ReadMetadataKinds();
				case BlockId.cFunction:
					// Bodies refer to everything in the module, so they wait.
					mBodies.Add(mStream.Position);
					mStream.SkipBlock();
				case BlockId.cUselist: ReadUseLists();
				case BlockId.cOperandBundleTags: ReadNames(id, mBundleTags);
				case BlockId.cSyncScopeNames: ReadNames(id, mSyncScopes);
				case BlockId.cGlobalvalSummary, BlockId.cFullLtoGlobalvalSummary: Unsupported("module summary index is");
				// Names are in the string table, and the bodies are found without their offsets.
				default: mStream.SkipBlock();
				}
			case .Record(let abbrev):
				let code = mStream.ReadRecord(abbrev, mRecord);
				if (Failed)
					return;
				switch (code)
				{
				case ModuleCode.cVersion:
					let version = Take();
					if (version < 2)
						Unsupported(scope $"bitcode version {version} is");
					else if (version > 2)
						Fail("Invalid value");
				case ModuleCode.cTriple:
					mModule.mTargetTriple.Clear();
					TakeText(mModule.mTargetTriple);
				case ModuleCode.cDatalayout:
					if (hasLayout)
						Fail("datalayout too late in module");
					layout.Clear();
					TakeText(layout);
				case ModuleCode.cAsm:
					mModule.mInlineAsm.Clear();
					TakeText(mModule.mInlineAsm);
					if (!mModule.mInlineAsm.IsEmpty && !mModule.mInlineAsm.EndsWith('\n'))
						mModule.mInlineAsm.Append('\n');
				case ModuleCode.cSectionname: mSections.Add(TakeText(.. new .()));
				case ModuleCode.cGcname: mCollectors.Add(TakeText(.. new .()));
				case ModuleCode.cComdat: ReadComdat();
				case ModuleCode.cSourceFilename:
					mModule.mSourceFileName.Clear();
					TakeText(mModule.mSourceFileName);
				case ModuleCode.cGlobalvar: ReadGlobalVariable();
				case ModuleCode.cFunction:
					ResolveLayout();
					ReadFunctionHeader();
				case ModuleCode.cAlias, ModuleCode.cIfunc: ReadIndirect(code == ModuleCode.cIfunc);
				case ModuleCode.cAliasOld: Unsupported("old form of an alias is");
				default:
				}
			}
		}
	}

	/// Tags or scopes: one name per record, numbered in order.
	void ReadNames(uint32 id, List<String> names)
	{
		if (!names.IsEmpty)
			Fail("Invalid multiple blocks");
		mStream.EnterBlock(id);
		while (NextRecord(?))
			names.Add(TakeText(.. new .()));
	}

	void ReadComdat()
	{
		let name = TakeName();
		let kind = Take();
		if (Failed)
			return;
		let comdat = mModule.GetOrAddComdat(name);
		comdat.mSelection.Set(BitcodeEncoding.cComdatKinds[((kind > 0) && (kind < (uint64)BitcodeEncoding.cComdatKinds.Count)) ? (int)kind : 1]);
		mComdats.Add(comdat);
	}

	/// 0 for the null pointer of the numbers in LLVMBitCodes.h.
	uint64 DecodeAlign(uint64 exponent)
	{
		if (exponent <= 33)
			return (exponent == 0) ? 0 : (uint64)1 << (int)(exponent - 1);
		Fail("Invalid alignment value");
		return 0;
	}

	Linkage DecodeLinkage(uint64 value)
	{
		switch (value)
		{
		case 1, 4, 10, 11: Unsupported("old linkage with an implicit comdat is");
		// Two numbers that have fallen out of use for private.
		case 13, 14: return .Private;
		case 0, 5, 6, 15: return .External;
		default:
			let index = BitcodeEncoding.IndexOf(BitcodeEncoding.cLinkages, value);
			if (index >= 0)
				return (.)index;
		}
		return .External;
	}

	static UnnamedAddr DecodeUnnamedAddr(uint64 value) => (value == 1) ? .Global : (value == 2) ? .Local : .None;
	static ThreadLocalMode DecodeThreadLocal(uint64 value) => (value <= 4) ? (.)value : .GeneralDynamic;

	void SetVisibility(GlobalValue global, uint64 visibility)
	{
		if (!global.mLinkage.IsLocal && (visibility <= 2))
			global.mVisibility = (.)visibility;
	}

	void SetDLLStorage(GlobalValue global, uint64 storage)
	{
		if (!global.mLinkage.IsLocal && (storage <= 2))
			global.mDLLStorage = (.)storage;
	}

	/// The name with a number from one on; null for zero.
	String GetNumbered(List<String> names, uint64 number)
	{
		if (number == 0)
			return null;
		if (number <= (uint64)names.Count)
			return new .(names[(int)number - 1]);
		Fail("Invalid ID");
		return null;
	}

	void SetComdat(GlobalObject global, uint64 number)
	{
		if (number > (uint64)mComdats.Count)
			Fail("Invalid global variable comdat ID");
		else if (number > 0)
			global.mComdat = mComdats[(int)number - 1];
	}

	/// Null for no attributes, and after an error.
	AttributeList GetAttributes(uint64 number)
	{
		if ((number > 0) && (number <= (uint64)mAttributeLists.Count))
			return mAttributeLists[(int)number - 1];
		// Upstream takes numbers that are too large for no attributes as well.
		return null;
	}

	int TakeAddressSpace() => CheckAddressSpace(Take());

	int CheckAddressSpace(uint64 space)
	{
		if (space <= 0xFFFFFF)
			return (int)space;
		Fail("Invalid address space");
		return 0;
	}

	void AddPart(GlobalValue global, GlobalPart part, uint64 numberPlusOne)
	{
		if (numberPlusOne != 0)
			mPendingParts.Add(.() { mGlobal = global, mPart = part, mId = numberPlusOne - 1 });
	}

	/// The partition and whether the definition is in this linkage unit, which close the records of all globals.
	void TakePartition(GlobalValue global)
	{
		if (!HasMore)
			return;
		let name = TakeName();
		if (!name.IsEmpty)
			global.mPartition = new .(name);
	}

	void ReadGlobalVariable()
	{
		let name = TakeName();
		let type = TakeType();
		let flags = Take();
		let initializer = Take();
		let linkage = DecodeLinkage(Take());
		let align = DecodeAlign(Take());
		let section = Take();
		if (Failed)
			return;
		if ((flags & 2) == 0)
		{
			Unsupported("global variable with a typed pointer is");
			return;
		}
		if (type.IsVoid || type.IsLabel || type.IsMetadata || type.IsToken || type.IsFunction)
		{
			Fail("Invalid type for a global variable");
			return;
		}
		let global = mModule.AddGlobal(name, type, (flags & 1) != 0, linkage, null, CheckAddressSpace(flags >> 2));
		mValues.Add(global);
		global.mAlign = align;
		global.mSection = GetNumbered(mSections, section);
		AddPart(global, .Initializer, initializer);
		SetVisibility(global, TakeOptional());
		global.mThreadLocal = DecodeThreadLocal(TakeOptional());
		global.mUnnamedAddr = DecodeUnnamedAddr(TakeOptional());
		global.mExternallyInitialized = TakeOptional() != 0;
		SetDLLStorage(global, TakeOptional());
		SetComdat(global, TakeOptional());
		global.mAttributes = GetAttributes(TakeOptional())?.mFn;
		global.mDSOLocal = (TakeOptional() != 0) || global.ImpliesDSOLocal;
		TakePartition(global);
		let sanitizer = TakeOptional();
		global.mNoSanitizeAddress = (sanitizer & 1) != 0;
		global.mNoSanitizeHWAddress = (sanitizer & 2) != 0;
		global.mSanitizeMemtag = (sanitizer & 4) != 0;
		global.mSanitizeAddressDynInit = (sanitizer & 8) != 0;
		let model = TakeOptional();
		if (model >= (uint64)BitcodeEncoding.cCodeModels.Count)
			Fail("Invalid global variable code model");
		else if (model > 0)
			global.mCodeModel = new .(BitcodeEncoding.cCodeModels[(int)model]);
	}

	void ReadFunctionHeader()
	{
		let name = TakeName();
		let type = TakeType();
		let convention = Take();
		let isDeclaration = Take() != 0;
		let linkage = DecodeLinkage(Take());
		let attributes = GetAttributes(Take());
		let align = DecodeAlign(Take());
		let section = Take();
		let visibility = Take();
		if (Failed)
			return;
		if (!type.IsFunction)
		{
			Fail("Invalid type for value");
			return;
		}
		if (convention > 1023)
		{
			Fail("Invalid calling convention ID");
			return;
		}
		let collector = TakeOptional();
		let unnamedAddr = TakeOptional();
		let prologue = TakeOptional();
		let storage = TakeOptional();
		let comdat = TakeOptional();
		let prefix = TakeOptional();
		let personality = TakeOptional();
		let isLocal = TakeOptional() != 0;
		let space = HasMore ? TakeAddressSpace() : -1;
		let func = mModule.AddFunction(name, type, linkage, space);
		mValues.Add(func);
		func.mCallingConv = (uint32)convention;
		if (attributes != null)
			func.mAttributes.CopyFrom(attributes);
		// Once the type of the pointer said the same.
		if ((convention == cX86Interrupt) && (type.NumParams > 0) && !func.mAttributes.HasParam(0, .ByVal))
			Fail("Missing param element type for x86_intrcc upgrade");
		func.mAlign = align;
		func.mSection = GetNumbered(mSections, section);
		func.mGC = GetNumbered(mCollectors, collector);
		func.mUnnamedAddr = DecodeUnnamedAddr(unnamedAddr);
		SetVisibility(func, visibility);
		SetDLLStorage(func, storage);
		SetComdat(func, comdat);
		func.mDSOLocal = isLocal || func.ImpliesDSOLocal;
		AddPart(func, .Prologue, prologue);
		AddPart(func, .Prefix, prefix);
		AddPart(func, .Personality, personality);
		TakePartition(func);
		if (!isDeclaration)
			mDefined.Add(func);
	}

	void ReadIndirect(bool isIFunc)
	{
		let name = TakeName();
		let type = TakeType();
		let space = TakeAddressSpace();
		let target = Take();
		let linkage = DecodeLinkage(Take());
		if (Failed)
			return;
		if (type.IsVoid || type.IsLabel || type.IsMetadata || type.IsToken)
		{
			Fail("Invalid type for value");
			return;
		}
		// The target may be numbered later, so a null pointer takes its place.
		let global = mModule.AddIndirect(name, isIFunc, type, linkage, mContext.GetNull(mContext.GetPointer(space)));
		mValues.Add(global);
		mPendingParts.Add(.() { mGlobal = global, mPart = .Target, mId = target });
		SetVisibility(global, TakeOptional());
		if (!isIFunc)
		{
			SetDLLStorage(global, TakeOptional());
			global.mThreadLocal = DecodeThreadLocal(TakeOptional());
			global.mUnnamedAddr = DecodeUnnamedAddr(TakeOptional());
		}
		global.mDSOLocal = (TakeOptional() != 0) || global.ImpliesDSOLocal;
		TakePartition(global);
	}

	/// Called once the module's constants are known.
	void ResolveParts()
	{
		for (let pending in mPendingParts)
		{
			if (Failed)
				return;
			let constant = (pending.mId < (uint64)mValues.Count) ? mValues[(int)pending.mId] as Constant : null;
			if (constant == null)
			{
				Fail("Expected a constant");
				return;
			}
			let func = pending.mGlobal as IRFunction;
			switch (pending.mPart)
			{
			case .Initializer:
				let global = (GlobalVariable)pending.mGlobal;
				if (constant.mType != global.mValueType)
					Fail("Global variable initializer has a wrong type");
				else
					global.Initializer = constant;
			case .Prologue: func.PrologueData = constant;
			case .Prefix: func.PrefixData = constant;
			case .Personality: func.Personality = constant;
			case .Target:
				if (constant.mType != pending.mGlobal.mType)
					Fail("Alias and aliasee types don't match");
				else
					pending.mGlobal.SetOperand(0, constant);
			}
		}
		mPendingParts.Clear();
	}

	// Types

	void ReadTypes()
	{
		mStream.EnterBlock(BlockId.cType);
		if (!mTypes.IsEmpty)
			Fail("Invalid multiple blocks");
		uint64 count = 0;
		let name = scope String();
		while (NextRecord(let code))
		{
			IRType type = null;
			switch (code)
			{
			case TypeRecordCode.cNumentry:
				count = Take();
				continue;
			case TypeRecordCode.cStructName:
				name.Clear();
				TakeText(name);
				continue;
			case TypeRecordCode.cVoid: type = mContext.VoidType;
			case TypeRecordCode.cHalf: type = mContext.GetSimple(.Half);
			case TypeRecordCode.cBfloat: type = mContext.GetSimple(.BFloat);
			case TypeRecordCode.cFloat: type = mContext.GetSimple(.Float);
			case TypeRecordCode.cDouble: type = mContext.GetSimple(.Double);
			case TypeRecordCode.cX86Fp80: type = mContext.GetSimple(.X86FP80);
			case TypeRecordCode.cFp128: type = mContext.GetSimple(.FP128);
			case TypeRecordCode.cPpcFp128: type = mContext.GetSimple(.PPCFP128);
			case TypeRecordCode.cLabel: type = mContext.LabelType;
			case TypeRecordCode.cMetadata: type = mContext.MetadataType;
			case TypeRecordCode.cX86Amx: type = mContext.GetSimple(.X86AMX);
			case TypeRecordCode.cToken: type = mContext.TokenType;
			// The MMX type has become a vector.
			case TypeRecordCode.cX86Mmx: type = mContext.GetVector(mContext.Int64Type, 1);
			case TypeRecordCode.cInteger:
				let width = Take();
				if ((width < 1) || (width > Context.cMaxIntWidth))
					Fail("Bitwidth for integer type out of range");
				else
					type = mContext.GetInt((int)width);
			case TypeRecordCode.cOpaquePointer: type = mContext.GetPointer(TakeAddressSpace());
			case TypeRecordCode.cFunction:
				let isVarArg = Take() != 0;
				let parts = scope List<IRType>();
				let result = TakeType();
				if ((result != null) && (result.IsFunction || result.IsLabel || result.IsMetadata))
					Fail("Invalid function type");
				TakeTypes(parts, scope (part) => part.IsFirstClass);
				if (!Failed)
					type = mContext.GetFunction(result, parts, isVarArg);
			case TypeRecordCode.cStructAnon, TypeRecordCode.cStructNamed:
				let isPacked = Take() != 0;
				let parts = scope List<IRType>();
				TakeTypes(parts, scope (part) => !part.IsVoid && !part.IsLabel && !part.IsMetadata && !part.IsFunction && !part.IsToken);
				if (Failed)
					break;
				if (code == TypeRecordCode.cStructAnon)
					type = mContext.GetStruct(parts, isPacked);
				else
				{
					type = mContext.CreateStruct(name);
					type.SetBody(parts, isPacked);
					name.Clear();
				}
			case TypeRecordCode.cOpaque:
				type = mContext.CreateStruct(name);
				name.Clear();
			case TypeRecordCode.cTargetType:
				let typeCount = Take();
				if (typeCount > (uint64)mRecord.Count - 1)
				{
					Fail("Invalid target extension type record");
					break;
				}
				let parts = scope List<IRType>();
				for (uint64 i < typeCount)
					parts.Add(TakeType());
				let numbers = scope List<uint32>();
				while (HasMore)
					numbers.Add((uint32)Take());
				if (!Failed)
					type = mContext.GetTargetExt(name, parts, numbers);
				name.Clear();
			case TypeRecordCode.cArray:
				let elements = Take();
				let element = TakeType();
				if (Failed)
					break;
				if (element.IsVoid || element.IsLabel || element.IsMetadata || element.IsFunction || element.IsToken || (element.mKind == .X86AMX))
					Fail("Invalid type");
				else
					type = mContext.GetArray(element, elements);
			case TypeRecordCode.cVector:
				let elements = Take();
				let element = TakeType();
				if (Failed)
					break;
				if ((elements == 0) || (elements > uint32.MaxValue))
					Fail("Invalid vector length");
				else if (!element.IsInteger && !element.IsFloatingPoint && !element.IsPointer && !element.CanBeVectorElement)
					Fail("Invalid type");
				else
					type = mContext.GetVector(element, elements, TakeOptional() != 0);
			case TypeRecordCode.cPointer, TypeRecordCode.cFunctionOld: Unsupported("typed pointer is");
			default: Fail("Invalid value");
			}
			if (!Failed)
				mTypes.Add(type);
		}
		if (!Failed && ((uint64)mTypes.Count != count))
			Fail("Malformed block");
	}

	/// The rest of the record.
	void TakeTypes(List<IRType> types, delegate bool(IRType type) isValid)
	{
		while (HasMore && !Failed)
		{
			let type = TakeType();
			if ((type != null) && !isValid(type))
				Fail("Invalid type");
			types.Add(type);
		}
	}

	// Attributes

	void ReadAttributeGroups()
	{
		mStream.EnterBlock(BlockId.cParamattrGroup);
		if (!mGroups.IsEmpty)
			Fail("Invalid multiple blocks");
		while (NextRecord(let code))
		{
			if (code != AttributeCode.cGrpCodeEntry)
				continue;
			let id = Take();
			let index = Take();
			let builder = scope AttrBuilder();
			while (HasMore && !Failed)
				ReadAttribute(builder, index == uint32.MaxValue);
			if (Failed)
				return;
			UpgradeAttributes(builder);
			mGroups[id] = ((uint32)index, builder.Build(mContext));
		}
	}

	/// Null for a number of an unknown kind.
	static AttrKind? FindAttributeKind(uint64 code)
	{
		let index = BitcodeEncoding.IndexOf(AttributeKindCode.cCodes, code);
		return (index < 0) ? null : (AttrKind)index;
	}

	/// Function attributes that memory(...) has replaced: the accesses, and the locations they concern.
	static uint64? GetOldMemoryEffects(uint64 code)
	{
		static uint64 At(int location) => (uint64)3 << (location * 2);
		switch (code)
		{
		case 20: return 0;
		case 21: return IRAttribute.UniformMemory(1);
		case 52: return IRAttribute.UniformMemory(2);
		case 45: return At(0);
		case 49: return At(1);
		case 50: return At(0) | At(1);
		default: return null;
		}
	}

	void ReadAttribute(AttrBuilder builder, bool isFunction)
	{
		let form = Take();
		if ((form == 3) || (form == 4))
		{
			void TakeString(String strBuffer)
			{
				while (!Failed)
				{
					let c = (char8)Take();
					if (c == '\0')
						return;
					strBuffer.Append(c);
				}
			}
			let key = TakeString(.. scope .());
			let value = scope String();
			if (form == 4)
				TakeString(value);
			builder.Add(new IRAttribute(key, value));
			return;
		}
		let code = Take();
		if ((form == 0) && isFunction)
		{
			if (let effects = GetOldMemoryEffects(code))
			{
				// Several of these narrow each other down.
				let previous = builder.Get(.Memory);
				builder.Add(new IRAttribute(.Memory, (previous != null) ? effects & previous.mInt : effects));
				return;
			}
		}
		if ((form == 0) && (code == 11))
		{
			// nocapture
			builder.Add(new IRAttribute(.Captures, 0));
			return;
		}
		let found = FindAttributeKind(code);
		if (Failed)
			return;
		if (!found.HasValue)
		{
			Fail(scope $"Unknown attribute kind ({code})");
			return;
		}
		let kind = found.Value;
		switch (form)
		{
		case 0:
			if (kind.IsFlag)
				builder.Add(new IRAttribute(kind));
			else if (kind == .UWTable)
				builder.Add(new IRAttribute(kind, 2));
			else if (kind.IsTypeAttr)
				Unsupported(scope $"{kind.Name} without a type is");
			else
				Fail("Not an enum attribute");
		case 1:
			if (kind.IsFlag || kind.IsTypeAttr || (kind == .Range) || (kind == .Initializes))
				Fail("Not an int attribute");
			else
				ReadIntAttribute(builder, kind);
		case 5, 6:
			if (!kind.IsTypeAttr)
				Fail("Not a type attribute");
			else if ((form == 5) && (kind != .Preallocated) && (kind != .InAlloca))
				Unsupported(scope $"{kind.Name} without a type is");
			else
				builder.Add(new IRAttribute(kind, 0, (form == 6) ? TakeType() : null));
		case 7:
			if (kind != .Range)
			{
				Fail("Not a ConstantRange attribute");
				return;
			}
			let attr = new IRAttribute(kind);
			attr.mBounds = new .();
			builder.Add(attr);
			TakeRange(TakeWidth(), attr.mBounds);
		case 8:
			if (kind != .Initializes)
			{
				Fail("Not a constant range list attribute");
				return;
			}
			let attr = new IRAttribute(kind);
			attr.mBounds = new .();
			builder.Add(attr);
			let count = Take();
			let width = TakeWidth();
			for (uint64 i = 0; (i < count) && !Failed; i++)
				TakeRange(width, attr.mBounds);
			if (attr.mBounds.IsEmpty)
				Fail("Invalid (empty) range list");
			for (int i = 0; (i < attr.mBounds.Count) && !Failed; i++)
			{
				if ((i > 0) && !attr.mBounds[i - 1].SLt(attr.mBounds[i]))
					Fail("Invalid (unordered or overlapping) range list");
			}
		default: Fail("Invalid attribute group entry");
		}
	}

	int TakeWidth()
	{
		let width = Take();
		if ((width >= 1) && (width <= Context.cMaxIntWidth))
			return (int)width;
		Fail("Invalid bit width");
		return 1;
	}

	void TakeRange(int width, List<APInt> bounds)
	{
		if (width > 64)
		{
			let counts = Take();
			bounds.Add(TakeWide((uint32)counts, width));
			bounds.Add(TakeWide(counts >> 32, width));
			return;
		}
		bounds.Add(.(width, DecodeSigned(Take()), true));
		bounds.Add(.(width, DecodeSigned(Take()), true));
	}

	void ReadIntAttribute(AttrBuilder builder, AttrKind kind)
	{
		var number = Take();
		switch (kind)
		{
		case .Alignment, .StackAlignment:
			if (number == 0)
				return;
			if (!MathExtras.IsPowerOf2(number) || (number > ((uint64)1 << 32)))
				Fail("Invalid alignment value");
		case .Dereferenceable, .DereferenceableOrNull:
			if (number == 0)
				return;
		case .VScaleRange:
			if (number == 0)
				return;
			if ((uint32)number == 0)
				number |= IRAttribute.cAbsent;
		case .Memory:
			if ((number >> 56) == 0)
			{
				// Three locations, of which the last covers all that have been told apart since.
				let other = (number >> 4) & 3;
				number = (IRAttribute.UniformMemory(other) & ~(uint64)15) | (number & 15);
			}
			number &= IRAttribute.UniformMemory(3);
		case .Captures: number = ((number & 15) << 4) | ((number >> 4) & 15);
		case .NoFPClass:
			number &= 0x3FF;
			if (number == 0)
				return;
		case .UWTable:
			if (number == 0)
				return;
			if (number > 2)
				Fail("Invalid unwind table kind");
		default:
		}
		builder.Add(new IRAttribute(kind, number));
	}

	static void UpgradeAttributes(AttrBuilder builder)
	{
		StringView framePointer = "";
		let elimination = builder.Get("no-frame-pointer-elim");
		if (elimination != null)
		{
			framePointer = (elimination.mString == "true") ? "all" : "none";
			builder.Remove("no-frame-pointer-elim");
		}
		if (builder.Get("no-frame-pointer-elim-non-leaf") != null)
		{
			if (framePointer != "all")
				framePointer = "non-leaf";
			builder.Remove("no-frame-pointer-elim-non-leaf");
		}
		if (!framePointer.IsEmpty)
			builder.Add(new IRAttribute("frame-pointer", framePointer));
		let nullIsValid = builder.Get("null-pointer-is-valid");
		if (nullIsValid != null)
		{
			let isSet = nullIsValid.mString == "true";
			builder.Remove("null-pointer-is-valid");
			if (isSet)
				builder.Add(new IRAttribute(.NullPointerIsValid));
		}
	}

	void ReadAttributes()
	{
		mStream.EnterBlock(BlockId.cParamattr);
		if (!mAttributeLists.IsEmpty)
			Fail("Invalid multiple blocks");
		while (NextRecord(let code))
		{
			if (code == AttributeCode.cCodeEntryOld)
			{
				Unsupported("old form of attributes is");
				return;
			}
			if (code != AttributeCode.cCodeEntry)
				continue;
			let list = new AttributeList();
			mAttributeLists.Add(list);
			while (HasMore)
			{
				if (!mGroups.TryGetValue(Take(), let group))
					continue;
				if (group.mIndex == uint32.MaxValue)
					list.mFn = Merge(list.mFn, group.mSet);
				else if (group.mIndex == 0)
					list.mRet = Merge(list.mRet, group.mSet);
				else if (group.mIndex > 0xFFFFFF)
				{
					Fail("Invalid attribute index");
					return;
				}
				else
				{
					let index = (int)group.mIndex - 1;
					list.SetParam(index, Merge(list.GetParam(index), group.mSet));
				}
			}
		}
	}

	AttributeSet Merge(AttributeSet a, AttributeSet b)
	{
		if ((a == null) || (b == null))
			return a ?? b;
		let builder = scope AttrBuilder();
		builder.AddAll(a);
		builder.AddAll(b);
		return builder.Build(mContext);
	}

	// Use lists

	/// The orders for the values of a function or, outside of one, of the module.
	void ReadUseLists()
	{
		mStream.EnterBlock(BlockId.cUselist);
		while (NextRecord(let code))
		{
			let isBlock = code == UseListCode.cBb;
			if (!isBlock && (code != UseListCode.cDefault))
				continue;
			if (mRecord.Count < 3)
			{
				Fail("Invalid record");
				return;
			}
			let id = mRecord.PopBack();
			Value value;
			if (isBlock)
				value = (id < (uint64)mBlocks.Count) ? mBlocks[(int)id] : null;
			else
				value = (id < (uint64)mValues.Count) ? mValues[(int)id] : null;
			if (value == null)
			{
				Fail("Invalid record");
				return;
			}
			if (!value.TracksUses)
				continue;
			let uses = scope List<Use*>();
			value.GetOrderedUses(uses);
			let count = mRecord.Count;
			// The order says nothing about a list that has been changed by an upgrade.
			if (uses.Count != count)
				continue;
			let seen = scope List<bool>();
			seen.Resize(count);
			let indexes = scope List<uint32>();
			for (let index in mRecord)
			{
				if ((index >= (uint64)count) || seen[(int)index])
				{
					Fail("Invalid use list order");
					return;
				}
				seen[(int)index] = true;
				indexes.Add((uint32)index);
			}
			value.SortUses(indexes);
		}
	}
}
