// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/AsmParser/LLParser.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.AsmParser;

/// Reads IR text into a module.
///
/// The first error is recorded and moves the lexer to the end of input. Parse functions then still return, with
/// placeholders where a result is needed; whoever builds something from several parts checks mFailed first.
/// The parser is split over the files LLParser*.bf.
class LLParser
{
	Context mContext;
	Module mModule;
	StringView mSource;
	LLLexer mLex ~ delete _;
	bool mFailed;
	String mError;
	/// The first error without its position, and where it is.
	String mMessage = new .() ~ delete _;
	int mErrorPos;
	/// Where to remember the numbers of the text, or null.
	IRSlots mSlots;

	struct TypeEntry
	{
		public IRType mType;
		/// Where the type was first used; -1 once it is defined.
		public int mPos;
	}

	/// A stand-in for a value that is used before its definition.
	struct ForwardRef
	{
		public Value mValue;
		public int mPos;
	}

	Dictionary<StringView, TypeEntry> mNamedTypes = new .() ~ delete _;
	Dictionary<uint64, TypeEntry> mNumberedTypes = new .() ~ delete _;

	Dictionary<uint64, GlobalValue> mNumberedGlobals = new .() ~ delete _;
	uint64 mNextGlobal;
	Dictionary<StringView, ForwardRef> mForwardGlobals = new .() ~ delete _;
	Dictionary<uint64, ForwardRef> mForwardGlobalIds = new .() ~ delete _;
	Dictionary<StringView, int> mForwardComdats = new .() ~ delete _;

	/// Replaces the data layout in the text, if not empty.
	TargetLayout mTargetLayout;

	this(StringView source, Module module, String error)
	{
		mSource = source;
		mModule = module;
		mContext = module.mContext;
		mError = error;
		mLex = new .(source);
	}

	/// Parses text into a new module of context. On failure the error reads "name:line:column: message".
	/// On success it holds warnings, if any. A data layout takes the place of the one in the text.
	/// The numbers in the text are remembered in slots.
	public static Result<Module> Parse(Context context, StringView source, StringView name, String error, TargetLayout targetLayout = null, IRSlots slots = null)
	{
		let module = new Module(context, name);
		let parser = scope LLParser(source, module, error);
		parser.mTargetLayout = targetLayout;
		parser.mSlots = slots;
		parser.Run();
		if (!parser.mFailed)
			return module;
		parser.Abandon();
		return .Err;
	}

	void Run()
	{
		mLex.Next();
		ParseTargetDefinitions();
		ParseTopLevelEntities();
		if (!mFailed)
			FinishModule();
		if (!mFailed)
			TrackDebugRecords();
	}

	/// Values and nodes are final now, so debug records can be registered with them.
	void TrackDebugRecords()
	{
		for (let func in mModule.mFunctions)
		{
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					if (inst.mDbgRecords == null)
						continue;
					for (let record in inst.mDbgRecords)
						record.Track(inst);
				}
			}
		}
	}

	/// Hands the stand-ins that are still referenced to the context.
	void Abandon()
	{
		for (let entry in mForwardGlobals)
			mContext.Own(entry.value.mValue);
		for (let entry in mForwardGlobalIds)
			mContext.Own(entry.value.mValue);
		for (let pending in mPendingBlocks)
			mContext.Own(pending.mPlaceholder);
		for (let pending in mPendingEquivalents)
			mContext.Own(pending.mPlaceholder);
	}

	// Tokens

	void Error(int pos, StringView message)
	{
		if (mFailed)
			return;
		mFailed = true;
		mMessage.Set(message);
		mErrorPos = pos;
		int line = 1, column = 1;
		for (int i < pos)
		{
			column++;
			if (mSource[i] == '\n')
			{
				line++;
				column = 1;
			}
		}
		mError.AppendF($"{mModule.mIdentifier}:{line}:{column}: {message}");
		mLex.Stop();
	}

	void ErrorHere(StringView message) => Error(Pos, message);

	int Pos => mLex.mToken.mPos;
	TokenKind Kind => mLex.mToken.mKind;

	void Next()
	{
		mLex.Next();
		if (Kind == .Error)
			Error(Pos, scope String(mLex.mError));
	}

	bool IsPunct(char8 c) => (Kind == .Punct) && (mLex.mToken.mChar == c);
	bool IsWord(StringView word) => (Kind == .Keyword) && (mLex.mToken.mText == word);

	bool Eat(char8 c)
	{
		if (!IsPunct(c))
			return false;
		Next();
		return true;
	}

	bool EatWord(StringView word)
	{
		if (!IsWord(word))
			return false;
		Next();
		return true;
	}

	/// False, with an error, when the next token is something else.
	bool Expect(char8 c)
	{
		if (Eat(c))
			return true;
		ErrorHere(scope $"expected '{c}'");
		return false;
	}

	bool ExpectWord(StringView word)
	{
		if (EatWord(word))
			return true;
		ErrorHere(scope $"expected '{word}'");
		return false;
	}

	/// The word at the current position; empty for other tokens.
	StringView Word => (Kind == .Keyword) ? mLex.mToken.mText : "";

	/// The word at the current position, consumed. Empty for other tokens.
	StringView TakeWord()
	{
		if (Kind != .Keyword)
			return "";
		let word = mLex.mToken.mText;
		Next();
		return word;
	}

	StringView ParseString()
	{
		if (Kind != .String)
		{
			ErrorHere("expected string constant");
			return "";
		}
		let text = mLex.mToken.mText;
		Next();
		return text;
	}

	uint64 ParseUInt64()
	{
		let token = mLex.mToken;
		if ((token.mKind != .Integer) || token.mSigned)
		{
			ErrorHere("expected integer");
			return 0;
		}
		if (token.mInt.Width > 64)
		{
			ErrorHere("integer too large");
			return 0;
		}
		Next();
		return token.mInt.ZExtValue;
	}

	uint32 ParseUInt32()
	{
		let pos = Pos;
		let value = ParseUInt64();
		if (value > uint32.MaxValue)
		{
			Error(pos, "expected 32-bit integer (too large)");
			return 0;
		}
		return (uint32)value;
	}

	/// An integer that fits width bits, sign- or zero-extended as it was written.
	APInt ParseAPInt(int width)
	{
		let token = mLex.mToken;
		if (token.mKind != .Integer)
		{
			ErrorHere("expected integer");
			return .Zero(width);
		}
		if (token.mInt.Width > width)
		{
			ErrorHere("integer is too large for the bit width of specified type");
			return .Zero(width);
		}
		Next();
		return Extend(token, width);
	}

	static APInt Extend(Token token, int width) => token.mSigned ? token.mInt.SExtOrTrunc(width) : token.mInt.ZExtOrTrunc(width);

	// Top level

	void ParseTargetDefinitions()
	{
		String layout = scope .();
		int layoutPos = 0;
		while (true)
		{
			if (EatWord("source_filename"))
			{
				Expect('=');
				mModule.mSourceFileName.Set(ParseString());
			}
			else if (EatWord("target"))
			{
				if (EatWord("triple"))
				{
					Expect('=');
					mModule.mTargetTriple.Set(ParseString());
				}
				else if (EatWord("datalayout"))
				{
					Expect('=');
					layoutPos = Pos;
					layout.Set(ParseString());
				}
				else
					ErrorHere("unknown target property");
			}
			else
				break;
		}
		if (mFailed)
			return;
		if (mTargetLayout != null)
			mTargetLayout(mModule.mTargetTriple, layout..Clear());
		let error = scope String();
		if (mModule.mDataLayout.Parse(layout, error) case .Err)
			Error(layoutPos, error);
	}

	void ParseTopLevelEntities()
	{
		while (!mFailed)
		{
			switch (Kind)
			{
			case .Eof: return;
			case .LocalId, .LocalVar: ParseTypeDefinition();
			case .GlobalId, .GlobalVar: ParseGlobalDefinition();
			case .ComdatVar: ParseComdat();
			case .MetadataVar: ParseNamedMetadata();
			case .SummaryId: ErrorHere("module summaries are not supported yet");
			case .Punct:
				if (IsPunct('!'))
					ParseStandaloneMetadata();
				else
					ErrorHere("expected top-level entity");
			case .Keyword:
				if (IsWord("declare"))
					ParseDeclare();
				else if (IsWord("define"))
					ParseDefine();
				else if (EatWord("module"))
				{
					ExpectWord("asm");
					let text = ParseString();
					mModule.mInlineAsm.Append(text);
					if (!mModule.mInlineAsm.IsEmpty && !mModule.mInlineAsm.EndsWith('\n'))
						mModule.mInlineAsm.Append('\n');
				}
				else if (IsWord("attributes"))
					ParseAttributeGroup();
				else if (IsWord("uselistorder"))
					ParseUseListOrder();
				else if (IsWord("uselistorder_bb"))
					ParseUseListOrderBB();
				else
				{
					// Unnamed globals may be written without their number.
					let start = Pos;
					ParseGlobalDefinition();
					if (mFailed && (mLex.mError.IsEmpty) && (start == mSource.Length))
						return;
				}
			default: ErrorHere("expected top-level entity");
			}
		}
	}

	void ParseTypeDefinition()
	{
		let token = mLex.mToken;
		Next();
		Expect('=');
		ExpectWord("type");
		if (mFailed)
			return;
		let isNamed = token.mKind == .LocalVar;
		TypeEntry entry = .() { mPos = 0 };
		let isKnown = isNamed ? mNamedTypes.TryGetValue(token.mText, out entry) : mNumberedTypes.TryGetValue(token.mUInt, out entry);
		if (isKnown && (entry.mPos < 0))
		{
			Error(token.mPos, "redefinition of type");
			return;
		}
		void Define(IRType type)
		{
			if (isNamed)
				mNamedTypes[token.mText] = .() { mType = type, mPos = -1 };
			else
				mNumberedTypes[token.mUInt] = .() { mType = type, mPos = -1 };
		}
		IRType Struct() => isKnown ? entry.mType : mContext.CreateStruct(isNamed ? token.mText : "");

		if (EatWord("opaque"))
		{
			Define(Struct());
			return;
		}
		let isPacked = Eat('<');
		if (!IsPunct('{'))
		{
			if (isKnown)
			{
				Error(token.mPos, "forward references to non-struct type");
				return;
			}
			let type = isPacked ? ParseArrayOrVector(true) : ParseType();
			if (isNamed ? mNamedTypes.ContainsKey(token.mText) : mNumberedTypes.ContainsKey(token.mUInt))
				Error(token.mPos, "non-struct types may not be recursive");
			else
				Define(type);
			return;
		}
		let type = Struct();
		Define(type);
		let body = scope List<IRType>();
		ParseStructBody(body);
		if (isPacked)
			Expect('>');
		if (mFailed)
			return;
		for (let field in body)
		{
			if (ContainsType(field, type))
			{
				Error(token.mPos, scope $"identified structure type '{token.mText}' is recursive");
				return;
			}
		}
		type.SetBody(body, isPacked);
	}

	/// A value of type holds a value of target inside itself.
	static bool ContainsType(IRType type, IRType target)
	{
		if (type == target)
			return true;
		if (!type.IsStruct && !type.IsArray && !type.IsVector)
			return false;
		for (let contained in type.mContained)
		{
			if (ContainsType(contained, target))
				return true;
		}
		return false;
	}

	void ParseComdat()
	{
		let name = mLex.mToken.mText;
		let pos = Pos;
		Next();
		Expect('=');
		ExpectWord("comdat");
		let kindPos = Pos;
		let selection = TakeWord();
		if (mFailed)
			return;
		if ((selection != "any") && (selection != "exactmatch") && (selection != "largest") && (selection != "nodeduplicate") &&
			(selection != "samesize"))
		{
			Error(kindPos, "unknown selection kind");
			return;
		}
		let count = mModule.mComdats.Count;
		let comdat = mModule.GetOrAddComdat(name);
		if ((mModule.mComdats.Count == count) && !mForwardComdats.Remove(name))
		{
			Error(pos, scope $"redefinition of comdat '${name}'");
			return;
		}
		comdat.mSelection.Set(selection);
	}

	Comdat ParseOptionalComdat(StringView globalName)
	{
		var pos = Pos;
		if (!EatWord("comdat"))
			return null;
		var name = globalName;
		if (Eat('('))
		{
			if (Kind != .ComdatVar)
			{
				ErrorHere("expected comdat variable");
				return null;
			}
			name = mLex.mToken.mText;
			pos = Pos;
			Next();
			Expect(')');
		}
		else if (name.IsEmpty)
		{
			ErrorHere("comdat cannot be unnamed");
			return null;
		}
		let count = mModule.mComdats.Count;
		let comdat = mModule.GetOrAddComdat(name);
		if (mModule.mComdats.Count != count)
			mForwardComdats[name] = pos;
		return comdat;
	}

	// Globals

	/// Properties written in front of every kind of global.
	struct GlobalHead
	{
		public bool mHasLinkage;
		public Linkage mLinkage;
		public bool mDSOLocal;
		public Visibility mVisibility;
		public DLLStorage mDLLStorage;
		public ThreadLocalMode mThreadLocal;
		public UnnamedAddr mUnnamedAddr;

		public void Apply(GlobalValue global)
		{
			global.mLinkage = mLinkage;
			global.mVisibility = mVisibility;
			global.mDLLStorage = mDLLStorage;
			global.mThreadLocal = mThreadLocal;
			global.mUnnamedAddr = mUnnamedAddr;
			global.mDSOLocal = mDSOLocal || global.ImpliesDSOLocal;
		}
	}

	GlobalHead ParseLinkage()
	{
		GlobalHead head = default;
		let pos = Pos;
		if ((Kind == .Keyword) && Linkage.FromName(mLex.mToken.mText, out head.mLinkage))
		{
			head.mHasLinkage = true;
			Next();
		}
		if (EatWord("dso_local"))
			head.mDSOLocal = true;
		else
			EatWord("dso_preemptable");
		if (EatWord("hidden"))
			head.mVisibility = .Hidden;
		else if (EatWord("protected"))
			head.mVisibility = .Protected;
		else
			EatWord("default");
		if (EatWord("dllimport"))
			head.mDLLStorage = .Import;
		else if (EatWord("dllexport"))
			head.mDLLStorage = .Export;
		if (head.mDSOLocal && (head.mDLLStorage == .Import))
			ErrorHere("dso_location and DLL-StorageClass mismatch");
		if (head.mLinkage.IsLocal)
		{
			if (head.mVisibility != .Default)
				Error(pos, "symbol with local linkage must have default visibility");
			if (head.mDLLStorage != .Default)
				Error(pos, "symbol with local linkage cannot have a DLL storage class");
		}
		return head;
	}

	ThreadLocalMode ParseOptionalThreadLocal()
	{
		if (!EatWord("thread_local"))
			return .None;
		if (!Eat('('))
			return .GeneralDynamic;
		ThreadLocalMode mode = .None;
		if (EatWord("localdynamic"))
			mode = .LocalDynamic;
		else if (EatWord("initialexec"))
			mode = .InitialExec;
		else if (EatWord("localexec"))
			mode = .LocalExec;
		else
			ErrorHere("expected localdynamic, initialexec or localexec");
		Expect(')');
		return mode;
	}

	UnnamedAddr ParseOptionalUnnamedAddr() => EatWord("unnamed_addr") ? .Global : EatWord("local_unnamed_addr") ? .Local : .None;

	int ParseOptionalAddressSpace(int defaultSpace = 0)
	{
		if (!EatWord("addrspace"))
			return defaultSpace;
		Expect('(');
		let pos = Pos;
		uint64 space = 0;
		if (Kind == .String)
		{
			let name = ParseString();
			let layout = mModule.mDataLayout;
			switch (name)
			{
			case "A": space = (uint64)layout.mAllocaAddressSpace;
			case "G": space = (uint64)layout.mGlobalsAddressSpace;
			case "P": space = (uint64)layout.mProgramAddressSpace;
			default: Error(pos, scope $"invalid symbolic addrspace '{name}'");
			}
		}
		else
		{
			space = ParseUInt32();
			if (space >= (1 << 24))
				Error(pos, "invalid address space, must be a 24-bit integer");
		}
		Expect(')');
		return (int)space;
	}

	uint64 ParseOptionalAlignment(bool allowParens = false)
	{
		if (!EatWord("align"))
			return 0;
		let pos = Pos;
		let hasParens = allowParens && Eat('(');
		let value = ParseUInt64();
		if (hasParens)
			Expect(')');
		CheckAlignment(pos, value);
		return value;
	}

	void CheckAlignment(int pos, uint64 value)
	{
		if (!MathExtras.IsPowerOf2(value))
			Error(pos, "alignment is not a power of two");
		else if (value > ((uint64)1 << 32))
			Error(pos, "huge alignments are not supported yet");
	}

	void CheckValueId(int pos, StringView kind, StringView prefix, uint64 next, uint64 id)
	{
		if (id < next)
			Error(pos, scope $"{kind} expected to be numbered '{prefix}{next}' or greater");
	}

	/// Takes the stand-in made for earlier uses of a global that is now being defined. Null when there was none.
	GlobalValue TakeForwardGlobal(int pos, StringView name, uint64 id)
	{
		if (!name.IsEmpty)
		{
			if (mForwardGlobals.GetAndRemove(name) case .Ok(let pair))
				return (GlobalValue)pair.value.mValue;
			if (mModule.GetNamed(name) != null)
				Error(pos, scope $"redefinition of global '@{name}'");
		}
		else if (mForwardGlobalIds.GetAndRemove(id) case .Ok(let pair))
			return (GlobalValue)pair.value.mValue;
		return null;
	}

	void NumberGlobal(uint64 id, GlobalValue global)
	{
		mNumberedGlobals[id] = global;
		mNextGlobal = id + 1;
	}

	void ReplaceForwardGlobal(GlobalValue placeholder, GlobalValue global)
	{
		if (placeholder == null)
			return;
		placeholder.ReplaceAllUsesWith(global);
		delete placeholder;
	}

	/// The global itself or a stand-in. Null after an error.
	GlobalValue GetGlobal(ValueRef reference, IRType type)
	{
		if (!type.IsPointer)
		{
			Error(reference.mPos, "global variable reference must have pointer type");
			return null;
		}
		let isNamed = reference.mKind == .GlobalName;
		GlobalValue global = null;
		ForwardRef forward = default;
		if (isNamed)
		{
			global = mModule.GetNamed(reference.mText);
			if ((global == null) && mForwardGlobals.TryGetValue(reference.mText, out forward))
				global = (GlobalValue)forward.mValue;
		}
		else if (!mNumberedGlobals.TryGetValue(reference.mId, out global) && mForwardGlobalIds.TryGetValue(reference.mId, out forward))
			global = (GlobalValue)forward.mValue;
		if (global == null)
		{
			global = NewPlaceholder(type.AddressSpace);
			forward = .() { mValue = global, mPos = reference.mPos };
			if (isNamed)
				mForwardGlobals[reference.mText] = forward;
			else
				mForwardGlobalIds[reference.mId] = forward;
		}
		return (GlobalValue)CheckType(reference, type, global);
	}

	GlobalVariable NewPlaceholder(int addressSpace)
	{
		let global = new GlobalVariable(mContext.GetPointer(addressSpace), mContext.Int8Type, false);
		global.mLinkage = .ExternalWeak;
		return global;
	}

	/// The value if it has the expected type, otherwise null and an error.
	Value CheckType(ValueRef reference, IRType type, Value value)
	{
		if (value.mType == type)
			return value;
		let name = scope String();
		reference.AppendName(name);
		if (type.IsLabel)
			Error(reference.mPos, scope $"'{name}' is not a basic block");
		else
			Error(reference.mPos, scope $"'{name}' defined with type '{value.mType}' but expected '{type}'");
		return null;
	}

	void ParseGlobalDefinition()
	{
		let pos = Pos;
		StringView name = "";
		uint64 id = mNextGlobal;
		if (Kind == .GlobalVar)
		{
			name = mLex.mToken.mText;
			Next();
			Expect('=');
		}
		else if (Kind == .GlobalId)
		{
			id = mLex.mToken.mUInt;
			CheckValueId(pos, "global", "@", mNextGlobal, id);
			Next();
			Expect('=');
		}
		var head = ParseLinkage();
		head.mThreadLocal = ParseOptionalThreadLocal();
		head.mUnnamedAddr = ParseOptionalUnnamedAddr();
		if (mFailed)
			return;
		if (EatWord("alias"))
			ParseIndirect(pos, name, id, head, false);
		else if (EatWord("ifunc"))
			ParseIndirect(pos, name, id, head, true);
		else
			ParseVariable(pos, name, id, head);
	}

	void ParseIndirect(int pos, StringView name, uint64 id, GlobalHead head, bool isIFunc)
	{
		if (!isIFunc && ((head.mLinkage == .Appending) || (head.mLinkage == .Common) || (head.mLinkage == .ExternalWeak)))
		{
			Error(pos, "invalid linkage type for alias");
			return;
		}
		let typePos = Pos;
		let type = ParseType();
		Expect(',');
		let targetPos = Pos;
		Constant target;
		if (IsWord("bitcast") || IsWord("getelementptr") || IsWord("addrspacecast") || IsWord("inttoptr"))
		{
			let reference = scope ValueRef();
			ParseValueRef(reference, null);
			target = reference.mConstant;
		}
		else
			target = ParseTypedConstant();
		if (mFailed)
			return;
		if (!target.mType.IsPointer)
		{
			Error(targetPos, "An alias or ifunc must have pointer type");
			return;
		}
		let placeholder = TakeForwardGlobal(pos, name, id);
		if (mFailed)
			return;
		if ((placeholder != null) && (placeholder.mType != target.mType))
		{
			Error(typePos, "forward reference and definition of alias have different types");
			return;
		}
		let global = mModule.AddIndirect(name, isIFunc, type, head.mLinkage, target);
		head.Apply(global);
		if (name.IsEmpty)
			NumberGlobal(id, global);
		ReplaceForwardGlobal(placeholder, global);
		while (Eat(','))
		{
			if (EatWord("partition"))
				global.mPartition = new .(ParseString());
			else if (isIFunc && (Kind == .MetadataVar))
				ParseGlobalAttachment(global);
			else
				ErrorHere("unknown alias or ifunc property!");
		}
	}

	void ParseVariable(int pos, StringView name, uint64 id, GlobalHead head)
	{
		let addressSpace = ParseOptionalAddressSpace();
		let externallyInitialized = EatWord("externally_initialized");
		let isConstant = IsWord("constant");
		if (!EatWord("constant") && !EatWord("global"))
		{
			ErrorHere((head.mHasLinkage || (Kind != .Keyword) || !name.IsEmpty) ? "expected 'global' or 'constant'" : "expected top-level entity");
			return;
		}
		let typePos = Pos;
		let type = ParseType();
		Constant initializer = null;
		if (!head.mHasLinkage || ((head.mLinkage != .External) && (head.mLinkage != .ExternalWeak)))
			initializer = ParseConstant(type);
		if (mFailed)
			return;
		if (!IsPointee(type) || type.IsFunction)
		{
			Error(typePos, "invalid type for global variable");
			return;
		}
		let placeholder = TakeForwardGlobal(pos, name, id);
		if (mFailed)
			return;
		if ((placeholder != null) && (placeholder.mType.AddressSpace != addressSpace))
		{
			Error(typePos, "forward reference and definition of global have different types");
			return;
		}
		let global = mModule.AddGlobal(name, type, isConstant, head.mLinkage, initializer, addressSpace);
		head.Apply(global);
		global.mExternallyInitialized = externallyInitialized;
		if (name.IsEmpty)
			NumberGlobal(id, global);
		ReplaceForwardGlobal(placeholder, global);
		while (Eat(','))
		{
			if (EatWord("section"))
				SetText(ref global.mSection, ParseString());
			else if (EatWord("partition"))
				SetText(ref global.mPartition, ParseString());
			else if (IsWord("align"))
				global.mAlign = ParseOptionalAlignment();
			else if (EatWord("code_model"))
			{
				let modelPos = Pos;
				let model = ParseString();
				if ((model != "tiny") && (model != "small") && (model != "kernel") && (model != "medium") && (model != "large"))
					Error(modelPos, "expected global code model string");
				SetText(ref global.mCodeModel, model);
			}
			else if (Kind == .MetadataVar)
				ParseGlobalAttachment(global);
			else if (EatWord("no_sanitize_address"))
				global.mNoSanitizeAddress = true;
			else if (EatWord("no_sanitize_hwaddress"))
				global.mNoSanitizeHWAddress = true;
			else if (EatWord("sanitize_memtag"))
				global.mSanitizeMemtag = true;
			else if (EatWord("sanitize_address_dyninit"))
				global.mSanitizeAddressDynInit = true;
			else
			{
				let comdat = ParseOptionalComdat(name);
				if (comdat != null)
					global.mComdat = comdat;
				else
					ErrorHere("unknown global variable property!");
			}
		}
		let attributes = scope AttrBuilder();
		let groups = scope List<uint64>();
		ParseFunctionAttributes(attributes, groups);
		if (mFailed)
			return;
		global.mAttributes = attributes.Build(mContext);
		UseGroups(global, groups);
	}

	static void SetText(ref String target, StringView text)
	{
		delete target;
		target = text.IsEmpty ? null : new .(text);
	}

	// Types

	static bool IsPointee(IRType type) => !type.IsVoid && !type.IsLabel && !type.IsMetadata && !type.IsToken && (type.mKind != .X86AMX);
	static bool IsFieldType(IRType type) => !type.IsVoid && !type.IsLabel && !type.IsMetadata && !type.IsFunction && !type.IsToken;
	static bool IsReturnType(IRType type) => !type.IsFunction && !type.IsLabel && !type.IsMetadata;

	bool AtType
	{
		get
		{
			switch (Kind)
			{
			case .IntType, .LocalVar, .LocalId: return true;
			case .Punct: return IsPunct('{') || IsPunct('[') || IsPunct('<');
			case .Keyword: return (SimpleType(mLex.mToken.mText) != null) || IsWord("ptr") || IsWord("target");
			default: return false;
			}
		}
	}

	IRType SimpleType(StringView word)
	{
		switch (word)
		{
		case "void": return mContext.VoidType;
		case "half": return mContext.GetSimple(.Half);
		case "bfloat": return mContext.GetSimple(.BFloat);
		case "float": return mContext.FloatType;
		case "double": return mContext.DoubleType;
		case "x86_fp80": return mContext.GetSimple(.X86FP80);
		case "fp128": return mContext.GetSimple(.FP128);
		case "ppc_fp128": return mContext.GetSimple(.PPCFP128);
		case "label": return mContext.LabelType;
		case "metadata": return mContext.MetadataType;
		case "x86_amx": return mContext.GetSimple(.X86AMX);
		case "token": return mContext.TokenType;
		default: return null;
		}
	}

	/// Never null.
	IRType ParseType(bool allowVoid = false)
	{
		let start = Pos;
		var result = mContext.Int8Type;
		let token = mLex.mToken;
		switch (Kind)
		{
		case .IntType:
			result = mContext.GetInt((int)token.mUInt);
			Next();
		case .LocalVar:
			if (mNamedTypes.TryGetValue(token.mText, let entry))
				result = entry.mType;
			else
			{
				result = mContext.CreateStruct(token.mText);
				mNamedTypes[token.mText] = .() { mType = result, mPos = start };
			}
			Next();
		case .LocalId:
			if (mNumberedTypes.TryGetValue(token.mUInt, let entry))
				result = entry.mType;
			else
			{
				result = mContext.CreateStruct("");
				mNumberedTypes[token.mUInt] = .() { mType = result, mPos = start };
			}
			Next();
		case .Punct:
			if (IsPunct('{'))
				result = ParseLiteralStruct(false);
			else if (Eat('['))
				result = ParseArrayOrVector(false);
			else if (Eat('<'))
			{
				if (IsPunct('{'))
				{
					result = ParseLiteralStruct(true);
					Expect('>');
				}
				else
					result = ParseArrayOrVector(true);
			}
			else
				ErrorHere("expected type");
		case .Keyword:
			if (EatWord("ptr"))
			{
				result = mContext.GetPointer(ParseOptionalAddressSpace());
				if (IsPunct('*'))
					ErrorHere("ptr* is invalid - use ptr instead");
				if (!IsPunct('('))
					return result;
			}
			else if (EatWord("target"))
				result = ParseTargetExtType();
			else if (let simple = SimpleType(token.mText))
			{
				result = simple;
				Next();
			}
			else
				ErrorHere("expected type");
		default:
			ErrorHere("expected type");
		}

		while (!mFailed)
		{
			if (IsPunct('*') || IsWord("addrspace"))
			{
				if (!IsPointee(result))
					ErrorHere(result.IsLabel ? "basic block pointers are invalid" : result.IsVoid ? "pointers to void are invalid - use i8* instead" :
						"pointer to this type is invalid");
				let space = ParseOptionalAddressSpace();
				Expect('*');
				result = mContext.GetPointer(space);
			}
			else if (IsPunct('('))
				result = ParseFunctionType(result);
			else
			{
				if (!allowVoid && result.IsVoid)
					Error(start, "void type only allowed for function results");
				break;
			}
		}
		return result;
	}

	IRType ParseLiteralStruct(bool isPacked)
	{
		let body = scope List<IRType>();
		ParseStructBody(body);
		return mContext.GetStruct(body, isPacked);
	}

	void ParseStructBody(List<IRType> body)
	{
		Expect('{');
		if (Eat('}'))
			return;
		repeat
		{
			let pos = Pos;
			let type = ParseType();
			if (!IsFieldType(type))
				Error(pos, "invalid element type for struct");
			body.Add(type);
		}
		while (Eat(','));
		Expect('}');
	}

	/// Everything after the opening bracket.
	IRType ParseArrayOrVector(bool isVector)
	{
		let isScalable = isVector && EatWord("vscale");
		if (isScalable)
			ExpectWord("x");
		let countPos = Pos;
		let count = ParseUInt64();
		ExpectWord("x");
		let typePos = Pos;
		let element = ParseType();
		Expect(isVector ? '>' : ']');
		if (mFailed)
			return element;
		if (!isVector)
		{
			if (!IsFieldType(element) || (element.mKind == .X86AMX))
				Error(typePos, "invalid array element type");
			return mContext.GetArray(element, count);
		}
		if (count == 0)
			Error(countPos, "zero element vector is illegal");
		else if (count > uint32.MaxValue)
			Error(countPos, "size too large for vector");
		else if (!element.IsInteger && !element.IsFloatingPoint && !element.IsPointer && !element.CanBeVectorElement)
			Error(typePos, "invalid vector element type");
		else
			return mContext.GetVector(element, count, isScalable);
		return element;
	}

	IRType ParseTargetExtType()
	{
		let pos = Pos;
		Expect('(');
		let name = ParseString();
		let types = scope List<IRType>();
		let ints = scope List<uint32>();
		while (Eat(','))
		{
			if (Kind == .Integer)
				ints.Add(ParseUInt32());
			else if (!ints.IsEmpty)
				ErrorHere("expected uint32 param");
			else
				types.Add(ParseType(true));
		}
		Expect(')');
		if ((name == "aarch64.svcount") && (!types.IsEmpty || !ints.IsEmpty))
			Error(pos, "target extension type aarch64.svcount should have no parameters");
		else if ((name == "riscv.vector.tuple") && ((types.Count != 1) || (ints.Count != 1)))
			Error(pos, "target extension type riscv.vector.tuple should have one type parameter and one integer parameter");
		else if ((name == "amdgcn.named.barrier") && (!types.IsEmpty || (ints.Count != 1)))
			Error(pos, "target extension type amdgcn.named.barrier should have no type parameters and one integer parameter");
		else if ((name == "spirv.Type") && (ints.Count < 3))
			Error(pos, "target extension type spirv.Type should have three integer parameters");
		else if (((name == "spirv.Padding") || (name == "dx.Padding")) && ints.IsEmpty)
			Error(pos, "target padding types should have an integer parameter");
		return mContext.GetTargetExt(name, types, ints);
	}

	struct ArgInfo
	{
		public int mPos;
		public IRType mType;
		public AttributeSet mAttributes;
		public StringView mName;
		public uint64 mId;
	}

	/// Returns whether the list ends in an ellipsis.
	bool ParseArgumentList(List<ArgInfo> args)
	{
		Expect('(');
		uint64 nextId = 0;
		bool isVarArg = false;
		if (!IsPunct(')'))
		{
			repeat
			{
				if (Kind == .Ellipsis)
				{
					Next();
					isVarArg = true;
					break;
				}
				ArgInfo arg = .() { mPos = Pos, mType = ParseType(), mAttributes = ParseParamAttributes(true) };
				if (Kind == .LocalVar)
				{
					arg.mName = mLex.mToken.mText;
					Next();
				}
				else
				{
					arg.mId = nextId;
					if (Kind == .LocalId)
					{
						arg.mId = mLex.mToken.mUInt;
						CheckValueId(arg.mPos, "argument", "%", nextId, arg.mId);
						Next();
					}
					nextId = arg.mId + 1;
				}
				if (!arg.mType.IsFirstClass || arg.mType.IsLabel)
					Error(arg.mPos, "invalid type for function argument");
				args.Add(arg);
			}
			while (Eat(','));
		}
		Expect(')');
		return isVarArg;
	}

	IRType ParseFunctionType(IRType returnType)
	{
		if (!IsReturnType(returnType))
			ErrorHere("invalid function return type");
		let args = scope List<ArgInfo>();
		let isVarArg = ParseArgumentList(args);
		let types = scope List<IRType>();
		for (let arg in args)
		{
			if (!arg.mName.IsEmpty)
				Error(arg.mPos, "argument name invalid in function type");
			if (arg.mAttributes != null)
				Error(arg.mPos, "argument attributes invalid in function type");
			types.Add(arg.mType);
		}
		return mFailed ? returnType : mContext.GetFunction(returnType, types, isVarArg);
	}
}
