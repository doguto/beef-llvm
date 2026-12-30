// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the function and instruction parts of llvm/lib/AsmParser/LLParser.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.AsmParser;

extension LLParser
{
	/// Names known while a function body is parsed.
	class FunctionState
	{
		public IRFunction mFunc;
		public Dictionary<uint64, Value> mNumbered = new .() ~ delete _;
		public uint64 mNext;
		public Dictionary<StringView, ForwardRef> mForward = new .() ~ delete _;
		public Dictionary<uint64, ForwardRef> mForwardIds = new .() ~ delete _;

		public void Number(uint64 id, Value value)
		{
			mNumbered[id] = value;
			mNext = id + 1;
		}
	}

	/// The function whose body is being parsed, or null.
	FunctionState mState;

	/// The value, block or a stand-in for it. Null after an error.
	Value GetLocal(ValueRef reference, IRType type)
	{
		let isNamed = reference.mKind == .LocalName;
		Value value = null;
		ForwardRef forward = default;
		if (isNamed)
		{
			value = mState.mFunc.mSymbols.Lookup(reference.mText);
			if ((value == null) && mState.mForward.TryGetValue(reference.mText, out forward))
				value = forward.mValue;
		}
		else if (!mState.mNumbered.TryGetValue(reference.mId, out value) && mState.mForwardIds.TryGetValue(reference.mId, out forward))
			value = forward.mValue;
		if (value != null)
			return CheckType(reference, type, value);
		if (!type.IsFirstClass && !type.IsLabel)
		{
			Error(reference.mPos, "invalid use of a non-first-class type");
			return null;
		}
		if (type.IsLabel)
			value = mState.mFunc.AddBlock(isNamed ? reference.mText : "");
		else
			value = new Argument(type, null, 0);
		forward = .() { mValue = value, mPos = reference.mPos };
		if (isNamed)
			mState.mForward[reference.mText] = forward;
		else
			mState.mForwardIds[reference.mId] = forward;
		return value;
	}

	void ParseDeclare()
	{
		Next();
		let attachments = scope List<MDAttachment>();
		while (Kind == .MetadataVar)
			attachments.Add(ParseAttachment());
		let func = ParseFunctionHeader(false, null);
		if (func == null)
			return;
		for (let attachment in attachments)
			func.AddMetadata(attachment.mKind, attachment.mNode);
		let name = scope ValueRef();
		name.mKind = func.HasName ? .GlobalName : .GlobalId;
		name.mText = func.Name;
		name.mId = mNextGlobal - 1;
		for (let pending in mPendingBlocks)
		{
			if (pending.mFunc.Matches(name))
				Error(pending.mFunc.mPos, "cannot take blockaddress inside a declaration");
		}
	}

	void ParseDefine()
	{
		Next();
		let state = scope FunctionState();
		let func = ParseFunctionHeader(true, state);
		if (func == null)
			return;
		while (Kind == .MetadataVar)
			ParseGlobalAttachment(func);
		state.mFunc = func;
		mState = state;
		ParseFunctionBody();
		mState = null;
		// Stand-ins are left over only after an error.
		for (let entry in state.mForward)
		{
			if (!(entry.value.mValue is BasicBlock))
				mContext.Own(entry.value.mValue);
		}
		for (let entry in state.mForwardIds)
		{
			if (!(entry.value.mValue is BasicBlock))
				mContext.Own(entry.value.mValue);
		}
	}

	/// Null after an error. The state receives the numbers of unnamed arguments.
	IRFunction ParseFunctionHeader(bool isDefinition, FunctionState state)
	{
		let start = Pos;
		var head = ParseLinkage();
		let convention = ParseCallingConvention();
		let returnAttributes = ParseParamAttributes(false);
		let returnPos = Pos;
		let returnType = ParseType(true);
		if ((head.mLinkage == .Appending) || (head.mLinkage == .Common))
			Error(start, "invalid function linkage type");
		else if (isDefinition && (head.mLinkage == .ExternalWeak))
			Error(start, "invalid linkage for function definition");
		else if (!isDefinition && (head.mLinkage != .External) && (head.mLinkage != .ExternalWeak))
			Error(start, "invalid linkage for function declaration");
		if (!IsReturnType(returnType))
			Error(returnPos, "invalid function return type");
		let namePos = Pos;
		StringView name = "";
		uint64 id = mNextGlobal;
		if (Kind == .GlobalVar)
			name = mLex.mToken.mText;
		else if (Kind == .GlobalId)
		{
			id = mLex.mToken.mUInt;
			CheckValueId(namePos, "function", "@", mNextGlobal, id);
		}
		else
			ErrorHere("expected function name");
		Next();
		if (!IsPunct('('))
			ErrorHere("expected '(' in function argument list");
		let args = scope List<ArgInfo>();
		let isVarArg = ParseArgumentList(args);
		head.mUnnamedAddr = ParseOptionalUnnamedAddr();
		let addressSpace = ParseOptionalAddressSpace(mModule.mDataLayout.mProgramAddressSpace);
		let attributes = scope AttrBuilder();
		let groups = scope List<uint64>();
		let attributePos = Pos;
		ParseFunctionAttributes(attributes, groups);
		let section = EatWord("section") ? ParseString() : "";
		let partition = EatWord("partition") ? ParseString() : "";
		let comdat = ParseOptionalComdat(name);
		var align = ParseOptionalAlignment();
		let gc = EatWord("gc") ? ParseString() : "";
		let prefix = EatWord("prefix") ? ParseTypedConstant() : null;
		let prologue = EatWord("prologue") ? ParseTypedConstant() : null;
		let personality = EatWord("personality") ? ParseTypedConstant() : null;
		if (mFailed)
			return null;
		if (attributes.Get(.Builtin) != null)
			Error(attributePos, "'builtin' attribute not valid on function");
		if (attributes.Get(.Alignment) != null)
		{
			align = attributes.Get(.Alignment).mInt;
			attributes.Remove(.Alignment);
		}
		if (!args.IsEmpty && (args[0].mAttributes != null) && (args[0].mAttributes.Get(.StructRet) != null) && !returnType.IsVoid)
			Error(returnPos, "functions with 'sret' argument must return void");

		GlobalValue placeholder = null;
		ForwardRef forward = default;
		if (name.IsEmpty ? mForwardGlobalIds.TryGetValue(id, out forward) : mForwardGlobals.TryGetValue(name, out forward))
		{
			let actual = forward.mValue.mType;
			if (actual.AddressSpace != addressSpace)
				Error(name.IsEmpty ? namePos : forward.mPos, scope $"invalid forward reference to function '{name}' with wrong type: expected '{mContext.GetPointer(addressSpace)}' but was '{actual}'");
		}
		if (mFailed)
			return null;
		if ((!name.IsEmpty) && (mModule.GetNamed(name) is IRFunction))
			Error(namePos, scope $"invalid redefinition of function '{name}'");
		placeholder = TakeForwardGlobal(namePos, name, id);
		if (mFailed)
			return null;

		let types = scope List<IRType>();
		for (let arg in args)
			types.Add(arg.mType);
		let func = mModule.AddFunction(name, mContext.GetFunction(returnType, types, isVarArg), head.mLinkage, addressSpace);
		if (name.IsEmpty)
			NumberGlobal(id, func);
		head.Apply(func);
		func.mCallingConv = convention;
		func.mAttributes.mFn = attributes.Build(mContext);
		func.mAttributes.mRet = returnAttributes;
		func.mAlign = align;
		SetText(ref func.mSection, section);
		SetText(ref func.mPartition, partition);
		SetText(ref func.mGC, gc);
		func.mComdat = comdat;
		if (personality != null)
			func.Personality = personality;
		if (prefix != null)
			func.PrefixData = prefix;
		if (prologue != null)
			func.PrologueData = prologue;
		UseGroups(func, groups);
		for (let arg in args)
		{
			let index = @arg.Index;
			let argument = func.mArgs[index];
			if (arg.mAttributes != null)
				func.mAttributes.SetParam(index, arg.mAttributes);
			if (arg.mName.IsEmpty)
				state?.Number(arg.mId, argument);
			else
			{
				func.mSymbols.SetName(argument, arg.mName);
				if (argument.Name != arg.mName)
					Error(arg.mPos, scope $"redefinition of argument '%{arg.mName}'");
			}
		}
		ReplaceForwardGlobal(placeholder, func);
		return func;
	}

	uint32 ParseCallingConvention()
	{
		if (EatWord("cc"))
			return ParseUInt32();
		if (Kind != .Keyword)
			return CallingConv.cC;
		if (EatWord("riscv_vls_cc"))
		{
			uint32 bits = 128;
			if (Eat('('))
			{
				let pos = Pos;
				bits = ParseUInt32();
				Expect(')');
				if (!MathExtras.IsPowerOf2(bits) || (bits < 32) || (bits > 65536))
					Error(pos, "unknown RISC-V ABI VLEN");
			}
			for (uint32 i = 0; i <= CallingConv.cLastRISCVVLS - CallingConv.cFirstRISCVVLS; i++)
			{
				if (((uint32)32 << i) == bits)
					return CallingConv.cFirstRISCVVLS + i;
			}
			return CallingConv.cC;
		}
		if (!CallingConv.FromName(mLex.mToken.mText, let convention))
			return CallingConv.cC;
		Next();
		return convention;
	}

	void ParseFunctionBody()
	{
		Expect('{');
		if (mFailed)
			return;
		let func = mState.mFunc;
		let name = scope ValueRef();
		name.mKind = func.HasName ? .GlobalName : .GlobalId;
		name.mText = func.Name;
		name.mId = mNextGlobal - 1;
		for (int i = 0; i < mPendingBlocks.Count;)
		{
			let pending = mPendingBlocks[i];
			if (!pending.mFunc.Matches(name))
			{
				i++;
				continue;
			}
			let block = GetLocal(pending.mLabel, mContext.LabelType) as BasicBlock;
			if (block == null)
			{
				Error(pending.mLabel.mPos, "referenced value is not a basic block");
				return;
			}
			let address = mContext.GetBlockAddress(func, block);
			if (CheckType(pending.mLabel, pending.mPlaceholder.mType, address) == null)
				return;
			pending.mPlaceholder.ReplaceAllUsesWith(address);
			delete pending.mPlaceholder;
			delete pending;
			mPendingBlocks.RemoveAt(i);
		}
		if (IsPunct('}') || IsWord("uselistorder"))
			ErrorHere("function body requires at least one basic block");
		while (!mFailed && !IsPunct('}') && !IsWord("uselistorder"))
			ParseBlock();
		while (!mFailed && !IsPunct('}'))
			ParseUseListOrder();
		Next();
		if (mFailed)
			return;
		for (let entry in mState.mForward)
			Error(entry.value.mPos, scope $"use of undefined value '%{entry.key}'");
		for (let entry in mState.mForwardIds)
			Error(entry.value.mPos, scope $"use of undefined value '%{entry.key}'");
	}

	void ParseBlock()
	{
		let state = mState;
		let func = state.mFunc;
		let reference = scope ValueRef();
		reference.mPos = Pos;
		reference.mKind = .LocalId;
		reference.mId = state.mNext;
		if (Kind == .LabelStr)
		{
			reference.mKind = .LocalName;
			reference.mText = mLex.mToken.mText;
			Next();
		}
		else if (Kind == .LabelId)
		{
			reference.mId = mLex.mToken.mUInt;
			CheckValueId(reference.mPos, "label", "", state.mNext, reference.mId);
			Next();
		}
		let block = GetLocal(reference, mContext.LabelType) as BasicBlock;
		if (mFailed)
			return;
		if (reference.mKind == .LocalId)
		{
			state.mForwardIds.Remove(reference.mId);
			state.Number(reference.mId, block);
		}
		else if (!state.mForward.Remove(reference.mText))
		{
			Error(reference.mPos, scope $"redefinition of label '{reference.mText}'");
			return;
		}
		// Blocks appear in the order of their definitions.
		func.Unlink(block);
		func.Insert(block);

		List<DbgRecord> records = null;
		defer { if (records != null) DeleteContainerAndItems!(records); }
		Instruction inst = null;
		repeat
		{
			while (Eat('#'))
			{
				if (mSeenOldDebugInfo)
					ErrorHere("debug record should not appear in a module containing debug info intrinsics");
				mSeenNewDebugInfo = true;
				if (records == null)
					records = new .();
				records.Add(ParseDebugRecord());
			}
			let token = mLex.mToken;
			let isNumbered = token.mKind == .LocalId, isNamed = token.mKind == .LocalVar;
			if (isNumbered || isNamed)
			{
				Next();
				Expect('=');
			}
			inst = ParseInstruction();
			if (inst == null)
			{
				Error(Pos, "expected instruction");
				return;
			}
			block.Insert(inst);
			while (Eat(','))
				ParseInstructionAttachment(inst);
			NameInstruction(inst, token);
			if (records != null)
			{
				inst.mDbgRecords = records;
				records = null;
			}
		}
		while (!mFailed && !inst.IsTerminator);
	}

	void NameInstruction(Instruction inst, Token token)
	{
		if (mFailed)
			return;
		let state = mState;
		let isNamed = token.mKind == .LocalVar;
		if (inst.mType.IsVoid)
		{
			if (isNamed || (token.mKind == .LocalId))
				Error(token.mPos, "instructions returning void cannot have a name");
			return;
		}
		ForwardRef forward = default;
		bool hasForward = false;
		uint64 id = state.mNext;
		if (isNamed)
			hasForward = state.mForward.TryGetValue(token.mText, out forward);
		else
		{
			if (token.mKind == .LocalId)
				id = token.mUInt;
			CheckValueId(token.mPos, "instruction", "%", state.mNext, id);
			hasForward = state.mForwardIds.TryGetValue(id, out forward);
		}
		if (hasForward)
		{
			if (forward.mValue.mType != inst.mType)
			{
				Error(token.mPos, scope $"instruction forward referenced with type '{forward.mValue.mType}'");
				return;
			}
			forward.mValue.ReplaceAllUsesWith(inst);
			delete forward.mValue;
			if (isNamed)
				state.mForward.Remove(token.mText);
			else
				state.mForwardIds.Remove(id);
		}
		if (!isNamed)
		{
			state.Number(id, inst);
			return;
		}
		state.mFunc.mSymbols.SetName(inst, token.mText);
		if (inst.Name != token.mText)
			Error(token.mPos, scope $"multiple definition of local value named '{token.mText}'");
	}

	// Values inside a function

	Value ParseValue(IRType type)
	{
		let reference = scope ValueRef();
		ParseValueRef(reference, type);
		return Convert(type, reference, mState);
	}

	Value ParseTypedValue() => ParseValue(ParseType());

	/// Null after an error.
	BasicBlock ParseLabel()
	{
		let pos = Pos;
		let block = ParseTypedValue() as BasicBlock;
		if (block == null)
			Error(pos, "expected a basic block");
		return block;
	}

	InstFlags ParseFastMathFlags()
	{
		InstFlags flags = .None;
		while (Kind == .Keyword)
		{
			switch (mLex.mToken.mText)
			{
			case "fast": flags |= .FastMath;
			case "nnan": flags |= .NoNaNs;
			case "ninf": flags |= .NoInfs;
			case "nsz": flags |= .NoSignedZeros;
			case "arcp": flags |= .AllowReciprocal;
			case "contract": flags |= .AllowContract;
			case "reassoc": flags |= .Reassoc;
			case "afn": flags |= .ApproxFunc;
			default: return flags;
			}
			Next();
		}
		return flags;
	}

	InstFlags ParseFlag(StringView word, InstFlags flag) => EatWord(word) ? flag : .None;

	InstFlags ParseWrapFlags() => ParseFlag("nuw", .NUW) | ParseFlag("nsw", .NSW) | ParseFlag("nuw", .NUW);

	// Instructions

	/// Null after an error.
	Instruction ParseInstruction()
	{
		let pos = Pos;
		let word = TakeWord();
		switch (word)
		{
		case "call": return ParseCall(pos, .Call, .None);
		case "tail", "musttail", "notail":
			ExpectWord("call");
			return ParseCall(pos, .Call, (word == "tail") ? .Tail : (word == "musttail") ? .MustTail : .NoTail);
		default:
		}
		if (!Opcode.FromName(word, let opcode))
		{
			Error(pos, "expected instruction opcode");
			return null;
		}
		switch (opcode)
		{
		case .Ret: return ParseRet();
		case .Br: return ParseBr();
		case .Switch: return ParseSwitch();
		case .IndirectBr: return ParseIndirectBr();
		case .Invoke, .CallBr: return ParseCall(pos, opcode, .None);
		case .Unreachable: return new Instruction(opcode, mContext.VoidType);
		case .Resume:
			let value = ParseTypedValue();
			return mFailed ? null : new Instruction(opcode, mContext.VoidType, value);
		case .CleanupRet, .CatchRet: return ParsePadReturn(opcode);
		case .CatchSwitch: return ParseCatchSwitch();
		case .CatchPad, .CleanupPad: return ParsePad(opcode);
		case .FNeg:
			let flags = ParseFastMathFlags();
			let valuePos = Pos;
			let value = ParseTypedValue();
			if (!value.mType.IsFPOrFPVector)
				Error(valuePos, "invalid operand type for instruction");
			return mFailed ? null : new Instruction(opcode, value.mType, value) { mFlags = flags };
		case .Add, .Sub, .Mul, .Shl: return ParseBinary(opcode, ParseWrapFlags());
		case .FAdd, .FSub, .FMul, .FDiv, .FRem: return ParseBinary(opcode, ParseFastMathFlags());
		case .SDiv, .UDiv, .LShr, .AShr: return ParseBinary(opcode, ParseFlag("exact", .Exact));
		case .Or: return ParseBinary(opcode, ParseFlag("disjoint", .Disjoint));
		case .URem, .SRem, .And, .Xor: return ParseBinary(opcode, .None);
		case .ICmp: return ParseCompare(true, ParseFlag("samesign", .SameSign));
		case .FCmp: return ParseCompare(false, ParseFastMathFlags());
		case .UIToFP, .ZExt: return ParseCast(opcode, ParseFlag("nneg", .NonNeg));
		case .Trunc: return ParseCast(opcode, ParseWrapFlags());
		case .FPTrunc, .FPExt: return ParseCast(opcode, ParseFastMathFlags());
		case .SExt, .BitCast, .AddrSpaceCast, .SIToFP, .FPToUI, .FPToSI, .IntToPtr, .PtrToAddr, .PtrToInt: return ParseCast(opcode, .None);
		case .Select: return ParseSelect(pos);
		case .VAArg:
			let list = ParseTypedValue();
			Expect(',');
			let typePos = Pos;
			let type = ParseType();
			if (!type.IsFirstClass)
				Error(typePos, "va_arg requires operand with first class type");
			return mFailed ? null : new Instruction(opcode, type, list);
		case .ExtractElement:
			let vectorPos = Pos;
			let vector = ParseTypedValue();
			Expect(',');
			let index = ParseTypedValue();
			if (!vector.mType.IsVector || !index.mType.IsInteger)
				Error(vectorPos, "invalid extractelement operands");
			return mFailed ? null : new Instruction(opcode, vector.mType.ElementType, vector, index);
		case .InsertElement:
			let vectorPos = Pos;
			let vector = ParseTypedValue();
			Expect(',');
			let element = ParseTypedValue();
			Expect(',');
			let index = ParseTypedValue();
			if (!vector.mType.IsVector || (element.mType != vector.mType.ElementType) || !index.mType.IsInteger)
				Error(vectorPos, "invalid insertelement operands");
			return mFailed ? null : new Instruction(opcode, vector.mType, vector, element, index);
		case .ShuffleVector: return ParseShuffle();
		case .PHI: return ParsePHI(pos);
		case .LandingPad: return ParseLandingPad();
		case .Freeze:
			let value = ParseTypedValue();
			return mFailed ? null : new Instruction(opcode, value.mType, value);
		case .Alloca: return ParseAlloca();
		case .Load: return ParseLoad();
		case .Store: return ParseStore();
		case .AtomicCmpXchg: return ParseCmpXchg();
		case .AtomicRMW: return ParseAtomicRMW();
		case .Fence: return ParseFence();
		case .GetElementPtr: return ParseGEP();
		case .ExtractValue: return ParseExtractValue();
		case .InsertValue: return ParseInsertValue();
		default:
			Error(pos, "expected instruction opcode");
			return null;
		}
	}

	Instruction ParseRet()
	{
		let pos = Pos;
		let type = ParseType(true);
		let value = type.IsVoid ? null : ParseValue(type);
		let expected = mState.mFunc.ReturnType;
		if (type != expected)
			Error(pos, scope $"value doesn't match function result type '{expected}'");
		if (mFailed)
			return null;
		return (value != null) ? new Instruction(.Ret, mContext.VoidType, value) : new Instruction(.Ret, mContext.VoidType);
	}

	Instruction ParseBr()
	{
		let pos = Pos;
		let first = ParseTypedValue();
		if (mFailed)
			return null;
		if (first is BasicBlock)
			return new Instruction(.Br, mContext.VoidType, first);
		if (!first.mType.IsIntegerOf(1))
			Error(pos, "branch condition must have 'i1' type");
		Expect(',');
		let ifTrue = ParseLabel();
		Expect(',');
		let ifFalse = ParseLabel();
		return mFailed ? null : new Instruction(.Br, mContext.VoidType, first, ifTrue, ifFalse);
	}

	Instruction ParseSwitch()
	{
		let pos = Pos;
		let operands = scope List<Value>();
		let condition = ParseTypedValue();
		operands.Add(condition);
		Expect(',');
		operands.Add(ParseLabel());
		Expect('[');
		if (!condition.mType.IsInteger)
			Error(pos, "switch condition must have integer type");
		let seen = scope HashSet<Value>();
		while (!mFailed && !IsPunct(']'))
		{
			let casePos = Pos;
			let value = ParseTypedValue();
			Expect(',');
			let block = ParseLabel();
			if (!seen.Add(value))
				Error(casePos, "duplicate case value in switch");
			if (!(value is ConstantInt))
				Error(casePos, "case value is not a constant integer");
			operands.Add(value);
			operands.Add(block);
		}
		Expect(']');
		return mFailed ? null : new Instruction(.Switch, mContext.VoidType, params operands);
	}

	void ParseLabelList(List<Value> blocks)
	{
		Expect('[');
		if (!IsPunct(']'))
		{
			repeat
			{
				blocks.Add(ParseLabel());
			}
			while (Eat(','));
		}
		Expect(']');
	}

	Instruction ParseIndirectBr()
	{
		let pos = Pos;
		let operands = scope List<Value>();
		let address = ParseTypedValue();
		operands.Add(address);
		if (!address.mType.IsPointer)
			Error(pos, "indirectbr address must have pointer type");
		Expect(',');
		ParseLabelList(operands);
		return mFailed ? null : new Instruction(.IndirectBr, mContext.VoidType, params operands);
	}

	Instruction ParsePadReturn(Opcode opcode)
	{
		ExpectWord("from");
		let pad = ParseValue(mContext.TokenType);
		BasicBlock block = null;
		if (opcode == .CatchRet)
		{
			ExpectWord("to");
			block = ParseLabel();
		}
		else
			block = ParseUnwindDestination();
		if (mFailed)
			return null;
		return (block != null) ? new Instruction(opcode, mContext.VoidType, pad, block) : new Instruction(opcode, mContext.VoidType, pad);
	}

	/// Null for "to caller".
	BasicBlock ParseUnwindDestination()
	{
		ExpectWord("unwind");
		if (!EatWord("to"))
			return ParseLabel();
		ExpectWord("caller");
		return null;
	}

	Value ParseParentPad(bool allowNone)
	{
		ExpectWord("within");
		if ((Kind != .LocalVar) && (Kind != .LocalId) && (!allowNone || !IsWord("none")))
			ErrorHere("expected scope value");
		return ParseValue(mContext.TokenType);
	}

	Instruction ParseCatchSwitch()
	{
		let parent = ParseParentPad(true);
		let handlers = scope List<Value>();
		if (IsPunct('['))
			ParseLabelList(handlers);
		else
			Expect('[');
		if (handlers.IsEmpty)
			ErrorHere("expected type");
		let unwind = ParseUnwindDestination();
		if (mFailed)
			return null;
		let inst = new CatchSwitchInst(mContext.TokenType, parent);
		inst.AddOperands(handlers);
		if (unwind != null)
		{
			inst.AddOperand(unwind);
			inst.mHasUnwindDest = true;
		}
		return inst;
	}

	Instruction ParsePad(Opcode opcode)
	{
		let operands = scope List<Value>();
		operands.Add(ParseParentPad(opcode == .CleanupPad));
		Expect('[');
		while (!mFailed && !IsPunct(']'))
		{
			if (operands.Count > 1)
				Expect(',');
			operands.Add(ParseArgument(ParseType()));
		}
		Expect(']');
		return mFailed ? null : new Instruction(opcode, mContext.TokenType, params operands);
	}

	Value ParseArgument(IRType type) => type.IsMetadata ? ParseMetadataValue() : ParseValue(type);

	Instruction ParseBinary(Opcode opcode, InstFlags flags)
	{
		let pos = Pos;
		let left = ParseTypedValue();
		Expect(',');
		let right = ParseValue(left.mType);
		if (opcode.IsFloatBinaryOp ? !left.mType.IsFPOrFPVector : !left.mType.IsIntOrIntVector)
			Error(pos, "invalid operand type for instruction");
		return mFailed ? null : new Instruction(opcode, left.mType, left, right) { mFlags = flags };
	}

	Instruction ParseCompare(bool isInt, InstFlags flags)
	{
		if (!CmpPredicate.FromName(Word, isInt, let predicate))
		{
			ErrorHere(isInt ? "expected icmp predicate (e.g. 'eq')" : "expected fcmp predicate (e.g. 'oeq')");
			return null;
		}
		Next();
		let pos = Pos;
		let left = ParseTypedValue();
		Expect(',');
		let right = ParseValue(left.mType);
		let type = left.mType;
		if (!isInt && !type.IsFPOrFPVector)
			Error(pos, "fcmp requires floating point operands");
		if (isInt && !type.IsIntOrIntVector && !type.IsPtrOrPtrVector)
			Error(pos, "icmp requires integer operands");
		return mFailed ? null : new CmpInst(predicate, type.WithScalarType(mContext.Int1Type), left, right) { mFlags = flags };
	}

	Instruction ParseCast(Opcode opcode, InstFlags flags)
	{
		let pos = Pos;
		let value = ParseTypedValue();
		ExpectWord("to");
		let type = ParseType();
		if (!mFailed && !ConstantFold.CastIsValid(opcode, value.mType, type))
			Error(pos, scope $"invalid cast opcode for cast from '{value.mType}' to '{type}'");
		return mFailed ? null : new Instruction(opcode, type, value) { mFlags = flags };
	}

	Instruction ParseSelect(int start)
	{
		let flags = ParseFastMathFlags();
		let pos = Pos;
		let condition = ParseTypedValue();
		Expect(',');
		let ifTrue = ParseTypedValue();
		Expect(',');
		let ifFalse = ParseTypedValue();
		if (mFailed)
			return null;
		let type = ifTrue.mType;
		let conditionType = condition.mType;
		if (type != ifFalse.mType)
			Error(pos, "both values to select must have same type");
		else if (type.IsToken)
			Error(pos, "select values cannot have token type");
		else if (!conditionType.ScalarType.IsIntegerOf(1))
			Error(pos, conditionType.IsVector ? "vector select condition element type must be i1" : "select condition must be i1 or <n x i1>");
		else if (conditionType.IsVector && (type.IsVector ? (type.WithScalarType(mContext.Int1Type) != conditionType) : true))
			Error(pos, type.IsVector ? "vector select requires selected vectors to have the same vector length as select condition" :
				"selected values for vector select must be vectors");
		if (mFailed)
			return null;
		let inst = new Instruction(.Select, type, condition, ifTrue, ifFalse);
		return WithFastMath(inst, flags, start, "select");
	}

	Instruction WithFastMath(Instruction inst, InstFlags flags, int pos, StringView kind)
	{
		if ((flags != .None) && !inst.IsFPMathOperator)
		{
			Error(pos, scope $"fast-math-flags specified for {kind} without floating-point scalar or vector return type");
			DeleteDetached(inst);
			return null;
		}
		inst.mFlags |= flags;
		return inst;
	}

	static void DeleteDetached(Instruction inst)
	{
		inst.DropAllReferences();
		delete inst;
	}

	Instruction ParseShuffle()
	{
		let pos = Pos;
		let a = ParseTypedValue();
		Expect(',');
		let b = ParseTypedValue();
		Expect(',');
		let maskValue = ParseTypedValue();
		if (mFailed)
			return null;
		let mask = scope List<int32>();
		if (!GetShuffleMask(a, b, maskValue, mask))
		{
			Error(pos, "invalid shufflevector operands");
			return null;
		}
		return new ShuffleVectorInst(mContext.GetVector(a.mType.ElementType, maskValue.mType.NumElements, a.mType.IsScalableVector), a, b, mask);
	}

	Instruction ParsePHI(int start)
	{
		let flags = ParseFastMathFlags();
		let pos = Pos;
		let type = ParseType();
		if (!type.IsFirstClass)
			Error(pos, "phi node must have first class type");
		let operands = scope List<Value>();
		if (IsPunct('['))
		{
			repeat
			{
				// The comma belonged to an attachment.
				if (Kind == .MetadataVar)
					break;
				Expect('[');
				operands.Add(ParseValue(type));
				Expect(',');
				operands.Add(ParseValue(mContext.LabelType));
				Expect(']');
			}
			while (EatListComma());
		}
		if (mFailed)
			return null;
		let inst = new PHINode(type, operands.Count / 2);
		inst.AddOperands(operands);
		return WithFastMath(inst, flags, start, "phi");
	}

	/// Eats a comma unless metadata attachments follow it.
	bool EatListComma()
	{
		if (!IsPunct(','))
			return false;
		let comma = mLex.mToken;
		Next();
		if (Kind != .MetadataVar)
			return true;
		mLex.Rewind(comma);
		return false;
	}

	Instruction ParseLandingPad()
	{
		let type = ParseType();
		let isCleanup = EatWord("cleanup");
		let clauses = scope List<Value>();
		while (IsWord("catch") || IsWord("filter"))
		{
			let isCatch = TakeWord() == "catch";
			let pos = Pos;
			let clause = ParseTypedValue();
			if (isCatch == clause.mType.IsArray)
				Error(pos, isCatch ? "'catch' clause has an invalid type" : "'filter' clause has an invalid type");
			if (!(clause is Constant))
				Error(pos, "clause argument must be a constant");
			clauses.Add(clause);
		}
		if (mFailed)
			return null;
		let inst = new LandingPadInst(type);
		inst.mCleanup = isCleanup;
		inst.AddOperands(clauses);
		return inst;
	}

	struct CallArg
	{
		public int mPos;
		public Value mValue;
		public AttributeSet mAttributes;
	}

	void ParseCallArguments(List<CallArg> args, bool isMustTail)
	{
		let inVarArg = mState.mFunc.FunctionType.mVarArg;
		Expect('(');
		while (!mFailed && !IsPunct(')'))
		{
			if (!args.IsEmpty)
				Expect(',');
			if (Kind == .Ellipsis)
			{
				if (!isMustTail)
					ErrorHere("unexpected ellipsis in argument list for non-musttail call");
				else if (!inVarArg)
					ErrorHere("unexpected ellipsis in argument list for musttail call in non-varargs function");
				Next();
				Expect(')');
				return;
			}
			CallArg arg = .() { mPos = Pos };
			let type = ParseType();
			if (!type.IsFirstClass || type.IsLabel)
				Error(arg.mPos, "invalid type for function argument");
			if (!type.IsMetadata)
				arg.mAttributes = ParseParamAttributes(true);
			arg.mValue = ParseArgument(type);
			args.Add(arg);
		}
		if (isMustTail && inVarArg)
			ErrorHere("expected '...' at end of argument list for musttail call in varargs function");
		Expect(')');
	}

	class Bundle
	{
		public StringView mTag;
		public List<Value> mInputs = new .() ~ delete _;
	}

	void ParseBundles(List<Bundle> bundles)
	{
		let pos = Pos;
		if (!Eat('['))
			return;
		while (!mFailed && !IsPunct(']'))
		{
			if (!bundles.IsEmpty)
				Expect(',');
			let bundle = new Bundle();
			bundles.Add(bundle);
			bundle.mTag = ParseString();
			Expect('(');
			while (!mFailed && !IsPunct(')'))
			{
				if (!bundle.mInputs.IsEmpty)
					Expect(',');
				bundle.mInputs.Add(ParseArgument(ParseType()));
			}
			Expect(')');
		}
		if (bundles.IsEmpty)
			Error(pos, "operand bundle set must not be empty");
		Expect(']');
	}

	Instruction ParseCall(int pos, Opcode opcode, TailCallKind tailKind)
	{
		let flags = (opcode == .Call) ? ParseFastMathFlags() : InstFlags.None;
		let convention = ParseCallingConvention();
		let returnAttributes = ParseParamAttributes(false);
		let addressSpace = (opcode == .CallBr) ? 0 : ParseOptionalAddressSpace(mModule.mDataLayout.mProgramAddressSpace);
		let typePos = Pos;
		var type = ParseType(true);
		let calleeRef = scope ValueRef();
		ParseValueRef(calleeRef, null);
		let args = scope List<CallArg>();
		ParseCallArguments(args, tailKind == .MustTail);
		let attributes = scope AttrBuilder();
		let groups = scope List<uint64>();
		ParseFunctionAttributes(attributes, groups);
		let bundles = scope List<Bundle>();
		defer { ClearAndDeleteItems!(bundles); }
		ParseBundles(bundles);
		let destinations = scope List<Value>();
		if (opcode != .Call)
		{
			ExpectWord("to");
			destinations.Add(ParseLabel());
			if (opcode == .Invoke)
			{
				ExpectWord("unwind");
				destinations.Add(ParseLabel());
			}
			else
				ParseLabelList(destinations);
		}
		if (mFailed)
			return null;

		if (!type.IsFunction)
		{
			if (!IsReturnType(type))
			{
				Error(typePos, "Invalid result type for LLVM function");
				return null;
			}
			let types = scope List<IRType>();
			for (let arg in args)
				types.Add(arg.mValue.mType);
			type = mContext.GetFunction(type, types);
		}
		calleeRef.mFunctionType = type;
		let callee = Convert(mContext.GetPointer(addressSpace), calleeRef, mState);
		let values = scope List<Value>();
		for (let arg in args)
		{
			let index = @arg.Index;
			if ((index >= type.NumParams) && !type.mVarArg)
				Error(arg.mPos, "too many arguments specified");
			else if ((index < type.NumParams) && (type.GetParam(index) != arg.mValue.mType))
				Error(arg.mPos, scope $"argument is not of expected type '{type.GetParam(index)}'");
			values.Add(arg.mValue);
		}
		if (args.Count < type.NumParams)
			Error(pos, "not enough parameters specified for call");
		if (calleeRef.mKind == .GlobalName)
		{
			if ((calleeRef.mText == "llvm.dbg.value") || (calleeRef.mText == "llvm.dbg.declare") || (calleeRef.mText == "llvm.dbg.assign"))
			{
				if (mSeenNewDebugInfo)
					Error(pos, "llvm.dbg intrinsic should not appear in a module using non-intrinsic debug info");
				mSeenOldDebugInfo = true;
			}
		}
		if (mFailed)
			return null;

		let call = new CallBase(opcode, type, callee, values);
		if (!destinations.IsEmpty)
			call.AddDestinations(params destinations);
		for (let bundle in bundles)
			call.AddBundle(bundle.mTag, bundle.mInputs);
		call.mTailKind = tailKind;
		call.mCallingConv = convention;
		call.mAttributes.mFn = attributes.Build(mContext);
		call.mAttributes.mRet = returnAttributes;
		for (let arg in args)
		{
			if (arg.mAttributes != null)
				call.mAttributes.SetParam(@arg.Index, arg.mAttributes);
		}
		if (WithFastMath(call, flags, pos, "call") == null)
			return null;
		UseGroups(call, groups);
		return call;
	}

	Instruction ParseAlloca()
	{
		let inAlloca = EatWord("inalloca");
		let swiftError = EatWord("swifterror");
		let typePos = Pos;
		let type = ParseType();
		if (!IsPointee(type) || type.IsFunction)
			Error(typePos, "invalid type for alloca");
		Value count = null;
		uint64 align = 0;
		int addressSpace = 0;
		int stage = 0;
		while (EatListComma())
		{
			// The size, the alignment and the address space come in this order.
			if (IsWord("align") && (stage < 2))
			{
				align = ParseOptionalAlignment();
				stage = 2;
			}
			else if (IsWord("addrspace") && (stage < 3))
			{
				addressSpace = ParseOptionalAddressSpace();
				stage = 3;
			}
			else if (stage == 0)
			{
				stage = 1;
				let pos = Pos;
				count = ParseTypedValue();
				if (!count.mType.IsInteger)
					Error(pos, "element count must have integer type");
			}
			else
				ErrorHere("expected metadata after comma");
		}
		if (!mFailed && (align == 0))
		{
			if (!type.IsSized)
				Error(typePos, "Cannot allocate unsized type");
			else
				align = mModule.mDataLayout.PreferredAlign(type);
		}
		if (mFailed)
			return null;
		if (count == null)
			count = mContext.GetInt(mContext.Int32Type, 1);
		let inst = new AllocaInst(mContext.GetPointer(addressSpace), type, count, align);
		inst.mInAlloca = inAlloca;
		inst.mSwiftError = swiftError;
		return inst;
	}

	struct AtomicInfo
	{
		public StringView mScope;
		public bool mHasScope;
		public AtomicOrdering mOrdering;
		public AtomicOrdering mFailureOrdering;
		public uint64 mAlign;

		public void Apply(MemoryInst inst)
		{
			inst.mAlign = mAlign;
			inst.mOrdering = mOrdering;
			inst.mFailureOrdering = mFailureOrdering;
			if (mHasScope)
				inst.mSyncScope = new .(mScope);
		}
	}

	AtomicOrdering ParseOrdering()
	{
		if ((Kind == .Keyword) && AtomicOrdering.FromName(mLex.mToken.mText, let ordering))
		{
			Next();
			return ordering;
		}
		ErrorHere("Expected ordering on atomic instruction");
		return .NotAtomic;
	}

	void ParseScopeAndOrdering(ref AtomicInfo info)
	{
		if (EatWord("syncscope"))
		{
			Expect('(');
			info.mScope = ParseString();
			// The empty name is the system scope.
			info.mHasScope = !info.mScope.IsEmpty;
			Expect(')');
		}
		info.mOrdering = ParseOrdering();
	}

	void ParseCommaAlign(ref AtomicInfo info)
	{
		while (EatListComma())
		{
			if (!IsWord("align"))
				ErrorHere("expected metadata or 'align'");
			info.mAlign = ParseOptionalAlignment();
		}
	}

	Instruction ParseLoad()
	{
		let isAtomic = EatWord("atomic");
		let flags = ParseFlag("volatile", .Volatile);
		let typePos = Pos;
		let type = ParseType();
		Expect(',');
		let pos = Pos;
		let pointer = ParseTypedValue();
		AtomicInfo info = default;
		if (isAtomic)
			ParseScopeAndOrdering(ref info);
		ParseCommaAlign(ref info);
		if (mFailed)
			return null;
		if (!pointer.mType.IsPointer || !type.IsFirstClass)
			Error(pos, "load operand must be a pointer to a first class type");
		else if (isAtomic && (info.mAlign == 0))
			Error(pos, "atomic load must have explicit non-zero alignment");
		else if ((info.mOrdering == .Release) || (info.mOrdering == .AcquireRelease))
			Error(pos, "atomic load cannot use Release ordering");
		else if (info.mAlign == 0)
		{
			if (!type.IsSized)
				Error(typePos, "loading unsized types is not allowed");
			else
				info.mAlign = mModule.mDataLayout.ABIAlign(type);
		}
		if (mFailed)
			return null;
		let inst = new MemoryInst(.Load, type, pointer) { mFlags = flags };
		info.Apply(inst);
		return inst;
	}

	Instruction ParseStore()
	{
		let isAtomic = EatWord("atomic");
		let flags = ParseFlag("volatile", .Volatile);
		let pos = Pos;
		let value = ParseTypedValue();
		Expect(',');
		let pointerPos = Pos;
		let pointer = ParseTypedValue();
		AtomicInfo info = default;
		if (isAtomic)
			ParseScopeAndOrdering(ref info);
		ParseCommaAlign(ref info);
		if (mFailed)
			return null;
		if (!pointer.mType.IsPointer)
			Error(pointerPos, "store operand must be a pointer");
		else if (!value.mType.IsFirstClass || value.mType.IsLabel)
			Error(pos, "store operand must be a first class value");
		else if (isAtomic && (info.mAlign == 0))
			Error(pos, "atomic store must have explicit non-zero alignment");
		else if ((info.mOrdering == .Acquire) || (info.mOrdering == .AcquireRelease))
			Error(pos, "atomic store cannot use Acquire ordering");
		else if (info.mAlign == 0)
		{
			if (!value.mType.IsSized)
				Error(pos, "storing unsized types is not allowed");
			else
				info.mAlign = mModule.mDataLayout.ABIAlign(value.mType);
		}
		if (mFailed)
			return null;
		let inst = new MemoryInst(.Store, mContext.VoidType, value, pointer) { mFlags = flags };
		info.Apply(inst);
		return inst;
	}

	Instruction ParseCmpXchg()
	{
		let isWeak = EatWord("weak");
		let flags = ParseFlag("volatile", .Volatile);
		let pos = Pos;
		let pointer = ParseTypedValue();
		Expect(',');
		let expected = ParseTypedValue();
		Expect(',');
		let valuePos = Pos;
		let value = ParseTypedValue();
		AtomicInfo info = default;
		ParseScopeAndOrdering(ref info);
		info.mFailureOrdering = ParseOrdering();
		ParseCommaAlign(ref info);
		if (mFailed)
			return null;
		if (info.mOrdering == .Unordered)
			ErrorHere("invalid cmpxchg success ordering");
		else if ((info.mFailureOrdering == .Unordered) || (info.mFailureOrdering == .Release) || (info.mFailureOrdering == .AcquireRelease))
			ErrorHere("invalid cmpxchg failure ordering");
		else if (!pointer.mType.IsPointer)
			Error(pos, "cmpxchg operand must be a pointer");
		else if (expected.mType != value.mType)
			Error(valuePos, "compare value and new value type do not match");
		else if (!value.mType.IsFirstClass)
			Error(valuePos, "cmpxchg operand must be a first class value");
		if (mFailed)
			return null;
		if (info.mAlign == 0)
			info.mAlign = DefaultAtomicAlign(valuePos, value.mType);
		if (mFailed)
			return null;
		let type = mContext.GetStruct(scope IRType[](value.mType, mContext.Int1Type));
		let inst = new MemoryInst(.AtomicCmpXchg, type, pointer, expected, value) { mFlags = flags };
		inst.mWeak = isWeak;
		info.Apply(inst);
		return inst;
	}

	/// Atomic operations are aligned to their size unless they say otherwise.
	uint64 DefaultAtomicAlign(int pos, IRType type)
	{
		let size = type.IsSized ? mModule.mDataLayout.StoreSize(type) : 0;
		if (!MathExtras.IsPowerOf2(size))
			Error(pos, "atomic operand must have a power-of-two size");
		return size;
	}

	Instruction ParseAtomicRMW()
	{
		let flags = ParseFlag("volatile", .Volatile);
		if (!RMWOperation.FromName(Word, let operation))
		{
			ErrorHere("expected binary operation in atomicrmw");
			return null;
		}
		Next();
		let pos = Pos;
		let pointer = ParseTypedValue();
		Expect(',');
		let valuePos = Pos;
		let value = ParseTypedValue();
		AtomicInfo info = default;
		ParseScopeAndOrdering(ref info);
		ParseCommaAlign(ref info);
		if (mFailed)
			return null;
		let type = value.mType;
		if (info.mOrdering == .Unordered)
			ErrorHere("atomicrmw cannot be unordered");
		else if (!pointer.mType.IsPointer)
			Error(pos, "atomicrmw operand must be a pointer");
		else if (type.IsScalableVector)
			Error(valuePos, "atomicrmw operand may not be scalable");
		else if ((operation == .Xchg) && !type.IsInteger && !type.IsFloatingPoint && !type.IsPointer)
			Error(valuePos, "atomicrmw xchg operand must be an integer, floating point, or pointer type");
		else if (operation.IsFloat && !type.IsFPOrFPVector)
			Error(valuePos, scope $"atomicrmw {operation.Name} operand must be a floating point type");
		else if (!operation.IsFloat && (operation != .Xchg) && !type.IsInteger)
			Error(valuePos, scope $"atomicrmw {operation.Name} operand must be an integer");
		if (mFailed)
			return null;
		let size = mModule.mDataLayout.StoreSize(type);
		if (!MathExtras.IsPowerOf2(size))
		{
			Error(valuePos, "atomicrmw operand must be power-of-two byte-sized integer");
			return null;
		}
		if (info.mAlign == 0)
			info.mAlign = size;
		let inst = new MemoryInst(.AtomicRMW, type, pointer, value) { mFlags = flags };
		inst.mOperation = operation;
		info.Apply(inst);
		return inst;
	}

	Instruction ParseFence()
	{
		AtomicInfo info = default;
		ParseScopeAndOrdering(ref info);
		if (info.mOrdering == .Unordered)
			ErrorHere("fence cannot be unordered");
		if (info.mOrdering == .Monotonic)
			ErrorHere("fence cannot be monotonic");
		if (mFailed)
			return null;
		let inst = new MemoryInst(.Fence, mContext.VoidType);
		info.Apply(inst);
		return inst;
	}

	Instruction ParseGEP()
	{
		let flags = ParseGEPFlags();
		let type = ParseType();
		Expect(',');
		let pos = Pos;
		let operands = scope List<Value>();
		let pointer = ParseTypedValue();
		operands.Add(pointer);
		if (!pointer.mType.IsPtrOrPtrVector)
			Error(pos, "base of getelementptr must be a pointer");
		var vectorType = pointer.mType.IsVector ? pointer.mType.WithScalarType(mContext.Int1Type) : null;
		while (EatListComma())
		{
			let indexPos = Pos;
			let index = ParseTypedValue();
			if (!index.mType.IsIntOrIntVector)
				Error(indexPos, "getelementptr index must be an integer");
			else if (index.mType.IsVector)
			{
				let shape = index.mType.WithScalarType(mContext.Int1Type);
				if ((vectorType != null) && (vectorType != shape))
					Error(indexPos, "getelementptr vector index has a wrong number of elements");
				vectorType = shape;
			}
			operands.Add(index);
		}
		if (mFailed)
			return null;
		if ((operands.Count > 1) && !type.IsSized)
			Error(pos, "base element of getelementptr must be sized");
		else if (type.IsStruct && IsScalable(type))
			Error(pos, "getelementptr cannot target structure that contains scalable vector type");
		else if (GetElementPtrInst.GetIndexedType(type, operands) == null)
			Error(pos, "invalid getelementptr indices");
		if (mFailed)
			return null;
		return new GetElementPtrInst(mContext.GetGEPType(pointer, operands), type, params operands) { mFlags = flags };
	}

	void ParseIndexList(List<uint32> indices)
	{
		if (!IsPunct(','))
			ErrorHere("expected ',' as start of index list");
		while (EatListComma())
			indices.Add(ParseUInt32());
		if (indices.IsEmpty)
			ErrorHere("expected index");
	}

	Instruction ParseExtractValue()
	{
		let pos = Pos;
		let aggregate = ParseTypedValue();
		let indices = scope List<uint32>();
		ParseIndexList(indices);
		if (mFailed)
			return null;
		if (!aggregate.mType.IsAggregate)
		{
			Error(pos, "extractvalue operand must be aggregate type");
			return null;
		}
		let type = ValueIndexInst.GetIndexedType(aggregate.mType, indices);
		if (type == null)
		{
			Error(pos, "invalid indices for extractvalue");
			return null;
		}
		return new ValueIndexInst(.ExtractValue, type, indices, aggregate);
	}

	Instruction ParseInsertValue()
	{
		let pos = Pos;
		let aggregate = ParseTypedValue();
		Expect(',');
		let valuePos = Pos;
		let value = ParseTypedValue();
		let indices = scope List<uint32>();
		ParseIndexList(indices);
		if (mFailed)
			return null;
		if (!aggregate.mType.IsAggregate)
		{
			Error(pos, "insertvalue operand must be aggregate type");
			return null;
		}
		let type = ValueIndexInst.GetIndexedType(aggregate.mType, indices);
		if (type == null)
			Error(pos, "invalid indices for insertvalue");
		else if (type != value.mType)
			Error(valuePos, scope $"insertvalue operand and field disagree in type: '{value.mType}' instead of '{type}'");
		return mFailed ? null : new ValueIndexInst(.InsertValue, aggregate.mType, indices, aggregate, value);
	}

	// Use lists

	void ParseUseListIndexes(List<uint32> indexes)
	{
		let pos = Pos;
		Expect('{');
		if (IsPunct('}'))
			ErrorHere("expected non-empty list of uselistorder indexes");
		repeat
		{
			indexes.Add(ParseUInt32());
		}
		while (Eat(','));
		Expect('}');
		if (mFailed)
			return;
		if (indexes.Count < 2)
		{
			Error(pos, "expected >= 2 uselistorder indexes");
			return;
		}
		let seen = scope bool[indexes.Count];
		bool isOrdered = true;
		for (let index in indexes)
		{
			if ((index >= indexes.Count) || seen[index])
			{
				Error(pos, "expected distinct uselistorder indexes in range [0, size)");
				return;
			}
			seen[index] = true;
			if (index != @index.Index)
				isOrdered = false;
		}
		if (isOrdered)
			Error(pos, "expected uselistorder indexes to change the order");
	}

	void SortUses(int pos, Value value, List<uint32> indexes)
	{
		if (mFailed || !value.TracksUses)
			return;
		let uses = scope List<Use*>();
		value.GetOrderedUses(uses);
		let count = uses.Count;
		if (count == 0)
			Error(pos, "value has no uses");
		else if (count == 1)
			Error(pos, "value only has one use");
		else if (count != indexes.Count)
			Error(pos, scope $"wrong number of indexes, expected {count}");
		else
			value.SortUses(indexes);
	}

	void ParseUseListOrder()
	{
		let pos = Pos;
		ExpectWord("uselistorder");
		let type = ParseType();
		let value = (mState != null) ? ParseValue(type) : ParseConstant(type);
		Expect(',');
		let indexes = scope List<uint32>();
		ParseUseListIndexes(indexes);
		SortUses(pos, value, indexes);
	}

	void ParseUseListOrderBB()
	{
		let pos = Pos;
		Next();
		let func = scope ValueRef();
		let label = scope ValueRef();
		ParseValueRef(func, null);
		Expect(',');
		ParseValueRef(label, null);
		Expect(',');
		let indexes = scope List<uint32>();
		ParseUseListIndexes(indexes);
		if (mFailed)
			return;
		let target = func.IsGlobal ? FindGlobal(func) as IRFunction : null;
		if (target == null)
			Error(func.mPos, "expected function name in uselistorder_bb");
		else if (target.IsDeclaration)
			Error(func.mPos, "invalid declaration in uselistorder_bb");
		else if (label.mKind == .LocalId)
			Error(label.mPos, "invalid numeric label in uselistorder_bb");
		else if (label.mKind != .LocalName)
			Error(label.mPos, "expected basic block name in uselistorder_bb");
		if (mFailed)
			return;
		let block = target.mSymbols.Lookup(label.mText) as BasicBlock;
		if (block == null)
			Error(label.mPos, "expected basic block in uselistorder_bb");
		else
			SortUses(pos, block, indexes);
	}
}
