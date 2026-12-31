// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MIRParser/MIParser.cpp
using System;
using System.Collections;
using BeefLLVM.AsmParser;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// The names that a target gives to its things in machine IR.
class MIRTargetNames
{
	public readonly TargetSubtargetInfo mSubtarget;
	List<String> mTexts = new .() ~ DeleteContainerAndItems!(_);
	public Dictionary<StringView, MCRegister> mRegisters = new .() ~ delete _;
	public Dictionary<StringView, int> mOpcodes = new .() ~ delete _;
	public Dictionary<StringView, uint8*> mMasks = new .() ~ delete _;
	public Dictionary<StringView, int> mSubRegIndices = new .() ~ delete _;
	public Dictionary<StringView, TargetRegisterClass> mClasses = new .() ~ delete _;
	public Dictionary<StringView, RegisterBank> mBanks = new .() ~ delete _;

	public this(TargetSubtargetInfo subtarget)
	{
		mSubtarget = subtarget;
		let registerInfo = subtarget.RegisterInfo;
		mRegisters["noreg"] = 0;
		for (int i < registerInfo.NumRegisters)
			mRegisters[Lower(registerInfo.GetName((.)i))] = (.)i;
		let instrInfo = subtarget.InstrInfo;
		for (int i < instrInfo.mInstructions.NumOpcodes)
			mOpcodes[instrInfo.GetName(i)] = i;
		for (int i < registerInfo.NumMasks)
		{
			let (name, mask) = registerInfo.GetMask(i);
			mMasks[Lower(name)] = mask;
		}
		for (int i = 1; i < registerInfo.NumSubRegIndices; i++)
			mSubRegIndices[registerInfo.GetSubRegIndexName(i)] = i;
		for (int i < registerInfo.NumRegClasses)
			mClasses[Lower(registerInfo.GetRegClass(i).mName)] = registerInfo.GetRegClass(i);
		for (let bank in subtarget.RegBankInfo.Banks)
			mBanks[Lower(bank.mName)] = bank;
	}

	StringView Lower(StringView name)
	{
		let text = new String(name)..ToLower();
		mTexts.Add(text);
		return text;
	}
}

/// What is known about a virtual register while a function is read.
class MIRVirtualRegister
{
	public enum Kind : uint8
	{
		case Unknown, Normal, Generic, Bank;
	}

	public Kind mKind;
	/// Whether the class or bank was given.
	public bool mIsExplicit;
	public TargetRegisterClass mClass;
	public RegisterBank mBank;
	public Register mRegister;
	public Register mPreferred;
}

/// Parses the text of instructions, and other short texts in a machine function that refer to the same things.
class MIParser
{
	public readonly MachineFunction mFunc;
	readonly MachineRegisterInfo mRegInfo;
	readonly MIRTargetNames mNames;
	readonly IRSlots mSlots;
	/// Knows the numbers of values in functions.
	readonly AsmWriter mNumbers;

	// What the numbers in the text of the function stand for

	public Dictionary<uint32, MachineBasicBlock> mBlocks = new .() ~ delete _;
	public Dictionary<uint32, MIRVirtualRegister> mVirtual = new .() ~ DeleteDictionaryAndValues!(_);
	public Dictionary<String, MIRVirtualRegister> mNamedVirtual = new .() ~ DeleteDictionaryAndKeysAndValues!(_);
	public Dictionary<uint32, int> mFixedStackObjects = new .() ~ delete _;
	public Dictionary<uint32, int> mStackObjects = new .() ~ delete _;
	public Dictionary<uint32, int> mConstants = new .() ~ delete _;
	public Dictionary<uint32, int> mJumpTables = new .() ~ delete _;
	/// Unnamed values of the IR function, made when needed.
	Dictionary<uint32, Value> mValues ~ delete _;

	MILexer mLex ~ delete _;
	List<MachineOperand> mOperands = new .() ~ delete _;
	/// The begin and the end of each operand, and the definition it is tied to or -1.
	List<(int mBegin, int mEnd, int mTiedDef)> mPlaces = new .() ~ delete _;

	public this(MachineFunction func, MIRTargetNames names, IRSlots slots, AsmWriter numbers)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mNames = names;
		mSlots = slots;
		mNumbers = numbers;
	}

	// Errors, all functions return false for them

	public StringView Error => mLex.mError;
	/// In the text that was parsed last.
	public int ErrorPos => mLex.mErrorPos;

	bool Fail(StringView message) => Fail(mLex.mToken.mPos, message);
	bool Fail(int pos, StringView message)
	{
		mLex.Fail(pos, message);
		return false;
	}

	// Tokens

	void Start(StringView text)
	{
		delete mLex;
		mLex = new .(text);
		mLex.Next();
	}

	ref MIToken Token => ref mLex.mToken;
	/// All characters of the token.
	StringView Range => mLex.Source.Substring(Token.mPos, Token.mEnd - Token.mPos);
	bool Is(MIToken.Kind kind) => Token.mKind == kind;
	bool IsWord(StringView word) => (Token.mKind == .Keyword) && (Token.mText == word);
	bool IsName(StringView name) => (Token.mKind == .Identifier) && (Token.mText == name);
	void Next() => mLex.Next();

	bool Eat(MIToken.Kind kind)
	{
		if (Token.mKind != kind)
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

	bool Expect(MIToken.Kind kind)
	{
		if (Eat(kind))
			return true;
		StringView name;
		switch (kind)
		{
		case .Comma: name = "','";
		case .Equal: name = "'='";
		case .Colon: name = "':'";
		case .LParen: name = "'('";
		case .RParen: name = "')'";
		default: name = "<unknown token>";
		}
		return Fail(scope $"expected {name}");
	}

	/// The end of a text that stands on its own.
	bool ExpectEnd(StringView what) => Is(.Eof) || Fail(scope $"expected end of string after {what}");

	// Numbers

	/// The absolute value of a decimal number. False if it needs more than 64 bits.
	static bool ParseDigits(StringView digits, out uint64 value)
	{
		value = 0;
		for (let c in digits)
		{
			if (c == '-')
				continue;
			let digit = (uint64)(c - '0');
			if (value > (uint64.MaxValue - digit) / 10)
				return false;
			value = value * 10 + digit;
		}
		return true;
	}

	bool IsNegative => Token.mNumber.StartsWith('-');

	bool GetUInt64(out uint64 value)
	{
		value = 0;
		if (Is(.HexLiteral))
		{
			let digits = Token.mText.Substring(2)..TrimStart('0');
			if (digits.Length > 16)
				return Fail("expected 64-bit integer (too large)");
			for (let c in digits)
				value = value << 4 | (uint64)StringExtras.DigitValue(c);
			return true;
		}
		return !Token.mNumber.IsEmpty && (ParseDigits(Token.mNumber, out value) || Fail("expected 64-bit integer (too large)"));
	}

	bool GetUInt32(out uint32 result)
	{
		result = 0;
		uint64 value = 0;
		if (Is(.HexLiteral) ? (Token.mText.Substring(2)..TrimStart('0').Length > 8) :
			(IsNegative || !ParseDigits(Token.mNumber, out value) || (value > uint32.MaxValue)))
			return Fail("expected 32-bit integer (too large)");
		if (!GetUInt64(out value))
			return false;
		result = (.)value;
		return true;
	}

	/// The signed value of the integer token.
	bool GetInt64(out int64 result)
	{
		result = 0;
		if (!ParseDigits(Token.mNumber, let value))
			return false;
		if (value > (IsNegative ? 1uL << 63 : (uint64)int64.MaxValue))
			return false;
		result = IsNegative ? 0 &- (int64)value : (int64)value;
		return true;
	}

	// Entry points

	/// Creates the blocks and leaves their contents for ParseInstructions.
	public bool ParseBlockDefinitions(StringView text)
	{
		Start(text);
		while (Is(.Newline))
			Next();
		if (Token.IsErrorOrEof)
			return !Is(.Error);
		if (!Is(.BlockLabel))
			return Fail("expected a basic block definition before instructions");
		int depth = 0;
		repeat
		{
			if (!ParseBlockDefinition())
				return false;
			// Skip until the next definition of a block.
			bool isAfterNewline = false;
			while (true)
			{
				if ((Is(.BlockLabel) && isAfterNewline) || Token.IsErrorOrEof)
					break;
				if (Is(.BlockLabel))
					return Fail("basic block definition should be located at the start of the line");
				if (Eat(.Newline))
				{
					isAfterNewline = true;
					continue;
				}
				isAfterNewline = false;
				if (Is(.LBrace))
					depth++;
				if (Is(.RBrace))
				{
					if (depth == 0)
						return Fail("extraneous closing brace ('}')");
					depth--;
				}
				Next();
			}
			// Only the end of the text or the next block can be here.
			if (!Is(.Error) && (depth != 0))
				return Fail("expected '}'");
		}
		while (!Token.IsErrorOrEof);
		return !Is(.Error);
	}

	/// Fills the blocks.
	public bool ParseInstructions(StringView text)
	{
		Start(text);
		while (Is(.Newline))
			Next();
		if (Token.IsErrorOrEof)
			return !Is(.Error);
		MachineBasicBlock fallsThrough = null;
		repeat
		{
			if (!ParseBlockReference(let block))
				return false;
			if (fallsThrough != null)
			{
				if (!fallsThrough.IsSuccessor(block))
					fallsThrough.AddSuccessor(block);
				fallsThrough.NormalizeProbabilities();
				fallsThrough = null;
			}
			if (!ParseBlock(block, ref fallsThrough))
				return false;
		}
		while (!Is(.Eof));
		return true;
	}

	public bool ParseBlockAlone(StringView text, out MachineBasicBlock block)
	{
		block = null;
		Start(text);
		if (!Is(.Block))
			return Fail("expected a machine basic block reference");
		if (!ParseBlockReference(out block))
			return false;
		Next();
		return ExpectEnd("the machine basic block reference");
	}

	public bool ParseNamedRegisterAlone(StringView text, out MCRegister register)
	{
		register = 0;
		Start(text);
		if (!Is(.NamedRegister))
			return Fail("expected a named register");
		if (!ParseNamedRegister(out register))
			return false;
		Next();
		return ExpectEnd("the register reference");
	}

	public bool ParseVirtualRegisterAlone(StringView text, out MIRVirtualRegister info)
	{
		info = null;
		Start(text);
		if (!Is(.VirtualRegister))
			return Fail("expected a virtual register");
		if (!ParseVirtualRegister(out info))
			return false;
		Next();
		return ExpectEnd("the register reference");
	}

	public bool ParseRegisterAlone(StringView text, out Register register)
	{
		register = .None;
		Start(text);
		if (!Is(.NamedRegister) && !Is(.VirtualRegister))
			return Fail("expected either a named or virtual register");
		if (!ParseRegister(out register, ?))
			return false;
		Next();
		return ExpectEnd("the register reference");
	}

	public bool ParseStackObjectAlone(StringView text, out int index)
	{
		index = 0;
		Start(text);
		if (!Is(.StackObject))
			return Fail("expected a stack object");
		return ParseStackIndex(out index) && ExpectEnd("the stack object reference");
	}

	public bool ParseNodeAlone(StringView text, out MDNode node)
	{
		node = null;
		Start(text);
		if (!Is(.Exclaim) && !IsMetadata("DIExpression") && !IsMetadata("DILocation"))
			return Fail("expected a metadata node");
		return ParseNode(out node) && ExpectEnd("the metadata node");
	}

	// Blocks

	public MIRVirtualRegister GetVirtual(uint32 number)
	{
		if (!mVirtual.TryGetValue(number, var info))
		{
			info = new .() { mRegister = mRegInfo.CreateIncomplete() };
			mVirtual[number] = info;
		}
		return info;
	}

	MIRVirtualRegister GetNamedVirtual(StringView name)
	{
		if (mNamedVirtual.TryGetValueAlt(name, let known))
			return known;
		let info = new MIRVirtualRegister() { mRegister = mRegInfo.CreateIncomplete(name) };
		mNamedVirtual[new .(name)] = info;
		return info;
	}

	bool ParseSectionID(out MBBSectionID section)
	{
		section = .(.Default);
		Next();
		if (Is(.Integer))
		{
			if (!GetUInt32(let number))
				return Fail("Unknown Section ID");
			section = .(.Default, (.)number);
		}
		else if (Token.mText == "Exception")
			section = .(.Exception);
		else if (Token.mText == "Cold")
			section = .(.Cold);
		else
			return Fail("Unknown Section ID");
		Next();
		return true;
	}

	bool ParseBlockID(out UniqueBBID id)
	{
		id = default;
		Next();
		if (!GetUInt32(let number))
			return Fail("Unknown BB ID");
		id.mBase = (.)number;
		Next();
		if (Is(.Integer))
		{
			if (!GetUInt32(let clone))
				return Fail("Unknown Clone ID");
			id.mClone = (.)clone;
			Next();
		}
		return true;
	}

	bool ParseBlockDefinition()
	{
		if (!GetUInt32(let id))
			return false;
		let place = Token.mPos;
		let name = Token.mText;
		Next();
		let block = mFunc.CreateBlock(null, .());
		mFunc.InsertBlock(block);
		bool hasID = false;
		if (Eat(.LParen))
		{
			repeat
			{
				if (EatWord("machine-block-address-taken"))
					block.mIsMachineBlockAddressTaken = true;
				else if (EatWord("ir-block-address-taken"))
				{
					if (!Is(.IRBlock) && !Is(.NamedIRBlock))
						return Fail("expected basic block after 'ir_block_address_taken'");
					if (!ParseIRBlock(mFunc.mSource, out block.mAddressTakenSource))
						return false;
				}
				else if (EatWord("landing-pad"))
					block.mIsEHPad = true;
				else if (EatWord("inlineasm-br-indirect-target"))
					block.mIsInlineAsmBrIndirectTarget = true;
				else if (EatWord("ehfunclet-entry"))
					block.mIsEHFuncletEntry = true;
				else if (EatWord("ehscope-entry"))
					block.mIsEHScopeEntry = true;
				else if (IsWord("align"))
				{
					if (!ParseAlignment(out block.mAlign))
						return false;
				}
				else if (Is(.IRBlock) || Is(.NamedIRBlock))
				{
					if (!ParseIRBlock(mFunc.mSource, out block.mSource))
						return false;
				}
				else if (IsWord("bbsections"))
				{
					if (!ParseSectionID(out block.mSection))
						return false;
					mFunc.mHasSections = true;
				}
				else if (IsWord("bb_id"))
				{
					if (!ParseBlockID(let blockID))
						return false;
					hasID = true;
					// Only an option that asks for an address map keeps the number.
					if (mFunc.HasUniqueBlockIDs)
						block.mUniqueID = blockID;
				}
				else if (EatWord("call-frame-size"))
				{
					if (!GetUInt32(let size))
						return Fail("Unknown call frame size");
					block.mCallFrameSize = (.)size;
					Next();
				}
			}
			while (Eat(.Comma));
			if (!Expect(.RParen))
				return false;
		}
		if (!hasID)
			mFunc.AssignUniqueID(block);
		if (!Expect(.Colon))
			return false;
		if (!name.IsEmpty)
		{
			block.mSource = mFunc.mSource.mSymbols.Lookup(name) as BasicBlock;
			if (block.mSource == null)
				return Fail(place, scope $"basic block '{name}' is not defined in the function '{mFunc.mSource.Name}'");
		}
		if (!mBlocks.TryAdd(id, block))
			return Fail(place, scope $"redefinition of machine basic block with id #{id}");
		return true;
	}

	bool ParseLiveIns(MachineBasicBlock block)
	{
		Next();
		if (!Expect(.Colon))
			return false;
		if (Token.IsNewlineOrEof)
			return true;
		repeat
		{
			if (!Is(.NamedRegister))
				return Fail("expected a named register");
			if (!ParseNamedRegister(let register))
				return false;
			Next();
			var lanes = LaneBitmask.MaxValue;
			if (Eat(.Colon))
			{
				if (!Is(.Integer) && !Is(.HexLiteral))
					return Fail("expected a lane mask");
				if (!GetUInt64(out lanes))
					return Fail("invalid lane mask value");
				Next();
			}
			block.AddLiveIn(register, lanes);
		}
		while (Eat(.Comma));
		return true;
	}

	bool ParseSuccessors(MachineBasicBlock block)
	{
		Next();
		if (!Expect(.Colon))
			return false;
		if (Token.IsNewlineOrEof)
			return true;
		repeat
		{
			if (!Is(.Block))
				return Fail("expected a machine basic block reference");
			if (!ParseBlockReference(let successor))
				return false;
			Next();
			uint32 weight = 0;
			if (Eat(.LParen))
			{
				if (!Is(.Integer) && !Is(.HexLiteral))
					return Fail("expected an integer literal after '('");
				if (!GetUInt32(out weight))
					return false;
				Next();
				if (!Expect(.RParen))
					return false;
			}
			block.AddSuccessor(successor, .Raw(weight));
		}
		while (Eat(.Comma));
		block.NormalizeProbabilities();
		return true;
	}

	/// fallsThrough becomes the block if the next one still has to become its successor.
	bool ParseBlock(MachineBasicBlock block, ref MachineBasicBlock fallsThrough)
	{
		Next();
		if (Eat(.LParen))
		{
			while (!Is(.RParen) && !Token.IsErrorOrEof)
				Next();
			Eat(.RParen);
		}
		Eat(.Colon);

		bool hasSuccessors = false;
		while (true)
		{
			if (IsWord("successors"))
			{
				if (!ParseSuccessors(block))
					return false;
				hasSuccessors = true;
			}
			else if (IsWord("liveins"))
			{
				if (!ParseLiveIns(block))
					return false;
			}
			else if (Eat(.Newline))
				continue;
			else
				break;
			if (!Token.IsNewlineOrEof)
				return Fail("expected line break at the end of a list");
			Next();
		}

		bool isInBundle = false;
		while (!Is(.BlockLabel) && !Is(.Eof))
		{
			if (Eat(.Newline))
				continue;
			if (Eat(.RBrace))
			{
				isInBundle = false;
				continue;
			}
			let inst = ParseInstr();
			if (inst == null)
				return false;
			let previous = block.mLast;
			block.Insert(inst);
			if (isInBundle)
			{
				previous.SetFlag(.BundledSucc);
				inst.SetFlag(.BundledPred);
			}
			if (Is(.LBrace))
			{
				if (isInBundle)
					return Fail("nested instruction bundles are not allowed");
				Next();
				inst.SetFlag(.BundledSucc);
				isInBundle = true;
				if (!Is(.Newline))
					continue;
			}
			if (!Token.IsNewlineOrEof)
				return Fail("expected the end of the machine instruction");
			Next();
		}

		if (!hasSuccessors)
		{
			let successors = scope List<MachineBasicBlock>();
			MIRPrinter.GuessSuccessors(block, successors, let isFallThrough);
			for (let successor in successors)
				block.AddSuccessor(successor);
			if (isFallThrough)
				fallsThrough = block;
			else
				block.NormalizeProbabilities();
		}
		return true;
	}

	bool ParseBlockReference(out MachineBasicBlock block)
	{
		block = null;
		if (!GetUInt32(let number))
			return false;
		if (!mBlocks.TryGetValue(number, out block))
			return Fail(scope $"use of undefined machine basic block #{number}");
		let name = (block.mSource != null) ? block.mSource.Name : "";
		if (!Token.mText.IsEmpty && (Token.mText != name))
			return Fail(scope $"the name of machine basic block #{number} isn't '{Token.mText}'");
		return true;
	}

	// Instructions

	bool IsRegisterFlag
	{
		get
		{
			if (Token.mKind != .Keyword)
				return false;
			switch (Token.mText)
			{
			case "implicit", "implicit-def", "def", "dead", "killed", "undef", "internal", "early-clobber", "debug-use", "renamable": return true;
			default: return false;
			}
		}
	}

	bool IsAfterOperands
	{
		get
		{
			switch (Token.mKind)
			{
			case .Newline, .Eof, .ColonColon, .LBrace: return true;
			case .Keyword:
				switch (Token.mText)
				{
				case "pre-instr-symbol", "post-instr-symbol", "heap-alloc-marker", "pcsections", "cfi-type", "deactivation-symbol", "debug-location",
					"debug-instr-number": return true;
				default: return false;
				}
			default: return false;
			}
		}
	}

	/// Null after an error.
	MachineInstr ParseInstr()
	{
		mOperands.Clear();
		mPlaces.Clear();
		while (Token.IsRegister || IsRegisterFlag)
		{
			let place = Token.mPos;
			if (!ParseRegisterOperand(let operand, let tiedDef, true))
				return null;
			mOperands.Add(operand);
			mPlaces.Add((place, Token.mPos, tiedDef));
			if (!Eat(.Comma))
				break;
		}
		if (!mOperands.IsEmpty && !Expect(.Equal))
			return null;
		if (Is(.Error))
			return null;
		if (!ParseOpcode(let opcode, let flags))
			return null;

		while (!IsAfterOperands)
		{
			let place = Token.mPos;
			if (!ParseOperandWithFlags(let operand, let tiedDef))
				return null;
			mOperands.Add(operand);
			mPlaces.Add((place, Token.mPos, tiedDef));
			if (Token.IsNewlineOrEof || Is(.ColonColon) || Is(.LBrace))
				break;
			if (!Is(.Comma))
			{
				Fail("expected ',' before the next machine operand");
				return null;
			}
			Next();
		}

		MCSymbol preSymbol = null, postSymbol = null;
		if (IsWord("pre-instr-symbol") && !ParseInstrSymbol(out preSymbol))
			return null;
		if (IsWord("post-instr-symbol") && !ParseInstrSymbol(out postSymbol))
			return null;
		MDNode heapAllocMarker = null, sections = null;
		if (IsWord("heap-alloc-marker") && !ParseInstrNode(out heapAllocMarker))
			return null;
		if (IsWord("pcsections") && !ParseInstrNode(out sections))
			return null;
		uint32 cfiType = 0, debugNumber = 0;
		if (IsWord("cfi-type") && !ParseInstrNumber("cfi-type", out cfiType))
			return null;
		GlobalValue deactivationSymbol = null;
		if (EatWord("deactivation-symbol"))
		{
			if (!ParseGlobal(out deactivationSymbol))
				return null;
			Next();
		}
		if (IsWord("debug-instr-number") && !ParseInstrNumber("debug-instr-number", out debugNumber))
			return null;
		MDNode debugLoc = null;
		if (EatWord("debug-location"))
		{
			if (!Is(.Exclaim) && !IsMetadata("DILocation"))
			{
				Fail("expected a metadata node after 'debug-location'");
				return null;
			}
			if (!ParseNode(out debugLoc))
				return null;
			if (!IsNodeKind(debugLoc, "DILocation"))
			{
				Fail("referenced metadata is not a DILocation");
				return null;
			}
		}

		let memory = scope List<MachineMemOperand>();
		if (Eat(.ColonColon))
		{
			while (!Token.IsNewlineOrEof)
			{
				if (!ParseMemOperand(let memOperand))
					return null;
				memory.Add(memOperand);
				if (Token.IsNewlineOrEof || ((opcode == TargetOpcode.BUNDLE) && Is(.LBrace)))
					break;
				if (!Is(.Comma))
				{
					Fail("expected ',' before the next machine memory operand");
					return null;
				}
				Next();
			}
		}

		let desc = mFunc.mInstrInfo.Get(opcode);
		if (!desc.IsVariadic && !VerifyImplicitOperands(desc))
			return null;
		let inst = new MachineInstr(desc, false, debugLoc);
		inst.mFlags = flags;
		for (let operand in mOperands)
			inst.Add(operand);
		if (!AssignTies(inst))
		{
			delete inst;
			return null;
		}
		inst.PreSymbol = preSymbol;
		inst.PostSymbol = postSymbol;
		inst.HeapAllocMarker = heapAllocMarker;
		inst.PCSections = sections;
		inst.CFIType = cfiType;
		inst.DeactivationSymbol = deactivationSymbol;
		inst.mDebugInstrNum = (.)debugNumber;
		if (!memory.IsEmpty)
			inst.SetMemOperands(memory, mFunc);
		return inst;
	}

	/// The comma behind something that stands after the operands.
	bool EndOfExtra()
	{
		if (Token.IsNewlineOrEof || Is(.ColonColon) || Is(.LBrace) || Eat(.Comma))
			return true;
		return Fail("expected ',' before the next machine operand");
	}

	bool ParseInstrSymbol(out MCSymbol symbol)
	{
		symbol = null;
		Next();
		if (!Is(.MCSymbol))
			return Fail("expected a symbol after 'pre-instr-symbol'");
		symbol = GetSymbol();
		Next();
		return EndOfExtra();
	}

	bool ParseInstrNode(out MDNode node)
	{
		node = null;
		Next();
		if (!Is(.Exclaim))
			return Fail("expected a metadata node");
		return ParseNode(out node) && EndOfExtra();
	}

	bool ParseInstrNumber(StringView name, out uint32 number)
	{
		number = 0;
		Next();
		if (!Is(.Integer))
			return Fail(scope $"expected an integer literal after '{name}'");
		if (!GetUInt32(out number))
			return false;
		Next();
		Eat(.Comma);
		return true;
	}

	bool VerifyImplicitOperands(MCInstrDesc desc)
	{
		if (desc.IsCall)
			return true;
		bool Check(MCRegister register, bool isDef)
		{
			for (let operand in ref mOperands)
			{
				if (operand.IsReg && (operand.Reg == register) && (operand.IsDef == isDef) && (operand.SubReg == 0))
					return true;
			}
			let name = scope String(mNames.mSubtarget.RegisterInfo.GetName(register))..ToLower();
			return Fail(mPlaces.IsEmpty ? Token.mPos : mPlaces.Back.mEnd,
				scope $"missing implicit register operand '{isDef ? "implicit-def" : "implicit"} ${name}'");
		}
		for (let register in desc.mImplicitDefs)
		{
			if (!Check(register, true))
				return false;
		}
		for (let register in desc.mImplicitUses)
		{
			if (!Check(register, false))
				return false;
		}
		return true;
	}

	bool ParseOpcode(out int opcode, out MachineInstr.Flags flags)
	{
		opcode = 0;
		flags = .None;
		while (Token.mKind == .Keyword)
		{
			bool isFlag = true;
			switch (Token.mText)
			{
			case "frame-setup": flags |= .FrameSetup;
			case "frame-destroy": flags |= .FrameDestroy;
			case "nnan": flags |= .FmNoNans;
			case "ninf": flags |= .FmNoInfs;
			case "nsz": flags |= .FmNsz;
			case "arcp": flags |= .FmArcp;
			case "contract": flags |= .FmContract;
			case "afn": flags |= .FmAfn;
			case "reassoc": flags |= .FmReassoc;
			case "nuw": flags |= .NoUWrap;
			case "nsw": flags |= .NoSWrap;
			case "exact": flags |= .IsExact;
			case "nofpexcept": flags |= .NoFPExcept;
			case "unpredictable": flags |= .Unpredictable;
			case "noconvergent": flags |= .NoConvergent;
			case "nneg": flags |= .NonNeg;
			case "disjoint": flags |= .Disjoint;
			case "nusw": flags |= .NoUSWrap;
			case "samesign": flags |= .SameSign;
			case "inbounds": flags |= .InBounds;
			default: isFlag = false;
			}
			if (!isFlag)
				break;
			Next();
		}
		if (!Is(.Identifier))
			return Fail("expected a machine instruction");
		if (!mNames.mOpcodes.TryGetValue(Token.mText, out opcode))
			return Fail(scope $"unknown machine instruction name '{Token.mText}'");
		Next();
		return true;
	}

	bool AssignTies(MachineInstr inst)
	{
		let ties = scope List<(int mDef, int mUse)>();
		for (int i < mPlaces.Count)
		{
			let def = mPlaces[i].mTiedDef;
			if (def < 0)
				continue;
			let place = mPlaces[i].mBegin;
			if (def >= mOperands.Count)
				return Fail(place, scope $"use of invalid tied-def operand index '{def}'; instruction has only {mOperands.Count} operands");
			if (!mOperands[def].IsReg || !mOperands[def].IsDef)
				return Fail(place, scope $"use of invalid tied-def operand index '{def}'; the operand #{def} isn't a defined register");
			for (let tie in ties)
			{
				if (tie.mDef == def)
					return Fail(place, scope $"the tied-def operand #{def} is already tied with another register operand");
			}
			ties.Add((def, i));
		}
		// Add tied what the description says already.
		for (let (def, use) in ties)
		{
			if (inst[use].IsTied)
				inst.UntieOperand(use);
			inst.TieOperands(def, use);
		}
		return true;
	}

	// Registers

	bool ParseNamedRegister(out MCRegister register)
	{
		return mNames.mRegisters.TryGetValue(Token.mText, out register) || Fail(scope $"unknown register name '{Token.mText}'");
	}

	bool ParseVirtualRegister(out MIRVirtualRegister info)
	{
		info = null;
		if (Is(.NamedVirtualRegister))
		{
			info = GetNamedVirtual(Token.mText);
			return true;
		}
		if (!GetUInt32(let number))
			return false;
		info = GetVirtual(number);
		return true;
	}

	bool ParseRegister(out Register register, out MIRVirtualRegister info)
	{
		register = .None;
		info = null;
		if (Is(.Underscore))
			return true;
		if (Is(.NamedRegister))
		{
			if (!ParseNamedRegister(let physical))
				return false;
			register = physical;
			return true;
		}
		if (!ParseVirtualRegister(out info))
			return false;
		register = info.mRegister;
		return true;
	}

	bool ParseClassOrBank(MIRVirtualRegister info)
	{
		if (!Is(.Identifier) && !Is(.Underscore))
			return Fail("expected '_', register class, or register bank name");
		let place = Token.mPos;
		let name = Token.mText;
		if (mNames.mClasses.TryGetValue(name, let regClass))
		{
			Next();
			if ((info.mKind == .Generic) || (info.mKind == .Bank))
				return Fail(place, "register class specification on generic register");
			info.mKind = .Normal;
			if (info.mIsExplicit && (info.mClass != regClass))
				return Fail(place, scope $"conflicting register classes, previously: {info.mClass?.mName}");
			info.mClass = regClass;
			info.mIsExplicit = true;
			return true;
		}
		RegisterBank bank = null;
		if ((name != "_") && !mNames.mBanks.TryGetValue(name, out bank))
			return Fail(place, "expected '_', register class, or register bank name");
		Next();
		if (info.mKind == .Normal)
			return Fail(place, "register bank specification on normal register");
		info.mKind = (bank != null) ? .Bank : .Generic;
		if (info.mIsExplicit && (info.mBank != bank))
			return Fail(place, "conflicting generic register banks");
		info.mBank = bank;
		info.mIsExplicit = true;
		return true;
	}

	bool ParseRegisterFlag(ref RegState flags)
	{
		let old = flags;
		switch (Token.mText)
		{
		case "implicit": flags |= .Implicit;
		case "implicit-def": flags |= .ImplicitDefine;
		case "def": flags |= .Define;
		case "dead": flags |= .Dead;
		case "killed": flags |= .Kill;
		case "undef": flags |= .Undef;
		case "internal": flags |= .InternalRead;
		case "early-clobber": flags |= .EarlyClobber;
		case "debug-use": flags |= .Debug;
		case "renamable": flags |= .Renamable;
		}
		if (flags == old)
			return Fail(scope $"duplicate '{Token.mText}' register flag");
		Next();
		return true;
	}

	bool ParseSubRegIndex(out int subReg)
	{
		subReg = 0;
		Next();
		if (!Is(.Identifier))
			return Fail("expected a subregister index after '.'");
		if (!mNames.mSubRegIndices.TryGetValue(Token.mText, out subReg))
			return Fail(scope $"use of unknown subregister index '{Token.mText}'");
		Next();
		return true;
	}

	/// The type of a generic register, up to the closing parenthesis.
	bool ParseRegisterType(Register register)
	{
		if (!ParseLowLevelType(let type) || !Expect(.RParen))
			return false;
		if (!register.IsVirtual)
			return Fail("unexpected type on physical register");
		if (mRegInfo.GetType(register).IsValid && (mRegInfo.GetType(register) != type))
			return Fail("inconsistent type for generic virtual register");
		mRegInfo.SetClass(register, null);
		mRegInfo.SetBank(register, null);
		mRegInfo.SetType(register, type);
		return true;
	}

	bool ParseRegisterOperand(out MachineOperand result, out int tiedDef, bool isDef = false)
	{
		result = default;
		tiedDef = -1;
		RegState flags = isDef ? .Define : .None;
		while (IsRegisterFlag)
		{
			if (!ParseRegisterFlag(ref flags))
				return false;
		}
		if (!Token.IsRegister)
			return Fail("expected a register after register flags");
		if (!ParseRegister(let register, let info))
			return false;
		Next();
		int subReg = 0;
		if (Is(.Dot))
		{
			if (!ParseSubRegIndex(out subReg))
				return false;
			if (!register.IsVirtual)
				return Fail("subregister index expects a virtual register");
		}
		if (Is(.Colon))
		{
			if (!register.IsVirtual)
				return Fail("register class specification expects a virtual register");
			Next();
			if (!ParseClassOrBank(info))
				return false;
		}
		if ((flags & .Define) == 0)
		{
			if (Eat(.LParen))
			{
				if (EatWord("tied-def"))
				{
					if (!Is(.Integer))
						return Fail("expected an integer literal after 'tied-def'");
					if (!GetUInt32(let def))
						return false;
					tiedDef = def;
					Next();
					if (!Expect(.RParen))
						return false;
				}
				else if (!ParseRegisterType(register))
					return Fail("expected tied-def or low-level type after '('");
			}
		}
		else if (Is(.LParen))
		{
			if (!register.IsVirtual)
				return Fail("unexpected type on physical register");
			Next();
			if (!ParseRegisterType(register))
				return false;
		}
		// Generic virtual registers must have a type.
		else if (register.IsVirtual && ((info.mKind == .Generic) || (info.mKind == .Bank)))
			return Fail("generic virtual registers must have a type");
		if (((flags & .Define) != 0) && ((flags & .Kill) != 0) && ((flags & .Dead) == 0))
			return Fail("cannot have a killed def operand");
		if (((flags & .Define) == 0) && ((flags & .Dead) != 0))
			return Fail("cannot have a dead use operand");
		result = .Reg(register, flags, subReg);
		return true;
	}

	// Types and constants

	/// sN or pN.
	bool ParseSizedType(bool isElement, out LLT type)
	{
		type = .None;
		let text = Range;
		let digits = text.Substring(1);
		bool isNumber = !digits.IsEmpty;
		for (let c in digits)
			isNumber &= c.IsNumber;
		if (!isNumber)
			return Fail("expected integers after 's'/'p' type character");
		if (!ParseDigits(digits, var value))
			value = uint64.MaxValue;
		if (text[0] == 's')
		{
			if ((value == 0) && !isElement)
				type = .Token;
			else if ((value == 0) || (value > uint16.MaxValue))
				return Fail(isElement ? "invalid size for scalar element in vector" : "invalid size for scalar type");
			else
				type = .Scalar((.)value);
		}
		else
		{
			if (value >= 1 << 24)
				return Fail("invalid address space number");
			type = .Pointer((.)value, mFunc.DataLayout.PointerBits((.)value));
		}
		Next();
		return true;
	}

	bool IsSizedType => !Range.IsEmpty && ((Range[0] == 's') || (Range[0] == 'p'));

	bool ParseLowLevelType(out LLT type)
	{
		type = .None;
		if (IsSizedType)
			return ParseSizedType(false, out type);
		let place = Token.mPos;
		if (!Eat(.Less))
		{
			return Fail(place, "expected sN, pA, <M x sN>, <M x pA>, <vscale x M x sN>, or <vscale x M x pA> for GlobalISel type");
		}
		let isScalable = IsName("vscale");
		if (isScalable)
		{
			Next();
			if (!IsName("x"))
				return Fail("expected <vscale x M x sN> or <vscale x M x pA>");
			Next();
		}
		let message = isScalable ? "expected <vscale x M x sN> or <vscale M x pA> for vector type" : "expected <M x sN> or <M x pA> for vector type";
		if (!Is(.Integer))
			return Fail(place, message);
		if (!GetUInt64(let count) || (count == 0) || (count > uint16.MaxValue))
			return Fail("invalid number of vector elements");
		Next();
		if (!IsName("x"))
			return Fail(place, message);
		Next();
		if (!IsSizedType)
			return Fail(place, message);
		if (!ParseSizedType(true, let element))
			return false;
		if (!Eat(.Greater))
			return Fail(place, message);
		type = .Vector((.)count, element, isScalable);
		return true;
	}

	/// Parses a constant with its type from text at a place.
	bool ParseConstant(int place, StringView text, out Constant result)
	{
		let part = scope LLParser.Part(text, mSlots);
		result = part.ParseConstant();
		return (result != null) || Fail(place + part.ErrorPos, part.Message);
	}

	/// From place to the end of the current token.
	bool ParseConstantToHere(int place, out Constant result)
	{
		if (!ParseConstant(place, mLex.Source.Substring(place, Token.mEnd - place), out result))
			return false;
		Next();
		return true;
	}

	bool ParseTypedImmediate(out MachineOperand result)
	{
		result = default;
		let type = Range;
		if ((type[0] != 'i') && (type[0] != 's') && (type[0] != 'p'))
			return Fail("a typed immediate operand should start with one of 'i', 's', or 'p'");
		bool isNumber = type.Length > 1;
		for (let c in type.Substring(1))
			isNumber &= c.IsNumber;
		if (!isNumber)
			return Fail("expected integers after 'i'/'s'/'p' type character");
		let place = Token.mPos;
		Next();
		if (!Is(.Integer) && !IsName("true") && !IsName("false"))
			return Fail("expected an integer literal");
		if (!ParseConstantToHere(place, let value))
			return false;
		let integer = value as ConstantInt;
		if (integer == null)
			return Fail(place, "expected an integer constant");
		result = .CImm(integer);
		return true;
	}

	bool ParseFPImmediate(out MachineOperand result)
	{
		result = default;
		let place = Token.mPos;
		Next();
		if (!Is(.FloatingPoint) && !Is(.HexLiteral))
			return Fail("expected a floating point literal");
		if (!ParseConstantToHere(place, let value))
			return false;
		result = .FPImm((ConstantFP)value);
		return true;
	}

	// References

	bool ParseStackIndex(out int index)
	{
		index = 0;
		if (!GetUInt32(let id))
			return false;
		if (!mStackObjects.TryGetValue(id, out index))
			return Fail(scope $"use of undefined stack object '%stack.{id}'");
		let alloca = mFunc.mFrame[index].mAlloca;
		let name = (alloca != null) ? alloca.Name : "";
		if (!Token.mText.IsEmpty && (Token.mText != name))
			return Fail(scope $"the name of the stack object '%stack.{id}' isn't '{Token.mText}'");
		Next();
		return true;
	}

	bool ParseFixedStackIndex(out int index)
	{
		index = 0;
		if (!GetUInt32(let id))
			return false;
		if (!mFixedStackObjects.TryGetValue(id, out index))
			return Fail(scope $"use of undefined fixed stack object '%fixed-stack.{id}'");
		Next();
		return true;
	}

	/// Leaves the token.
	bool ParseGlobal(out GlobalValue result)
	{
		result = null;
		if (Is(.NamedGlobal))
		{
			result = mFunc.mSource.mModule.GetNamed(Token.mText);
			return (result != null) || Fail(scope $"use of undefined global value '{Range}'");
		}
		if (!Is(.Global))
			return Fail("expected a global value");
		if (!GetUInt32(let id))
			return false;
		return mSlots.mGlobals.TryGetValue(id, out result) || Fail(scope $"use of undefined global value '@{id}'");
	}

	bool ParseIRBlock(IRFunction func, out BasicBlock block)
	{
		block = null;
		if (Is(.NamedIRBlock))
		{
			block = func.mSymbols.Lookup(Token.mText) as BasicBlock;
			if (block == null)
				return Fail(scope $"use of undefined IR block '{Range}'");
		}
		else
		{
			if (!GetUInt32(let id))
				return false;
			block = GetValue(func, id) as BasicBlock;
			if (block == null)
				return Fail(scope $"use of undefined IR block '%ir-block.{id}'");
		}
		Next();
		return true;
	}

	/// The value with a number in a function, or null.
	Value GetValue(IRFunction func, uint32 id)
	{
		Dictionary<uint32, Value> Collect()
		{
			let result = new Dictionary<uint32, Value>();
			mNumbers.EnterFunction(func);
			void Add(Value value)
			{
				let slot = mNumbers.GetLocalSlot(value);
				if (slot >= 0)
					result[(.)slot] = value;
			}
			for (let argument in func.mArgs)
				Add(argument);
			for (let block in func.Blocks)
			{
				Add(block);
				for (let inst in block.Instructions)
					Add(inst);
			}
			return result;
		}
		if (func != mFunc.mSource)
		{
			let others = Collect();
			defer delete others;
			return others.TryGetValue(id, let other) ? other : null;
		}
		if (mValues == null)
			mValues = Collect();
		return mValues.TryGetValue(id, let value) ? value : null;
	}

	bool IsMetadata(StringView name) => (Token.mKind == .MetadataKeyword) && (Token.mText == name);
	static bool IsNodeKind(MDNode node, StringView kind) => (node.mKind != null) && (node.mKind.mName == kind);

	/// A number after an exclamation mark, or a node written in place.
	MCSymbol GetSymbol() => Token.mText.IsEmpty ? mFunc.mContext.UnnamedSymbol : mFunc.mContext.GetOrCreateSymbol(Token.mText);

	/// Behind the parenthesis that closes a node like "!DILocation(...)". The parser of the IR may have gone on to the next line.
	int NodeEnd(int start)
	{
		int depth = 0;
		bool isQuoted = false;
		for (int pos = start; pos < mLex.Source.Length; pos++)
		{
			let c = mLex.Source[pos];
			if (c == '"')
				isQuoted = !isQuoted;
			else if (isQuoted)
				continue;
			else if (c == '(')
				depth++;
			else if ((c == ')') && (--depth == 0))
				return pos + 1;
		}
		return mLex.Source.Length;
	}

	bool ParseNode(out MDNode node)
	{
		node = null;
		let place = Token.mPos;
		if (!Is(.Exclaim))
		{
			let part = scope LLParser.Part(mLex.Source.Substring(place), mSlots);
			// Expressions have no references to other nodes, which are costly to provide.
			node = part.ParseNode(!IsMetadata("DIExpression"));
			if (node == null)
				return Fail(place + part.ErrorPos, part.Message);
			mLex.mPos = NodeEnd(place);
			Next();
			return true;
		}
		Next();
		if (!Is(.Integer) || IsNegative)
			return Fail("expected metadata id after '!'");
		if (!GetUInt32(let id))
			return false;
		if (!mSlots.mNodes.TryGetValue(id, out node))
			return Fail(place, scope $"use of undefined metadata '!{id}'");
		Next();
		return true;
	}

	bool ParseOffset(out int64 offset)
	{
		offset = 0;
		if (!Is(.Plus) && !Is(.Minus))
			return true;
		let isMinus = Is(.Minus);
		Next();
		if (!Is(.Integer))
			return Fail(scope $"expected an integer literal after '{isMinus ? "-" : "+"}'");
		// The smallest number has no positive counterpart, but upstream prints it anyway.
		if (!GetInt64(out offset))
		{
			if (!isMinus || (Token.mNumber != "9223372036854775808"))
				return Fail("expected 64-bit integer (too large)");
			offset = int64.MinValue;
		}
		if (isMinus)
			offset = 0 &- offset;
		Next();
		return true;
	}

	bool ParseAlignment(out uint64 align)
	{
		align = 1;
		Next();
		if (!Is(.Integer) || IsNegative)
			return Fail("expected an integer literal after 'align'");
		if (!GetUInt64(out align))
			return false;
		Next();
		if ((align == 0) || ((align & (align - 1)) != 0))
			return Fail("expected a power-of-2 literal after 'align'");
		return true;
	}

	// Call frame information

	bool ParseCFIOffset(out int64 offset)
	{
		offset = 0;
		if (!Is(.Integer))
			return Fail("expected a cfi offset");
		if (!GetInt64(out offset) || (offset != (int32)offset))
			return Fail("expected a 32 bit integer (the cfi offset is too large)");
		Next();
		return true;
	}

	bool ParseCFIRegister(out int number)
	{
		number = 0;
		if (!Is(.NamedRegister))
			return Fail("expected a cfi register");
		if (!ParseNamedRegister(let register))
			return false;
		number = mFunc.mRegisterInfo.GetDwarfRegNum(register);
		if (number < 0)
			return Fail("invalid DWARF register");
		Next();
		return true;
	}

	bool ParseCFI(out MachineOperand result)
	{
		result = default;
		let word = Token.mText;
		MCCFIInstruction.OpType kind;
		bool hasRegister = false, hasOffset = false;
		switch (word)
		{
		case "same_value":
			kind = .SameValue;
			hasRegister = true;
		case "offset":
			kind = .Offset;
			hasRegister = hasOffset = true;
		case "rel_offset":
			kind = .RelOffset;
			hasRegister = hasOffset = true;
		case "def_cfa_register":
			kind = .DefCfaRegister;
			hasRegister = true;
		case "def_cfa_offset":
			kind = .DefCfaOffset;
			hasOffset = true;
		case "adjust_cfa_offset":
			kind = .AdjustCfaOffset;
			hasOffset = true;
		case "def_cfa":
			kind = .DefCfa;
			hasRegister = hasOffset = true;
		case "remember_state": kind = .RememberState;
		case "restore":
			kind = .Restore;
			hasRegister = true;
		case "restore_state": kind = .RestoreState;
		case "undefined":
			kind = .Undefined;
			hasRegister = true;
		case "register":
			kind = .Register;
			hasRegister = true;
		case "escape": kind = .Escape;
		default: return Fail(scope $"the unwind rule '{word}' is not supported yet");
		}
		Next();
		int register = 0, second = 0;
		int64 offset = 0;
		if (hasRegister && !ParseCFIRegister(out register))
			return false;
		if (hasRegister && (hasOffset || (kind == .Register)) && !Expect(.Comma))
			return false;
		if (hasOffset && !ParseCFIOffset(out offset))
			return false;
		if ((kind == .Register) && !ParseCFIRegister(out second))
			return false;
		let cfi = new MCCFIInstruction(kind) { mRegister = register, mRegister2 = second, mOffset = offset };
		result = .CFI(mFunc.AddFrameInst(cfi));
		if (kind != .Escape)
			return true;
		cfi.mBytes = new .();
		repeat
		{
			if (!Is(.HexLiteral))
				return Fail("expected a hexadecimal literal");
			if (!GetUInt32(let value))
				return false;
			if (value > uint8.MaxValue)
				return Fail("expected a 8-bit integer (too large)");
			cfi.mBytes.Add((.)value);
			Next();
		}
		while (Eat(.Comma));
		return true;
	}

	// Operands with a word in front

	bool ParseBlockAddress(out MachineOperand result)
	{
		result = default;
		Next();
		if (!Expect(.LParen))
			return false;
		if (!ParseGlobal(let global))
			return false;
		let func = global as IRFunction;
		if (func == null)
			return Fail("expected an IR function reference");
		Next();
		if (!Expect(.Comma))
			return false;
		if (!Is(.IRBlock) && !Is(.NamedIRBlock))
			return Fail("expected an IR block reference");
		if (!ParseIRBlock(func, let block) || !Expect(.RParen))
			return false;
		if (!ParseOffset(let offset))
			return false;
		result = .BlockAddress((BlockAddress)func.mModule.mContext.GetBlockAddress(func, block), offset);
		return true;
	}

	bool ParseIntrinsic(out MachineOperand result)
	{
		result = default;
		Next();
		if (!Eat(.LParen) || !Is(.NamedGlobal))
			return Fail("expected syntax intrinsic(@llvm.whatever)");
		let intrinsic = Intrinsic.Lookup(Token.mText);
		Next();
		if (!Eat(.RParen))
			return Fail("expected ')' to terminate intrinsic name");
		if (intrinsic == null)
			return Fail("unknown intrinsic name");
		result = .IntrinsicID((.)intrinsic.mID);
		return true;
	}

	bool ParsePredicate(out MachineOperand result)
	{
		result = default;
		let isInt = IsWord("intpred");
		Next();
		if (!Eat(.LParen))
			return Fail("expected syntax intpred(whatever) or floatpred(whatever");
		if (!Is(.Identifier))
			return Fail("whatever");
		if (!CmpPredicate.FromName(Token.mText, isInt, let predicate))
			return Fail(isInt ? "invalid integer predicate" : "invalid floating-point predicate");
		Next();
		result = .Predicate((.)predicate);
		return Eat(.RParen) || Fail("predicate should be terminated by ')'.");
	}

	bool ParseShuffleMask(out MachineOperand result)
	{
		result = default;
		Next();
		if (!Eat(.LParen))
			return Fail("expected syntax shufflemask(<integer or undef>, ...)");
		let mask = scope List<int32>();
		repeat
		{
			if (IsWord("undef"))
				mask.Add(-1);
			else if (Is(.Integer) && GetInt64(let value))
				mask.Add((.)value);
			else
				return Fail("expected integer constant");
			Next();
		}
		while (Eat(.Comma));
		if (!Eat(.RParen))
			return Fail("shufflemask should be terminated by ')'.");
		if (mask.Count < 2)
			return Fail("shufflemask should have > 1 element");
		let copy = new:(mFunc.mAlloc) int32[mask.Count]*;
		Internal.MemCpy(copy, mask.Ptr, mask.Count * sizeof(int32));
		result = .ShuffleMask(.(copy, mask.Count));
		return true;
	}

	bool ParseDbgInstrRef(out MachineOperand result)
	{
		result = default;
		let syntax = "expected syntax dbg-instr-ref(<unsigned>, <unsigned>)";
		Next();
		if (!Eat(.LParen))
			return Fail(syntax);
		if (!Is(.Integer) || IsNegative)
			return Fail("expected unsigned integer for instruction index");
		if (!GetUInt32(let inst))
			return false;
		Next();
		if (!Eat(.Comma))
			return Fail(syntax);
		if (!Is(.Integer) || IsNegative)
			return Fail("expected unsigned integer for operand index");
		if (!GetUInt32(let operand))
			return false;
		Next();
		result = .DbgInstrRef(inst, operand);
		return Eat(.RParen) || Fail(syntax);
	}

	bool ParseTargetIndex(out MachineOperand result)
	{
		result = default;
		Next();
		if (!Expect(.LParen))
			return false;
		if (!Is(.Identifier))
			return Fail("expected the name of the target index");
		for (let (index, name) in mFunc.mInstrInfo.TargetIndices)
		{
			if (name != Token.mText)
				continue;
			Next();
			if (!Expect(.RParen))
				return false;
			if (!ParseOffset(let offset))
				return false;
			result = .TargetIndex(index, offset);
			return true;
		}
		return Fail(scope $"use of undefined target index '{Token.mText}'");
	}

	/// Registers in parentheses.
	bool ParseRegisterSet(bool mayBeEmpty, out uint8* mask)
	{
		mask = mFunc.CreateRegisterMask();
		Next();
		if (!Expect(.LParen))
			return false;
		repeat
		{
			if (mayBeEmpty && Is(.RParen))
				continue;
			if (!Is(.NamedRegister))
				return Fail("expected a named register");
			if (!ParseNamedRegister(let register))
				return false;
			mask[register >> 3] |= (uint8)(1 << (register & 7));
			Next();
		}
		while (Eat(.Comma));
		return Expect(.RParen);
	}

	bool ParseLaneMask(out MachineOperand result)
	{
		result = default;
		Next();
		if (!Expect(.LParen))
			return false;
		if (!Is(.Integer) && !Is(.HexLiteral))
			return Fail("expected a valid lane mask value");
		if (!GetUInt64(let lanes))
			return false;
		Next();
		result = .Lanes(lanes);
		return Expect(.RParen);
	}

	bool ParseOperand(out MachineOperand result, out int tiedDef)
	{
		result = default;
		tiedDef = -1;
		int64 offset;
		switch (Token.mKind)
		{
		case .Underscore, .NamedRegister, .VirtualRegister, .NamedVirtualRegister: return ParseRegisterOperand(out result, out tiedDef);
		case .Integer:
			if (!GetInt64(var value))
			{
				if (!ParseDigits(Token.mNumber, let bits) || IsNegative)
					return Fail("integer literal is too large to be an immediate operand");
				value = (.)bits;
			}
			result = .Imm(value);
			Next();
			return true;
		case .Block:
			if (!ParseBlockReference(let block))
				return false;
			result = .Block(block);
			Next();
			return true;
		case .StackObject, .FixedStackObject:
			var index = 0;
			if (!(Is(.StackObject) ? ParseStackIndex(out index) : ParseFixedStackIndex(out index)))
				return false;
			result = .Frame(index);
			return true;
		case .Global, .NamedGlobal:
			if (!ParseGlobal(let global))
				return false;
			Next();
			if (!ParseOffset(out offset))
				return false;
			result = .Global(global, offset);
			return true;
		case .ConstantPoolItem:
			if (!GetUInt32(let id))
				return false;
			if (!mConstants.TryGetValue(id, let constant))
				return Fail(scope $"use of undefined constant '%const.{id}'");
			Next();
			if (!ParseOffset(out offset))
				return false;
			result = .ConstantPool(constant, offset);
			return true;
		case .JumpTableIndex:
			if (!GetUInt32(let id))
				return false;
			if (!mJumpTables.TryGetValue(id, let table))
				return Fail(scope $"use of undefined jump table '%jump-table.{id}'");
			Next();
			result = .JumpTable(table);
			return true;
		case .ExternalSymbol:
			let symbolName = mFunc.CreateSymbolName(Token.mText);
			Next();
			if (!ParseOffset(out offset))
				return false;
			result = .External(symbolName, 0, offset);
			return true;
		case .MCSymbol:
			let symbol = GetSymbol();
			Next();
			if (!ParseOffset(out offset))
				return false;
			result = .Symbol(symbol);
			result.Offset = offset;
			return true;
		case .SubRegIndex:
			if (!mNames.mSubRegIndices.TryGetValue(Token.mText, let subReg))
				return Fail(scope $"unknown subregister index '{Token.mText}'");
			Next();
			result = .Imm(subReg);
			return true;
		case .Exclaim, .MetadataKeyword:
			if (!Is(.Exclaim) && !IsMetadata("DIExpression"))
				return Fail("expected a machine operand");
			if (!ParseNode(let node))
				return false;
			result = .Metadata(node);
			return true;
		case .Identifier:
			if (mNames.mMasks.TryGetValue(Token.mText, let known))
			{
				result = .RegisterMask(known);
				Next();
				return true;
			}
			if (Token.mText != "CustomRegMask")
				return ParseTypedImmediate(out result);
			if (!ParseRegisterSet(true, let mask))
				return false;
			result = .RegisterMask(mask);
			return true;
		case .Keyword:
			break;
		default: return Fail("expected a machine operand");
		}

		switch (Token.mText)
		{
		case "implicit", "implicit-def", "def", "dead", "killed", "undef", "internal", "early-clobber", "debug-use", "renamable":
			return ParseRegisterOperand(out result, out tiedDef);
		case "half", "bfloat", "float", "double", "x86_fp80", "fp128", "ppc_fp128": return ParseFPImmediate(out result);
		case "same_value", "offset", "rel_offset", "def_cfa_register", "def_cfa_offset", "adjust_cfa_offset", "escape", "def_cfa", "llvm_def_aspace_cfa",
			"register", "remember_state", "restore", "restore_state", "undefined", "window_save", "negate_ra_sign_state", "negate_ra_sign_state_with_pc":
			return ParseCFI(out result);
		case "blockaddress": return ParseBlockAddress(out result);
		case "intrinsic": return ParseIntrinsic(out result);
		case "target-index": return ParseTargetIndex(out result);
		case "lanemask": return ParseLaneMask(out result);
		case "liveout":
			if (!ParseRegisterSet(false, let mask))
				return false;
			result = .RegisterLiveOut(mask);
			return true;
		case "floatpred", "intpred": return ParsePredicate(out result);
		case "shufflemask": return ParseShuffleMask(out result);
		case "dbg-instr-ref": return ParseDbgInstrRef(out result);
		default: return Fail("expected a machine operand");
		}
	}

	static bool FindFlag(Span<(uint16 mFlag, StringView mName)> flags, StringView name, ref uint16 result)
	{
		for (let (flag, known) in flags)
		{
			if (known == name)
			{
				result |= flag;
				return true;
			}
		}
		return false;
	}

	bool ParseOperandWithFlags(out MachineOperand result, out int tiedDef)
	{
		result = default;
		tiedDef = -1;
		if (!EatWord("target-flags"))
			return ParseOperand(out result, out tiedDef);
		if (!Expect(.LParen))
			return false;
		uint16 flags = 0;
		bool isFirst = true;
		repeat
		{
			if (!Is(.Identifier))
				return Fail("expected the name of the target flag");
			if ((!isFirst || !FindFlag(mFunc.mInstrInfo.DirectTargetFlags, Token.mText, ref flags)) &&
				!FindFlag(mFunc.mInstrInfo.BitmaskTargetFlags, Token.mText, ref flags))
				return Fail(scope $"use of undefined target flag '{Token.mText}'");
			isFirst = false;
			Next();
		}
		while (Eat(.Comma));
		if (!Expect(.RParen))
			return false;
		let place = Token.mPos;
		if (!ParseOperand(out result, out tiedDef))
			return false;
		if (result.IsReg)
			return Fail(place, "register operands can't have target flags");
		result.TargetFlags = flags;
		return true;
	}

	// Memory operands

	bool ParseMemoryFlag(ref MachineMemOperand.Flags flags)
	{
		let old = flags;
		if (Is(.StringConstant))
			return Fail(scope $"use of undefined target MMO flag '{Token.mText}'");
		switch (Token.mText)
		{
		case "volatile": flags |= .Volatile;
		case "non-temporal": flags |= .NonTemporal;
		case "dereferenceable": flags |= .Dereferenceable;
		case "invariant": flags |= .Invariant;
		}
		if (flags == old)
			return Fail(scope $"duplicate '{Token.mText}' memory operand flag");
		Next();
		return true;
	}

	/// Null without an error if the token does not name a place that is not in the IR.
	bool ParsePseudoSource(out PseudoSourceValue result)
	{
		result = null;
		let values = mFunc.mPseudoSourceValues;
		int index;
		if (Is(.FixedStackObject))
		{
			if (!ParseFixedStackIndex(out index))
				return false;
			result = values.GetFixedStack(index);
			return true;
		}
		if (Is(.StackObject))
		{
			if (!ParseStackIndex(out index))
				return false;
			result = values.GetFixedStack(index);
			return true;
		}
		if (EatWord("stack"))
			result = values.Stack;
		else if (EatWord("got"))
			result = values.GOT;
		else if (EatWord("jump-table"))
			result = values.JumpTable;
		else if (EatWord("constant-pool"))
			result = values.ConstantPool;
		else if (EatWord("call-entry"))
		{
			if (Is(.ExternalSymbol))
				result = values.GetSymbolCallEntry(Token.mText);
			else if (Is(.Global) || Is(.NamedGlobal))
			{
				if (!ParseGlobal(let global))
					return false;
				result = values.GetGlobalCallEntry(global);
			}
			else
				return Fail("expected a global value or an external symbol after 'call-entry'");
			Next();
		}
		else if (IsWord("custom"))
			return Fail("unable to parse target custom pseudo source value");
		return true;
	}

	bool ParsePointer(out MachinePointerInfo pointer)
	{
		pointer = .();
		int64 offset;
		if (!ParsePseudoSource(let pseudo))
			return false;
		if (pseudo != null)
		{
			if (!ParseOffset(out offset))
				return false;
			pointer = .(pseudo, offset);
			return true;
		}
		Value value = null;
		switch (Token.mKind)
		{
		case .NamedIRValue:
			value = mFunc.mSource.mSymbols.Lookup(Token.mText);
		case .IRValue:
			if (!GetUInt32(let id))
				return false;
			value = GetValue(mFunc.mSource, id);
		case .NamedGlobal, .Global:
			if (!ParseGlobal(let global))
				return false;
			value = global;
		case .QuotedIRValue:
			if (!ParseConstant(Token.mPos, Token.mText, let constant))
				return false;
			value = constant;
		default:
			if (!IsWord("unknown-address"))
				return Fail("expected an IR value reference");
		}
		if ((value == null) && !IsWord("unknown-address"))
			return Fail(scope $"use of undefined IR value '{Range}'");
		if ((value != null) && !value.mType.IsPointer)
			return Fail("expected a pointer IR value");
		Next();
		if (!ParseOffset(out offset))
			return false;
		pointer = (value != null) ? .(value, offset) : .Unknown(0, offset);
		return true;
	}

	bool ParseOrdering(out AtomicOrdering ordering)
	{
		ordering = .NotAtomic;
		if (!Is(.Identifier))
			return true;
		if (AtomicOrdering.FromName(Token.mText, out ordering) && (ordering != .NotAtomic))
		{
			Next();
			return true;
		}
		return Fail("expected an atomic scope, ordering or a size specification");
	}

	bool ParseMemOperand(out MachineMemOperand result)
	{
		result = null;
		if (!Expect(.LParen))
			return false;
		MachineMemOperand.Flags flags = .None;
		while (Token.IsMemoryOperandFlag)
		{
			if (!ParseMemoryFlag(ref flags))
				return false;
		}
		if (!IsName("load") && !IsName("store"))
			return Fail("expected 'load' or 'store' memory operation");
		flags |= IsName("load") ? .Load : .Store;
		Next();
		if (IsName("store"))
		{
			flags |= .Store;
			Next();
		}
		String scopeName = null;
		if (IsName("syncscope"))
		{
			Next();
			if (!Eat(.LParen))
				return Fail("expected '(' in syncscope");
			if (!Is(.StringConstant))
				return Fail("expected string constant");
			if (!Token.mText.IsEmpty)
				scopeName = mFunc.CreateSymbolName(Token.mText);
			Next();
			if (!Eat(.RParen))
				return Fail("expected ')' in syncscope");
		}
		if (!ParseOrdering(let ordering))
			return false;
		if (!ParseOrdering(let failureOrdering))
			return false;

		LLT type = .None;
		if (Is(.Integer))
		{
			if (!GetUInt64(let size))
				return false;
			type = .Scalar((.)size * 8);
			Next();
		}
		else if (Eat(.LParen))
		{
			if (!ParseLowLevelType(out type) || !Expect(.RParen))
				return false;
		}
		else if (!EatWord("unknown-size"))
			return Fail("expected memory LLT, the size integer literal or 'unknown-size' after memory operation");

		MachinePointerInfo pointer = .();
		if (Is(.Identifier))
		{
			let word = ((flags & .Load) != 0) && ((flags & .Store) != 0) ? "on" : ((flags & .Load) != 0) ? "from" : "into";
			if (Token.mText != word)
				return Fail(scope $"expected '{word}'");
			Next();
			if (!ParsePointer(out pointer))
				return false;
		}
		uint64 align = type.IsValid ? MathExtras.PowerOf2Ceil((uint64)type.Bytes) : 1;
		AAMDNodes aaInfo = default;
		MDNode ranges = null;
		while (Eat(.Comma))
		{
			if (IsWord("align"))
			{
				if (!ParseAlignment(out align))
					return false;
				if (((uint64)pointer.mOffset & (align - 1)) != 0)
					return Fail("specified alignment is more aligned than offset");
				continue;
			}
			if (IsWord("basealign"))
			{
				if (!ParseAlignment(out align))
					return false;
				continue;
			}
			if (EatWord("addrspace"))
			{
				if (!Is(.Integer) || IsNegative)
					return Fail("expected an integer literal after 'addrspace'");
				if (!GetUInt32(let addressSpace))
					return false;
				pointer.mAddressSpace = (.)addressSpace;
				Next();
				continue;
			}
			if (!Is(.MetadataKeyword) || IsMetadata("DIExpression") || IsMetadata("DILocation"))
				return Fail("expected 'align' or '!tbaa' or '!alias.scope' or '!noalias' or '!range' or '!noalias.addrspace'");
			let kind = Token.mText;
			Next();
			if (!Is(.Exclaim))
				return Fail("expected a metadata node");
			if (!ParseNode(let node))
				return false;
			switch (kind)
			{
			case "tbaa": aaInfo.mTBAA = node;
			case "alias.scope": aaInfo.mScope = node;
			case "noalias": aaInfo.mNoAlias = node;
			case "noalias.addrspace": aaInfo.mNoAliasAddrSpace = node;
			default: ranges = node;
			}
		}
		if (!Expect(.RParen))
			return false;
		result = mFunc.CreateMemOperand(pointer, flags, type, Math.Max(align, 1), aaInfo, ranges, scopeName, ordering, failureOrdering);
		return true;
	}
}
