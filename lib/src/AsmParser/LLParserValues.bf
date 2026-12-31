// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the constant parts of llvm/lib/AsmParser/LLParser.cpp and of InlineAsm::verify in llvm/lib/IR/InlineAsm.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.AsmParser;

enum ValueKind
{
	LocalId,
	LocalName,
	GlobalId,
	GlobalName,
	Int,
	Float,
	Null,
	Undef,
	Poison,
	Zero,
	None,
	EmptyArray,
	/// mConstant holds the finished value.
	Constant,
	/// mConstant holds the element.
	Splat,
	Struct,
	PackedStruct,
	InlineAsm
}

/// A value as written, before the type it is used with is known.
class ValueRef
{
	public ValueKind mKind;
	public int mPos;
	public uint64 mId;
	/// A name, or the text of inline assembly.
	public StringView mText;
	public StringView mConstraints;
	public Token mNumber;
	public Constant mConstant;
	public List<Constant> mElements ~ delete _;
	public bool mNoCFI;
	public bool mSideEffect, mAlignStack, mIntelDialect, mCanThrow;
	/// Set for callees only.
	public IRType mFunctionType;

	public bool IsGlobal => (mKind == .GlobalId) || (mKind == .GlobalName);
	public bool IsLocal => (mKind == .LocalId) || (mKind == .LocalName);

	public void AppendName(String strBuffer)
	{
		switch (mKind)
		{
		case .LocalId: strBuffer.AppendF($"%{mId}");
		case .LocalName: strBuffer.AppendF($"%{mText}");
		case .GlobalId: strBuffer.AppendF($"@{mId}");
		case .GlobalName: strBuffer.AppendF($"@{mText}");
		default:
		}
	}

	/// Names the same global or local.
	public bool Matches(ValueRef other) => (mKind == other.mKind) && ((mKind == .GlobalId) || (mKind == .LocalId) ? (mId == other.mId) : (mText == other.mText));
}

extension LLParser
{
	/// A blockaddress in a function that is not defined yet.
	class PendingBlock
	{
		public ValueRef mFunc = new .() ~ delete _;
		public ValueRef mLabel = new .() ~ delete _;
		public GlobalVariable mPlaceholder;
	}

	/// A dso_local_equivalent of a global that is not known yet.
	class PendingEquivalent
	{
		public ValueRef mGlobal = new .() ~ delete _;
		public GlobalVariable mPlaceholder;
	}

	List<PendingBlock> mPendingBlocks = new .() ~ DeleteContainerAndItems!(_);
	List<PendingEquivalent> mPendingEquivalents = new .() ~ DeleteContainerAndItems!(_);

	/// Stands in for a value after an error.
	Constant ErrorValue(IRType type) => mContext.GetPoison((type.IsFirstClass && !type.IsLabel) ? type : mContext.Int8Type);

	Constant ParseTypedConstant() => ParseConstant(ParseType());

	Constant ParseConstant(IRType type)
	{
		let reference = scope ValueRef();
		ParseValueRef(reference, type);
		let value = Convert(type, reference, null);
		if (let constant = value as Constant)
			return constant;
		Error(reference.mPos, "global values must be constants");
		return ErrorValue(type);
	}

	void ParseConstantList(List<Constant> list)
	{
		if (IsPunct('}') || IsPunct(']') || IsPunct('>') || IsPunct(')'))
			return;
		repeat
		{
			list.Add(ParseTypedConstant());
		}
		while (Eat(','));
	}

	/// The expected type is only needed for block addresses and may be null.
	void ParseValueRef(ValueRef reference, IRType expectedType)
	{
		let token = mLex.mToken;
		reference.mPos = token.mPos;
		switch (Kind)
		{
		case .GlobalId, .LocalId:
			reference.mKind = (Kind == .GlobalId) ? .GlobalId : .LocalId;
			reference.mId = token.mUInt;
			Next();
		case .GlobalVar, .LocalVar:
			reference.mKind = (Kind == .GlobalVar) ? .GlobalName : .LocalName;
			reference.mText = token.mText;
			Next();
		case .Integer, .Float:
			reference.mKind = (Kind == .Integer) ? .Int : .Float;
			reference.mNumber = token;
			Next();
		case .Punct:
			if (Eat('{'))
			{
				reference.mKind = .Struct;
				reference.mElements = new .();
				ParseConstantList(reference.mElements);
				Expect('}');
			}
			else if (Eat('<'))
				ParseAngleConstant(reference);
			else if (Eat('['))
				ParseArrayConstant(reference);
			else
				ErrorHere("expected value token");
		case .Keyword:
			Next();
			ParseWordValue(reference, token.mText, expectedType);
		default: ErrorHere("expected value token");
		}
	}

	void ParseAngleConstant(ValueRef reference)
	{
		let isStruct = Eat('{');
		let pos = Pos;
		let elements = new List<Constant>();
		reference.mElements = elements;
		ParseConstantList(elements);
		if (isStruct)
			Expect('}');
		Expect('>');
		if (isStruct)
		{
			reference.mKind = .PackedStruct;
			return;
		}
		if (mFailed)
			return;
		if (elements.IsEmpty)
		{
			Error(reference.mPos, "constant vector must not be empty");
			return;
		}
		let type = elements[0].mType;
		if (!type.IsInteger && !type.IsFloatingPoint && !type.IsPointer)
		{
			Error(pos, "vector elements must have integer, pointer or floating point type");
			return;
		}
		if (CheckElements(elements, pos, "vector"))
			SetConstant(reference, mContext.GetAggregate(mContext.GetVector(type, (uint64)elements.Count), elements));
	}

	void ParseArrayConstant(ValueRef reference)
	{
		let pos = Pos;
		let elements = new List<Constant>();
		reference.mElements = elements;
		ParseConstantList(elements);
		Expect(']');
		if (mFailed)
			return;
		if (elements.IsEmpty)
		{
			reference.mKind = .EmptyArray;
			return;
		}
		let type = elements[0].mType;
		if (!type.IsFirstClass)
		{
			Error(pos, scope $"invalid array element type: {type}");
			return;
		}
		if (CheckElements(elements, pos, "array"))
			SetConstant(reference, mContext.GetAggregate(mContext.GetArray(type, (uint64)elements.Count), elements));
	}

	bool CheckElements(List<Constant> elements, int pos, StringView kind)
	{
		for (let element in elements)
		{
			if (element.mType != elements[0].mType)
			{
				Error(pos, scope $"{kind} element #{@element.Index} is not of type '{elements[0].mType}'");
				return false;
			}
		}
		return true;
	}

	static void SetConstant(ValueRef reference, Constant value)
	{
		reference.mKind = .Constant;
		reference.mConstant = value;
	}

	/// The word is already consumed.
	void ParseWordValue(ValueRef reference, StringView word, IRType expectedType)
	{
		switch (word)
		{
		case "true": SetConstant(reference, mContext.GetBool(true));
		case "false": SetConstant(reference, mContext.GetBool(false));
		case "null": reference.mKind = .Null;
		case "undef": reference.mKind = .Undef;
		case "poison": reference.mKind = .Poison;
		case "zeroinitializer": reference.mKind = .Zero;
		case "none": reference.mKind = .None;
		case "c":
			let bytes = ParseString();
			SetConstant(reference, mContext.GetString(bytes));
		case "asm":
			reference.mKind = .InlineAsm;
			reference.mSideEffect = EatWord("sideeffect");
			reference.mAlignStack = EatWord("alignstack");
			reference.mIntelDialect = EatWord("inteldialect");
			reference.mCanThrow = EatWord("unwind");
			reference.mText = ParseString();
			Expect(',');
			reference.mConstraints = ParseString();
		case "blockaddress": ParseBlockAddress(reference, expectedType);
		case "dso_local_equivalent": ParseEquivalent(reference);
		case "no_cfi":
			ParseValueRef(reference, null);
			if (!reference.IsGlobal)
				Error(reference.mPos, "expected global value name in no_cfi");
			reference.mNoCFI = true;
		case "ptrauth": ParsePtrAuth(reference);
		case "splat":
			Expect('(');
			reference.mConstant = ParseTypedConstant();
			reference.mKind = .Splat;
			Expect(')');
		case "trunc", "bitcast", "addrspacecast", "inttoptr", "ptrtoaddr", "ptrtoint":
			Opcode.FromName(word, let opcode);
			Expect('(');
			let value = ParseTypedConstant();
			ExpectWord("to");
			let type = ParseType();
			Expect(')');
			if (mFailed)
				return;
			if (!ConstantFold.CastIsValid(opcode, value.mType, type))
			{
				Error(reference.mPos, scope $"invalid cast opcode for cast from '{value.mType}' to '{type}'");
				return;
			}
			SetConstant(reference, ConstantFold.GetCast(opcode, value, type));
		case "add", "sub", "xor":
			Opcode.FromName(word, let opcode);
			InstFlags flags = .None;
			while (opcode != .Xor)
			{
				if (EatWord("nuw"))
					flags |= .NUW;
				else if (EatWord("nsw"))
					flags |= .NSW;
				else
					break;
			}
			Expect('(');
			let a = ParseTypedConstant();
			Expect(',');
			let b = ParseTypedConstant();
			Expect(')');
			if (mFailed)
				return;
			if (a.mType != b.mType)
				Error(reference.mPos, "operands of constexpr must have same type");
			else if (!a.mType.IsIntOrIntVector)
				Error(reference.mPos, "constexpr requires integer or integer vector operands");
			else
				SetConstant(reference, ConstantFold.GetBinary(opcode, a, b, flags));
		case "getelementptr": ParseConstantGEP(reference);
		case "shufflevector", "insertelement", "extractelement":
			let elements = scope List<Constant>();
			Expect('(');
			ParseConstantList(elements);
			Expect(')');
			if (mFailed)
				return;
			let isExtract = word == "extractelement";
			if (elements.Count != (isExtract ? 2 : 3))
			{
				Error(reference.mPos, scope $"expected {isExtract ? "two" : "three"} operands to {word}");
				return;
			}
			let mask = scope List<int32>();
			if (word == "shufflevector")
			{
				if (!GetShuffleMask(elements[0], elements[1], elements[2], mask))
					Error(reference.mPos, "invalid operands to shufflevector");
				else
					SetConstant(reference, ConstantFold.GetShuffleVector(elements[0], elements[1], mask));
			}
			else if (isExtract)
			{
				if (!elements[0].mType.IsVector || !elements[1].mType.IsInteger)
					Error(reference.mPos, "invalid extractelement operands");
				else
					SetConstant(reference, ConstantFold.GetExtractElement(elements[0], elements[1]));
			}
			else if (!elements[0].mType.IsVector || (elements[1].mType != elements[0].mType.ElementType) || !elements[2].mType.IsInteger)
				Error(reference.mPos, "invalid insertelement operands");
			else
				SetConstant(reference, ConstantFold.GetInsertElement(elements[0], elements[1], elements[2]));
		default:
			if (Opcode.FromName(word, ?))
				Error(reference.mPos, scope $"{word} constexprs are no longer supported");
			else
				Error(reference.mPos, "expected value token");
		}
	}

	void ParseConstantGEP(ValueRef reference)
	{
		let flags = ParseGEPFlags();
		APInt low = .Zero(64), high = .Zero(64);
		let hasInRange = EatWord("inrange");
		if (hasInRange)
		{
			Expect('(');
			let lowToken = mLex.mToken;
			ParseAPInt(Context.cMaxIntWidth);
			Expect(',');
			let highToken = mLex.mToken;
			ParseAPInt(Context.cMaxIntWidth);
			Expect(')');
			if (mFailed)
				return;
			low = Extend(lowToken, 64);
			high = Extend(highToken, 64);
		}
		Expect('(');
		let type = ParseType();
		Expect(',');
		let operands = scope List<Constant>();
		ParseConstantList(operands);
		Expect(')');
		if (mFailed)
			return;
		if (operands.IsEmpty || !operands[0].mType.IsPtrOrPtrVector)
		{
			Error(reference.mPos, "base of getelementptr must be a pointer");
			return;
		}
		let baseType = operands[0].mType;
		if (hasInRange)
		{
			let width = mModule.mDataLayout.IndexBits(baseType.ScalarType.AddressSpace);
			low = low.SExtOrTrunc(width);
			high = high.SExtOrTrunc(width);
			if (!low.SLt(high))
			{
				Error(reference.mPos, "expected end to be larger than start");
				return;
			}
		}
		uint64 count = baseType.IsVector ? baseType.NumElements : 0;
		for (int i = 1; i < operands.Count; i++)
		{
			let indexType = operands[i].mType;
			if (!indexType.IsIntOrIntVector)
				Error(reference.mPos, "getelementptr index must be an integer");
			else if (indexType.IsVector)
			{
				if ((count != 0) && (indexType.NumElements != count))
					Error(reference.mPos, "getelementptr vector index has a wrong number of elements");
				count = indexType.NumElements;
			}
		}
		if ((operands.Count > 1) && !type.IsSized)
			Error(reference.mPos, "base element of getelementptr must be sized");
		else if (IsScalable(type))
			Error(reference.mPos, "invalid base element for constant getelementptr");
		if (mFailed)
			return;
		let values = scope List<Value>();
		for (let operand in operands)
			values.Add(operand);
		if (GetElementPtrInst.GetIndexedType(type, values) == null)
			Error(reference.mPos, "invalid getelementptr indices");
		else
			SetConstant(reference, ConstantFold.GetGEP(type, operands, flags, hasInRange, low, high));
	}

	static bool IsScalable(IRType type)
	{
		if (type.IsScalableVector || (type.IsTargetExt && ((type.mName == "aarch64.svcount") || (type.mName == "riscv.vector.tuple"))))
			return true;
		if (type.IsArray)
			return IsScalable(type.ElementType);
		if (type.IsStruct)
		{
			for (let field in type.mContained)
			{
				if (IsScalable(field))
					return true;
			}
		}
		return false;
	}

	InstFlags ParseGEPFlags()
	{
		InstFlags flags = .None;
		while (true)
		{
			// inbounds implies nusw.
			if (EatWord("inbounds"))
				flags |= .InBounds | .NUSW;
			else if (EatWord("nusw"))
				flags |= .NUSW;
			else if (EatWord("nuw"))
				flags |= .NUW;
			else
				return flags;
		}
	}

	/// Checks the operands of a shuffle and reads its mask.
	static bool GetShuffleMask(Value a, Value b, Value maskValue, List<int32> mask)
	{
		let type = maskValue.mType;
		if (!a.mType.IsVector || (a.mType != b.mType) || !type.IsVector || !type.ElementType.IsIntegerOf(32) ||
			(type.IsScalableVector != a.mType.IsScalableVector))
			return false;
		let constant = maskValue as Constant;
		if (constant == null)
			return false;
		let isUndef = constant is UndefValue;
		if (type.IsScalableVector && !isUndef && !constant.IsNullValue)
			return false;
		for (int i < (int)type.NumElements)
		{
			let element = isUndef ? null : type.IsScalableVector ? constant.SplatValue : constant.GetElement(i);
			if (let index = element as ConstantInt)
			{
				if (!type.IsScalableVector && (index.ZExtValue >= a.mType.NumElements * 2))
					return false;
				mask.Add((int32)index.ZExtValue);
			}
			else if (isUndef || (element is UndefValue))
				mask.Add(ShuffleVectorInst.cPoison);
			else
				return false;
		}
		return true;
	}

	void ParsePtrAuth(ValueRef reference)
	{
		let nullPointer = mContext.GetNull(mContext.GetPointer());
		Constant[5] operands = .(null, null, mContext.GetInt(mContext.Int64Type, 0), nullPointer, nullPointer);
		Expect('(');
		operands[0] = ParseTypedConstant();
		Expect(',');
		operands[1] = ParseTypedConstant();
		for (int i = 2; (i < 5) && Eat(','); i++)
			operands[i] = ParseTypedConstant();
		Expect(')');
		if (mFailed)
			return;
		if (!operands[0].mType.IsPointer)
			Error(reference.mPos, "constant ptrauth base pointer must be a pointer");
		else if (!(operands[1] is ConstantInt) || !operands[1].mType.IsIntegerOf(32))
			Error(reference.mPos, "constant ptrauth key must be i32 constant");
		else if (!(operands[2] is ConstantInt) || !operands[2].mType.IsIntegerOf(64))
			Error(reference.mPos, "constant ptrauth integer discriminator must be i64 constant");
		else if (!operands[3].mType.IsPointer)
			Error(reference.mPos, "constant ptrauth address discriminator must be a pointer");
		else if (!operands[4].mType.IsPointer)
			Error(reference.mPos, "constant ptrauth deactivation symbol must be a pointer");
		else
			SetConstant(reference, mContext.GetPtrAuth(operands));
	}

	/// The global a reference names, if it is already in the module.
	GlobalValue FindGlobal(ValueRef reference)
	{
		if (reference.mKind == .GlobalName)
			return mModule.GetNamed(reference.mText);
		return mNumberedGlobals.TryGetValue(reference.mId, let global) ? global : null;
	}

	void ParseBlockAddress(ValueRef reference, IRType expectedType)
	{
		let func = scope ValueRef();
		let label = scope ValueRef();
		Expect('(');
		ParseValueRef(func, null);
		Expect(',');
		ParseValueRef(label, null);
		Expect(')');
		if (mFailed)
			return;
		if (!func.IsGlobal)
		{
			Error(func.mPos, "expected function name in blockaddress");
			return;
		}
		if (!label.IsLocal)
		{
			Error(label.mPos, "expected basic block name in blockaddress");
			return;
		}
		let global = FindGlobal(func);
		if (global == null)
		{
			if ((expectedType != null) && !expectedType.IsPointer)
			{
				Error(reference.mPos, scope $"type of blockaddress must be a pointer and not '{expectedType}'");
				return;
			}
			let space = (expectedType != null) ? expectedType.AddressSpace : (mState != null) ? mState.mFunc.mType.AddressSpace : 0;
			let pending = new PendingBlock();
			CopyName(func, pending.mFunc);
			CopyName(label, pending.mLabel);
			pending.mPlaceholder = NewPlaceholder(space);
			mPendingBlocks.Add(pending);
			SetConstant(reference, pending.mPlaceholder);
			return;
		}
		let target = global as IRFunction;
		if (target == null)
		{
			Error(func.mPos, "expected function name in blockaddress");
			return;
		}
		BasicBlock block = null;
		if ((mState != null) && (mState.mFunc == target))
			block = GetLocal(label, mContext.LabelType) as BasicBlock;
		else if (target.IsDeclaration)
			Error(func.mPos, "cannot take blockaddress inside a declaration");
		else if (label.mKind == .LocalId)
			Error(label.mPos, "cannot take address of numeric label after the function is defined");
		else
			block = target.mSymbols.Lookup(label.mText) as BasicBlock;
		if (block != null)
			SetConstant(reference, mContext.GetBlockAddress(target, block));
		else
			Error(label.mPos, "referenced value is not a basic block");
	}

	static void CopyName(ValueRef from, ValueRef to)
	{
		to.mKind = from.mKind;
		to.mPos = from.mPos;
		to.mId = from.mId;
		to.mText = from.mText;
	}

	void ParseEquivalent(ValueRef reference)
	{
		let target = scope ValueRef();
		ParseValueRef(target, null);
		if (mFailed)
			return;
		if (!target.IsGlobal)
		{
			Error(target.mPos, "expected global value name in dso_local_equivalent");
			return;
		}
		let global = FindGlobal(target);
		if (global != null)
		{
			let equivalent = GetEquivalent(target, global);
			if (equivalent != null)
				SetConstant(reference, equivalent);
			return;
		}
		let pending = new PendingEquivalent();
		CopyName(target, pending.mGlobal);
		pending.mPlaceholder = NewPlaceholder(0);
		mPendingEquivalents.Add(pending);
		SetConstant(reference, pending.mPlaceholder);
	}

	Constant GetEquivalent(ValueRef reference, GlobalValue global)
	{
		if (global.mValueType.IsFunction)
			return mContext.GetGlobalWrapper(.DSOLocalEquivalent, global);
		Error(reference.mPos, "expected a function, alias to function, or ifunc in dso_local_equivalent");
		return null;
	}

	void ResolveEquivalents()
	{
		while (!mFailed && !mPendingEquivalents.IsEmpty)
		{
			let pending = mPendingEquivalents.Back;
			let global = FindGlobal(pending.mGlobal);
			if (global == null)
			{
				Error(pending.mGlobal.mPos, scope $"unknown function '{pending.mGlobal.mText}' referenced by dso_local_equivalent");
				return;
			}
			let equivalent = GetEquivalent(pending.mGlobal, global);
			if (equivalent == null)
				return;
			pending.mPlaceholder.ReplaceAllUsesWith(equivalent);
			delete pending.mPlaceholder;
			delete mPendingEquivalents.PopBack();
		}
	}

	/// Gives a reference its type. Local names are only valid while a function state is given. Never null.
	Value Convert(IRType type, ValueRef reference, FunctionState state)
	{
		let value = mFailed ? null : TryConvert(type, reference, state);
		return value ?? ErrorValue(type);
	}

	/// Null after an error.
	Value TryConvert(IRType type, ValueRef reference, FunctionState state)
	{
		Value Fail(StringView message)
		{
			Error(reference.mPos, message);
			return null;
		}

		if (type.IsFunction)
			return Fail("functions are not values, refer to them as pointers");
		let isPlain = type.IsFirstClass && !type.IsLabel;
		switch (reference.mKind)
		{
		case .LocalId, .LocalName:
			return (state != null) ? GetLocal(reference, type) : Fail("invalid use of function-local name");
		case .GlobalId, .GlobalName:
			let global = GetGlobal(reference, type);
			return ((global != null) && reference.mNoCFI) ? mContext.GetGlobalWrapper(.NoCFI, global) : global;
		case .InlineAsm:
			if (reference.mFunctionType == null)
				return Fail("invalid type for inline asm constraint string");
			let error = scope String();
			if (!VerifyInlineAsm(reference.mFunctionType, reference.mConstraints, error))
				return Fail(error);
			let inlineAsm = new InlineAsm(mContext.GetPointer(0));
			inlineAsm.mFunctionType = reference.mFunctionType;
			inlineAsm.mAsm = new .(reference.mText);
			inlineAsm.mConstraints = new .(reference.mConstraints);
			inlineAsm.mSideEffect = reference.mSideEffect;
			inlineAsm.mAlignStack = reference.mAlignStack;
			inlineAsm.mIntelDialect = reference.mIntelDialect;
			inlineAsm.mCanThrow = reference.mCanThrow;
			return mContext.OwnInlineAsm(inlineAsm);
		case .Int:
			if (!type.IsInteger)
				return Fail("integer constant must have integer type");
			return mContext.GetInt(type, Extend(reference.mNumber, type.BitWidth));
		case .Float:
			if (!type.IsFloatingPoint)
				return Fail("floating point constant invalid for type");
			if (!ConvertFloat(reference.mNumber.mFloat, type.FloatKind, let number))
				return Fail("floating point constant invalid for type");
			return mContext.GetFP(type, number);
		case .Null: return type.IsPointer ? mContext.GetNull(type) : Fail("null must be a pointer type");
		case .Undef: return isPlain ? mContext.GetUndef(type) : Fail("invalid type for undef constant");
		case .Poison: return isPlain ? mContext.GetPoison(type) : Fail("invalid type for poison constant");
		case .EmptyArray:
			return (type.IsArray && (type.NumElements == 0)) ? mContext.GetPoison(type) : Fail("invalid empty array initializer");
		case .Zero:
			return (isPlain && (!type.IsTargetExt || HasZeroInit(type))) ? mContext.GetNull(type) : Fail("invalid type for null constant");
		case .None: return type.IsToken ? mContext.GetNull(type) : Fail("invalid type for none constant");
		case .Constant:
			if (reference.mConstant.mType != type)
				return Fail(scope $"constant expression type mismatch: got type '{reference.mConstant.mType}' but expected '{type}'");
			return reference.mConstant;
		case .Splat:
			if (!type.IsVector)
				return Fail("vector constant must have vector type");
			if (reference.mConstant.mType != type.ElementType)
				return Fail(scope $"constant expression type mismatch: got type '{reference.mConstant.mType}' but expected '{type.ElementType}'");
			return mContext.GetSplat(type, reference.mConstant);
		case .Struct, .PackedStruct:
			if (!type.IsStruct)
				return Fail("constant expression type mismatch");
			let elements = reference.mElements;
			if (type.mContained.Count != elements.Count)
				return Fail("initializer with struct type has wrong # elements");
			if (type.mPacked != (reference.mKind == .PackedStruct))
				return Fail("packed'ness of initializer and type don't match");
			for (let element in elements)
			{
				if (element.mType != type.mContained[@element.Index])
					return Fail(scope $"element {@element.Index} of struct initializer doesn't match struct element type");
			}
			return mContext.GetAggregate(type, elements);
		}
	}

	static bool HasZeroInit(IRType type) => (type.mName == "aarch64.svcount") || (type.mName == "riscv.vector.tuple") ||
		(type.mName.StartsWith("spirv.") && (type.mName != "spirv.Image") && (type.mName != "spirv.SignedImage") && (type.mName != "spirv.Type") &&
			(type.mName != "spirv.IntegralConstant") && (type.mName != "spirv.Literal") && (type.mName != "spirv.Padding"));

	/// Decimal and plain hexadecimal numbers are doubles; they convert to the smaller types when that loses nothing.
	static bool ConvertFloat(APFloat value, FloatKind kind, out APFloat result)
	{
		result = value;
		if (value.mKind == kind)
			return true;
		if ((value.mKind != .Double) || ((kind != .Half) && (kind != .BFloat) && (kind != .Single)))
			return false;
		result = value.Convert(kind);
		let quietBit = APInt(value.mBits.Width, 1).Shl(value.mKind.Precision - 2);
		let expected = value.IsNaN ? (value.mBits | quietBit) : value.mBits;
		if (result.Convert(.Double).mBits != expected)
			return false;
		if (value.IsSignaling)
		{
			// Conversion made it quiet; a signaling NaN needs some other bit in place of the quiet one.
			let width = result.mBits.Width;
			let quiet = APInt(width, 1).Shl(kind.Precision - 2);
			var bits = result.mBits ^ quiet;
			if (APFloat(kind, bits).IsInfinity)
				bits = bits | APInt(width, 1).Shl(kind.Precision - 3);
			result = .(kind, bits);
		}
		return true;
	}

	/// Checks the constraint list of inline assembly against its function type.
	static bool VerifyInlineAsm(IRType type, StringView constraints, String error)
	{
		bool Fail(StringView message)
		{
			error.Set(message);
			return false;
		}

		if (type.mVarArg)
			return Fail("inline asm cannot be variadic");
		int outputs = 0, inputs = 0, clobbers = 0, indirect = 0, labels = 0;
		if (!constraints.IsEmpty)
		{
			for (var text in constraints.Split(','))
			{
				let kind = text.IsEmpty ? '\0' : text[0];
				let isClobber = kind == '~', isOutput = kind == '=', isLabel = kind == '!';
				if (isClobber || isOutput || isLabel)
					text.RemoveFromStart(1);
				let isIndirect = text.StartsWith('*');
				if (isIndirect)
					text.RemoveFromStart(1);
				if (!ScanConstraint(text, isClobber, isOutput))
					return Fail("failed to parse constraints");
				if (isOutput && !isIndirect)
				{
					if ((inputs != indirect) || (clobbers != 0) || (labels != 0))
						return Fail("output constraint occurs after input, clobber or label constraint");
					outputs++;
				}
				else if (isClobber)
					clobbers++;
				else if (isLabel)
				{
					if (clobbers != 0)
						return Fail("label constraint occurs after clobber constraint");
					labels++;
				}
				else
				{
					if (isOutput)
					{
						if ((inputs != indirect) || (clobbers != 0) || (labels != 0))
							return Fail("output constraint occurs after input, clobber or label constraint");
						indirect++;
					}
					if (clobbers != 0)
						return Fail("input constraint occurs after clobber constraint");
					inputs++;
				}
			}
		}
		let returnType = type.ReturnType;
		if ((outputs == 0) && !returnType.IsVoid)
			return Fail("inline asm without outputs must return void");
		if ((outputs == 1) && returnType.IsStruct)
			return Fail("inline asm with one output cannot return struct");
		if ((outputs > 1) && (!returnType.IsStruct || (returnType.mContained.Count != outputs)))
			return Fail("number of output constraints does not match number of return struct elements");
		if (type.NumParams != inputs)
			return Fail("number of input constraints does not match number of parameters");
		return true;
	}

	/// One constraint after its leading '~', '=', '!' and '*'.
	static bool ScanConstraint(StringView text, bool isClobber, bool isOutput)
	{
		int i = 0;
		if (text.IsEmpty || (isClobber && (text[0] != '{')))
			return false;
		bool earlyClobber = false, commutative = false;
		while ((i < text.Length) && ((text[i] == '&') || (text[i] == '%') || (text[i] == '#') || (text[i] == '*')))
		{
			if (text[i] == '&')
			{
				if (!isOutput || earlyClobber)
					return false;
				earlyClobber = true;
			}
			else if (text[i] == '%')
			{
				if (isClobber || commutative)
					return false;
				commutative = true;
			}
			else
				return false;
			i++;
		}
		if (i == text.Length)
			return false;
		while (i < text.Length)
		{
			switch (text[i])
			{
			case '{':
				let end = text.IndexOf('}', i);
				if (end < 0)
					return false;
				i = end + 1;
			case '^': i += 3;
			case '@':
				if (i + 1 >= text.Length)
					return false;
				i += 2 + (text[i + 1] - '0');
			default: i++;
			}
		}
		return i == text.Length;
	}
}
