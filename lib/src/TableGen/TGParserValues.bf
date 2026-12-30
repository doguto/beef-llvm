// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TableGen/TGParser.cpp: types and values
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.TableGen;

extension TGParser
{
	/// Reports an error where a value was expected.
	Init Fail(SMLoc loc, StringView message)
	{
		Error(loc, message);
		return null;
	}

	Init TokFail(StringView message) => Fail(mLex.Loc, message);

	/// RangePiece ::= INTVAL (('...' | '-')? INTVAL)?
	/// The first value may have been parsed already.
	bool ParseRangePiece(List<uint32> ranges, TypedInit first = null)
	{
		let value = (first ?? ParseValue(null)) as IntInit;
		if (value == null)
			return TokError("expected integer or bitrange");
		let start = value.mValue;
		if (start < 0)
			return TokError("invalid range, cannot be negative");
		int64 end = start;
		switch (mLex.mCode)
		{
		case .DotDotDot, .Minus:
			mLex.Lex();
			let endValue = ParseValue(null) as IntInit;
			if (endValue == null)
				return TokError("expected integer value as end of range");
			end = endValue.mValue;
		case .IntVal:
			end = -mLex.mIntVal;
			mLex.Lex();
		default:
		}
		if (end < 0)
			return TokError("invalid range, cannot be negative");
		let step = (start <= end) ? 1 : -1;
		for (int64 i = start; true; i += step)
		{
			ranges.Add((.)i);
			if (i == end)
				return false;
		}
	}

	/// RangeList ::= RangePiece (',' RangePiece)*
	/// Leaves the list empty on error.
	void ParseRangeList(List<uint32> result)
	{
		repeat
		{
			if (ParseRangePiece(result))
			{
				result.Clear();
				return;
			}
		}
		while (Consume(.Comma));
	}

	/// Parses a list of bits in brackets, if there is one, with the lowest bit first.
	bool ParseOptionalBits(List<uint32> bits, TokKind open, TokKind close, StringView message, StringView note)
	{
		let loc = mLex.Loc;
		if (!Consume(open))
			return false;
		ParseRangeList(bits);
		if (bits.IsEmpty)
			return true;
		if (Expect(close, message))
			return Error(loc, note);
		Reverse(bits);
		return false;
	}

	static void Reverse<T>(List<T> list)
	{
		for (int i < list.Count / 2)
			Swap!(list[i], list[list.Count - 1 - i]);
	}

	RecTy TypeFail(StringView message)
	{
		TokError(message);
		return null;
	}

	/// Type ::= 'string' | 'code' | 'bit' | 'bits' '<' INTVAL '>' | 'int' | 'list' '<' Type '>' | 'dag' | ClassID
	RecTy ParseType()
	{
		switch (mLex.mCode)
		{
		case .String, .Code:
			mLex.Lex();
			return mRecords.mStringTy;
		case .Bit:
			mLex.Lex();
			return mRecords.mBitTy;
		case .Int:
			mLex.Lex();
			return mRecords.mIntTy;
		case .Dag:
			mLex.Lex();
			return mRecords.mDagTy;
		case .Id:
			if (mTypeAliases.TryGetValue(mLex.mStrVal, let alias))
			{
				mLex.Lex();
				return alias;
			}
			let cls = ParseClassID();
			return (cls != null) ? mRecords.GetRecordTy(cls) : TypeFail("unknown class name");
		case .Bits:
			if (mLex.Lex() != .Less)
				return TypeFail("expected '<' after bits type");
			if (mLex.Lex() != .IntVal)
				return TypeFail("expected integer in bits<n> type");
			let size = mLex.mIntVal;
			if (mLex.Lex() != .Greater)
				return TypeFail("expected '>' at end of bits<n> type");
			mLex.Lex();
			if ((size < 0) || (size > uint16.MaxValue))
				return TypeFail("unsupported number of bits in bits<n> type");
			return mRecords.GetBitsTy(size);
		case .List:
			if (mLex.Lex() != .Less)
				return TypeFail("expected '<' after list type");
			mLex.Lex();
			let element = ParseType();
			if (element == null)
				return null;
			return Consume(.Greater) ? element.ListTy : TypeFail("expected '>' at end of list<ty> type");
		default:
			return TypeFail("Unknown token when expecting a type");
		}
	}

	/// Looks up a name.
	Init ParseIDValue(Record rec, StringInit name, SMLoc loc, NameMode mode)
	{
		if (let variable = mScope.Find(name))
			return variable;
		if (mode == .Name)
			return name;
		if (let global = mRecords.GetGlobal(name.mValue))
			return global;
		// A definition may refer to itself, but its type is only known in the end.
		if ((rec != null) && !rec.IsClass && (mCurMultiClass == null) && (rec.mName == name))
			return UnOpInit.Get(.Cast, name, rec.GetRecordTy());
		return Fail(loc, scope $"Variable not defined: '{name.mValue}'");
	}

	/// SimpleValue ::= ID | INTVAL | STRVAL+ | CODEFRAGMENT | '?' | '{' ValueList '}' | ClassID '<' ArgValueList '>'
	///     | '[' ValueList ']' ('<' Type '>')? | '(' Value (':' VARNAME)? DagArgList ')' | Operation
	Init ParseSimpleValue(Record rec, RecTy itemType, NameMode mode)
	{
		if (mLex.mCode.IsBangOperator)
			return ParseOperation(rec, itemType);
		Init result;
		switch (mLex.mCode)
		{
		case .TrueVal:
			result = mRecords.GetInt(1);
		case .FalseVal:
			result = mRecords.GetInt(0);
		case .IntVal:
			result = mRecords.GetInt(mLex.mIntVal);
		case .BinaryIntVal:
			let bits = scope Init[mLex.BinaryDigits];
			for (int i < bits.Count)
				bits[i] = mRecords.GetBit((i < 64) && ((mLex.mIntVal >> i) & 1 != 0));
			result = BitsInit.Get(mRecords, bits);
		case .StrVal:
			let text = scope String(mLex.mStrVal);
			while (mLex.Lex() == .StrVal)
				text.Append(mLex.mStrVal);
			return mRecords.GetString(text);
		case .CodeFragment:
			result = mRecords.GetString(mLex.mStrVal, true);
		case .Question:
			result = mRecords.mUnset;
		case .Id:
			return ParseIDOrClass(rec, mode);
		case .LBrace:
			return ParseBitList(rec);
		case .LSquare:
			return ParseList(rec, itemType);
		case .LParen:
			return ParseDag(rec);
		default:
			return TokFail("Unknown or reserved token when parsing a value");
		}
		mLex.Lex();
		return result;
	}

	Init ParseIDOrClass(Record rec, NameMode mode)
	{
		let loc = mLex.Loc;
		let name = TokenString;
		let next = mLex.Lex();
		// The name of a named argument.
		if (next == .Equal)
			return name;
		if (next != .Less)
			return ParseIDValue(rec, name, loc, mode);
		let cls = mRecords.GetClass(name.mValue);
		if (cls == null)
			return Fail(loc, scope $"Expected a class name, got '{name.mValue}'");
		mLex.Lex();
		let args = scope List<ArgumentInit>();
		let locs = scope List<SMLoc>();
		if (ParseTemplateArgValueList(args, locs, rec, cls) || CheckTemplateArgValues(args, locs, cls)
			|| ResolveArguments(cls, args, loc, scope (argName, value) => {}))
			return null;
		return VarDefInit.Get(loc, cls, args).Fold();
	}

	Init ParseBitList(Record rec)
	{
		let loc = mLex.Loc;
		mLex.Lex();
		let values = scope List<Init>();
		if (mLex.mCode != .RBrace)
		{
			ParseValueList(values, rec);
			if (values.IsEmpty)
				return null;
		}
		if (Expect(.RBrace, "expected '}' at end of bit list value"))
			return null;
		// The highest bit is the first in the source.
		let bits = scope List<Init>();
		for (let value in values)
		{
			let variable = value as VarInit;
			int count = 0;
			if (let known = value as BitsInit)
				count = known.Count;
			else if ((variable != null) && (variable.mType.mKind == .Bits))
				count = ((BitsRecTy)variable.mType).mSize;
			else
			{
				let bit = value.GetCastTo(mRecords.mBitTy);
				if (bit == null)
					return Fail(loc, scope $"Element #{@value.Index} ({value}) is not convertable to a bit");
				bits.Add(bit);
			}
			for (int i = count - 1; i >= 0; i--)
				bits.Add(value.GetBit(i));
		}
		Reverse(bits);
		return BitsInit.Get(mRecords, bits);
	}

	Init ParseList(Record rec, RecTy itemType)
	{
		mLex.Lex();
		if ((itemType != null) && (itemType.mKind != .List))
			return TokFail(scope $"Encountered a list when expecting a {itemType}");
		let expectedTy = (itemType as ListRecTy)?.mElement;
		let values = scope List<Init>();
		if (mLex.mCode != .RSquare)
		{
			ParseValueList(values, rec, expectedTy);
			if (values.IsEmpty)
				return null;
		}
		if (Expect(.RSquare, "expected ']' at end of list value"))
			return null;
		RecTy givenTy = null;
		if (Consume(.Less))
		{
			givenTy = ParseType();
			if ((givenTy == null) || Expect(.Greater, "expected '>' at end of list element type"))
				return null;
		}
		RecTy elementTy = null;
		for (let value in values)
		{
			let typed = value as TypedInit;
			if (typed == null)
				continue;
			elementTy = (elementTy != null) ? RecTy.Resolve(elementTy, typed.mType) : typed.mType;
			if (elementTy == null)
				return TokFail("Incompatible types in list elements");
		}
		if (givenTy != null)
		{
			if ((elementTy != null) && !elementTy.IsConvertibleTo(givenTy))
				return TokFail("Incompatible types in list elements");
			elementTy = givenTy;
		}
		if (elementTy == null)
		{
			if (expectedTy == null)
				return TokFail("No type for list");
			elementTy = expectedTy;
		}
		else if ((expectedTy != null) && !elementTy.IsConvertibleTo(expectedTy))
			return TokFail(scope $"Element type mismatch for list: element type '{elementTy}' not convertible to '{expectedTy}");
		return ListInit.Get(values, elementTy);
	}

	Init ParseDag(Record rec)
	{
		switch (mLex.Lex())
		{
		case .Id, .XCast, .Question, .XGetDagOp, .LSquare:
		default:
			return TokFail("expected identifier or list of value types in dag init");
		}
		let op = ParseValue(rec);
		if (op == null)
			return null;
		StringInit opName = null;
		if (Consume(.Colon))
		{
			if (mLex.mCode != .VarName)
				return TokFail("expected variable name in dag operator");
			opName = TokenString;
			mLex.Lex();
		}
		let args = scope List<Init>();
		let names = scope List<StringInit>();
		if (mLex.mCode != .RParen)
		{
			// DagArg ::= Value (':' VARNAME)? | VARNAME
			repeat
			{
				Init value = mRecords.mUnset;
				StringInit name = null;
				if (mLex.mCode == .VarName)
				{
					name = TokenString;
					mLex.Lex();
				}
				else
				{
					value = ParseValue(rec);
					if (value == null)
						return null;
					if (mLex.mCode == .Colon)
					{
						if (mLex.Lex() != .VarName)
							return TokFail("expected variable name in dag literal");
						name = TokenString;
						mLex.Lex();
					}
				}
				args.Add(value);
				names.Add(name);
			}
			while (Consume(.Comma));
		}
		if (Expect(.RParen, "expected ')' in dag init"))
			return null;
		return DagInit.Get(op, opName, args, names);
	}

	/// Value ::= SimpleValue ValueSuffix*
	/// ValueSuffix ::= '{' RangeList '}' | '[' SliceElements ']' | '.' ID | '#' Value?
	Init ParseValue(Record rec, RecTy itemType = null, NameMode mode = .Value)
	{
		let loc = mLex.Loc;
		var result = ParseSimpleValue(rec, itemType, mode);
		while (result != null)
		{
			switch (mLex.mCode)
			{
			case .LBrace:
				// After a name, this begins the body of the object.
				if (mode == .Name)
					return result;
				let braceLoc = mLex.Loc;
				mLex.Lex();
				let bits = scope List<uint32>();
				ParseRangeList(bits);
				if (bits.IsEmpty)
					return null;
				Reverse(bits);
				result = result.ConvertBitRange(bits);
				if (result == null)
					return Fail(braceLoc, "Invalid bit range for value");
				if (Expect(.RBrace, "expected '}' at end of bit range list"))
					return null;
			case .LSquare:
				let list = result as TypedInit;
				if (list == null)
					return Fail(loc, "Invalid value, list expected");
				let listTy = list.mType as ListRecTy;
				if (listTy == null)
					return Fail(loc, scope $"Type '{list.mType}' is invalid, list expected");
				mLex.Lex();
				let index = ParseSliceElements(rec, true);
				if (index == null)
					return null;
				let isSlice = index.mType.mKind == .List;
				result = BinOpInit.Get(isSlice ? .ListSlice : .ListElem, list, index, isSlice ? listTy : listTy.mElement).Fold(rec);
				if (Expect(.RSquare, "expected ']' at end of list slice"))
					return null;
			case .Dot:
				if (mLex.Lex() != .Id)
					return TokFail("expected field identifier after '.'");
				let name = TokenString;
				if (result.GetFieldType(name) == null)
					return TokFail(scope $"Cannot access field '{name.mValue}' of value '{result}'");
				result = FieldInit.Get(result, name).Fold(rec);
				mLex.Lex();
			case .Paste:
				result = ParsePaste(rec, result, itemType);
			default:
				return result;
			}
		}
		return null;
	}

	/// Whether the token after a trailing '#' begins the body of an object.
	bool AtObjectBody => (mLex.mCode == .Colon) || (mLex.mCode == .Semi) || (mLex.mCode == .LBrace);

	/// A value as a string for pasting.
	TypedInit CastToString(TypedInit value, SMLoc loc, Record rec)
	{
		if (value.mType == mRecords.mStringTy)
			return value;
		let cast = UnOpInit.Get(.Cast, value, mRecords.mStringTy).Fold(rec) as TypedInit;
		if (cast == null)
			Error(loc, scope $"can't cast '{value}' to string");
		return cast;
	}

	Init ParsePaste(Record rec, Init left, RecTy itemType)
	{
		let loc = mLex.Loc;
		let lhs = left as TypedInit;
		if (lhs == null)
			return Fail(loc, "LHS of paste is not typed!");
		if (lhs.mType.mKind == .List)
		{
			mLex.Lex();
			if (AtObjectBody)
				return lhs;
			let rhs = ParseValue(rec, itemType);
			return (rhs != null) ? BinOpInit.GetListConcat(lhs, rhs) : null;
		}
		let leftText = CastToString(lhs, loc, rec);
		if (leftText == null)
			return null;
		mLex.Lex();
		if (AtObjectBody)
			return BinOpInit.GetStrConcat(leftText, mRecords.GetString(""));
		let right = ParseValue(rec, null, .Name);
		if (right == null)
			return null;
		let rhs = right as TypedInit;
		if (rhs == null)
			return Fail(loc, "RHS of paste is not typed!");
		let rightText = CastToString(rhs, loc, rec);
		return (rightText != null) ? BinOpInit.GetStrConcat(leftText, rightText) : null;
	}

	/// SliceElement ::= Value (('...' | '-')? Value)?
	/// The result is an integer or a list.
	TypedInit ParseSliceElement(Record rec)
	{
		let loc = mLex.Loc;
		let lhs = ParseValue(rec) as TypedInit;
		if (lhs == null)
			return null;
		TypedInit rhs;
		switch (mLex.mCode)
		{
		case .DotDotDot, .Minus:
			mLex.Lex();
			let endLoc = mLex.Loc;
			rhs = ParseValue(rec) as TypedInit;
			if (rhs == null)
				return null;
			if (rhs.mType.mKind != .Int)
			{
				Error(endLoc, scope $"expected int...int, got {rhs.mType}");
				return null;
			}
		case .IntVal:
			let end = -mLex.mIntVal;
			if (end < 0)
			{
				TokError("invalid range, cannot be negative");
				return null;
			}
			rhs = mRecords.GetInt(end);
			mLex.Lex();
		default:
			return lhs;
		}
		if (lhs.mType.mKind != .Int)
		{
			Error(loc, scope $"expected int...int, got {lhs.mType}");
			return null;
		}
		return (.)BinOpInit.Get(.RangeC, lhs, rhs, mRecords.mIntTy.ListTy).Fold(rec);
	}

	/// SliceElements ::= (SliceElement ',')* SliceElement ','?
	/// The result is a list, except that one integer without a comma stays one if allowed.
	TypedInit ParseSliceElements(Record rec, bool allowSingle)
	{
		var allowSingle;
		let indices = scope List<Init>();
		TypedInit result = null;
		void Append(TypedInit slice)
		{
			result = (result != null) ? BinOpInit.GetListConcat(result, slice) : slice;
		}
		repeat
		{
			let loc = mLex.Loc;
			let value = ParseSliceElement(rec);
			if (value == null)
				return null;
			if (let listTy = value.mType as ListRecTy)
			{
				if (listTy.mElement.mKind != .Int)
				{
					Error(loc, scope $"expected list<int>, got {listTy}");
					return null;
				}
				if (!indices.IsEmpty)
					Append(ListInit.Get(indices, mRecords.mIntTy));
				indices.Clear();
				Append(value);
				allowSingle = false;
			}
			else if (value.mType.mKind != .Int)
			{
				Error(loc, scope $"unhandled type {value.mType} in range");
				return null;
			}
			else
				indices.Add(value);
			if (!Consume(.Comma))
				break;
			allowSingle = false;
		}
		while (mLex.mCode != .RSquare);
		if (allowSingle)
			return (.)indices[0];
		if (!indices.IsEmpty)
			Append(ListInit.Get(indices, mRecords.mIntTy));
		return result;
	}

	/// ValueList ::= Value (',' Value)*
	/// Leaves the list empty on error.
	void ParseValueList(List<Init> result, Record rec, RecTy itemType = null)
	{
		repeat
		{
			// Lists may have a comma at the end.
			if (!result.IsEmpty && (mLex.mCode == .RSquare))
				return;
			let value = ParseValue(rec, itemType);
			if (value == null)
			{
				result.Clear();
				return;
			}
			result.Add(value);
		}
		while (Consume(.Comma));
	}

	/// ArgValueList ::= (Value (',' Value)*)? (',' ID '=' Value)* '>'
	bool ParseTemplateArgValueList(List<ArgumentInit> result, List<SMLoc> locs, Record rec, Record argsRec)
	{
		if (Consume(.Greater))
			return false;
		bool hasNamed = false;
		for (int index = 0; true; index++)
		{
			if (index >= argsRec.mTemplateArgs.Count)
				return TokError(scope $"Too many template arguments: {index + 1}");
			var loc = mLex.Loc;
			locs.Add(loc);
			var value = ParseValue(rec, hasNamed ? null : argsRec.GetValue(argsRec.mTemplateArgs[index]).mType);
			if (value == null)
				return true;
			if (mLex.mCode == .Equal)
			{
				let name = value as StringInit;
				if (name == null)
					return Error(loc, "The name of named argument should be a valid identifier");
				let qualified = QualifyName(argsRec, name);
				let arg = argsRec.GetValue(qualified);
				if (arg == null)
					return Error(loc, scope $"Argument {name} doesn't exist");
				mLex.Lex();
				loc = mLex.Loc;
				value = ParseValue(rec, arg.mType);
				if (value == null)
					return true;
				if (value is UnsetInit)
					return Error(loc, scope $"The value of named argument should be initialized, but we got '{value}'");
				result.Add(ArgumentInit.Get(value, 0, qualified));
				hasNamed = true;
			}
			else
			{
				if (hasNamed)
					return Error(loc, "Positional argument should be put before named argument");
				result.Add(ArgumentInit.Get(value, index, null));
			}
			if (Consume(.Greater))
				return false;
			if (Expect(.Comma, "Expected comma before next argument"))
				return true;
		}
	}

	/// Converts template arguments to their types. True if one does not fit.
	bool CheckTemplateArgValues(List<ArgumentInit> values, List<SMLoc> locs, Record argsRec)
	{
		bool failed = false;
		for (int i < values.Count)
		{
			let value = values[i].mValue as TypedInit;
			if (value == null)
				continue;
			let arg = argsRec.GetValue(values[i].mName ?? argsRec.mTemplateArgs[values[i].mIndex]);
			let cast = value.GetCastTo(arg.mType);
			if (cast != null)
			{
				values[i] = values[i].WithValue(cast);
				continue;
			}
			let name = arg.mName.AppendUnquoted(.. scope .());
			failed |= Error(locs[i], scope $"Value specified for template argument '{name}' is of type {value.mType}; expected type {arg.mType}: {value}");
		}
		return failed;
	}
}
