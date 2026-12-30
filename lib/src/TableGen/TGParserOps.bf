// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TableGen/TGParser.cpp: bang operators
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.TableGen;

extension TGParser
{
	/// Operation ::= XOperator ('<' Type '>')? '(' Args ')'
	Init ParseOperation(Record rec, RecTy itemType)
	{
		let op = mLex.mCode;
		switch (op)
		{
		case .XNot, .XToLower, .XToUpper, .XListFlatten, .XLog2, .XHead, .XTail, .XSize, .XEmpty, .XCast, .XRepr, .XGetDagOp,
			.XGetDagOpName, .XInitialized:
			return ParseUnary(rec);
		case .XIsA:
			return ParseIsA(rec);
		case .XExists:
			return ParseExists(rec);
		case .XInstances:
			return ParseInstances(rec);
		case .XForEach, .XFilter:
			return ParseForEachFilter(rec, itemType);
		case .XRange:
			return ParseRange(rec);
		case .XSetDagArg, .XSetDagName, .XDag, .XIf, .XSubst:
			return ParseTernary(rec, itemType);
		case .XSubstr, .XFind:
			return ParseSubstrFind(rec, itemType);
		case .XCond:
			return ParseCond(rec, itemType);
		case .XFoldl:
			return ParseFoldl(rec);
		default:
			return ParseBinary(rec, itemType);
		}
	}

	/// OperatorType ::= '<' Type '>'
	RecTy ParseOperatorType()
	{
		const String cMessage = "expected type name for operator";
		if (Expect(.Less, cMessage))
			return null;
		if (mLex.mCode == .Code)
			TokError("the 'code' type is not allowed in bang operators; use 'string'");
		let type = ParseType();
		if (type == null)
			return TypeFail(cMessage);
		return Expect(.Greater, cMessage) ? null : type;
	}

	/// Whether a value may be of one of the given types.
	static bool IsTyped(Init value, params RecTyKind[] kinds)
	{
		let typed = value as TypedInit;
		if (typed == null)
			return false;
		for (let kind in kinds)
		{
			if (typed.mType.mKind == kind)
				return true;
		}
		return false;
	}

	/// Unary ::= XOperator '(' Value ')'
	Init ParseUnary(Record rec)
	{
		let token = mLex.mCode;
		mLex.Lex();
		UnaryOp op;
		// The type is only known later if it depends on the operand.
		RecTy type = null;
		switch (token)
		{
		case .XCast:
			op = .Cast;
			type = ParseOperatorType();
			if (type == null)
				return TokFail("did not get type for unary operator");
		case .XGetDagOp:
			op = .GetDagOp;
			if (mLex.mCode == .Less)
			{
				type = ParseOperatorType();
				if (type == null)
					return TokFail("did not get type for unary operator");
				if (type.mKind != .Record)
					TokError("type for !getdagop must be a record type");
			}
			else
				type = mRecords.GetRecordTy(Span<Record>());
		case .XRepr: op = .Repr; type = mRecords.mStringTy;
		case .XToLower: op = .ToLower; type = mRecords.mStringTy;
		case .XToUpper: op = .ToUpper; type = mRecords.mStringTy;
		case .XGetDagOpName: op = .GetDagOpName; type = mRecords.mStringTy;
		case .XNot: op = .Not; type = mRecords.mIntTy;
		case .XLog2: op = .Log2; type = mRecords.mIntTy;
		case .XSize: op = .Size; type = mRecords.mIntTy;
		case .XEmpty: op = .Empty; type = mRecords.mIntTy;
		case .XInitialized: op = .Initialized; type = mRecords.mIntTy;
		case .XHead: op = .Head;
		case .XTail: op = .Tail;
		default: op = .ListFlatten;
		}
		if (Expect(.LParen, "expected '(' after unary operator"))
			return null;
		let operand = ParseValue(rec);
		if (operand == null)
			return null;
		switch (op)
		{
		case .Empty, .Size:
			if (!IsTyped(operand, .List, .String, .Dag))
				return TokFail("expected string, list, or dag type argument in unary operator");
		case .Head, .Tail, .ListFlatten:
			if (!IsTyped(operand, .List))
				return TokFail("expected list type argument in unary operator");
			var elementTy = ((ListRecTy)((TypedInit)operand).mType).mElement;
			if (let list = operand as ListInit)
			{
				if (list.Count == 0)
					return TokFail("empty list argument in unary operator");
				let first = list.Elements[0] as TypedInit;
				if (first == null)
					return TokFail("untyped list element in unary operator");
				elementTy = first.mType;
			}
			// Flattening a list whose elements are not lists does nothing.
			if (op == .Head)
				type = elementTy;
			else
				type = ((op == .ListFlatten) && (elementTy.mKind == .List)) ? elementTy : elementTy.ListTy;
		default:
		}
		if (Expect(.RParen, "expected ')' in unary operator"))
			return null;
		return UnOpInit.Get(op, operand, type).Fold(rec);
	}

	/// IsA ::= '!isa' '<' Type '>' '(' Value ')'
	Init ParseIsA(Record rec)
	{
		mLex.Lex();
		let type = ParseOperatorType();
		if ((type == null) || Expect(.LParen, "expected '(' after type of !isa"))
			return null;
		let value = ParseValue(rec);
		if ((value == null) || Expect(.RParen, "expected ')' in !isa"))
			return null;
		return IsAOpInit.Get(type, value).Fold();
	}

	/// Exists ::= '!exists' '<' Type '>' '(' Value ')'
	Init ParseExists(Record rec)
	{
		mLex.Lex();
		let type = ParseOperatorType();
		if ((type == null) || Expect(.LParen, "expected '(' after type of !exists"))
			return null;
		let loc = mLex.Loc;
		let value = ParseValue(rec);
		if (value == null)
			return null;
		if (IsTyped(value, .Record))
			return Fail(loc, "expected string type argument in !exists operator, please use !isa instead");
		if (!IsTyped(value, .String))
			return Fail(loc, "expected string type argument in !exists operator");
		if (Expect(.RParen, "expected ')' in !exists"))
			return null;
		return ExistsOpInit.Get(type, value).Fold(rec);
	}

	/// Instances ::= '!instances' '<' Type '>' '(' Regex? ')'
	Init ParseInstances(Record rec)
	{
		mLex.Lex();
		let type = ParseOperatorType();
		if ((type == null) || Expect(.LParen, "expected '(' after type of !instances"))
			return null;
		Init pattern = mRecords.GetString(".*");
		if (mLex.mCode != .RParen)
		{
			let loc = mLex.Loc;
			pattern = ParseValue(rec);
			if (pattern == null)
				return null;
			if (!IsTyped(pattern, .String))
				return Fail(loc, "expected string type argument in !instances operator");
		}
		if (Expect(.RParen, "expected ')' in !instances"))
			return null;
		return InstancesOpInit.Get(type, pattern).Fold(rec);
	}

	static BinaryOp GetBinaryOp(TokKind token)
	{
		switch (token)
		{
		case .XConcat: return .Concat;
		case .XMatch: return .Match;
		case .XAdd: return .Add;
		case .XSub: return .Sub;
		case .XMul: return .Mul;
		case .XDiv: return .Div;
		case .XAnd: return .And;
		case .XOr: return .Or;
		case .XXor: return .Xor;
		case .XSra: return .Sra;
		case .XSrl: return .Srl;
		case .XShl: return .Shl;
		case .XEq: return .Eq;
		case .XNe: return .Ne;
		case .XLe: return .Le;
		case .XLt: return .Lt;
		case .XGe: return .Ge;
		case .XGt: return .Gt;
		case .XListConcat: return .ListConcat;
		case .XListSplat: return .ListSplat;
		case .XListRemove: return .ListRemove;
		case .XStrConcat: return .StrConcat;
		case .XInterleave: return .Interleave;
		case .XSetDagOp: return .SetDagOp;
		case .XSetDagOpName: return .SetDagOpName;
		case .XGetDagArg: return .GetDagArg;
		case .XGetDagName: return .GetDagName;
		default: Runtime.FatalError("unknown bang operator");
		}
	}

	/// Checks an argument whose type is not given by the operator. The count includes the argument.
	bool CheckBinaryArg(BinaryOp op, SMLoc opLoc, SMLoc loc, RecTy type, int count, RecTy itemType)
	{
		bool Converts(RecTy to) => type.IsConvertibleTo(to);
		let intTy = mRecords.mIntTy, stringTy = mRecords.mStringTy;
		switch (op)
		{
		case .ListConcat, .ListRemove:
			if (type.mKind != .List)
				return Error(loc, scope $"expected a list, got value of type '{type}'");
		case .ListSplat:
			if ((itemType != null) && (count == 1))
			{
				if (itemType.mKind != .List)
					return Error(opLoc, scope $"expected output type to be a list, got type '{itemType}'");
				if (!type.ListTy.IsConvertibleTo(itemType))
					return Error(opLoc, scope $"expected first arg type to be '{type}', got value of type '{((ListRecTy)itemType).mElement}'");
			}
			if ((count == 2) && (type.mKind != .Int))
				return Error(loc, scope $"expected second parameter to be an int, got value of type '{type}'");
		case .Eq, .Ne:
			if (!Converts(intTy) && !Converts(stringTy) && !Converts(mRecords.GetRecordTy(Span<Record>())))
				return Error(loc, scope $"expected bit, bits, int, string, or record; got value of type '{type}'");
		case .GetDagArg, .Le, .Lt, .Ge, .Gt:
			if (!Converts(intTy) && !Converts(stringTy))
				return Error(loc, scope $"expected bit, bits, int, or string; got value of type '{type}'");
		case .Interleave:
			if ((count == 1) && (type != stringTy.ListTy) && !Converts(intTy.ListTy))
				return Error(loc, scope $"expected list of string, int, bits, or bit; got value of type '{type}'");
			if ((count == 2) && (type.mKind != .String))
				return Error(loc, scope $"expected second argument to be a string, got value of type '{type}'");
		default:
		}
		return false;
	}

	/// Binary ::= XOperator '(' Value (',' Value)* ')'
	Init ParseBinary(Record rec, RecTy itemType)
	{
		let token = mLex.mCode;
		let opLoc = mLex.Loc;
		mLex.Lex();
		let op = GetBinaryOp(token);

		// The types of the result and of the next argument, or null if they depend on the arguments.
		RecTy type = null, argTy = null;
		bool isArithmetic = false;
		switch (op)
		{
		case .Match:
			type = mRecords.mBitTy;
			argTy = mRecords.mStringTy;
		case .Concat, .SetDagOp, .SetDagOpName:
			type = argTy = mRecords.mDagTy;
		case .GetDagArg:
			type = ParseOperatorType();
			if (type == null)
				return TokFail("did not get type for !getdagarg operator");
			argTy = mRecords.mDagTy;
		case .GetDagName:
			type = mRecords.mStringTy;
			argTy = mRecords.mDagTy;
		case .And, .Or, .Xor, .Sra, .Srl, .Shl, .Add, .Sub, .Mul, .Div:
			type = argTy = mRecords.mIntTy;
			isArithmetic = true;
		case .Eq, .Ne, .Le, .Lt, .Ge, .Gt:
			type = mRecords.mBitTy;
		case .ListConcat, .ListRemove:
			argTy = itemType;
		case .StrConcat:
			type = argTy = mRecords.mStringTy;
		case .Interleave:
			type = mRecords.mStringTy;
		default:
		}
		if ((type != null) && (itemType != null) && !type.IsConvertibleTo(itemType))
			return Fail(opLoc, scope $"expected value of type '{itemType}', got '{type}'");
		if (Expect(.LParen, "expected '(' after binary operator"))
			return null;

		let args = scope List<Init>();
		repeat
		{
			let loc = mLex.Loc;
			let value = ParseValue(rec, argTy);
			if (value == null)
				return null;
			args.Add(value);
			let typed = value as TypedInit;
			if (typed == null)
				return Fail(opLoc, scope $"expected value to be a typed value, got '{value}'");
			if (argTy == null)
			{
				if (CheckBinaryArg(op, opLoc, loc, typed.mType, args.Count, itemType))
					return null;
				// The arguments of these have different types.
				if ((op != .ListSplat) && (op != .Interleave))
					argTy = typed.mType;
			}
			else
			{
				let resolved = RecTy.Resolve(argTy, typed.mType);
				if (resolved == null)
					return Fail(loc, scope $"expected value of type '{argTy}', got '{typed.mType}'");
				if (!isArithmetic)
					argTy = resolved;
			}
			// After the dag.
			switch (op)
			{
			case .SetDagOpName: argTy = mRecords.mStringTy;
			case .SetDagOp: argTy = mRecords.GetRecordTy(Span<Record>());
			case .GetDagArg: argTy = null;
			case .GetDagName: argTy = mRecords.mIntTy;
			default:
			}
		}
		while (Consume(.Comma));
		if (Expect(.RParen, "expected ')' in operator"))
			return null;

		switch (op)
		{
		case .ListConcat, .ListRemove: type = argTy;
		case .ListSplat: type = ((TypedInit)args[0]).mType.ListTy;
		default:
		}
		switch (op)
		{
		case .StrConcat, .ListConcat, .Concat, .Add, .And, .Or, .Xor, .Mul:
			while (args.Count > 2)
			{
				let last = args.PopBack();
				args.Back = BinOpInit.Get(op, args.Back, last, type).Fold(rec);
			}
		default:
		}
		return (args.Count == 2) ? BinOpInit.Get(op, args[0], args[1], type).Fold(rec) : Fail(opLoc, "expected two operands to operator");
	}

	/// Range ::= '!range' '(' (List | End | Start ',' End (',' Step)?) ')'
	Init ParseRange(Record rec)
	{
		let opLoc = mLex.Loc;
		mLex.Lex();
		if (Expect(.LParen, "expected '(' after !range operator"))
			return null;
		let args = scope List<Init>();
		bool isList = false;
		repeat
		{
			if (args.Count >= 3)
				return TokFail("expected at most three values of integer");
			let loc = mLex.Loc;
			let value = ParseValue(rec);
			if (value == null)
				return null;
			args.Add(value);
			let type = (value as TypedInit)?.mType;
			if (type == null)
				return Fail(opLoc, scope $"expected value to be a typed value, got '{value}'");
			if (isList)
				return Fail(loc, scope $"expected one list, got extra value of type '{type}'");
			if ((args.Count == 1) && (type.mKind == .List))
				isList = true;
			else if (type.mKind != .Int)
			{
				if (args.Count == 1)
					return Fail(loc, scope $"expected list or int, got value of type '{type}'");
				return Fail(loc, scope $"expected value of type 'int', got '{type}'");
			}
		}
		while (Consume(.Comma));
		if (Expect(.RParen, "expected ')' in operator"))
			return null;
		Init start = mRecords.GetInt(0), end = args[0], step = mRecords.GetInt(1);
		if (isList)
			end = UnOpInit.Get(.Size, end, mRecords.mIntTy).Fold(rec);
		if (args.Count > 1)
		{
			start = args[0];
			end = args[1];
		}
		if (args.Count > 2)
			step = args[2];
		return TernOpInit.Get(.Range, start, end, step, mRecords.mIntTy.ListTy).Fold(rec);
	}

	/// Ternary ::= XOperator '(' Value ',' Value ',' Value ')'
	Init ParseTernary(Record rec, RecTy itemType)
	{
		let token = mLex.mCode;
		mLex.Lex();
		let valueTy = ((token == .XIf) || (token == .XSubst)) ? itemType : null;
		if (Expect(.LParen, "expected '(' after ternary operator"))
			return null;
		let lhs = ParseValue(rec);
		if ((lhs == null) || Expect(.Comma, "expected ',' in ternary operator"))
			return null;
		let mhsLoc = mLex.Loc;
		let mhs = ParseValue(rec, valueTy);
		if ((mhs == null) || Expect(.Comma, "expected ',' in ternary operator"))
			return null;
		let rhsLoc = mLex.Loc;
		let rhs = ParseValue(rec, valueTy);
		if ((rhs == null) || Expect(.RParen, "expected ')' in binary operator"))
			return null;
		var mhsTy = (mhs as TypedInit)?.mType, rhsTy = (rhs as TypedInit)?.mType;

		TernaryOp op;
		RecTy type = mRecords.mDagTy;
		switch (token)
		{
		case .XDag:
			op = .Dag;
			if ((mhsTy == null) && !(mhs is UnsetInit))
				return Fail(mhsLoc, "could not determine type of the child list in !dag");
			if ((mhsTy != null) && (mhsTy.mKind != .List))
				return Fail(mhsLoc, scope $"expected list of children, got type '{mhsTy}'");
			if ((rhsTy == null) && !(rhs is UnsetInit))
				return Fail(rhsLoc, "could not determine type of the name list in !dag");
			if ((rhsTy != null) && (rhsTy != mRecords.mStringTy.ListTy))
				return Fail(rhsLoc, scope $"expected list<string>, got type '{rhsTy}'");
			if ((mhsTy == null) && (rhsTy == null))
				return Fail(mhsLoc, "cannot have both unset children and unset names in !dag");
		case .XIf:
			op = .If;
			if (mhs is UnsetInit)
				mhsTy = rhsTy;
			if (rhs is UnsetInit)
				rhsTy = mhsTy;
			if ((mhsTy == null) || (rhsTy == null))
				return TokFail("could not get type for !if");
			type = RecTy.Resolve(mhsTy, rhsTy);
			if (type == null)
				return TokFail(scope $"inconsistent types '{mhsTy}' and '{rhsTy}' for !if");
		case .XSubst:
			op = .Subst;
			if (rhsTy == null)
				return TokFail("could not get type for !subst");
			type = rhsTy;
		default:
			op = (token == .XSetDagArg) ? .SetDagArg : .SetDagName;
			if (mhsTy == null)
				return Fail(mhsLoc, scope $"expected integer index or string name, got '{mhs}'");
			if ((mhsTy.mKind != .Int) && (mhsTy.mKind != .String))
				return Fail(mhsLoc, scope $"expected integer index or string name, got type '{mhsTy}'");
			if ((op == .SetDagName) && (rhsTy != null) && (rhsTy.mKind != .String))
				return Fail(rhsLoc, scope $"expected string or unset name, got type '{rhsTy}'");
		}
		return TernOpInit.Get(op, lhs, mhs, rhs, type).Fold(rec);
	}

	/// Substr ::= '!substr' '(' Value ',' Value (',' Value)? ')'
	/// Find ::= '!find' '(' Value ',' Value (',' Value)? ')'
	Init ParseSubstrFind(Record rec, RecTy itemType)
	{
		let isFind = mLex.mCode == .XFind;
		let name = isFind ? "!find" : "!substr";
		let type = isFind ? mRecords.mIntTy : mRecords.mStringTy;
		mLex.Lex();
		if (Expect(.LParen, scope $"expected '(' after {name} operator"))
			return null;
		let lhs = ParseValue(rec);
		if ((lhs == null) || Expect(.Comma, scope $"expected ',' in {name} operator"))
			return null;
		let mhsLoc = mLex.Loc;
		let mhs = ParseValue(rec);
		if (mhs == null)
			return null;
		var rhsLoc = mLex.Loc;
		Init rhs = mRecords.GetInt(isFind ? 0 : int64.MaxValue);
		if (Consume(.Comma))
		{
			rhsLoc = mLex.Loc;
			rhs = ParseValue(rec);
			if (rhs == null)
				return null;
		}
		if (Expect(.RParen, scope $"expected ')' in {name} operator"))
			return null;
		if ((itemType != null) && !type.IsConvertibleTo(itemType))
			Error(rhsLoc, scope $"expected value of type '{itemType}', got '{type}'");

		/// Whether an operand has the wrong type. An invalid location stands for the current token.
		bool Check(Init value, RecTy expected, SMLoc loc, StringView what)
		{
			let valueTy = (value as TypedInit)?.mType;
			if (valueTy == null)
				return !(value is UnsetInit) && TokError(scope $"could not determine type of the {what} in {name}");
			if (valueTy.mKind == expected.mKind)
				return false;
			return Error(loc.IsValid ? loc : mLex.Loc, scope $"expected {expected}, got type '{valueTy}'");
		}
		if (Check(lhs, mRecords.mStringTy, default, isFind ? "source string" : "string")
			|| Check(mhs, isFind ? mRecords.mStringTy : mRecords.mIntTy, mhsLoc, isFind ? "target string" : "start position")
			|| Check(rhs, mRecords.mIntTy, default, isFind ? "start position" : "length"))
			return null;
		return TernOpInit.Get(isFind ? .Find : .Substr, lhs, mhs, rhs, type).Fold(rec);
	}

	/// Parses an expression in which some variables are declared.
	Init ParseWithVariables(Record rec, RecTy itemType, params Span<(Init name, RecTy type)> variables)
	{
		// The variables become fields for the time being.
		var holder = rec;
		if (holder == null)
			holder = scope:: Record(mRecords, mRecords.GetString(".parse"), .(), .Def, 0);
		PushScope(holder);
		for (let variable in variables)
			holder.mValues.Add(.(variable.name, default, variable.type, .Normal));
		let result = ParseValue(holder, itemType);
		for (let variable in variables)
			holder.RemoveValue(variable.name);
		PopScope();
		return result;
	}

	/// ForEach ::= '!foreach' '(' ID ',' Value ',' Value ')'
	/// Filter ::= '!filter' '(' ID ',' Value ',' Value ')'
	Init ParseForEachFilter(Record rec, RecTy itemType)
	{
		let opLoc = mLex.Loc;
		let isForEach = mLex.mCode == .XForEach;
		if (mLex.Lex() != .LParen)
			return TokFail("expected '(' after !foreach/!filter");
		if (mLex.Lex() != .Id)
			return TokFail("first argument of !foreach/!filter must be an identifier");
		let name = TokenString;
		mLex.Lex();
		if (rec?.GetValue(name) != null)
			return TokFail(scope $"iteration variable '{name}' is already defined");
		if (Expect(.Comma, "expected ',' in !foreach/!filter"))
			return null;
		let source = ParseValue(rec);
		if ((source == null) || Expect(.Comma, "expected ',' in !foreach/!filter"))
			return null;
		let sourceTy = (source as TypedInit)?.mType;
		if (sourceTy == null)
			return TokFail("could not get type of !foreach/!filter list or dag");

		RecTy elementTy, resultTy = null;
		if (let listTy = sourceTy as ListRecTy)
		{
			elementTy = listTy.mElement;
			if (itemType != null)
			{
				if (itemType.mKind != .List)
					return Fail(opLoc, scope $"expected value of type '{itemType}', but got list type");
				resultTy = isForEach ? ((ListRecTy)itemType).mElement : mRecords.mIntTy;
			}
		}
		else if (!isForEach)
			return TokFail("!filter must have a list argument");
		else if (sourceTy.mKind == .Dag)
		{
			elementTy = sourceTy;
			if ((itemType != null) && (itemType.mKind != .Dag))
				return Fail(opLoc, scope $"expected value of type '{itemType}', but got dag type");
		}
		else
			return TokFail("!foreach must have a list or dag argument");

		let expr = ParseWithVariables(rec, resultTy, (name, elementTy));
		if ((expr == null) || Expect(.RParen, "expected ')' in !foreach/!filter"))
			return null;
		RecTy type = sourceTy;
		if (!isForEach)
			type = elementTy.ListTy;
		else if (sourceTy.mKind == .List)
		{
			let typed = expr as TypedInit;
			if (typed == null)
				return TokFail("could not get type of !foreach result expression");
			type = typed.mType.ListTy;
		}
		return TernOpInit.Get(isForEach ? .ForEach : .Filter, name, source, expr, type).Fold(rec);
	}

	/// Cond ::= '!cond' '(' (Value ':' Value ','?)+ ')'
	Init ParseCond(Record rec, RecTy itemType)
	{
		mLex.Lex();
		if (Expect(.LParen, "expected '(' after !cond operator"))
			return null;
		let conditions = scope List<Init>();
		let values = scope List<Init>();
		while (!Consume(.RParen))
		{
			let condition = ParseValue(rec);
			if ((condition == null) || Expect(.Colon, "expected ':'  following a condition in !cond operator"))
				return null;
			let value = ParseValue(rec, itemType);
			if (value == null)
				return null;
			conditions.Add(condition);
			values.Add(value);
			if (Consume(.RParen))
				break;
			if (Expect(.Comma, "expected ',' or ')' following a value in !cond operator"))
				return null;
		}
		if (values.IsEmpty)
			return TokFail("there should be at least 1 'condition : value' in the !cond operator");
		RecTy type = null;
		for (let value in values)
		{
			let valueTy = (value as TypedInit)?.mType;
			if (valueTy == null)
				continue;
			let resolved = (type != null) ? RecTy.Resolve(type, valueTy) : valueTy;
			if (resolved == null)
				return TokFail(scope $"inconsistent types '{type}' and '{valueTy}' for !cond");
			type = resolved;
		}
		if (type == null)
			return TokFail("could not determine type for !cond from its arguments");
		return CondOpInit.Get(conditions, values, type).Fold(rec);
	}

	/// A name between commas in !foldl. The next token is the one after the second comma.
	Init ParseFoldVariable(Record rec, StringView which, StringView side)
	{
		if (mLex.mCode != .Comma)
			return TokFail("expected ',' in !foldl");
		if (mLex.Lex() != .Id)
			return TokFail(scope $"{which} argument of !foldl must be an identifier");
		let name = TokenString;
		if (rec?.GetValue(name) != null)
			return TokFail(scope $"{side} !foldl variable '{name}' already defined");
		if (mLex.Lex() != .Comma)
			return TokFail("expected ',' in !foldl");
		return name;
	}

	/// Foldl ::= '!foldl' '(' Value ',' Value ',' ID ',' ID ',' Value ')'
	Init ParseFoldl(Record rec)
	{
		mLex.Lex();
		if (Expect(.LParen, "expected '(' after !foldl"))
			return null;
		let start = ParseValue(rec);
		if (start == null)
			return null;
		let startTy = (start as TypedInit)?.mType;
		if (startTy == null)
			return TokFail(scope $"could not get type of !foldl start: '{start}'");
		if (Expect(.Comma, "expected ',' in !foldl"))
			return null;
		let list = ParseValue(rec);
		if (list == null)
			return null;
		let type = (list as TypedInit)?.mType;
		if (type == null)
			return TokFail(scope $"could not get type of !foldl list: '{list}'");
		let listTy = type as ListRecTy;
		if (listTy == null)
			return TokFail(scope $"!foldl list must be a list, but is of type '{type}");
		let a = ParseFoldVariable(rec, "third", "left");
		if (a == null)
			return null;
		let b = ParseFoldVariable(rec, "fourth", "right");
		if (b == null)
			return null;
		mLex.Lex();
		let expr = ParseWithVariables(rec, null, (a, startTy), (b, listTy.mElement));
		if (expr == null)
			return null;
		let exprTy = (expr as TypedInit)?.mType;
		if (exprTy == null)
			return TokFail("could not get type of !foldl expression");
		if (exprTy != startTy)
			return TokFail(scope $"!foldl expression must be of same type as start ({startTy}), but is of type {exprTy}");
		if (Expect(.RParen, "expected ')' in fold operator"))
			return null;
		return FoldOpInit.Get(start, list, a, b, expr, startTy).Fold(rec);
	}
}
