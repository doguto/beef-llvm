// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TableGen/TGParser.cpp: statements
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.TableGen;

extension TGParser
{
	bool Consume(TokKind kind)
	{
		if (mLex.mCode != kind)
			return false;
		mLex.Lex();
		return true;
	}

	/// Reads a token. If another one is there, reports the message and returns true.
	bool Expect(TokKind kind, StringView message) => Consume(kind) ? false : TokError(message);

	/// The text of the current token as a value.
	StringInit TokenString => mRecords.GetString(mLex.mStrVal);

	/// Parses the whole input. True on error.
	public bool ParseFile()
	{
		mLex.Lex();
		PushScope();
		if (ParseObjectList(null))
			return true;
		PopScope();
		return (mLex.mCode == .Eof) ? false : TokError("Unexpected token at top level");
	}

	/// ObjectList ::= Object*
	bool ParseObjectList(MultiClass multiClass)
	{
		while (mLex.mCode.IsObjectStart)
		{
			if (ParseObject(multiClass))
				return true;
		}
		return false;
	}

	/// Object ::= Object
	/// Object ::= '{' ObjectList '}'
	bool ParseObjectOrList(MultiClass multiClass, StringView context)
	{
		if (mLex.mCode != .LBrace)
			return ParseObject(multiClass);
		let braceLoc = mLex.Loc;
		mLex.Lex();
		if (ParseObjectList(multiClass))
			return true;
		if (Consume(.RBrace))
			return false;
		TokError(scope $"expected '}}' at end of {context}");
		return Error(braceLoc, "to match this '{'");
	}

	bool ParseObject(MultiClass multiClass)
	{
		switch (mLex.mCode)
		{
		case .Assert:
			return ParseAssert(null);
		case .Def:
			return ParseDef(multiClass);
		case .Defm:
			return ParseDefm(multiClass);
		case .Deftype:
			return ParseDeftype();
		case .Defvar:
			return ParseDefvar(null);
		case .Dump:
			return ParseDump(null);
		case .Foreach:
			return ParseForeach(multiClass);
		case .If:
			return ParseIf(multiClass);
		case .Let:
			return ParseTopLevelLet(multiClass);
		case .Defset:
			return (multiClass != null) ? TokError("defset is not allowed inside multiclass") : ParseDefset();
		case .Class:
			if (multiClass != null)
				return TokError("class is not allowed inside multiclass");
			return mLoops.IsEmpty ? ParseClass() : TokError("class is not allowed inside foreach loop");
		case .MultiClass:
			return mLoops.IsEmpty ? ParseMultiClass() : TokError("multiclass is not allowed inside foreach loop");
		default:
			return TokError("Expected assert, class, def, defm, defset, dump, foreach, if, or let");
		}
	}

	/// The name of a definition. It is '?' if there is none, and null on error.
	Init ParseObjectName(MultiClass multiClass)
	{
		switch (mLex.mCode)
		{
		case .Colon, .Semi, .LBrace:
			return mRecords.mUnset;
		default:
		}
		let name = ParseValue(multiClass?.mRec, mRecords.mStringTy, .Name);
		if ((name == null) || (multiClass == null))
			return name;
		let implicitName = QualifiedNAME(multiClass.mRec);
		let resolver = scope HasReferenceResolver(implicitName);
		name.Resolve(resolver);
		return resolver.mFound ? name : BinOpInit.GetStrConcat(VarInit.Get(implicitName, mRecords.mStringTy), name);
	}

	/// The class whose name comes next, or null.
	Record ParseClassID()
	{
		if (mLex.mCode != .Id)
		{
			TokError("expected name for ClassID");
			return null;
		}
		let name = mLex.mStrVal;
		let result = mRecords.GetClass(name);
		if (result == null)
		{
			let message = scope $"Couldn't find class '{name}'";
			if (mMultiClasses.ContainsKey(name))
				message.AppendF(". Use 'defm' if you meant to use multiclass '{}'", name);
			TokError(message);
		}
		mLex.Lex();
		return result;
	}

	MultiClass ParseMultiClassID()
	{
		if (mLex.mCode != .Id)
		{
			TokError("expected name for MultiClassID");
			return null;
		}
		if (!mMultiClasses.TryGetValue(mLex.mStrVal, let result))
			TokError(scope $"Couldn't find multiclass '{mLex.mStrVal}'");
		mLex.Lex();
		return result;
	}

	/// SubClassRef ::= ClassID ('<' ArgValueList '>')?
	/// The argument types of multiclasses are checked unless checkArgs is false.
	bool ParseSubClassRef(Record rec, bool isMultiClass, bool checkArgs, out SubClassRef result, List<ArgumentInit> args)
	{
		result = default;
		args.Clear();
		let start = mLex.Loc;
		Record target;
		if (isMultiClass)
		{
			result.mMultiClass = ParseMultiClassID();
			target = result.mMultiClass?.mRec;
		}
		else
			target = ParseClassID();
		if (target == null)
			return true;
		if (Consume(.Less))
		{
			let locs = scope List<SMLoc>();
			if (ParseTemplateArgValueList(args, locs, rec, target) || (checkArgs && CheckTemplateArgValues(args, locs, target)))
				return true;
		}
		result.mRec = target;
		result.mRange = .(start, mLex.Loc);
		return false;
	}

	/// TemplateArgList ::= '<' Declaration (',' Declaration)* '>'
	/// The record is null for a multiclass.
	bool ParseTemplateArgList(Record rec)
	{
		mLex.Lex();
		let args = (rec ?? mCurMultiClass.mRec).mTemplateArgs;
		repeat
		{
			let loc = mLex.Loc;
			let arg = ParseDeclaration(rec, true);
			if (arg == null)
				return true;
			if (args.Contains(arg))
				return Error(loc, "template argument with the same name has already been defined");
			args.Add(arg);
		}
		while (Consume(.Comma));
		return Expect(.Greater, "expected '>' at end of template argument list");
	}

	/// Declaration ::= 'field'? Type ID ('=' Value)?
	/// Returns the name, or null on error.
	Init ParseDeclaration(Record rec, bool isTemplateArg)
	{
		let hasField = Consume(.Field);
		let type = ParseType();
		if (type == null)
			return null;
		if (mLex.mCode != .Id)
			return TokFail("Expected identifier in declaration");
		if (mLex.mStrVal == "NAME")
			return TokFail("'NAME' is a reserved variable name");
		if (!isTemplateArg && mScope.Has(mLex.mStrVal))
			return TokFail("local variable of this name already exists");
		let loc = mLex.Loc;
		Init name = TokenString;
		mLex.Lex();
		if (isTemplateArg)
			name = QualifyName(rec ?? mCurMultiClass.mRec, name);
		let kind = isTemplateArg ? FieldKind.TemplateArg : hasField ? FieldKind.NonconcreteOK : FieldKind.Normal;
		if (AddValue(rec, loc, .(name, loc, type, kind)))
			return null;
		if (Consume(.Equal))
		{
			// An error in the value does not stop the parser.
			let valueLoc = mLex.Loc;
			let value = ParseValue(rec, type);
			if (value != null)
				SetValue(rec, valueLoc, name, null, value, false, false);
		}
		return name;
	}

	/// BodyItem ::= Declaration ';'
	/// BodyItem ::= 'let' ID ('{' RangeList '}')? '=' Value ';'
	/// BodyItem ::= Defvar | Dump | Assert
	bool ParseBodyItem(Record rec)
	{
		switch (mLex.mCode)
		{
		case .Assert:
			return ParseAssert(rec);
		case .Defvar:
			return ParseDefvar(rec);
		case .Dump:
			return ParseDump(rec);
		case .Let:
		default:
			return (ParseDeclaration(rec, false) == null) || Expect(.Semi, "expected ';' after declaration");
		}
		if (mLex.Lex() != .Id)
			return TokError("expected field identifier after let");
		let loc = mLex.Loc;
		let name = TokenString;
		mLex.Lex();
		let bits = scope List<uint32>();
		if (ParseOptionalBits(bits, .LBrace, .RBrace, "expected '}' at end of bit list", "to match this '{'")
			|| Expect(.Equal, "expected '=' in let expression"))
			return true;
		let field = rec.GetValue(name);
		if (field == null)
			return Error(loc, scope $"Value '{name.mValue}' unknown!");
		var type = field.mType;
		if (!bits.IsEmpty && (type.mKind == .Bits))
			type = mRecords.GetBitsTy(bits.Count);
		let value = ParseValue(rec, type);
		if ((value == null) || Expect(.Semi, "expected ';' after let expression"))
			return true;
		return SetValue(rec, loc, name, bits, value);
	}

	/// Body ::= ';'
	/// Body ::= '{' BodyItem* '}'
	bool ParseBody(Record rec)
	{
		if (Consume(.Semi))
			return false;
		if (Expect(.LBrace, "Expected '{' to start body or ';' for declaration only"))
			return true;
		while (mLex.mCode != .RBrace)
		{
			if (ParseBodyItem(rec))
				return true;
		}
		mLex.Lex();
		RejectSemicolon("A class or def body should not end with a semicolon");
		return false;
	}

	void RejectSemicolon(StringView message)
	{
		let loc = mLex.Loc;
		if (!Consume(.Semi))
			return;
		Error(loc, message);
		mDiag.Note("Semicolon ignored; remove to eliminate this error");
	}

	/// Sets the fields that the enclosing 'let' statements name.
	bool ApplyLetStack(Record rec)
	{
		for (let lets in mLetStack)
		{
			for (let item in lets)
			{
				if (SetValue(rec, item.mLoc, item.mName, item.mBits, item.mValue))
					return true;
			}
		}
		return false;
	}

	bool ApplyLetStack(RecordsEntry entry)
	{
		switch (entry)
		{
		case .Rec(let rec):
			return ApplyLetStack(rec);
		case .Loop(let loop):
			for (let inner in loop.mEntries)
			{
				if (ApplyLetStack(inner))
					return true;
			}
		default:
		}
		return false;
	}

	/// ObjectBody ::= (':' SubClassRef (',' SubClassRef)*)? Body
	bool ParseObjectBody(Record rec)
	{
		PushScope(rec);
		if (Consume(.Colon))
		{
			let args = scope List<ArgumentInit>();
			repeat
			{
				if (ParseSubClassRef(rec, false, true, let reference, args) || AddSubClass(rec, reference, args))
					return true;
			}
			while (Consume(.Comma));
		}
		if (ApplyLetStack(rec))
			return true;
		let failed = ParseBody(rec);
		PopScope();
		return failed;
	}

	/// Def ::= 'def' ObjectName ObjectBody
	bool ParseDef(MultiClass multiClass)
	{
		let defLoc = mLex.Loc;
		let isPlainName = mLex.Lex() == .Id;
		let nameLoc = mLex.Loc;
		let name = ParseObjectName(multiClass);
		if (name == null)
			return true;
		let isAnonymous = name is UnsetInit;
		var loc = isPlainName ? nameLoc : defLoc;
		let rec = mRecords.NewRecord(isAnonymous ? mRecords.NewAnonymousName() : name, .(&loc, 1), isAnonymous ? .AnonymousDef : .Def);
		return ParseObjectBody(rec) || AddEntry(.Rec(rec));
	}

	/// Defset ::= 'defset' Type ID '=' '{' ObjectList '}'
	bool ParseDefset()
	{
		mLex.Lex();
		let defset = scope Defset();
		defset.mLoc = mLex.Loc;
		let type = ParseType();
		if (type == null)
			return true;
		if (type.mKind != .List)
			return Error(defset.mLoc, "expected list type");
		defset.mElementTy = ((ListRecTy)type).mElement;
		if (mLex.mCode != .Id)
			return TokError("expected identifier");
		let name = TokenString;
		if (mRecords.GetGlobal(name.mValue) != null)
			return TokError("def or global variable of this name already exists");
		if (mLex.Lex() != .Equal)
			return TokError("expected '='");
		if (mLex.Lex() != .LBrace)
			return TokError("expected '{'");
		mDefsets.Add(defset);
		let failed = ParseObjectOrList(null, "defset");
		mDefsets.PopBack();
		if (failed)
			return true;
		mRecords.AddGlobal(name.mValue, ListInit.Get(defset.mElements, defset.mElementTy));
		return false;
	}

	/// Deftype ::= 'deftype' ID '=' Type ';'
	bool ParseDeftype()
	{
		if (mLex.Lex() != .Id)
			return TokError("expected identifier");
		let name = TokenString.mValue;
		if (mTypeAliases.ContainsKeyAlt(name) || (mRecords.GetClass(name) != null))
			return TokError(scope $"type of this name '{name}' already exists");
		mLex.Lex();
		if (Expect(.Equal, "expected '='"))
			return true;
		let loc = mLex.Loc;
		let type = ParseType();
		if (type == null)
			return true;
		if (type.mKind == .Record)
			return Error(loc, scope $"cannot define type alias for class type '{type}'");
		mTypeAliases.Add(new .(name), type);
		return Expect(.Semi, "expected ';'");
	}

	/// Defvar ::= 'defvar' ID '=' Value ';'
	bool ParseDefvar(Record rec)
	{
		if (mLex.Lex() != .Id)
			return TokError("expected identifier");
		let name = TokenString;
		if (mScope.Has(name.mValue))
			return TokError("local variable of this name already exists");
		let field = rec?.GetValue(name);
		if ((field != null) && (field.mKind != .TemplateArg))
			return TokError("field of this name already exists");
		let isGlobal = mScope.mParent == null;
		if (isGlobal && (mRecords.GetGlobal(name.mValue) != null))
			return TokError("def or global variable of this name already exists");
		mLex.Lex();
		if (Expect(.Equal, "expected '='"))
			return true;
		let value = ParseValue(rec);
		if ((value == null) || Expect(.Semi, "expected ';'"))
			return true;
		if (isGlobal)
			mRecords.AddGlobal(name.mValue, value);
		else
			mScope.Add(name.mValue, value);
		return false;
	}

	/// Foreach ::= 'foreach' ForeachDeclaration 'in' ObjectOrList
	bool ParseForeach(MultiClass multiClass)
	{
		let loc = mLex.Loc;
		mLex.Lex();
		let variable = ParseForeachDeclaration(let list);
		if (variable == null)
			return TokError("expected declaration in for");
		if (Expect(.In, "Unknown tok"))
			return true;
		let loop = NewLoop(loc, variable, list);
		PushScope(null, loop);
		mLoops.Add(loop);
		if (ParseObjectOrList(multiClass, "foreach command"))
			return true;
		PopScope();
		mLoops.PopBack();
		return AddEntry(.Loop(loop));
	}

	/// ForeachDeclaration ::= ID '=' '{' RangeList '}'
	/// ForeachDeclaration ::= ID '=' RangePiece
	/// ForeachDeclaration ::= ID '=' Value
	VarInit ParseForeachDeclaration(out Init list)
	{
		list = null;
		if (mLex.mCode != .Id)
		{
			TokError("Expected identifier in foreach declaration");
			return null;
		}
		let name = TokenString;
		mLex.Lex();
		if (Expect(.Equal, "Expected '=' in foreach declaration"))
			return null;
		let ranges = scope List<uint32>();
		if (Consume(.LBrace))
		{
			ParseRangeList(ranges);
			if (Expect(.RBrace, "expected '}' at end of bit range list"))
				return null;
		}
		else
		{
			let loc = mLex.Loc;
			let value = ParseValue(null);
			if (value == null)
				return null;
			let typed = value as TypedInit;
			if (typed == null)
			{
				Error(loc, scope $"expected a list, got '{value}'");
				if (mCurMultiClass != null)
					mDiag.Note(.(), "references to multiclass template arguments cannot be resolved at this time");
				return null;
			}
			if (let listTy = typed.mType as ListRecTy)
			{
				list = value;
				return VarInit.Get(name, listTy.mElement);
			}
			if (ParseRangePiece(ranges, typed))
				return null;
		}
		if (ranges.IsEmpty)
			return null;
		let values = scope List<Init>();
		for (let value in ranges)
			values.Add(mRecords.GetInt(value));
		list = ListInit.Get(values, mRecords.mIntTy);
		return VarInit.Get(name, mRecords.mIntTy);
	}

	/// If ::= 'if' Value 'then' ObjectOrList ('else' ObjectOrList)?
	bool ParseIf(MultiClass multiClass)
	{
		let loc = mLex.Loc;
		mLex.Lex();
		let condition = ParseValue(null);
		if ((condition == null) || Expect(.Then, "Unknown tok"))
			return true;
		// Each clause becomes a loop over a list that has one element or none, depending on the condition.
		let bitTy = mRecords.mBitTy;
		Init bit = mRecords.GetBit(true);
		let none = ListInit.Get(.(), bitTy);
		let one = ListInit.Get(.(&bit, 1), bitTy);
		if (ParseIfClause(multiClass, loc, TernOpInit.Get(.If, condition, one, none, bitTy.ListTy), "'then' clause"))
			return true;
		return Consume(.ElseKW)
			&& ParseIfClause(multiClass, loc, TernOpInit.Get(.If, condition, none, one, bitTy.ListTy), "'else' clause");
	}

	bool ParseIfClause(MultiClass multiClass, SMLoc loc, TernOpInit list, StringView context)
	{
		let loop = NewLoop(loc, null, list.Fold(null));
		mLoops.Add(loop);
		PushScope();
		if (ParseObjectOrList(multiClass, context))
			return true;
		PopScope();
		mLoops.PopBack();
		return AddEntry(.Loop(loop));
	}

	/// Assert ::= 'assert' Value ',' Value ';'
	bool ParseAssert(Record rec)
	{
		mLex.Lex();
		let loc = mLex.Loc;
		let condition = ParseValue(rec);
		if ((condition == null) || Expect(.Comma, "expected ',' in assert statement"))
			return true;
		let message = ParseValue(rec);
		if ((message == null) || Expect(.Semi, "expected ';'"))
			return true;
		let assertion = Record.AssertionInfo(loc, condition, message);
		if (rec != null)
			rec.mAssertions.Add(assertion);
		else
			AddEntry(.Assertion(assertion));
		return false;
	}

	/// Dump ::= 'dump' Value ';'
	bool ParseDump(Record rec)
	{
		let loc = mLex.Loc;
		mLex.Lex();
		var message = ParseValue(rec);
		if (message == null)
			return true;
		if (message is DefInit)
			message = UnOpInit.Get(.Repr, message, mRecords.mStringTy).Fold(rec);
		if (Expect(.Semi, "expected ';'"))
			return true;
		if (rec != null)
		{
			rec.mDumps.Add(.(loc, message));
			return false;
		}
		let resolver = scope HasReferenceResolver(null);
		resolver.mIsFinal = true;
		AddEntry(.Dump(.(loc, message.Resolve(resolver))));
		return false;
	}

	/// Class ::= 'class' ID TemplateArgList? ObjectBody
	bool ParseClass()
	{
		if (mLex.Lex() != .Id)
			return TokError("expected class name after 'class' keyword");
		let name = TokenString;
		var loc = mLex.Loc;
		var rec = mRecords.GetClass(name.mValue);
		if (rec != null)
		{
			if (!rec.mValues.IsEmpty || !rec.mSuperClasses.IsEmpty || !rec.mTemplateArgs.IsEmpty)
				return TokError(scope $"Class '{name.mValue}' already defined");
			rec.UpdateClassLoc(loc);
		}
		else
		{
			rec = mRecords.NewRecord(name, .(&loc, 1), .Class);
			mRecords.mClasses.Add(rec);
		}
		if (mTypeAliases.ContainsKeyAlt(name.mValue))
			return TokError(scope $"there is already a defined type alias '{name.mValue}'");
		mLex.Lex();
		PushScope(rec);
		if ((mLex.mCode == .Less) && ParseTemplateArgList(rec))
			return true;
		if (ParseObjectBody(rec))
			return true;
		if (mWarnUnusedArgs)
			rec.CheckUnusedTemplateArgs();
		PopScope();
		return false;
	}

	/// LetList ::= LetItem (',' LetItem)*
	/// LetItem ::= ID ('<' RangeList '>')? '=' Value
	bool ParseLetList(List<LetRecord> result)
	{
		repeat
		{
			if (mLex.mCode != .Id)
				return TokError("expected identifier in let definition");
			LetRecord item = default;
			item.mName = TokenString;
			item.mLoc = mLex.Loc;
			mLex.Lex();
			if (mLex.mCode == .Less)
				mBitLists.Add(item.mBits = new .());
			if (ParseOptionalBits(item.mBits, .Less, .Greater, "expected '>' at end of range list", "to match this '<'")
				|| Expect(.Equal, "expected '=' in let expression"))
				return true;
			item.mValue = ParseValue(null);
			if (item.mValue == null)
				return true;
			result.Add(item);
		}
		while (Consume(.Comma));
		return false;
	}

	/// TopLevelLet ::= 'let' LetList 'in' ObjectOrList
	bool ParseTopLevelLet(MultiClass multiClass)
	{
		mLex.Lex();
		let lets = new List<LetRecord>();
		mLetStack.Add(lets);
		if (ParseLetList(lets) || Expect(.In, "expected 'in' at end of top-level 'let'"))
			return true;
		let hasScope = mLex.mCode == .LBrace;
		if (hasScope)
			PushScope();
		if (ParseObjectOrList(multiClass, "top level let command"))
			return true;
		if (hasScope)
			PopScope();
		delete mLetStack.PopBack();
		return false;
	}

	/// MultiClass ::= 'multiclass' ID TemplateArgList? (':' SubMultiClassRef (',' SubMultiClassRef)*)? '{' Object+ '}'
	bool ParseMultiClass()
	{
		if (mLex.Lex() != .Id)
			return TokError("expected identifier after multiclass for name");
		let name = TokenString;
		var loc = mLex.Loc;
		if (mMultiClasses.ContainsKeyAlt(name.mValue))
			return TokError(scope $"multiclass '{name.mValue}' already defined");
		let multiClass = new MultiClass(mRecords.NewRecord(name, .(&loc, 1), .MultiClass));
		mMultiClasses.Add(new .(name.mValue), multiClass);
		mCurMultiClass = multiClass;
		mLex.Lex();
		PushScope(null, null, multiClass);
		if ((mLex.mCode == .Less) && ParseTemplateArgList(null))
			return true;
		let inherits = Consume(.Colon);
		if (inherits)
		{
			let args = scope List<ArgumentInit>();
			repeat
			{
				if (ParseSubClassRef(multiClass.mRec, true, false, let reference, args) || AddSubMultiClass(multiClass, reference, args))
					return true;
			}
			while (Consume(.Comma));
		}
		if (mLex.mCode != .LBrace)
		{
			if (!inherits)
				return TokError("expected '{' in multiclass definition");
			if (Expect(.Semi, "expected ';' in multiclass definition"))
				return true;
		}
		else
		{
			if (mLex.Lex() == .RBrace)
				return TokError("multiclass must contain at least one def");
			while (mLex.mCode != .RBrace)
			{
				switch (mLex.mCode)
				{
				case .Assert, .Def, .Defm, .Defvar, .Dump, .Foreach, .If, .Let:
					if (ParseObject(multiClass))
						return true;
				default:
					return TokError("expected 'assert', 'def', 'defm', 'defvar', 'dump', 'foreach', 'if', or 'let' in multiclass body");
				}
			}
			mLex.Lex();
			RejectSemicolon("A multiclass body should not end with a semicolon");
		}
		if (mWarnUnusedArgs)
			multiClass.mRec.CheckUnusedTemplateArgs();
		PopScope();
		mCurMultiClass = null;
		return false;
	}

	/// Defm ::= 'defm' ObjectName ':' SubMultiClassRef (',' SubMultiClassRef)* (',' SubClassRef)* ';'
	bool ParseDefm(MultiClass multiClass)
	{
		mLex.Lex();
		var name = ParseObjectName(multiClass);
		if (name == null)
			return true;
		if (name is UnsetInit)
		{
			name = mRecords.NewAnonymousName();
			if (multiClass != null)
				name = BinOpInit.GetStrConcat(VarInit.Get(QualifiedNAME(multiClass.mRec), mRecords.mStringTy), name);
		}
		if (Expect(.Colon, "expected ':' after defm identifier"))
			return true;

		let entries = scope List<RecordsEntry>();
		let args = scope List<ArgumentInit>();
		let isFinal = (multiClass == null) && mLoops.IsEmpty;
		bool isClass = false;
		while (true)
		{
			let loc = mLex.Loc;
			if (ParseSubClassRef(null, !isClass, true, let reference, args))
				return true;
			if (isClass)
			{
				for (let entry in entries)
				{
					if (AddSubClass(entry, reference, args))
						return true;
				}
				if (!Consume(.Comma))
					break;
				continue;
			}
			let substs = scope Substs();
			if (ResolveArgumentsOfMultiClass(substs, reference.mMultiClass, args, name, loc)
				|| Resolve(reference.mMultiClass.mEntries, substs, isFinal, entries, loc))
				return true;
			if (!Consume(.Comma))
				break;
			if (mLex.mCode != .Id)
				return TokError("expected identifier");
			// Once there is a class, only classes may follow.
			isClass = mRecords.GetClass(mLex.mStrVal) != null;
		}
		for (let entry in entries)
		{
			if (ApplyLetStack(entry))
				return true;
			AddEntry(entry);
		}
		return Expect(.Semi, "expected ';' at end of defm");
	}
}
