// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TableGen/TGParser.cpp and TGParser.h: scopes, and the semantics of classes, loops and definitions
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.TableGen;

/// Something defined in a loop or a multiclass.
enum RecordsEntry
{
	case Rec(Record rec);
	case Loop(ForeachLoop loop);
	case Assertion(Record.AssertionInfo assertion);
	case Dump(Record.DumpInfo dump);
}

/// 'foreach', and also 'if', which is a loop over one or no elements.
class ForeachLoop
{
	public SMLoc mLoc;
	/// The loop variable, or null.
	public VarInit mIterVar;
	public Init mList;
	public List<RecordsEntry> mEntries = new .() ~ delete _;

	public this(SMLoc loc, VarInit iterVar, Init list)
	{
		mLoc = loc;
		mIterVar = iterVar;
		mList = list;
	}
}

class Defset
{
	public SMLoc mLoc;
	public RecTy mElementTy;
	public List<Init> mElements = new .() ~ delete _;
}

class MultiClass
{
	/// Holds the name and the template arguments.
	public Record mRec;
	public List<RecordsEntry> mEntries = new .() ~ delete _;

	public this(Record rec)
	{
		mRec = rec;
	}
}

/// The variables visible in a part of the source.
class TGVarScope
{
	public TGVarScope mParent;
	Dictionary<String, Init> mVars ~ if (_ != null) DeleteDictionaryAndKeys!(_);
	Record mRec;
	ForeachLoop mLoop;
	MultiClass mMultiClass;

	public this(TGVarScope parent, Record rec, ForeachLoop loop, MultiClass multiClass)
	{
		mParent = parent;
		mRec = rec;
		mLoop = loop;
		mMultiClass = multiClass;
	}

	public bool Has(StringView name) => (mVars != null) && mVars.ContainsKeyAlt(name);

	public void Add(StringView name, Init value)
	{
		if (mVars == null)
			mVars = new .();
		mVars.Add(new .(name), value);
	}

	static Init FindTemplateArg(Record rec, StringInit name)
	{
		let argName = TGParser.QualifyName(rec, name);
		if (rec.IsTemplateArg(argName))
		{
			let arg = rec.GetValue(argName);
			arg.mIsUsed = true;
			return VarInit.Get(argName, arg.mType);
		}
		return (name.mValue == "NAME") ? VarInit.Get(argName, rec.mRecords.mStringTy) : null;
	}

	/// The value of a variable here or in an outer scope, or null.
	public Init Find(StringInit name)
	{
		if ((mVars != null) && mVars.TryGetValueAlt(name.mValue, let value))
			return value;
		if (mRec != null)
		{
			let field = mRec.GetValue(name);
			if (field != null)
				return VarInit.Get(name, field.mType);
			if (mRec.IsClass)
			{
				if (let arg = FindTemplateArg(mRec, name))
					return arg;
			}
		}
		if ((mLoop?.mIterVar != null) && (mLoop.mIterVar.mVarName == name))
			return mLoop.mIterVar;
		if (mMultiClass != null)
		{
			if (let arg = FindTemplateArg(mMultiClass.mRec, name))
				return arg;
		}
		return mParent?.Find(name);
	}
}

/// Parses TableGen source into records. The methods named Parse and the like return true or null on error.
class TGParser
{
	struct LetRecord
	{
		public StringInit mName;
		/// The bits to set, or null for all of the value. Owned by mBitLists.
		public List<uint32> mBits;
		public Init mValue;
		public SMLoc mLoc;
	}

	struct SubClassRef
	{
		public SMRange mRange;
		/// Null on error.
		public Record mRec;
		/// Null for multiclasses that are referenced as classes, and on error.
		public MultiClass mMultiClass;
	}

	typealias Substs = List<(Init name, Init value)>;

	enum NameMode
	{
		/// The name of a value that is looked up.
		Value,
		/// The name of an object that is being defined.
		Name
	}

	RecordKeeper mRecords;
	Diagnostics mDiag;
	TGLexer mLex ~ delete _;
	bool mWarnUnusedArgs;
	List<List<LetRecord>> mLetStack = new .() ~ DeleteContainerAndItems!(_);
	List<List<uint32>> mBitLists = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<String, MultiClass> mMultiClasses = new .() ~ DeleteDictionaryAndKeysAndValues!(_);
	Dictionary<String, RecTy> mTypeAliases = new .() ~ DeleteDictionaryAndKeys!(_);
	List<ForeachLoop> mAllLoops = new .() ~ DeleteContainerAndItems!(_);
	/// The loops around the current position.
	List<ForeachLoop> mLoops = new .() ~ delete _;
	List<Defset> mDefsets = new .() ~ delete _;
	MultiClass mCurMultiClass;
	TGVarScope mScope;

	public this(RecordKeeper records, Span<String> macros, bool warnUnusedArgs)
	{
		mRecords = records;
		mDiag = records.mDiag;
		mLex = new TGLexer(mDiag, macros);
		mWarnUnusedArgs = warnUnusedArgs;
	}

	public ~this()
	{
		while (mScope != null)
			PopScope();
	}

	bool Error(SMLoc loc, StringView message)
	{
		mDiag.Error(loc, message);
		return true;
	}

	bool TokError(StringView message) => Error(mLex.Loc, message);

	TGVarScope PushScope(Record rec = null, ForeachLoop loop = null, MultiClass multiClass = null)
		=> mScope = new TGVarScope(mScope, rec, loop, multiClass);

	void PopScope()
	{
		let old = mScope;
		mScope = old.mParent;
		delete old;
	}

	ForeachLoop NewLoop(SMLoc loc, VarInit iterVar, Init list)
	{
		let loop = new ForeachLoop(loc, iterVar, list);
		mAllLoops.Add(loop);
		return loop;
	}

	/// The name with that of the class or multiclass in front.
	public static Init QualifyName(Record rec, Init name)
	{
		let records = rec.mRecords;
		let result = BinOpInit.GetStrConcat(BinOpInit.GetStrConcat(rec.mName, records.GetString(rec.IsMultiClass ? "::" : ":")), name);
		if (let op = result as BinOpInit)
			return op.Fold(rec);
		return result;
	}

	/// The implicit template argument that is the name of the definition.
	static Init QualifiedNAME(Record rec) => QualifyName(rec, rec.mRecords.GetString("NAME"));

	static bool AreBitsConcrete(Record rec, BitsInit value)
	{
		for (let bit in value.Bits)
		{
			if (bit.IsConcrete || (bit is VarInit))
				continue;
			let reference = bit as VarBitInit;
			let variable = reference?.mVar as VarInit;
			if ((variable == null) || (rec.GetValue(variable.Name) == null))
				return false;
		}
		return true;
	}

	void CheckConcrete(Record rec)
	{
		for (let field in rec.mValues)
		{
			if ((field.mKind == .NonconcreteOK) || (field.mValue == null))
				continue;
			let bits = field.mValue as BitsInit;
			if ((bits != null) ? AreBitsConcrete(rec, bits) : field.mValue.IsConcrete)
				continue;
			let fieldName = field.mName.AppendUnquoted(.. scope .());
			let name = rec.mName.AppendUnquoted(.. scope .());
			mDiag.Error(rec.mLocs, scope $"Initializer of '{fieldName}' in '{name}' could not be fully resolved: {field.mValue}");
		}
	}

	bool AddValue(Record rec, SMLoc loc, RecordVal field)
	{
		let target = rec ?? mCurMultiClass.mRec;
		let existing = target.GetValue(field.mName);
		if (existing == null)
		{
			target.mValues.Add(field);
			return false;
		}
		if (existing.SetValue(field.mValue))
			return Error(loc, scope $"New definition of '{field.Name}' of type '{field.mType}' is incompatible with previous definition of type '{existing.mType}'");
		return false;
	}

	bool SetValue(Record rec, SMLoc loc, Init name, List<uint32> bitList, Init value, bool allowSelfAssignment = false,
		bool overrideLoc = true)
	{
		var value;
		if (value == null)
			return false;
		let field = (rec ?? mCurMultiClass.mRec).GetValue(name);
		let nameText = name.AppendUnquoted(.. scope .());
		if (field == null)
			return Error(loc, scope $"Value '{nameText}' unknown!");
		if ((bitList == null) || bitList.IsEmpty)
		{
			// 'X = X' would never resolve.
			if ((value is VarInit) && (((VarInit)value).mVarName == name) && !allowSelfAssignment)
				return Error(loc, "Recursion / self-assignment forbidden");
		}
		else
		{
			let current = field.mValue as BitsInit;
			if (current == null)
				return Error(loc, scope $"Value '{nameText}' is not a bits type");
			let bits = value.GetCastTo(mRecords.GetBitsTy(bitList.Count));
			if (bits == null)
				return Error(loc, "Initializer is not compatible with bit range");
			let result = scope Init[current.Count];
			for (let bit in bitList)
			{
				if (bit >= current.Count)
					return Error(loc, scope $"Bit #{bit} of value '{nameText}' is out of range");
				if (result[bit] != null)
					return Error(loc, scope $"Cannot set bit #{bit} of value '{nameText}' more than once");
				result[bit] = bits.GetBit(@bit.Index);
			}
			for (int i < result.Count)
			{
				if (result[i] == null)
					result[i] = current.GetBit(i);
			}
			value = BitsInit.Get(mRecords, result);
		}
		if (overrideLoc)
			field.mLoc = loc;
		if (!field.SetValue(value))
			return false;
		let type = scope String();
		if (let bits = value as BitsInit)
			type.AppendF("' of type bit initializer with length {}", bits.Count);
		else if (let typed = value as TypedInit)
			type.AppendF("' of type '{}'", typed.mType);
		return Error(loc, scope $"Field '{nameText}' of type '{field.mType}' is incompatible with value '{value}{type}");
	}

	/// Makes a record derive from a class, with the arguments given for its template.
	bool AddSubClass(Record rec, SubClassRef reference, Span<ArgumentInit> args)
	{
		let cls = reference.mRec;
		let loc = reference.mRange.mStart;
		for (int i < cls.mValues.Count)
		{
			if ((cls.mValues[i].mKind != .TemplateArg) && AddValue(rec, loc, cls.mValues[i]))
				return true;
		}
		let resolver = scope MapResolver(rec);
		if (ResolveArguments(cls, args, loc, scope (name, value) => resolver.Set(name, value)))
			return true;
		rec.mAssertions.AddRange(cls.mAssertions);
		rec.mDumps.AddRange(cls.mDumps);
		resolver.Set(QualifiedNAME(cls), rec.IsClass ? VarInit.Get(QualifiedNAME(rec), mRecords.mStringTy) : rec.mName);
		rec.ResolveReferences(resolver);
		if (rec.IsSubClassOf(cls))
			return Error(loc, scope $"Already subclass of '{cls.Name}'!\n");
		rec.AddSuperClass(cls, reference.mRange);
		return false;
	}

	bool AddSubClass(RecordsEntry entry, SubClassRef reference, Span<ArgumentInit> args)
	{
		switch (entry)
		{
		case .Rec(let rec):
			return AddSubClass(rec, reference, args);
		case .Loop(let loop):
			for (let inner in loop.mEntries)
			{
				if (AddSubClass(inner, reference, args))
					return true;
			}
		default:
		}
		return false;
	}

	/// Adds the definitions of another multiclass to one.
	bool AddSubMultiClass(MultiClass current, SubClassRef reference, Span<ArgumentInit> args)
	{
		let substs = scope Substs();
		let name = VarInit.Get(QualifiedNAME(current.mRec), mRecords.mStringTy);
		if (ResolveArgumentsOfMultiClass(substs, reference.mMultiClass, args, name, reference.mRange.mStart))
			return true;
		return Resolve(reference.mMultiClass.mEntries, substs, false, current.mEntries);
	}

	/// Puts something that was parsed where it belongs: the current loop or multiclass, or the RecordKeeper.
	bool AddEntry(RecordsEntry entry)
	{
		if (!mLoops.IsEmpty)
		{
			mLoops.Back.mEntries.Add(entry);
			return false;
		}
		if (case .Loop(let loop) = entry)
			return Resolve(loop, scope .(), mCurMultiClass == null, mCurMultiClass?.mEntries);
		if (mCurMultiClass != null)
		{
			mCurMultiClass.mEntries.Add(entry);
			return false;
		}
		switch (entry)
		{
		case .Assertion(let assertion):
			mDiag.CheckAssert(assertion.mLoc, assertion.mCondition, assertion.mMessage);
		case .Dump(let dump):
			mDiag.Dump(dump.mLoc, dump.mMessage);
		case .Rec(let rec):
			return AddDefOne(rec);
		default:
		}
		return false;
	}

	static void SetAll(MapResolver resolver, Substs substs)
	{
		for (let subst in substs)
			resolver.Set(subst.name, subst.value);
	}

	/// Runs a loop with the substitutions. The results go to dest, or to the RecordKeeper if that is null.
	bool Resolve(ForeachLoop loop, Substs substs, bool isFinal, List<RecordsEntry> dest)
	{
		let resolver = scope MapResolver();
		SetAll(resolver, substs);
		var list = loop.mList.Resolve(resolver);
		let choice = list as TernOpInit;
		if ((choice != null) && (choice.mOp == .If) && isFinal)
		{
			// The condition of an 'if' has to be known now, the lists it chooses from are resolved later.
			resolver.mIsFinal = true;
			let condition = choice.mLHS.Resolve(resolver);
			if (condition == choice.mLHS)
				return Error(loop.mLoc, scope $"unable to resolve if condition '{condition}' at end of containing scope");
			list = TernOpInit.Get(.If, condition, choice.mMHS, choice.mRHS, choice.mType).Fold(null);
		}
		let elements = list as ListInit;
		if (elements == null)
		{
			if (isFinal)
				return Error(loop.mLoc, scope $"attempting to loop over '{list}', expected a list");
			let copy = NewLoop(loop.mLoc, loop.mIterVar, list);
			dest.Add(.Loop(copy));
			return Resolve(loop.mEntries, substs, isFinal, copy.mEntries);
		}
		for (let element in elements.Elements)
		{
			if (loop.mIterVar != null)
				substs.Add((loop.mIterVar.mVarName, element));
			let failed = Resolve(loop.mEntries, substs, isFinal, dest);
			if (loop.mIterVar != null)
				substs.PopBack();
			if (failed)
				return true;
		}
		return false;
	}

	bool Resolve(List<RecordsEntry> source, Substs substs, bool isFinal, List<RecordsEntry> dest, SMLoc loc = default)
	{
		for (int i < source.Count)
		{
			if (case .Loop(let loop) = source[i])
			{
				if (Resolve(loop, substs, isFinal, dest))
					return true;
				continue;
			}
			RecordsEntry result;
			let resolver = scope MapResolver();
			SetAll(resolver, substs);
			switch (source[i])
			{
			case .Assertion(let assertion):
				result = .Assertion(.(assertion.mLoc, assertion.mCondition.Resolve(resolver), assertion.mMessage.Resolve(resolver)));
			case .Dump(let dump):
				result = .Dump(.(dump.mLoc, dump.mMessage.Resolve(resolver)));
			case .Rec(let original):
				let rec = mRecords.CloneRecord(original);
				if (loc.IsValid)
					rec.mLocs.Add(loc);
				resolver.mRecord = rec;
				rec.ResolveReferences(resolver);
				result = .Rec(rec);
			default:
				Runtime.FatalError();
			}
			if (dest != null)
			{
				dest.Add(result);
				continue;
			}
			switch (result)
			{
			case .Assertion(let assertion):
				mDiag.CheckAssert(assertion.mLoc, assertion.mCondition, assertion.mMessage);
			case .Dump(let dump):
				mDiag.Dump(dump.mLoc, dump.mMessage);
			case .Rec(let rec):
				if (AddDefOne(rec))
					return true;
			default:
			}
		}
		return false;
	}

	/// Resolves a definition for good and adds it to the RecordKeeper.
	bool AddDefOne(Record rec)
	{
		Init newName = null;
		let name = rec.mName.AppendUnquoted(.. scope .());
		if (let previous = mRecords.GetDef(name))
		{
			if (!rec.IsAnonymous)
			{
				mDiag.Error(rec.mLocs, scope $"def already exists: {name}");
				mDiag.Note(previous.mLocs, "location of previous definition");
				return true;
			}
			newName = mRecords.NewAnonymousName();
		}
		rec.ResolveReferences(newName);
		CheckConcrete(rec);
		if (!(rec.mName is StringInit))
		{
			mDiag.Error(rec.mLocs, scope $"record name '{rec.mName}' could not be fully resolved");
			return true;
		}
		rec.CheckAssertions();
		rec.EmitDumps();
		for (let defset in mDefsets)
		{
			let def = rec.GetDefInit();
			if (!def.mType.IsA(defset.mElementTy))
			{
				mDiag.Error(rec.mLocs, scope $"adding record of incompatible type '{def.mType}' to defset");
				var loc = defset.mLoc;
				mDiag.Note(.(&loc, 1), "location of defset declaration");
				return true;
			}
			defset.mElements.Add(def);
		}
		mRecords.AddDef(rec);
		return false;
	}

	/// Calls handler with every template argument and its value, given or default.
	bool ResolveArguments(Record rec, Span<ArgumentInit> args, SMLoc loc, delegate void(Init name, Init value) handler)
	{
		let missing = scope List<Init>();
		missing.AddRange(rec.mTemplateArgs);
		for (let arg in args)
		{
			let name = arg.mName ?? rec.mTemplateArgs[arg.mIndex];
			if (!missing.Remove(name))
				return Error(loc, scope $"We can only specify the template argument '{name.AppendUnquoted(.. scope .())}' once");
			handler(name, arg.mValue);
		}
		for (let name in missing)
		{
			let field = rec.GetValue(name);
			if (!field.mValue.IsComplete)
			{
				Error(loc, scope $"value not specified for template argument '{name.AppendUnquoted(.. scope .())}'");
				mDiag.Note(.(&field.mLoc, 1), scope $"declared in '{rec.mName.AppendUnquoted(.. scope .())}'");
				return true;
			}
			handler(name, field.mValue);
		}
		return false;
	}

	bool ResolveArgumentsOfMultiClass(Substs substs, MultiClass multiClass, Span<ArgumentInit> args, Init defmName, SMLoc loc)
	{
		substs.Add((QualifiedNAME(multiClass.mRec), defmName));
		return ResolveArguments(multiClass.mRec, args, loc, scope (name, value) => substs.Add((name, value)));
	}
}
