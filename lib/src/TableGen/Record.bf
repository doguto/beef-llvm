// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the records in llvm/lib/TableGen/Record.cpp and llvm/include/llvm/TableGen/Record.h
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.TableGen;

enum FieldKind
{
	Normal,
	/// Declared with 'field': the value may stay unresolved.
	NonconcreteOK,
	TemplateArg
}

/// A field of a record: its name, type and value.
struct RecordVal
{
	public Init mName;
	public SMLoc mLoc;
	public RecTy mType;
	public FieldKind mKind;
	public Init mValue;
	public bool mIsUsed;

	public this(Init name, SMLoc loc, RecTy type, FieldKind kind)
	{
		mName = name;
		mLoc = loc;
		mType = type;
		mKind = kind;
		mValue = type.mRecords.mUnset;
		mIsUsed = false;
		SetValue(mValue);
	}

	public StringView Name => ((StringInit)mName).mValue;

	/// Sets the value, converted to the type of the field. True if it does not fit.
	public bool SetValue(Init value) mut
	{
		mValue = value?.GetCastTo(mType);
		if (value == null)
			return false;
		if (mValue == null)
			return true;
		if ((mType.mKind == .Bits) && !(mValue is BitsInit))
		{
			let bits = scope Init[((BitsRecTy)mType).mSize];
			for (int i < bits.Count)
				bits[i] = mValue.GetBit(i);
			mValue = BitsInit.Get(mType.mRecords, bits);
		}
		return false;
	}

	/// Appends the type for output, which is "code" for strings in that format.
	public void AppendPrintType(String strBuffer)
	{
		if ((mType.mKind == .String) && (mValue is StringInit) && ((StringInit)mValue).mIsCode)
			strBuffer.Append("code");
		else
			mType.ToString(strBuffer);
	}

	public override void ToString(String strBuffer)
	{
		if (mKind == .NonconcreteOK)
			strBuffer.Append("field ");
		AppendPrintType(strBuffer);
		strBuffer.Append(' ');
		mName.AppendUnquoted(strBuffer);
		if (mValue != null)
		{
			strBuffer.Append(" = ");
			mValue.ToString(strBuffer);
		}
	}
}

enum RecordKind
{
	Def,
	AnonymousDef,
	Class,
	MultiClass
}

/// A class or a definition.
class Record
{
	public struct AssertionInfo : this(SMLoc mLoc, Init mCondition, Init mMessage);
	public struct DumpInfo : this(SMLoc mLoc, Init mMessage);
	public struct SuperClass : this(Record mClass, SMRange mRange);

	public RecordKeeper mRecords;
	public Init mName;
	public RecordKind mKind;
	/// Counts up in the order of creation.
	public int mId;
	/// Where the record is defined, followed by where its multiclasses are instantiated.
	public List<SMLoc> mLocs = new .() ~ delete _;
	public List<SMLoc> mForwardLocs ~ delete _;
	public List<Init> mTemplateArgs = new .() ~ delete _;
	public List<RecordVal> mValues = new .() ~ delete _;
	public List<AssertionInfo> mAssertions = new .() ~ delete _;
	public List<DumpInfo> mDumps = new .() ~ delete _;
	/// The direct superclasses.
	public List<SuperClass> mSuperClasses = new .() ~ delete _;
	DefInit mDefInit;

	public this(RecordKeeper records, Init name, Span<SMLoc> locs, RecordKind kind, int id)
	{
		mRecords = records;
		mName = name;
		mKind = kind;
		mId = id;
		mLocs.AddRange(locs);
		CheckName();
	}

	public StringView Name => ((StringInit)mName).mValue;
	public bool IsClass => mKind == .Class;
	public bool IsMultiClass => mKind == .MultiClass;
	public bool IsAnonymous => mKind == .AnonymousDef;

	void CheckName()
	{
		if (((TypedInit)mName).mType.mKind != .String)
			mRecords.mDiag.Fatal(mLocs, scope $"Record name '{mName}' is not a string!");
	}

	public void SetName(Init name)
	{
		mName = name;
		CheckName();
	}

	/// Whether a string is the name of the record, or will be once the record is named.
	public bool IsNamed(StringInit name)
	{
		if (name == mName)
			return true;
		let anonymous = mName as AnonymousNameInit;
		return (anonymous != null) && (anonymous.NameInit == name);
	}

	/// Replaces the location of a forward declaration by that of the definition.
	public void UpdateClassLoc(SMLoc loc)
	{
		if (mForwardLocs == null)
			mForwardLocs = new .();
		mForwardLocs.Add(mLocs[0]);
		mLocs.Clear();
		mLocs.Add(loc);
	}

	public RecordRecTy GetRecordTy()
	{
		let classes = scope List<Record>();
		for (let sup in mSuperClasses)
			classes.Add(sup.mClass);
		return mRecords.GetRecordTy(classes);
	}

	public DefInit GetDefInit() => mDefInit ?? (mDefInit = new:(mRecords.mAlloc) DefInit(this));

	public RecordVal* GetValue(Init name)
	{
		for (int i < mValues.Count)
		{
			if (mValues[i].mName == name)
				return &mValues[i];
		}
		return null;
	}

	public RecordVal* GetValue(StringView name) => GetValue(mRecords.GetString(name));

	public void RemoveValue(Init name)
	{
		let index = mValues.FindIndex(scope (field) => field.mName == name);
		Runtime.Assert(index >= 0, "Cannot remove an entry that does not exist!");
		mValues.RemoveAt(index);
	}

	public bool IsTemplateArg(Init name) => mTemplateArgs.Contains(name);

	public void AddSuperClass(Record cls, SMRange range)
	{
		Runtime.Assert(mDefInit == null, "changing type of record after it has been referenced");
		mSuperClasses.Add(.(cls, range));
	}

	public bool HasDirectSuperClass(Record cls)
	{
		for (let sup in mSuperClasses)
		{
			if (sup.mClass == cls)
				return true;
		}
		return false;
	}

	public bool IsSubClassOf(Record cls)
	{
		for (let sup in mSuperClasses)
		{
			if ((sup.mClass == cls) || sup.mClass.IsSubClassOf(cls))
				return true;
		}
		return false;
	}

	public bool IsSubClassOf(StringView name)
	{
		for (let sup in mSuperClasses)
		{
			if ((sup.mClass.mName.AppendUnquoted(.. scope .()) == name) || sup.mClass.IsSubClassOf(name))
				return true;
		}
		return false;
	}

	/// Appends all superclasses, each after its own ones.
	public void GetSuperClasses(List<Record> classes)
	{
		for (let sup in mSuperClasses)
		{
			sup.mClass.GetSuperClasses(classes);
			classes.Add(sup.mClass);
		}
	}

	/// Replaces the references that the resolver knows in the name, the fields, the assertions and the dumps.
	/// The field skipped, if any, is left as it is.
	public void ResolveReferences(Resolver resolver, Init skipped = null)
	{
		let name = mName.Resolve(resolver);
		if (name != mName)
			SetName(name);
		for (int i < mValues.Count)
		{
			let old = mValues[i].mValue;
			if ((old == null) || ((skipped != null) && (mValues[i].mName == skipped)))
				continue;
			let value = old.Resolve(resolver);
			if (!mValues[i].SetValue(value))
				continue;
			let type = scope String();
			if (let typed = value as TypedInit)
				type.AppendF("of type '{}' ", typed.mType);
			let fieldName = mValues[i].mName.AppendUnquoted(.. scope .());
			let text = value.AppendUnquoted(.. scope .());
			mRecords.mDiag.Fatal(mLocs,
				scope $"Invalid value {type}found when setting field '{fieldName}' of type '{mValues[i].mType}' after resolving references: {text}\n");
		}
		for (var assertion in ref mAssertions)
		{
			assertion.mCondition = assertion.mCondition.Resolve(resolver);
			assertion.mMessage = assertion.mMessage.Resolve(resolver);
		}
		for (var dump in ref mDumps)
			dump.mMessage = dump.mMessage.Resolve(resolver);
	}

	/// Resolves the references between the fields, for the last time.
	public void ResolveReferences(Init newName = null)
	{
		let resolver = scope RecordResolver(this);
		resolver.mName = newName;
		resolver.mIsFinal = true;
		ResolveReferences(resolver);
	}

	public void CheckAssertions()
	{
		if (mAssertions.IsEmpty)
			return;
		let resolver = scope RecordResolver(this);
		resolver.mIsFinal = true;
		bool failed = false;
		for (let assertion in mAssertions)
			failed |= mRecords.mDiag.CheckAssert(assertion.mLoc, assertion.mCondition.Resolve(resolver), assertion.mMessage.Resolve(resolver));
		if (failed)
			mRecords.mDiag.Error(mLocs, "assertion failed in this record");
	}

	public void EmitDumps()
	{
		if (mDumps.IsEmpty)
			return;
		let resolver = scope RecordResolver(this);
		resolver.mIsFinal = true;
		for (let dump in mDumps)
			mRecords.mDiag.Dump(dump.mLoc, dump.mMessage.Resolve(resolver));
	}

	/// Warns about template arguments that are not used.
	public void CheckUnusedTemplateArgs()
	{
		for (let arg in mTemplateArgs)
		{
			let field = GetValue(arg);
			if (!field.mIsUsed)
				mRecords.mDiag.Warning(field.mLoc, scope $"unused template argument: {field.Name}");
		}
	}

	public override void ToString(String strBuffer)
	{
		mName.AppendUnquoted(strBuffer);
		if (!mTemplateArgs.IsEmpty)
		{
			strBuffer.Append('<');
			for (let arg in mTemplateArgs)
			{
				if (@arg.Index > 0)
					strBuffer.Append(", ");
				(*GetValue(arg)).ToString(strBuffer);
			}
			strBuffer.Append('>');
		}
		strBuffer.Append(" {");
		let classes = GetSuperClasses(.. scope .());
		if (!classes.IsEmpty)
		{
			strBuffer.Append("\t//");
			for (let cls in classes)
			{
				strBuffer.Append(' ');
				cls.mName.AppendUnquoted(strBuffer);
			}
		}
		strBuffer.Append('\n');
		for (int pass < 2)
		{
			for (let field in mValues)
			{
				if (((field.mKind == .NonconcreteOK) != (pass == 0)) || IsTemplateArg(field.mName))
					continue;
				strBuffer.Append("  ");
				field.ToString(strBuffer);
				strBuffer.Append(";\n");
			}
		}
		strBuffer.Append("}\n");
	}

	[NoReturn]
	void FieldError(StringView field, StringView problem)
	{
		mRecords.mDiag.Fatal(mLocs, scope $"Record `{Name}', field `{field}' {problem}");
	}

	/// The value of a field. A missing field is a fatal error, as are values of the wrong kind in the methods below.
	public Init GetValueInit(StringView field)
	{
		let value = GetValue(field);
		if ((value == null) || (value.mValue == null))
			mRecords.mDiag.Fatal(mLocs, scope $"Record `{Name}' does not have a field named `{field}'!\n");
		return value.mValue;
	}

	public bool IsUnset(StringView field) => GetValueInit(field) is UnsetInit;

	public StringView GetString(StringView field)
	{
		let value = GetValueInit(field) as StringInit;
		if (value == null)
			FieldError(field, "exists but does not have a string value");
		return value.mValue;
	}

	public BitsInit GetBits(StringView field)
	{
		let value = GetValueInit(field) as BitsInit;
		if (value == null)
			FieldError(field, "exists but does not have a bits value");
		return value;
	}

	public ListInit GetList(StringView field)
	{
		let value = GetValueInit(field) as ListInit;
		if (value == null)
			FieldError(field, "exists but does not have a list value");
		return value;
	}

	public void GetListOfDefs(StringView field, List<Record> defs)
	{
		for (let element in GetList(field).Elements)
		{
			let def = element as DefInit;
			if (def == null)
				FieldError(field, "list is not entirely DefInit!");
			defs.Add(def.mDef);
		}
	}

	public void GetListOfInts(StringView field, List<int64> numbers)
	{
		for (let element in GetList(field).Elements)
		{
			let number = element as IntInit;
			if (number == null)
				FieldError(field, scope $"exists but does not have a list of ints value: {element}");
			numbers.Add(number.mValue);
		}
	}

	public void GetListOfStrings(StringView field, List<StringView> strings)
	{
		for (let element in GetList(field).Elements)
		{
			let str = element as StringInit;
			if (str == null)
				FieldError(field, scope $"exists but does not have a list of strings value: {element}");
			strings.Add(str.mValue);
		}
	}

	public int64 GetInt(StringView field)
	{
		let value = GetValueInit(field);
		let known = value as IntInit;
		if (known == null)
			FieldError(field, scope $"exists but does not have an int value: {value}");
		return known.mValue;
	}

	/// The record that a field refers to, or null if the field is unset.
	public Record GetOptionalDef(StringView field)
	{
		let value = GetValueInit(field);
		if (value is UnsetInit)
			return null;
		let def = value as DefInit;
		if (def == null)
			FieldError(field, "does not have either a def initializer or '?'!");
		return def.mDef;
	}

	public Record GetDef(StringView field)
	{
		let def = GetValueInit(field) as DefInit;
		if (def == null)
			FieldError(field, "does not have a def initializer!");
		return def.mDef;
	}

	public bool GetBit(StringView field)
	{
		let value = GetValueInit(field) as BitInit;
		if (value == null)
			FieldError(field, "does not have a bit initializer!");
		return value.mValue;
	}

	public DagInit GetDag(StringView field)
	{
		let value = GetValueInit(field) as DagInit;
		if (value == null)
			FieldError(field, "does not have a dag initializer!");
		return value;
	}

	/// The order of the bytes.
	public static int CompareNames(StringView a, StringView b)
	{
		let order = Internal.MemCmp(a.Ptr, b.Ptr, Math.Min(a.Length, b.Length));
		return (order != 0) ? order : a.Length <=> b.Length;
	}

	/// The order of registers: by PositionOrder, then by name with the numbers in it compared after its other parts.
	public static int CompareRegisters(Record a, Record b)
	{
		let positionA = a.GetInt("PositionOrder"), positionB = b.GetInt("PositionOrder");
		if (positionA != positionB)
			return positionA <=> positionB;

		/// Splits a name into parts that alternate between digits and others.
		void Split(StringView name, List<StringView> parts)
		{
			int start = 0;
			for (int i = 1; i <= name.Length; i++)
			{
				if ((i == name.Length) || (name[i].IsDigit != name[start].IsDigit))
				{
					parts.Add(name.Substring(start, i - start));
					start = i;
				}
			}
		}
		let partsA = Split(a.Name, .. scope .(16)), partsB = Split(b.Name, .. scope .(16));
		if (partsA.Count != partsB.Count)
			return partsA.Count <=> partsB.Count;
		for (int i = 0; i < partsA.Count; i += 2)
		{
			let order = CompareNames(partsA[i], partsB[i]);
			if (order != 0)
				return order;
		}
		for (int i = 1; i < partsA.Count; i += 2)
		{
			if (partsA[i].Length != partsB[i].Length)
				return partsA[i].Length <=> partsB[i].Length;
			// Of the same length, so that the order of the digits is the order of the numbers.
			let order = CompareNames(partsA[i], partsB[i]);
			if (order != 0)
				return order;
		}
		return 0;
	}

	/// The order of the bytes, except that numbers in the names compare by their value.
	public static int CompareNumeric(StringView a, StringView b)
	{
		let length = Math.Min(a.Length, b.Length);
		for (int i = 0; i < length; i++)
		{
			if (!a[i].IsDigit || !b[i].IsDigit)
			{
				if (a[i] != b[i])
					return (uint8)a[i] <=> (uint8)b[i];
				continue;
			}
			int end = i + 1;
			while (true)
			{
				let digitA = (end < a.Length) && a[end].IsDigit;
				let digitB = (end < b.Length) && b[end].IsDigit;
				if (digitA != digitB)
					return digitB ? -1 : 1;
				if (!digitA)
					break;
				end++;
			}
			let order = Internal.MemCmp(a.Ptr + i, b.Ptr + i, end - i);
			if (order != 0)
				return order;
			i = end - 1;
		}
		return a.Length <=> b.Length;
	}
}

/// Finds values by their keys, so that there is only one of each.
class InitPool
{
	Init[] mTable = new Init[1024] ~ delete _;
	int mCount;

	static int Hash(Span<int> key)
	{
		uint64 hash = (.)key.Length;
		for (let word in key)
		{
			hash = (hash ^ (uint64)word) &* 0x9E3779B97F4A7C15;
			hash ^= hash >> 32;
		}
		return (.)(hash & (uint64)int.MaxValue);
	}

	/// The slot that holds the key, or the free one where it belongs.
	int FindSlot(Span<int> key)
	{
		let mask = mTable.Count - 1;
		int slot = Hash(key) & mask;
		while (true)
		{
			let init = mTable[slot];
			if ((init == null) || ((init.mKey.Length == key.Length) && (Internal.MemCmp(init.mKey.Ptr, key.Ptr, key.Length * sizeof(int)) == 0)))
				return slot;
			slot = (slot + 1) & mask;
		}
	}

	public Init Find(Span<int> key) => mTable[FindSlot(key)];

	/// Adds a value that is not in the pool yet.
	public void Add(BumpAllocator alloc, Init init, Span<int> key)
	{
		let words = new:alloc int[key.Length]*;
		key.CopyTo(.(words, key.Length));
		init.mKey = .(words, key.Length);
		if (++mCount * 2 > mTable.Count)
		{
			let old = mTable;
			mTable = new Init[old.Count * 2];
			for (let entry in old)
			{
				if (entry != null)
					mTable[FindSlot(entry.mKey)] = entry;
			}
			delete old;
		}
		mTable[FindSlot(init.mKey)] = init;
	}
}

/// Records by name, also in the order of the names.
class RecordMap
{
	append Dictionary<String, Record> mMap ~ { for (let key in _.Keys) delete key; };
	append List<Record> mSorted;
	bool mIsSorted;

	public Record Find(StringView name)
	{
		mMap.TryGetValueAlt(name, let rec);
		return rec;
	}

	/// False if there is one with that name.
	public bool Add(Record rec)
	{
		if (Find(rec.Name) != null)
			return false;
		mMap.Add(new .(rec.Name), rec);
		mIsSorted = false;
		return true;
	}

	/// All records, ordered by name.
	public Span<Record> Sorted
	{
		get
		{
			if (!mIsSorted)
			{
				mSorted.Clear();
				mSorted.AddRange(mMap.Values);
				mSorted.Sort(scope (a, b) => Record.CompareNames(a.Name, b.Name));
				mIsSorted = true;
			}
			return mSorted;
		}
	}
}

/// Owns all records, values and types of a run.
class RecordKeeper
{
	/// Types and values, which own nothing.
	public BumpAllocator mAlloc = new BumpAllocator() ~ delete _;
	public Diagnostics mDiag = new .() ~ delete _;
	public InitPool mPool = new .() ~ delete _;
	public String mInputName = new .() ~ delete _;
	public RecordMap mClasses = new .() ~ delete _;
	public RecordMap mDefs = new .() ~ delete _;
	/// The names defined by 'defvar' and 'defset' at the top level.
	Dictionary<String, Init> mGlobals = new .() ~ DeleteDictionaryAndKeys!(_);
	List<Record> mAllRecords = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<String, List<Record>> mDerived = new .() ~ DeleteDictionaryAndKeysAndValues!(_);
	Dictionary<String, Regex> mRegexes = new .() ~ DeleteDictionaryAndKeysAndValues!(_);
	Dictionary<StringView, StringInit> mStrings = new .() ~ delete _;
	Dictionary<StringView, StringInit> mCodeStrings = new .() ~ delete _;
	Dictionary<int64, IntInit> mInts = new .() ~ delete _;
	List<BitsRecTy> mBitsTypes = new .() ~ delete _;
	List<RecordRecTy> mRecordTypes = new .() ~ delete _;
	Dictionary<Record, RecordRecTy> mSingleTypes = new .() ~ delete _;
	int mAnonymousCount;

	public RecTy mBitTy;
	public RecTy mIntTy;
	public RecTy mStringTy;
	public RecTy mDagTy;
	public UnsetInit mUnset;
	BitInit mFalse;
	BitInit mTrue;

	public this()
	{
		// The constructor of the allocator ignores its argument.
		mAlloc.DestructorHandling = .Ignore;
		mBitTy = new:mAlloc RecTy(.Bit, this);
		mIntTy = new:mAlloc RecTy(.Int, this);
		mStringTy = new:mAlloc RecTy(.String, this);
		mDagTy = new:mAlloc RecTy(.Dag, this);
		mUnset = new:mAlloc UnsetInit(this);
		mFalse = new:mAlloc BitInit(mBitTy, false);
		mTrue = new:mAlloc BitInit(mBitTy, true);
	}

	public BitInit GetBit(bool value) => value ? mTrue : mFalse;

	public IntInit GetInt(int64 value)
	{
		if (mInts.TryAdd(value, let key, let init))
			*init = new:mAlloc IntInit(mIntTy, value);
		return *init;
	}

	public StringInit GetString(StringView value, bool isCode = false)
	{
		let pool = isCode ? mCodeStrings : mStrings;
		if (pool.TryGetValue(value, let found))
			return found;
		let text = new:mAlloc char8[value.Length + 1]*;
		Internal.MemCpy(text, value.Ptr, value.Length);
		let init = new:mAlloc StringInit(mStringTy, .(text, value.Length), isCode);
		pool.Add(init.mValue, init);
		return init;
	}

	public BitsRecTy GetBitsTy(int size)
	{
		while (mBitsTypes.Count <= size)
			mBitsTypes.Add(null);
		if (mBitsTypes[size] == null)
			mBitsTypes[size] = new:mAlloc BitsRecTy(this, size);
		return mBitsTypes[size];
	}

	/// The type of the records derived from all of the classes, none of which derives from another.
	public RecordRecTy GetRecordTy(Span<Record> classes)
	{
		if (classes.Length == 1)
			return GetRecordTy(classes[0]);
		let sorted = new:mAlloc Record[classes.Length]*;
		classes.CopyTo(.(sorted, classes.Length));
		Span<Record>(sorted, classes.Length).Sort(scope (a, b) => Record.CompareNames(a.mName.AppendUnquoted(.. scope .()), b.mName.AppendUnquoted(.. scope .())));
		search: for (let type in mRecordTypes)
		{
			if (type.mClasses.Length != classes.Length)
				continue;
			for (int i < classes.Length)
			{
				if (type.mClasses[i] != sorted[i])
					continue search;
			}
			return type;
		}
		let type = new:mAlloc RecordRecTy(this, .(sorted, classes.Length));
		mRecordTypes.Add(type);
		return type;
	}

	public RecordRecTy GetRecordTy(Record cls)
	{
		if (mSingleTypes.TryAdd(cls, let key, let type))
		{
			let classes = new:mAlloc Record[1]*;
			classes[0] = cls;
			*type = new:mAlloc RecordRecTy(this, .(classes, 1));
		}
		return *type;
	}

	/// The compiled form of a regular expression. An invalid one is a fatal error.
	public Regex GetRegex(StringView pattern)
	{
		if (mRegexes.TryGetValueAlt(pattern, let found))
			return found;
		let regex = new Regex(pattern);
		if (!regex.IsValid)
			mDiag.Fatal(scope $"invalid regex '{pattern}'");
		mRegexes.Add(new .(pattern), regex);
		return regex;
	}

	/// Creates a record, which is not added to the classes or definitions yet.
	public Record NewRecord(Init name, Span<SMLoc> locs, RecordKind kind)
	{
		let rec = new Record(this, name, locs, kind, mAllRecords.Count);
		mAllRecords.Add(rec);
		return rec;
	}

	/// The number that the next record gets.
	public int RecordCount => mAllRecords.Count;

	/// A copy of a record under a new number.
	public Record CloneRecord(Record source)
	{
		let rec = NewRecord(source.mName, source.mLocs, source.mKind);
		rec.mTemplateArgs.AddRange(source.mTemplateArgs);
		rec.mValues.AddRange(source.mValues);
		rec.mAssertions.AddRange(source.mAssertions);
		rec.mSuperClasses.AddRange(source.mSuperClasses);
		return rec;
	}

	public Init NewAnonymousName() => new:mAlloc AnonymousNameInit(this, mAnonymousCount++);

	public Record GetClass(StringView name) => mClasses.Find(name);
	public Record GetDef(StringView name) => mDefs.Find(name);

	public void AddDef(Record rec)
	{
		let added = mDefs.Add(rec);
		Runtime.Assert(added, "Record already exists");
		if (!mDerived.IsEmpty)
			ClearDerived();
	}

	void ClearDerived()
	{
		for (let entry in mDerived)
		{
			delete entry.key;
			delete entry.value;
		}
		mDerived.Clear();
	}

	/// The value of a global name, or null.
	public Init GetGlobal(StringView name)
	{
		if (let def = GetDef(name))
			return def.GetDefInit();
		mGlobals.TryGetValueAlt(name, let value);
		return value;
	}

	public void AddGlobal(StringView name, Init value)
	{
		mGlobals.Add(new .(name), value);
	}

	/// The names defined by 'defvar' and 'defset' at the top level, in order.
	public void GetGlobals(List<(StringView name, Init value)> result)
	{
		for (let entry in mGlobals)
			result.Add((entry.key, entry.value));
		result.Sort(scope (a, b) => Record.CompareNames(a.name, b.name));
	}

	/// All definitions derived from a class, with the numbers in their names in order. A missing class is a fatal error.
	/// The list is valid until the next definition is added.
	public Span<Record> GetAllDerivedDefinitions(StringView className)
	{
		if (mDerived.TryGetValueAlt(className, let known))
			return known;
		let cls = GetClass(className);
		if (cls == null)
			mDiag.Fatal(scope $"The class '{className}' is not defined\n");
		let defs = new List<Record>();
		for (let def in mDefs.Sorted)
		{
			if (def.IsSubClassOf(cls))
				defs.Add(def);
		}
		defs.Sort(scope (a, b) => Record.CompareNumeric(a.Name, b.Name));
		mDerived.Add(new .(className), defs);
		return defs;
	}

	public Span<Record> GetAllDerivedDefinitionsIfDefined(StringView className)
		=> (GetClass(className) != null) ? GetAllDerivedDefinitions(className) : .();

	/// The output of -print-records.
	public override void ToString(String strBuffer)
	{
		strBuffer.Append("------------- Classes -----------------\n");
		for (let cls in mClasses.Sorted)
		{
			strBuffer.Append("class ");
			cls.ToString(strBuffer);
		}
		strBuffer.Append("------------- Defs -----------------\n");
		for (let def in mDefs.Sorted)
		{
			strBuffer.Append("def ");
			def.ToString(strBuffer);
		}
	}
}
