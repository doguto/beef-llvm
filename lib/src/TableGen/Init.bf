// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the initializers in llvm/lib/TableGen/Record.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.TableGen;

/// A TableGen value or expression. Values live as long as their RecordKeeper.
/// All but anonymous names are unique, so that equal ones are the same object.
abstract class Init
{
	/// The words that identify the value: its kind and its operands.
	public Span<int> mKey;

	public abstract RecordKeeper Records { get; }
	/// Whether the value has no unset part.
	public virtual bool IsComplete => true;
	/// Whether the value depends on nothing that is still to be resolved.
	public virtual bool IsConcrete => false;
	public virtual void AppendUnquoted(String strBuffer) => ToString(strBuffer);
	/// The value converted to a type, with a !cast if need be. Null if the types do not fit.
	public abstract Init GetCastTo(RecTy type);
	/// The value converted to a type if that is possible right now, or null.
	public abstract Init ConvertTo(RecTy type);
	/// The bits<n> value of the listed bits, or null.
	public virtual Init ConvertBitRange(Span<uint32> bits) => null;
	/// The type of a field of the value, or null.
	public virtual RecTy GetFieldType(StringInit name) => null;
	/// The value with the references replaced that the resolver knows.
	public virtual Init Resolve(Resolver resolver) => this;
	public abstract Init GetBit(int bit);

	protected enum KeyKind
	{
		Argument,
		Bits,
		List,
		UnOp,
		BinOp,
		TernOp,
		FoldOp,
		IsAOp,
		ExistsOp,
		InstancesOp,
		CondOp,
		Var,
		VarBit,
		VarDef,
		Field,
		Dag
	}

	protected static int Key(KeyKind kind, int opcode = 0) => ((int)kind << 8) | opcode;

	protected static int Id(Object object) => (int)Internal.UnsafeCastToPtr(object);

	/// The operands of the key from an index on.
	protected Span<T> Operands<T>(int start, int count) where T : class => .((T*)(void*)(mKey.Ptr + start), count);

	protected static void CopyIds<T>(Span<int> key, int start, Span<T> objects) where T : class
	{
		for (int i < objects.Length)
			key[start + i] = Id(objects[i]);
	}

	/// The integer that the value converts to, or null.
	protected IntInit AsInt => ConvertTo(Records.mIntTy) as IntInit;
	public IntInit ToIntInit() => AsInt;
}

/// A value whose type is known.
abstract class TypedInit : Init
{
	public RecTy mType;

	public this(RecTy type)
	{
		mType = type;
	}

	public override RecordKeeper Records => mType.mRecords;

	public override Init GetCastTo(RecTy type)
	{
		if ((mType == type) || mType.IsA(type))
			return this;
		if (let converted = ConvertTo(type))
			return converted;
		if (!mType.IsConvertibleTo(type))
			return null;
		return UnOpInit.Get(.Cast, this, type).Fold(null);
	}

	public override Init ConvertTo(RecTy type)
	{
		if ((mType == type) || mType.IsA(type))
			return this;
		if ((mType.mKind == .Bit) && (type.mKind == .Bits) && (((BitsRecTy)type).mSize == 1))
		{
			Init bit = this;
			return BitsInit.Get(Records, .(&bit, 1));
		}
		return null;
	}

	public override Init ConvertBitRange(Span<uint32> bits)
	{
		if (mType.mKind != .Bits)
			return null;
		let size = ((BitsRecTy)mType).mSize;
		let result = scope Init[bits.Length];
		for (int i < bits.Length)
		{
			if (bits[i] >= size)
				return null;
			result[i] = VarBitInit.Get(this, bits[i]);
		}
		return BitsInit.Get(Records, result);
	}

	public override RecTy GetFieldType(StringInit name)
	{
		if (mType.mKind == .Record)
		{
			for (let cls in ((RecordRecTy)mType).mClasses)
			{
				let field = cls.GetValue(name);
				if (field != null)
					return field.mType;
			}
		}
		return null;
	}

	/// The reference to a bit of an expression.
	protected Init BitReference(int bit) => VarBitInit.Get(this, bit);

	/// GetBit of the expressions that may be a single bit themselves.
	protected Init BitOrReference(int bit) => (mType.mKind == .Bit) ? this : VarBitInit.Get(this, bit);
}

/// '?'
class UnsetInit : Init
{
	RecordKeeper mRecords;

	public this(RecordKeeper records)
	{
		mRecords = records;
	}

	public override RecordKeeper Records => mRecords;
	public override bool IsComplete => false;
	public override bool IsConcrete => true;
	public override Init GetCastTo(RecTy type) => this;
	public override Init ConvertTo(RecTy type) => this;
	public override Init GetBit(int bit) => this;
	public override void ToString(String strBuffer) => strBuffer.Append('?');
}

/// An argument of a class or multiclass, given by position or by name.
class ArgumentInit : Init
{
	public Init mValue;
	/// The name, or null for a positional argument.
	public Init mName;
	public int mIndex;

	this(Init value, int index, Init name)
	{
		mValue = value;
		mIndex = index;
		mName = name;
	}

	public static ArgumentInit Get(Init value, int index, Init name)
	{
		let records = value.Records;
		int[4] key = .(Key(.Argument), Id(value), index, Id(name));
		if (let found = records.mPool.Find(.(&key, 4)))
			return (.)found;
		let init = new:(records.mAlloc) ArgumentInit(value, index, name);
		records.mPool.Add(records.mAlloc, init, .(&key, 4));
		return init;
	}

	public ArgumentInit WithValue(Init value) => Get(value, mIndex, mName);

	public override RecordKeeper Records => mValue.Records;
	public override bool IsComplete => false;
	public override Init GetCastTo(RecTy type) => mValue.GetCastTo(type);
	public override Init ConvertTo(RecTy type) => mValue.ConvertTo(type);
	public override Init GetBit(int bit) => mValue.GetBit(bit);

	public override Init Resolve(Resolver resolver)
	{
		let value = mValue.Resolve(resolver);
		return (value != mValue) ? WithValue(value) : this;
	}

	public override void ToString(String strBuffer)
	{
		if (mName != null)
			mName.ToString(strBuffer);
		else
			mIndex.ToString(strBuffer);
		strBuffer.Append(": ");
		mValue.ToString(strBuffer);
	}
}

class BitInit : TypedInit
{
	public bool mValue;

	public this(RecTy type, bool value) : base(type)
	{
		mValue = value;
	}

	public override bool IsConcrete => true;

	public override Init ConvertTo(RecTy type)
	{
		switch (type.mKind)
		{
		case .Bit:
			return this;
		case .Int:
			return Records.GetInt(mValue ? 1 : 0);
		case .Bits:
			if (((BitsRecTy)type).mSize != 1)
				return null;
			Init bit = this;
			return BitsInit.Get(Records, .(&bit, 1));
		default:
			return null;
		}
	}

	public override Init GetBit(int bit) => this;
	public override void ToString(String strBuffer) => strBuffer.Append(mValue ? '1' : '0');
}

/// '{ a, b, c }', with the lowest bit first.
class BitsInit : TypedInit
{
	this(RecTy type) : base(type)
	{
	}

	public Span<Init> Bits => Operands<Init>(1, mKey.Length - 1);
	public int Count => mKey.Length - 1;

	/// The number that the bits make, with 0 for the unknown ones.
	public uint64 KnownBits
	{
		get
		{
			uint64 value = 0;
			for (let bit in Bits)
			{
				if ((let known = bit as BitInit) && known.mValue)
					value |= (uint64)1 << @bit.Index;
			}
			return value;
		}
	}

	public static BitsInit Get(RecordKeeper records, Span<Init> bits)
	{
		let key = scope int[bits.Length + 1];
		key[0] = Key(.Bits);
		CopyIds(key, 1, bits);
		if (let found = records.mPool.Find(key))
			return (.)found;
		let init = new:(records.mAlloc) BitsInit(records.GetBitsTy(bits.Length));
		records.mPool.Add(records.mAlloc, init, key);
		return init;
	}

	public override bool IsComplete
	{
		get
		{
			for (let bit in Bits)
			{
				if (!bit.IsComplete)
					return false;
			}
			return true;
		}
	}

	public override bool IsConcrete
	{
		get
		{
			for (let bit in Bits)
			{
				if (!bit.IsConcrete)
					return false;
			}
			return true;
		}
	}

	/// The value as an integer, if all of its bits are known.
	public Result<int64> ToInt()
	{
		uint64 result = 0;
		for (let bit in Bits)
		{
			let known = bit as BitInit;
			if (known == null)
				return .Err;
			if (known.mValue && (@bit.Index < 64))
				result |= 1UL << @bit.Index;
		}
		return .Ok((.)result);
	}

	public override Init ConvertTo(RecTy type)
	{
		switch (type.mKind)
		{
		case .Bit:
			return (Count == 1) ? Bits[0] : null;
		case .Bits:
			return (Count == ((BitsRecTy)type).mSize) ? this : null;
		case .Int:
			if (ToInt() case .Ok(let value))
				return Records.GetInt(value);
			return null;
		default:
			return null;
		}
	}

	public override Init ConvertBitRange(Span<uint32> bits)
	{
		let result = scope Init[bits.Length];
		for (int i < bits.Length)
		{
			if (bits[i] >= Count)
				return null;
			result[i] = Bits[bits[i]];
		}
		return Get(Records, result);
	}

	public override Init GetBit(int bit) => Bits[bit];

	public override Init Resolve(Resolver resolver)
	{
		bool changed = false;
		let bits = Bits;
		let result = scope Init[bits.Length];
		Init lastVar = null;
		Init lastResolved = null;
		for (int i < bits.Length)
		{
			let bit = bits[i];
			var resolved = bit;
			if (let reference = bit as VarBitInit)
			{
				if (reference.mVar != lastVar)
				{
					lastVar = reference.mVar;
					lastResolved = lastVar.Resolve(resolver);
				}
				resolved = lastResolved.GetBit(reference.mBit);
			}
			else if (!(bit is BitInit))
				resolved = bit.Resolve(resolver).GetBit(0);
			if ((resolved is UnsetInit) && resolver.KeepUnsetBits)
				resolved = bit;
			result[i] = resolved;
			changed |= resolved != bit;
		}
		return changed ? Get(Records, result) : this;
	}

	public override void ToString(String strBuffer)
	{
		strBuffer.Append("{ ");
		let bits = Bits;
		for (int i = bits.Length - 1; i >= 0; i--)
		{
			bits[i].ToString(strBuffer);
			if (i > 0)
				strBuffer.Append(", ");
		}
		strBuffer.Append(" }");
	}
}

class IntInit : TypedInit
{
	public int64 mValue;

	public this(RecTy type, int64 value) : base(type)
	{
		mValue = value;
	}

	public override bool IsConcrete => true;

	public override Init ConvertTo(RecTy type)
	{
		switch (type.mKind)
		{
		case .Int:
			return this;
		case .Bit:
			return ((mValue == 0) || (mValue == 1)) ? Records.GetBit(mValue != 0) : null;
		case .Bits:
			let size = ((BitsRecTy)type).mSize;
			// For example, 4 bits take the values from -8 to 15.
			if ((size < 64) && (mValue >> size != 0) && ((size == 0) || (mValue >> (size - 1) != -1)))
				return null;
			let bits = scope Init[size];
			for (int i < size)
				bits[i] = Records.GetBit((i < 64) && ((mValue >> i) & 1 != 0));
			return BitsInit.Get(Records, bits);
		default:
			return null;
		}
	}

	public override Init ConvertBitRange(Span<uint32> bits)
	{
		let result = scope Init[bits.Length];
		for (int i < bits.Length)
		{
			if (bits[i] >= 64)
				return null;
			result[i] = GetBit(bits[i]);
		}
		return BitsInit.Get(Records, result);
	}

	public override Init GetBit(int bit) => Records.GetBit((mValue >> (bit & 63)) & 1 != 0);
	public override void ToString(String strBuffer) => mValue.ToString(strBuffer);
}

/// The name of an anonymous record, which becomes "anonymous_n" in the end.
class AnonymousNameInit : TypedInit
{
	public int mValue;

	public this(RecordKeeper records, int value) : base(records.mStringTy)
	{
		mValue = value;
	}

	public StringInit NameInit => Records.GetString(ToString(.. scope String()));

	public override Init Resolve(Resolver resolver)
	{
		let result = resolver.Resolve(this) ?? this;
		if (resolver.mIsFinal)
		{
			if (let anonymous = result as AnonymousNameInit)
				return anonymous.NameInit;
		}
		return result;
	}

	public override Init GetBit(int bit) => Runtime.FatalError("Illegal bit reference off string");
	public override void ToString(String strBuffer) => strBuffer.AppendF("anonymous_{}", mValue);
}

class StringInit : TypedInit
{
	public StringView mValue;
	/// Whether the string is written as [{code}].
	public bool mIsCode;

	public this(RecTy type, StringView value, bool isCode) : base(type)
	{
		mValue = value;
		mIsCode = isCode;
	}

	public override bool IsConcrete => true;
	public override Init ConvertTo(RecTy type) => (type.mKind == .String) ? this : null;
	public override Init GetBit(int bit) => Runtime.FatalError("Illegal bit reference off string");
	public override void AppendUnquoted(String strBuffer) => strBuffer.Append(mValue);
	public override void ToString(String strBuffer)
	{
		if (mIsCode)
			strBuffer.Append("[{", mValue, "}]");
		else
			strBuffer.Append("\"", mValue, "\"");
	}
}

class ListInit : TypedInit
{
	this(ListRecTy type) : base(type)
	{
	}

	public Span<Init> Elements => Operands<Init>(2, mKey.Length - 2);
	public int Count => mKey.Length - 2;
	public RecTy ElementTy => ((ListRecTy)mType).mElement;

	public static ListInit Get(Span<Init> elements, RecTy elementTy)
	{
		let records = elementTy.mRecords;
		let key = scope int[elements.Length + 2];
		key[0] = Key(.List);
		key[1] = Id(elementTy);
		CopyIds(key, 2, elements);
		if (let found = records.mPool.Find(key))
			return (.)found;
		let init = new:(records.mAlloc) ListInit(elementTy.ListTy);
		records.mPool.Add(records.mAlloc, init, key);
		return init;
	}

	public override bool IsComplete
	{
		get
		{
			for (let element in Elements)
			{
				if (!element.IsComplete)
					return false;
			}
			return true;
		}
	}

	public override bool IsConcrete
	{
		get
		{
			for (let element in Elements)
			{
				if (!element.IsConcrete)
					return false;
			}
			return true;
		}
	}

	public override Init ConvertTo(RecTy type)
	{
		if (mType == type)
			return this;
		if (type.mKind != .List)
			return null;
		let elementTy = ((ListRecTy)type).mElement;
		let elements = Elements;
		let result = scope Init[elements.Length];
		bool changed = false;
		for (int i < elements.Length)
		{
			result[i] = elements[i].ConvertTo(elementTy);
			if (result[i] == null)
				return null;
			changed |= result[i] != elements[i];
		}
		return changed ? Get(result, elementTy) : this;
	}

	public override Init Resolve(Resolver resolver)
	{
		let elements = Elements;
		let result = scope Init[elements.Length];
		bool changed = false;
		for (int i < elements.Length)
		{
			result[i] = elements[i].Resolve(resolver);
			changed |= result[i] != elements[i];
		}
		return changed ? Get(result, ElementTy) : this;
	}

	public override Init GetBit(int bit) => Runtime.FatalError("Illegal bit reference off list");

	public override void ToString(String strBuffer)
	{
		strBuffer.Append('[');
		for (let element in Elements)
		{
			if (@element.Index > 0)
				strBuffer.Append(", ");
			element.ToString(strBuffer);
		}
		strBuffer.Append(']');
	}
}

/// A reference to a field, a template argument or a loop variable.
class VarInit : TypedInit
{
	public Init mVarName;

	this(Init name, RecTy type) : base(type)
	{
		mVarName = name;
	}

	public StringView Name => ((StringInit)mVarName).mValue;

	public static VarInit Get(Init name, RecTy type)
	{
		let records = type.mRecords;
		int[3] key = .(Key(.Var), Id(name), Id(type));
		if (let found = records.mPool.Find(.(&key, 3)))
			return (.)found;
		let init = new:(records.mAlloc) VarInit(name, type);
		records.mPool.Add(records.mAlloc, init, .(&key, 3));
		return init;
	}

	public override Init Resolve(Resolver resolver) => resolver.Resolve(mVarName) ?? this;
	public override Init GetBit(int bit) => BitOrReference(bit);
	public override void ToString(String strBuffer) => strBuffer.Append(Name);
}

/// A bit of an expression.
class VarBitInit : TypedInit
{
	public TypedInit mVar;
	public int mBit;

	this(TypedInit variable, int bit) : base(variable.Records.mBitTy)
	{
		mVar = variable;
		mBit = bit;
	}

	public static VarBitInit Get(TypedInit variable, int bit)
	{
		let records = variable.Records;
		int[3] key = .(Key(.VarBit), Id(variable), bit);
		if (let found = records.mPool.Find(.(&key, 3)))
			return (.)found;
		let init = new:(records.mAlloc) VarBitInit(variable, bit);
		records.mPool.Add(records.mAlloc, init, .(&key, 3));
		return init;
	}

	public override Init Resolve(Resolver resolver)
	{
		let variable = mVar.Resolve(resolver);
		return (variable != mVar) ? variable.GetBit(mBit) : this;
	}

	public override Init GetBit(int bit) => this;

	public override void ToString(String strBuffer)
	{
		mVar.ToString(strBuffer);
		strBuffer.AppendF("{{{}}}", mBit);
	}
}

/// A reference to a record.
class DefInit : TypedInit
{
	public Record mDef;

	public this(Record def) : base(def.GetRecordTy())
	{
		mDef = def;
	}

	public override bool IsConcrete => true;
	public override Init ConvertTo(RecTy type) => ((type.mKind == .Record) && mType.IsConvertibleTo(type)) ? this : null;

	public override RecTy GetFieldType(StringInit name)
	{
		let field = mDef.GetValue(name);
		return (field != null) ? field.mType : null;
	}

	public override Init GetBit(int bit) => Runtime.FatalError("Illegal bit reference off def");
	public override void ToString(String strBuffer) => strBuffer.Append(mDef.Name);
}

/// 'Class<args>' as a value, which stands for a new anonymous record.
class VarDefInit : TypedInit
{
	SMLoc mLoc;
	Record mClass;
	DefInit mDef;

	this(SMLoc loc, Record cls) : base(cls.mRecords.GetRecordTy(cls))
	{
		mLoc = loc;
		mClass = cls;
	}

	public Span<ArgumentInit> Args => Operands<ArgumentInit>(2, mKey.Length - 2);

	public static VarDefInit Get(SMLoc loc, Record cls, Span<ArgumentInit> args)
	{
		let records = cls.mRecords;
		let key = scope int[args.Length + 2];
		key[0] = Key(.VarDef);
		key[1] = Id(cls);
		CopyIds(key, 2, args);
		if (let found = records.mPool.Find(key))
			return (.)found;
		let init = new:(records.mAlloc) VarDefInit(loc, cls);
		records.mPool.Add(records.mAlloc, init, key);
		return init;
	}

	DefInit Instantiate()
	{
		if (mDef != null)
			return mDef;
		let records = Records;
		let rec = records.NewRecord(records.NewAnonymousName(), .(&mLoc, 1), .AnonymousDef);
		rec.mValues.AddRange(mClass.mValues);
		rec.mAssertions.AddRange(mClass.mAssertions);
		rec.mDumps.AddRange(mClass.mDumps);
		let templateArgs = mClass.mTemplateArgs;
		let resolver = scope MapResolver(rec);
		for (let arg in templateArgs)
		{
			resolver.Set(arg, rec.GetValue(arg).mValue);
			rec.RemoveValue(arg);
		}
		for (let arg in Args)
			resolver.Set((arg.mName != null) ? arg.mName : templateArgs[arg.mIndex], arg.mValue);
		rec.ResolveReferences(resolver);
		let classLoc = mClass.mLocs.Back;
		rec.AddSuperClass(mClass, .(classLoc, classLoc));
		rec.ResolveReferences();
		records.AddDef(rec);
		rec.CheckAssertions();
		rec.EmitDumps();
		return mDef = rec.GetDefInit();
	}

	public Init Fold()
	{
		if (mDef != null)
			return mDef;
		let tracker = scope TrackUnresolvedResolver();
		for (let arg in Args)
			arg.Resolve(tracker);
		return tracker.mFoundUnresolved ? this : Instantiate();
	}

	public override Init Resolve(Resolver resolver)
	{
		let tracker = scope TrackUnresolvedResolver(resolver);
		let args = Args;
		let result = scope ArgumentInit[args.Length];
		bool changed = false;
		for (int i < args.Length)
		{
			result[i] = (.)args[i].Resolve(tracker);
			changed |= result[i] != args[i];
		}
		if (!changed)
			return this;
		let init = Get(mLoc, mClass, result);
		return tracker.mFoundUnresolved ? init : init.Instantiate();
	}

	public override Init GetBit(int bit) => Runtime.FatalError("Illegal bit reference off anonymous def");

	public override void ToString(String strBuffer)
	{
		mClass.mName.AppendUnquoted(strBuffer);
		strBuffer.Append('<');
		for (let arg in Args)
		{
			if (@arg.Index > 0)
				strBuffer.Append(", ");
			arg.ToString(strBuffer);
		}
		strBuffer.Append('>');
	}
}

/// 'record.field'
class FieldInit : TypedInit
{
	public Init mRecord;
	public StringInit mFieldName;

	this(Init rec, StringInit fieldName, RecTy type) : base(type)
	{
		mRecord = rec;
		mFieldName = fieldName;
	}

	public static FieldInit Get(Init rec, StringInit fieldName)
	{
		let records = rec.Records;
		int[3] key = .(Key(.Field), Id(rec), Id(fieldName));
		if (let found = records.mPool.Find(.(&key, 3)))
			return (.)found;
		let init = new:(records.mAlloc) FieldInit(rec, fieldName, rec.GetFieldType(fieldName));
		records.mPool.Add(records.mAlloc, init, .(&key, 3));
		return init;
	}

	public Init Fold(Record current)
	{
		if (let def = mRecord as DefInit)
		{
			if (def.mDef == current)
				Records.mDiag.Fatal(current, scope $"Attempting to access field '{mFieldName.mValue}' of '{mRecord}' is a forbidden self-reference");
			let value = def.mDef.GetValue(mFieldName).mValue;
			if (value.IsConcrete)
				return value;
		}
		return this;
	}

	public override bool IsConcrete => (mRecord is DefInit) && ((DefInit)mRecord).mDef.GetValue(mFieldName).mValue.IsConcrete;

	public override Init Resolve(Resolver resolver)
	{
		let rec = mRecord.Resolve(resolver);
		return (rec != mRecord) ? Get(rec, mFieldName).Fold(resolver.mRecord) : this;
	}

	public override Init GetBit(int bit) => BitOrReference(bit);

	public override void ToString(String strBuffer)
	{
		mRecord.ToString(strBuffer);
		strBuffer.Append(".", mFieldName.mValue);
	}
}

/// '(op a:$x, b:$y)'
class DagInit : TypedInit
{
	public Init Operator => Operands<Init>(1, 1)[0];
	/// The name of the operator, or null.
	public StringInit OperatorName => Operands<StringInit>(2, 1)[0];
	public int Count => (mKey.Length - 3) / 2;
	public Span<Init> Args => Operands<Init>(3, Count);
	/// The names of the arguments, null for those without.
	public Span<StringInit> ArgNames => Operands<StringInit>(3 + Count, Count);

	this(RecTy type) : base(type)
	{
	}

	public static DagInit Get(Init op, StringInit opName, Span<Init> args, Span<StringInit> argNames)
	{
		let records = op.Records;
		let key = scope int[args.Length * 2 + 3];
		key[0] = Key(.Dag);
		key[1] = Id(op);
		key[2] = Id(opName);
		CopyIds(key, 3, args);
		CopyIds(key, 3 + args.Length, argNames);
		if (let found = records.mPool.Find(key))
			return (.)found;
		let init = new:(records.mAlloc) DagInit(records.mDagTy);
		records.mPool.Add(records.mAlloc, init, key);
		return init;
	}

	/// The record that is the operator.
	public Record GetOperatorDef(Span<SMLoc> loc)
	{
		if (let def = Operator as DefInit)
			return def.mDef;
		Records.mDiag.Fatal(loc, "Expected record as operator");
	}

	/// The index of the argument with a name, or -1.
	public int IndexOf(StringView name)
	{
		for (let argName in ArgNames)
		{
			if ((argName != null) && (argName.mValue == name))
				return @argName.Index;
		}
		return -1;
	}

	public override bool IsConcrete
	{
		get
		{
			if (!Operator.IsConcrete)
				return false;
			for (let arg in Args)
			{
				if (!arg.IsConcrete)
					return false;
			}
			return true;
		}
	}

	public override Init Resolve(Resolver resolver)
	{
		let args = Args;
		let result = scope Init[args.Length];
		bool changed = false;
		for (int i < args.Length)
		{
			result[i] = args[i].Resolve(resolver);
			changed |= result[i] != args[i];
		}
		let op = Operator.Resolve(resolver);
		return (changed || (op != Operator)) ? Get(op, OperatorName, result, ArgNames) : this;
	}

	public override Init GetBit(int bit) => Runtime.FatalError("Illegal bit reference off dag");

	public override void ToString(String strBuffer)
	{
		strBuffer.Append('(');
		Operator.ToString(strBuffer);
		if (OperatorName != null)
			strBuffer.Append(":$", OperatorName.mValue);
		let args = Args;
		let names = ArgNames;
		for (int i < args.Length)
		{
			strBuffer.Append((i == 0) ? " " : ", ");
			args[i].ToString(strBuffer);
			if (names[i] != null)
				strBuffer.Append(":$", names[i].mValue);
		}
		strBuffer.Append(')');
	}
}
