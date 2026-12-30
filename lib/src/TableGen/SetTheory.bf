// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TableGen/SetTheory.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.TableGen;

/// Records without duplicates, in the order of insertion.
class RecSet
{
	public List<Record> mItems = new .() ~ delete _;
	HashSet<Record> mSet = new .() ~ delete _;

	public Span<Record> Items => mItems;
	public int Count => mItems.Count;
	public bool Contains(Record rec) => mSet.Contains(rec);

	public void Add(Record rec)
	{
		if (mSet.Add(rec))
			mItems.Add(rec);
	}

	public void AddRange(Span<Record> records)
	{
		for (let rec in records)
			Add(rec);
	}
}

/// Evaluates dags that describe sets of records, such as (add R0, (sequence "R%u", 1, 4)).
class SetTheory
{
	/// Adds the result of a set expression to a set.
	public delegate void Operator(SetTheory sets, DagInit expr, RecSet result, Span<SMLoc> loc);
	/// Adds the elements of a definition to a set.
	public delegate void Expander(SetTheory sets, Record def, RecSet result);

	Dictionary<String, Operator> mOperators = new .() ~ DeleteDictionaryAndKeysAndValues!(_);
	Dictionary<String, Expander> mExpanders = new .() ~ DeleteDictionaryAndKeysAndValues!(_);
	/// The elements of the definitions seen so far.
	Dictionary<Record, List<Record>> mExpansions = new .() ~ DeleteDictionaryAndValues!(_);
	Diagnostics mDiag;

	public this(RecordKeeper records)
	{
		mDiag = records.mDiag;
		AddOperator("add", new (sets, expr, result, loc) => sets.Evaluate(expr.Args, result, loc));
		AddOperator("sub", new => Subtract);
		AddOperator("and", new => Intersect);
		AddOperator("shl", new (sets, expr, result, loc) =>
		{
			let set = sets.EvaluateWithInt(expr, let count, loc, .. scope .());
			if (count < 0)
				sets.Fatal(loc, "Positive shift required", expr);
			if ((uint32)count < set.Count)
				result.AddRange(set.Items.Slice((int)count));
		});
		AddOperator("trunc", new (sets, expr, result, loc) =>
		{
			let set = sets.EvaluateWithInt(expr, let count, loc, .. scope .());
			if (count < 0)
				sets.Fatal(loc, "Positive length required", expr);
			result.AddRange(set.Items.Slice(0, ((uint32)count > set.Count) ? set.Count : (int)count));
		});
		AddOperator("rotl", new (sets, expr, result, loc) => sets.Rotate(expr, result, loc, false));
		AddOperator("rotr", new (sets, expr, result, loc) => sets.Rotate(expr, result, loc, true));
		AddOperator("decimate", new (sets, expr, result, loc) =>
		{
			let set = sets.EvaluateWithInt(expr, let stride, loc, .. scope .());
			if (stride <= 0)
				sets.Fatal(loc, "Positive stride required", expr);
			for (int i = 0; i < set.Count; i += (int)stride)
				result.Add(set.mItems[i]);
		});
		AddOperator("interleave", new => Interleave);
		AddOperator("sequence", new => AddSequence);
	}

	/// Takes ownership of the operator, whose name is that of a definition.
	public void AddOperator(StringView name, Operator op) => mOperators.Add(new .(name), op);

	/// Takes ownership of the expander for the definitions derived from a class.
	public void AddExpander(StringView className, Expander expander) => mExpanders.Add(new .(className), expander);

	/// The elements of a definition derived from a class are those of a field. The name of the field has to stay alive.
	public void AddFieldExpander(StringView className, StringView fieldName)
		=> AddExpander(className, new (sets, def, result) => sets.Evaluate(def.GetValueInit(fieldName), result, def.mLocs));

	[NoReturn]
	void Fatal(Span<SMLoc> loc, StringView message, Init expr) => mDiag.Fatal(loc, scope $"{message}: {expr}");

	/// Adds the elements of an expression to a set.
	public void Evaluate(Init expr, RecSet result, Span<SMLoc> loc)
	{
		if (let def = expr as DefInit)
		{
			if (let elements = Expand(def.mDef))
				result.AddRange(elements);
			else
				result.Add(def.mDef);
			return;
		}
		if (let list = expr as ListInit)
		{
			Evaluate(list.Elements, result, loc);
			return;
		}
		let dag = expr as DagInit;
		if (dag == null)
			Fatal(loc, "Invalid set element", expr);
		let op = dag.Operator as DefInit;
		if (op == null)
			Fatal(loc, "Bad set expression", expr);
		if (!mOperators.TryGetValueAlt(op.mDef.Name, let apply))
			Fatal(loc, "Unknown set operator", expr);
		apply(this, dag, result, loc);
	}

	public void Evaluate(Span<Init> exprs, RecSet result, Span<SMLoc> loc)
	{
		for (let expr in exprs)
			Evaluate(expr, result, loc);
	}

	/// The elements of a definition, or null if it is no set.
	public List<Record> Expand(Record def)
	{
		if (mExpansions.TryGetValue(def, let known))
			return known;
		let classes = scope List<Record>();
		def.GetSuperClasses(classes);
		for (let cls in classes)
		{
			if (!(cls.mName is StringInit))
				continue;
			if (!mExpanders.TryGetValueAlt(cls.Name, let expander))
				continue;
			// A set that contains itself sees an empty one.
			let elements = new List<Record>();
			mExpansions.Add(def, elements);
			let result = scope RecSet();
			expander(this, def, result);
			elements.AddRange(result.mItems);
			return elements;
		}
		return null;
	}

	// Operators

	static void Subtract(SetTheory sets, DagInit expr, RecSet result, Span<SMLoc> loc)
	{
		if (expr.Count < 2)
			sets.Fatal(loc, "Set difference needs at least two arguments", expr);
		let from = scope RecSet(), removed = scope RecSet();
		sets.Evaluate(expr.Args[0], from, loc);
		sets.Evaluate(expr.Args.Slice(1), removed, loc);
		for (let rec in from.mItems)
		{
			if (!removed.Contains(rec))
				result.Add(rec);
		}
	}

	static void Intersect(SetTheory sets, DagInit expr, RecSet result, Span<SMLoc> loc)
	{
		if (expr.Count != 2)
			sets.Fatal(loc, "Set intersection requires two arguments", expr);
		let a = scope RecSet(), b = scope RecSet();
		sets.Evaluate(expr.Args[0], a, loc);
		sets.Evaluate(expr.Args[1], b, loc);
		for (let rec in a.mItems)
		{
			if (b.Contains(rec))
				result.Add(rec);
		}
	}

	/// Evaluates the operands of (op Set, Int).
	void EvaluateWithInt(DagInit expr, out int64 number, Span<SMLoc> loc, RecSet set)
	{
		if (expr.Count != 2)
			Fatal(loc, "Operator requires (Op Set, Int) arguments", expr);
		Evaluate(expr.Args[0], set, loc);
		let value = expr.Args[1] as IntInit;
		if (value == null)
			Fatal(loc, "Second argument must be an integer", expr);
		number = value.mValue;
	}

	void Rotate(DagInit expr, RecSet result, Span<SMLoc> loc, bool toRight)
	{
		let set = EvaluateWithInt(expr, var count, loc, .. scope .());
		if (toRight)
			count = -count;
		if (set.Count == 0)
			return;
		// Upstream computes with unsigned numbers.
		let size = (uint64)set.Count;
		let start = (int)((count < 0) ? size - (uint64)(-count) % size : (uint64)count % size);
		let items = set.Items;
		result.AddRange(items.Slice(start));
		result.AddRange(items.Slice(0, start));
	}

	static void Interleave(SetTheory sets, DagInit expr, RecSet result, Span<SMLoc> loc)
	{
		let values = scope List<RecSet>();
		defer { ClearAndDeleteItems!(values); }
		int longest = 0;
		for (let arg in expr.Args)
		{
			let set = new RecSet();
			values.Add(set);
			sets.Evaluate(arg, set, loc);
			longest = Math.Max(longest, set.Count);
		}
		for (int i < longest)
		{
			for (let set in values)
			{
				if (i < set.Count)
					result.Add(set.mItems[i]);
			}
		}
	}

	/// (sequence "Format", From, To, Stride?)
	static void AddSequence(SetTheory sets, DagInit expr, RecSet result, Span<SMLoc> loc)
	{
		let args = expr.Args;
		if (args.Length > 4)
			sets.Fatal(loc, "Bad args to (sequence \"Format\", From, To)", expr);
		int64 step = 1;
		if (args.Length == 4)
		{
			let stride = args[3] as IntInit;
			if (stride == null)
				sets.Fatal(loc, "Stride must be an integer", expr);
			step = stride.mValue;
		}
		let format = args[0] as StringInit;
		if (format == null)
			sets.Fatal(loc, "Format must be a string", expr);
		int64 GetBound(int index, StringView name)
		{
			let value = args[index] as IntInit;
			if (value == null)
				sets.Fatal(loc, scope $"{name} must be an integer", expr);
			if ((value.mValue < 0) || (value.mValue >= (1 << 30)))
				sets.mDiag.Fatal(loc, scope $"{name} out of range");
			return value.mValue;
		}
		var from = GetBound(1, "From");
		let to = GetBound(2, "To");
		if (step == 0)
			sets.Fatal(loc, "Stride must not be zero", expr);
		if (from > to)
			step = -step;
		let records = ((DefInit)expr.Operator).mDef.mRecords;
		for (; (step > 0) ? (from <= to) : (from >= to); from += step)
		{
			let name = scope String();
			if (AppendFormat(name, format.mValue, (.)from) case .Err)
				sets.Fatal(loc, "Unsupported format", expr);
			let rec = records.GetDef(name);
			if (rec == null)
				sets.Fatal(loc, scope $"No def named '{name}'", expr);
			if (let elements = sets.Expand(rec))
				result.AddRange(elements);
			else
				result.Add(rec);
		}
	}

	/// Does what printf does with one unsigned number, for the conversions d, i, u, x and X with a width.
	static Result<void> AppendFormat(String strBuffer, StringView format, uint32 value)
	{
		bool isUsed = false;
		for (int i = 0; i < format.Length; i++)
		{
			if (format[i] != '%')
			{
				strBuffer.Append(format[i]);
				continue;
			}
			if (++i == format.Length)
				return .Err;
			if (format[i] == '%')
			{
				strBuffer.Append('%');
				continue;
			}
			let pad = (format[i] == '0') ? '0' : ' ';
			int width = 0;
			for (; (i < format.Length) && format[i].IsDigit; i++)
				width = width * 10 + (int)(format[i] - '0');
			if ((i == format.Length) || isUsed || (width > 100))
				return .Err;
			isUsed = true;
			let digits = scope String();
			switch (format[i])
			{
			case 'd', 'i', 'u': value.ToString(digits);
			case 'x': value.ToString(digits, "x", null);
			case 'X': value.ToString(digits, "X", null);
			default: return .Err;
			}
			strBuffer.Append(pad, Math.Max(0, width - digits.Length));
			strBuffer.Append(digits);
		}
		return .Ok;
	}
}
