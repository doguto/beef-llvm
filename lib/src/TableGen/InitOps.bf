// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the operators in llvm/lib/TableGen/Record.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.TableGen;

enum UnaryOp
{
	ToLower, ToUpper, Cast, Not, Head, Tail, Size, Empty, GetDagOp, GetDagOpName, Log2, Repr, ListFlatten, Initialized
}

enum BinaryOp
{
	Add, Sub, Mul, Div, And, Or, Xor, Shl, Sra, Srl,
	ListConcat, ListSplat, ListRemove, ListElem, ListSlice, RangeC, StrConcat, Interleave, Concat, Match,
	Eq, Ne, Le, Lt, Ge, Gt,
	GetDagArg, GetDagName, SetDagOp, SetDagOpName
}

enum TernaryOp
{
	Subst, ForEach, Filter, If, Dag, Range, Substr, Find, SetDagArg, SetDagName
}

class UnOpInit : TypedInit
{
	public UnaryOp mOp;
	public Init mOperand;

	this(UnaryOp op, Init operand, RecTy type) : base(type)
	{
		mOp = op;
		mOperand = operand;
	}

	public static UnOpInit Get(UnaryOp op, Init operand, RecTy type)
	{
		let records = type.mRecords;
		int[3] key = .(Key(.UnOp, (.)op), Id(operand), Id(type));
		if (let found = records.mPool.Find(.(&key, 3)))
			return (.)found;
		let init = new:(records.mAlloc) UnOpInit(op, operand, type);
		records.mPool.Add(records.mAlloc, init, .(&key, 3));
		return init;
	}

	Init FoldCast(Record current, bool isFinal)
	{
		let records = Records;
		if (mType.mKind == .String)
		{
			if (mOperand is StringInit)
				return mOperand;
			if (let def = mOperand as DefInit)
				return records.GetString(def.mDef.Name);
			if (let value = mOperand.ToIntInit())
				return records.GetString(value.ToString(.. scope .()));
		}
		else if ((mType.mKind == .Record) && (mOperand is StringInit))
		{
			let name = (StringInit)mOperand;
			var def = records.GetDef(name.mValue);
			if ((def == null) && (current != null) && current.IsNamed(name))
			{
				// References to the record itself wait for the end, when its type is known.
				if (!isFinal)
					return this;
				def = current;
			}
			if (def == null)
			{
				if (isFinal)
					records.mDiag.Fatal(current, scope $"Undefined reference to record: '{name.mValue}'\n");
				return this;
			}
			let result = def.GetDefInit();
			if (!result.mType.IsA(mType))
				records.mDiag.Fatal(current, scope $"Expected type '{mType}', got '{result.mType}' in: {this}\n");
			return result;
		}
		return mOperand.ConvertTo(mType) ?? this;
	}

	public Init Fold(Record current, bool isFinal = false)
	{
		let records = Records;
		let list = mOperand as ListInit;
		let dag = mOperand as DagInit;
		let text = mOperand as StringInit;
		switch (mOp)
		{
		case .Repr:
			if (mOperand.IsConcrete)
			{
				let str = scope String();
				if (let def = mOperand as DefInit)
					def.mDef.ToString(str);
				else
					mOperand.ToString(str);
				return records.GetString(str);
			}
		case .ToLower:
			if (text != null)
				return records.GetString(scope String(text.mValue)..ToLower());
		case .ToUpper:
			if (text != null)
				return records.GetString(scope String(text.mValue)..ToUpper());
		case .Cast:
			return FoldCast(current, isFinal);
		case .Initialized:
			if (mOperand is UnsetInit)
				return records.GetInt(0);
			if (mOperand.IsConcrete)
				return records.GetInt(1);
		case .Not:
			if (let value = mOperand.ToIntInit())
				return records.GetInt((value.mValue != 0) ? 0 : 1);
		case .Head:
			if (list != null)
			{
				if (list.Count == 0)
					records.mDiag.Fatal(current, "Empty list in head");
				return list.Elements[0];
			}
		case .Tail:
			if (list != null)
			{
				if (list.Count == 0)
					records.mDiag.Fatal(current, "Empty list in tail");
				return ListInit.Get(list.Elements.Slice(1), list.ElementTy);
			}
		case .Size, .Empty:
			int size;
			if (list != null)
				size = list.Count;
			else if (dag != null)
				size = dag.Count;
			else if (text != null)
				size = text.mValue.Length;
			else
				break;
			return records.GetInt((mOp == .Size) ? size : (size == 0) ? 1 : 0);
		case .GetDagOp:
			if (dag != null)
			{
				let op = dag.Operator as TypedInit;
				if ((op == null) || !op.mType.IsA(mType))
				{
					let actual = (op != null) ? op.mType.ToString(.. scope:: .()) : "?";
					records.mDiag.Fatal(current, scope $"Expected type '{mType}', got '{actual}' in: {this}\n");
				}
				return op;
			}
		case .GetDagOpName:
			if (dag != null)
				return dag.OperatorName ?? (Init)records.mUnset;
		case .Log2:
			if (let value = mOperand.ToIntInit())
			{
				if (value.mValue <= 0)
					records.mDiag.Fatal(current, "Illegal operation: logtwo is undefined on arguments less than or equal to 0");
				int64 log = 0;
				while (value.mValue >> log > 1)
					log++;
				return records.GetInt(log);
			}
		case .ListFlatten:
			if (list != null)
			{
				let inner = list.ElementTy as ListRecTy;
				if (inner == null)
					return mOperand;
				let elements = scope List<Init>();
				for (let element in list.Elements)
				{
					let sub = element as ListInit;
					if (sub == null)
						return this;
					elements.AddRange(sub.Elements);
				}
				return ListInit.Get(elements, inner.mElement);
			}
		}
		return this;
	}

	public override Init Resolve(Resolver resolver)
	{
		let operand = mOperand.Resolve(resolver);
		if ((operand != mOperand) || (resolver.mIsFinal && (mOp == .Cast)))
			return Get(mOp, operand, mType).Fold(resolver.mRecord, resolver.mIsFinal);
		return this;
	}

	public override Init GetBit(int bit) => BitOrReference(bit);

	public override void ToString(String strBuffer)
	{
		switch (mOp)
		{
		case .Cast: strBuffer.Append("!cast<", mType.ToString(.. scope .()), ">");
		case .Not: strBuffer.Append("!not");
		case .Head: strBuffer.Append("!head");
		case .Tail: strBuffer.Append("!tail");
		case .Size: strBuffer.Append("!size");
		case .Empty: strBuffer.Append("!empty");
		case .GetDagOp: strBuffer.Append("!getdagop");
		case .GetDagOpName: strBuffer.Append("!getdagopname");
		case .Log2: strBuffer.Append("!logtwo");
		case .ListFlatten: strBuffer.Append("!listflatten");
		case .Repr: strBuffer.Append("!repr");
		case .ToLower: strBuffer.Append("!tolower");
		case .ToUpper: strBuffer.Append("!toupper");
		case .Initialized: strBuffer.Append("!initialized");
		}
		strBuffer.Append('(');
		mOperand.ToString(strBuffer);
		strBuffer.Append(')');
	}
}

class BinOpInit : TypedInit
{
	public BinaryOp mOp;
	public Init mLHS;
	public Init mRHS;

	this(BinaryOp op, Init lhs, Init rhs, RecTy type) : base(type)
	{
		mOp = op;
		mLHS = lhs;
		mRHS = rhs;
	}

	public static BinOpInit Get(BinaryOp op, Init lhs, Init rhs, RecTy type)
	{
		let records = type.mRecords;
		int[4] key = .(Key(.BinOp, (.)op), Id(lhs), Id(rhs), Id(type));
		if (let found = records.mPool.Find(.(&key, 4)))
			return (.)found;
		let init = new:(records.mAlloc) BinOpInit(op, lhs, rhs, type);
		records.mPool.Add(records.mAlloc, init, .(&key, 4));
		return init;
	}

	public static Init GetStrConcat(Init a, Init b)
	{
		if ((a is StringInit) && (b is StringInit))
			return ConcatStrings((.)a, (.)b);
		return Get(.StrConcat, a, b, a.Records.mStringTy);
	}

	public static TypedInit GetListConcat(TypedInit a, Init b)
	{
		if ((a is ListInit) && (b is ListInit))
			return ConcatLists((.)a, (.)b);
		return Get(.ListConcat, a, b, a.mType);
	}

	static StringInit ConcatStrings(StringInit a, StringInit b)
		=> a.Records.GetString(scope String(a.mValue.Length + b.mValue.Length)..Append(a.mValue, b.mValue), a.mIsCode || b.mIsCode);

	static ListInit ConcatLists(ListInit a, ListInit b)
	{
		let elements = scope List<Init>();
		elements.AddRange(a.Elements);
		elements.AddRange(b.Elements);
		return ListInit.Get(elements, a.ElementTy);
	}

	/// Joins the elements of a list of strings or integers, or returns null if one is not resolved.
	static StringInit Interleave(ListInit list, StringInit separator)
	{
		let result = scope String();
		bool isCode = false;
		let strings = list.ElementTy.mKind == .String;
		for (let element in list.Elements)
		{
			if (@element.Index > 0)
				result.Append(separator.mValue);
			if (strings)
			{
				let text = element as StringInit;
				if (text == null)
					return null;
				result.Append(text.mValue);
				// As in LLVM, the format of the first element does not count.
				isCode |= text.mIsCode && (@element.Index > 0);
			}
			else
			{
				let value = element.ToIntInit();
				if (value == null)
					return null;
				value.ToString(result);
			}
		}
		return list.Records.GetString(result, isCode);
	}

	/// Compares two values. Null if one of them is not resolved.
	static bool? Compare(BinaryOp op, Init lhs, Init rhs)
	{
		int order;
		let leftInt = lhs.ToIntInit();
		let rightInt = rhs.ToIntInit();
		if ((leftInt != null) && (rightInt != null))
			order = leftInt.mValue <=> rightInt.mValue;
		else if ((lhs is StringInit) && (rhs is StringInit))
			order = Record.CompareNames(((StringInit)lhs).mValue, ((StringInit)rhs).mValue);
		else if (((op == .Eq) || (op == .Ne)) && (lhs is DefInit) && (rhs is DefInit))
			order = (lhs == rhs) ? 0 : 1;
		else
			return null;
		switch (op)
		{
		case .Eq: return order == 0;
		case .Ne: return order != 0;
		case .Le: return order <= 0;
		case .Lt: return order < 0;
		case .Ge: return order >= 0;
		case .Gt: return order > 0;
		default: Runtime.FatalError();
		}
	}

	/// The index of an argument given by position or name. Anything else is a fatal error.
	public static int FindDagArg(DagInit dag, Init key, StringView op, Record current)
	{
		let diag = dag.Records.mDiag;
		if (let index = key as IntInit)
		{
			if (index.mValue < 0)
				diag.Fatal(current, scope $"{op} index {index.mValue} is negative");
			if (index.mValue >= dag.Count)
				diag.Fatal(current, scope $"{op} index {index.mValue} is out of range (dag has {dag.Count} arguments)");
			return index.mValue;
		}
		let name = (StringInit)key;
		let result = dag.IndexOf(name.mValue);
		if (result < 0)
			diag.Fatal(current, scope $"{op} key '{name.mValue}' is not found");
		return result;
	}

	Init FoldArithmetic(Record current)
	{
		let left = mLHS.ToIntInit();
		let right = mRHS.ToIntInit();
		if ((left == null) || (right == null))
			return this;
		let a = left.mValue;
		let b = right.mValue;
		let diag = Records.mDiag;
		if (((mOp == .Shl) || (mOp == .Sra) || (mOp == .Srl)) && ((b < 0) || (b >= 64)))
			diag.Fatal(current, "Illegal operation: out of bounds shift");
		int64 result;
		switch (mOp)
		{
		case .Add: result = a &+ b;
		case .Sub: result = a &- b;
		case .Mul: result = a &* b;
		case .Div:
			if (b == 0)
				diag.Fatal(current, "Illegal operation: division by zero");
			if ((a == int64.MinValue) && (b == -1))
				diag.Fatal(current, "Illegal operation: INT64_MIN / -1");
			result = a / b;
		case .And: result = a & b;
		case .Or: result = a | b;
		case .Xor: result = a ^ b;
		case .Shl: result = (.)((uint64)a << b);
		case .Sra: result = a >> b;
		case .Srl: result = (.)((uint64)a >> b);
		default: Runtime.FatalError();
		}
		return Records.GetInt(result);
	}

	Init FoldList(ListInit left)
	{
		let records = Records;
		let rightList = mRHS as ListInit;
		let rightInt = mRHS as IntInit;
		let result = scope List<Init>();
		switch (mOp)
		{
		case .ListConcat:
			if ((left != null) && (rightList != null))
				return ConcatLists(left, rightList);
		case .ListSplat:
			if ((mLHS is TypedInit) && (rightInt != null))
			{
				if (rightInt.mValue < 0)
					records.mDiag.Fatal(scope $"!listsplat count {rightInt.mValue} is negative");
				for (int64 i < rightInt.mValue)
					result.Add(mLHS);
				return ListInit.Get(result, ((TypedInit)mLHS).mType);
			}
		case .ListRemove:
			if ((left != null) && (rightList != null))
			{
				for (let element in left.Elements)
				{
					bool found = false;
					for (let removed in rightList.Elements)
					{
						if (Compare(.Eq, element, removed) == true)
						{
							found = true;
							break;
						}
					}
					if (!found)
						result.Add(element);
				}
				return ListInit.Get(result, left.ElementTy);
			}
		case .ListElem:
			if ((left != null) && (rightInt != null) && (rightInt.mValue >= 0) && (rightInt.mValue < left.Count))
				return left.Elements[rightInt.mValue];
		case .ListSlice:
			if ((left != null) && (rightList != null))
			{
				for (let element in rightList.Elements)
				{
					let index = element as IntInit;
					if ((index == null) || (index.mValue < 0) || (index.mValue >= left.Count))
						return this;
					result.Add(left.Elements[index.mValue]);
				}
				return ListInit.Get(result, left.ElementTy);
			}
		default:
			Runtime.FatalError();
		}
		return this;
	}

	Init FoldDag(Record current)
	{
		let dag = mLHS as DagInit;
		if (dag == null)
			return this;
		let records = Records;
		switch (mOp)
		{
		case .Concat:
			let right = mRHS as DagInit;
			if (right == null)
				return this;
			let leftOp = dag.Operator as DefInit;
			let rightOp = right.Operator as DefInit;
			if (((leftOp == null) && !(dag.Operator is UnsetInit)) || ((rightOp == null) && !(right.Operator is UnsetInit)))
				return this;
			if ((leftOp != null) && (rightOp != null) && (leftOp != rightOp))
				records.mDiag.Fatal(scope $"Concatenated Dag operators do not match: '{dag}' vs. '{right}'");
			let args = scope List<Init>();
			let names = scope List<StringInit>();
			args.AddRange(dag.Args);
			args.AddRange(right.Args);
			names.AddRange(dag.ArgNames);
			names.AddRange(right.ArgNames);
			Init op = leftOp ?? rightOp;
			return DagInit.Get(op ?? records.mUnset, dag.OperatorName ?? right.OperatorName, args, names);
		case .GetDagArg:
			if (!(mRHS is IntInit) && !(mRHS is StringInit))
				return this;
			let arg = dag.Args[FindDagArg(dag, mRHS, "!getdagarg", current)];
			let typed = arg as TypedInit;
			return ((typed != null) && !typed.mType.IsConvertibleTo(mType)) ? records.mUnset : arg;
		case .GetDagName:
			let index = mRHS as IntInit;
			if (index == null)
				return this;
			if ((index.mValue < 0) || (index.mValue >= dag.Count))
				records.mDiag.Fatal(current, scope $"!getdagname index is out of range 0...{dag.Count - 1}: {index.mValue}");
			return dag.ArgNames[index.mValue] ?? (Init)records.mUnset;
		case .SetDagOp:
			return (mRHS is DefInit) ? DagInit.Get(mRHS, null, dag.Args, dag.ArgNames) : (Init)this;
		case .SetDagOpName:
			return (mRHS is StringInit) ? DagInit.Get(dag.Operator, (.)mRHS, dag.Args, dag.ArgNames) : (Init)this;
		default:
			Runtime.FatalError();
		}
	}

	public Init Fold(Record current)
	{
		let records = Records;
		switch (mOp)
		{
		case .Add, .Sub, .Mul, .Div, .And, .Or, .Xor, .Shl, .Sra, .Srl:
			return FoldArithmetic(current);
		case .ListConcat, .ListSplat, .ListRemove, .ListElem, .ListSlice:
			return FoldList(mLHS as ListInit);
		case .Concat, .GetDagArg, .GetDagName, .SetDagOp, .SetDagOpName:
			return FoldDag(current);
		case .Eq, .Ne, .Le, .Lt, .Ge, .Gt:
			if (let result = Compare(mOp, mLHS, mRHS))
				return records.GetBit(result);
		case .StrConcat:
			if ((mLHS is StringInit) && (mRHS is StringInit))
				return ConcatStrings((.)mLHS, (.)mRHS);
		case .Match:
			if ((mLHS is StringInit) && (mRHS is StringInit))
				return records.GetBit(records.GetRegex(((StringInit)mRHS).mValue).Match(((StringInit)mLHS).mValue));
		case .Interleave:
			if ((mLHS is ListInit) && (mRHS is StringInit))
				return Interleave((.)mLHS, (.)mRHS) ?? (Init)this;
		case .RangeC:
			let start = mLHS as IntInit;
			let end = mRHS as IntInit;
			if ((start == null) || (end == null))
				break;
			let values = scope List<Init>();
			let step = (start.mValue <= end.mValue) ? 1 : -1;
			for (int64 i = start.mValue; true; i += step)
			{
				values.Add(records.GetInt(i));
				if (i == end.mValue)
					break;
			}
			return ListInit.Get(values, records.mIntTy);
		}
		return this;
	}

	public override Init Resolve(Resolver resolver)
	{
		let lhs = mLHS.Resolve(resolver);
		if ((mOp == .And) || (mOp == .Or))
		{
			let value = lhs.ToIntInit();
			if ((value != null) && (value.mValue == ((mOp == .And) ? 0 : -1)))
				return value;
		}
		let rhs = mRHS.Resolve(resolver);
		return ((lhs != mLHS) || (rhs != mRHS)) ? Get(mOp, lhs, rhs, mType).Fold(resolver.mRecord) : this;
	}

	public override Init GetBit(int bit) => BitOrReference(bit);

	public override void ToString(String strBuffer)
	{
		switch (mOp)
		{
		case .ListElem, .ListSlice:
			strBuffer.AppendF("{}[{}]", mLHS, mRHS);
			return;
		case .RangeC:
			strBuffer.AppendF("{}...{}", mLHS, mRHS);
			return;
		case .Concat: strBuffer.Append("!con");
		case .Match: strBuffer.Append("!match");
		case .Add: strBuffer.Append("!add");
		case .Sub: strBuffer.Append("!sub");
		case .Mul: strBuffer.Append("!mul");
		case .Div: strBuffer.Append("!div");
		case .And: strBuffer.Append("!and");
		case .Or: strBuffer.Append("!or");
		case .Xor: strBuffer.Append("!xor");
		case .Shl: strBuffer.Append("!shl");
		case .Sra: strBuffer.Append("!sra");
		case .Srl: strBuffer.Append("!srl");
		case .Eq: strBuffer.Append("!eq");
		case .Ne: strBuffer.Append("!ne");
		case .Le: strBuffer.Append("!le");
		case .Lt: strBuffer.Append("!lt");
		case .Ge: strBuffer.Append("!ge");
		case .Gt: strBuffer.Append("!gt");
		case .ListConcat: strBuffer.Append("!listconcat");
		case .ListSplat: strBuffer.Append("!listsplat");
		case .ListRemove: strBuffer.Append("!listremove");
		case .StrConcat: strBuffer.Append("!strconcat");
		case .Interleave: strBuffer.Append("!interleave");
		case .SetDagOp: strBuffer.Append("!setdagop");
		case .SetDagOpName: strBuffer.Append("!setdagopname");
		case .GetDagArg: strBuffer.Append("!getdagarg<", mType.ToString(.. scope .()), ">");
		case .GetDagName: strBuffer.Append("!getdagname");
		}
		strBuffer.Append('(');
		mLHS.ToString(strBuffer);
		strBuffer.Append(", ");
		mRHS.ToString(strBuffer);
		strBuffer.Append(')');
	}
}

class TernOpInit : TypedInit
{
	public TernaryOp mOp;
	public Init mLHS;
	public Init mMHS;
	public Init mRHS;

	this(TernaryOp op, Init lhs, Init mhs, Init rhs, RecTy type) : base(type)
	{
		mOp = op;
		mLHS = lhs;
		mMHS = mhs;
		mRHS = rhs;
	}

	public static TernOpInit Get(TernaryOp op, Init lhs, Init mhs, Init rhs, RecTy type)
	{
		let records = lhs.Records;
		int[5] key = .(Key(.TernOp, (.)op), Id(lhs), Id(mhs), Id(rhs), Id(type));
		if (let found = records.mPool.Find(.(&key, 5)))
			return (.)found;
		let init = new:(records.mAlloc) TernOpInit(op, lhs, mhs, rhs, type);
		records.mPool.Add(records.mAlloc, init, .(&key, 5));
		return init;
	}

	public override bool IsComplete => mLHS.IsComplete && mMHS.IsComplete && mRHS.IsComplete;

	/// The expression with the variable name replaced by a value.
	static Init Apply(Init name, Init value, Init expr, Record current)
	{
		let resolver = scope MapResolver(current);
		resolver.Set(name, value);
		return expr.Resolve(resolver);
	}

	static DagInit ForEachDag(Init name, DagInit dag, Init expr, Record current)
	{
		let op = Apply(name, dag.Operator, expr, current);
		let args = scope List<Init>();
		for (let arg in dag.Args)
			args.Add((arg is DagInit) ? ForEachDag(name, (.)arg, expr, current) : Apply(name, arg, expr, current));
		return DagInit.Get(op, dag.OperatorName, args, dag.ArgNames);
	}

	Init FoldSubst()
	{
		let records = Records;
		if ((mLHS is DefInit) && (mMHS is DefInit) && (mRHS is DefInit))
			return (mLHS == mRHS) ? mMHS : mRHS;
		if ((mLHS is VarInit) && (mMHS is VarInit) && (mRHS is VarInit))
			return VarInit.Get((((VarInit)mLHS).Name == ((VarInit)mRHS).Name) ? ((VarInit)mMHS).mVarName : ((VarInit)mRHS).mVarName, mType);
		if ((mLHS is StringInit) && (mMHS is StringInit) && (mRHS is StringInit))
		{
			let from = ((StringInit)mLHS).mValue;
			let text = scope String(((StringInit)mRHS).mValue);
			if (from.IsEmpty)
				records.mDiag.Fatal("!subst of an empty string");
			text.Replace(from, ((StringInit)mMHS).mValue);
			return records.GetString(text);
		}
		return this;
	}

	Init FoldDag()
	{
		let children = mMHS as ListInit;
		let names = mRHS as ListInit;
		if (((children == null) && !(mMHS is UnsetInit)) || ((names == null) && !(mRHS is UnsetInit)))
			return this;
		if (((children == null) && (names == null)) || ((children != null) && (names != null) && (children.Count != names.Count)))
			return this;
		let count = (children != null) ? children.Count : names.Count;
		let args = scope Init[count];
		let argNames = scope StringInit[count];
		for (int i < count)
		{
			args[i] = (children != null) ? children.Elements[i] : Records.mUnset;
			if (names == null)
				continue;
			argNames[i] = names.Elements[i] as StringInit;
			if ((argNames[i] == null) && !(names.Elements[i] is UnsetInit))
				return this;
		}
		return DagInit.Get(mLHS, null, args, argNames);
	}

	public Init Fold(Record current)
	{
		let records = Records;
		let diag = records.mDiag;
		switch (mOp)
		{
		case .Subst:
			return FoldSubst();
		case .Dag:
			return FoldDag();
		case .ForEach:
			if (let dag = mMHS as DagInit)
				return ForEachDag(mLHS, dag, mRHS, current);
			if (let list = mMHS as ListInit)
			{
				let result = scope List<Init>();
				for (let element in list.Elements)
					result.Add(Apply(mLHS, element, mRHS, current));
				return ListInit.Get(result, ((ListRecTy)mType).mElement);
			}
		case .Filter:
			if (let list = mMHS as ListInit)
			{
				let result = scope List<Init>();
				for (let element in list.Elements)
				{
					let include = Apply(mLHS, element, mRHS, current).ToIntInit();
					if (include == null)
						return this;
					if (include.mValue != 0)
						result.Add(element);
				}
				return ListInit.Get(result, ((ListRecTy)mType).mElement);
			}
		case .If:
			if (let condition = mLHS.ToIntInit())
				return (condition.mValue != 0) ? mMHS : mRHS;
		case .Range:
			let start = mLHS as IntInit;
			let end = mMHS as IntInit;
			let step = mRHS as IntInit;
			if ((start == null) || (end == null) || (step == null))
				break;
			if (step.mValue == 0)
				diag.Fatal(current, "Step of !range can't be 0");
			let values = scope List<Init>();
			for (int64 i = start.mValue; (step.mValue > 0) ? (i < end.mValue) : (i > end.mValue); i += step.mValue)
				values.Add(records.GetInt(i));
			return ListInit.Get(values, records.mIntTy);
		case .Substr:
			let text = mLHS as StringInit;
			let start = mMHS as IntInit;
			let length = mRHS as IntInit;
			if ((text == null) || (start == null) || (length == null))
				break;
			let size = text.mValue.Length;
			let locs = (current != null) ? (Span<SMLoc>)current.mLocs : Span<SMLoc>();
			if ((start.mValue < 0) || (start.mValue > size))
				diag.Error(locs, scope $"!substr start position is out of range 0...{size}: {start.mValue}");
			if (length.mValue < 0)
				diag.Error(locs, "!substr length must be nonnegative");
			let from = (int)Math.Min((uint64)start.mValue, (uint64)size);
			let count = (int)Math.Min((uint64)length.mValue, (uint64)(size - from));
			return records.GetString(text.mValue.Substring(from, count), text.mIsCode);
		case .Find:
			let text = mLHS as StringInit;
			let target = mMHS as StringInit;
			let start = mRHS as IntInit;
			if ((text == null) || (target == null) || (start == null))
				break;
			let size = text.mValue.Length;
			if ((start.mValue < 0) || (start.mValue > size))
			{
				diag.Error((current != null) ? (Span<SMLoc>)current.mLocs : .(), scope $"!find start position is out of range 0...{size}: {start.mValue}");
				return records.GetInt(-1);
			}
			if (target.mValue.IsEmpty)
				return records.GetInt(start.mValue);
			let index = text.mValue.Substring(start.mValue).IndexOf(target.mValue);
			return records.GetInt((index < 0) ? -1 : index + start.mValue);
		case .SetDagArg, .SetDagName:
			let dag = mLHS as DagInit;
			if ((dag == null) || (!(mMHS is IntInit) && !(mMHS is StringInit)))
				break;
			let index = BinOpInit.FindDagArg(dag, mMHS, (mOp == .SetDagArg) ? "!setdagarg" : "!setdagname", current);
			let args = scope List<Init>();
			let names = scope List<StringInit>();
			args.AddRange(dag.Args);
			names.AddRange(dag.ArgNames);
			if (mOp == .SetDagArg)
				args[index] = mRHS;
			else
				names[index] = mRHS as StringInit;
			return DagInit.Get(dag.Operator, dag.OperatorName, args, names);
		}
		return this;
	}

	public override Init Resolve(Resolver resolver)
	{
		let lhs = mLHS.Resolve(resolver);
		if ((mOp == .If) && (lhs != mLHS))
		{
			if (let condition = lhs.ToIntInit())
				return ((condition.mValue != 0) ? mMHS : mRHS).Resolve(resolver);
		}
		let mhs = mMHS.Resolve(resolver);
		Init rhs;
		if ((mOp == .ForEach) || (mOp == .Filter))
			rhs = mRHS.Resolve(scope ShadowResolver(resolver, lhs));
		else
			rhs = mRHS.Resolve(resolver);
		return ((lhs != mLHS) || (mhs != mMHS) || (rhs != mRHS)) ? Get(mOp, lhs, mhs, rhs, mType).Fold(resolver.mRecord) : this;
	}

	public override Init GetBit(int bit) => BitOrReference(bit);

	public override void ToString(String strBuffer)
	{
		switch (mOp)
		{
		case .Dag: strBuffer.Append("!dag(");
		case .Filter: strBuffer.Append("!filter(");
		case .ForEach: strBuffer.Append("!foreach(");
		case .If: strBuffer.Append("!if(");
		case .Range: strBuffer.Append("!range(");
		case .Subst: strBuffer.Append("!subst(");
		case .Substr: strBuffer.Append("!substr(");
		case .Find: strBuffer.Append("!find(");
		case .SetDagArg: strBuffer.Append("!setdagarg(");
		case .SetDagName: strBuffer.Append("!setdagname(");
		}
		if ((mOp == .Filter) || (mOp == .ForEach))
			mLHS.AppendUnquoted(strBuffer);
		else
			mLHS.ToString(strBuffer);
		strBuffer.Append(", ");
		mMHS.ToString(strBuffer);
		strBuffer.Append(", ");
		mRHS.ToString(strBuffer);
		strBuffer.Append(')');
	}
}

/// '!cond(condition: value, ...)'
class CondOpInit : TypedInit
{
	this(RecTy type) : base(type)
	{
	}

	int Count => (mKey.Length - 2) / 2;
	Span<Init> Conditions => Operands<Init>(2, Count);
	Span<Init> Values => Operands<Init>(2 + Count, Count);

	public static CondOpInit Get(Span<Init> conditions, Span<Init> values, RecTy type)
	{
		let records = type.mRecords;
		let key = scope int[conditions.Length * 2 + 2];
		key[0] = Key(.CondOp);
		key[1] = Id(type);
		CopyIds(key, 2, conditions);
		CopyIds(key, 2 + conditions.Length, values);
		if (let found = records.mPool.Find(key))
			return (.)found;
		let init = new:(records.mAlloc) CondOpInit(type);
		records.mPool.Add(records.mAlloc, init, key);
		return init;
	}

	public Init Fold(Record current)
	{
		for (int i < Count)
		{
			let condition = Conditions[i].ToIntInit();
			if (condition == null)
				return this;
			if (condition.mValue != 0)
				return Values[i].ConvertTo(mType);
		}
		let name = (current != null) ? current.mName.AppendUnquoted(.. scope .()) : "";
		Records.mDiag.Fatal(current, scope $"{name} does not have any true condition in:{this}");
	}

	public override Init Resolve(Resolver resolver)
	{
		let conditions = scope Init[Count];
		let values = scope Init[Count];
		bool changed = false;
		for (int i < Count)
		{
			conditions[i] = Conditions[i].Resolve(resolver);
			values[i] = Values[i].Resolve(resolver);
			changed |= (conditions[i] != Conditions[i]) || (values[i] != Values[i]);
		}
		return changed ? Get(conditions, values, mType).Fold(resolver.mRecord) : this;
	}

	public override bool IsConcrete
	{
		get
		{
			for (let operand in Operands<Init>(2, mKey.Length - 2))
			{
				if (!operand.IsConcrete)
					return false;
			}
			return true;
		}
	}

	public override bool IsComplete
	{
		get
		{
			for (let operand in Operands<Init>(2, mKey.Length - 2))
			{
				if (!operand.IsComplete)
					return false;
			}
			return true;
		}
	}

	public override Init GetBit(int bit) => BitReference(bit);

	public override void ToString(String strBuffer)
	{
		strBuffer.Append("!cond(");
		for (int i < Count)
		{
			if (i > 0)
				strBuffer.Append(", ");
			Conditions[i].ToString(strBuffer);
			strBuffer.Append(": ");
			Values[i].ToString(strBuffer);
		}
		strBuffer.Append(')');
	}
}

/// '!foldl(start, list, a, b, expr)'
class FoldOpInit : TypedInit
{
	Init mStart;
	Init mList;
	Init mA;
	Init mB;
	Init mExpr;

	this(Init start, Init list, Init a, Init b, Init expr, RecTy type) : base(type)
	{
		mStart = start;
		mList = list;
		mA = a;
		mB = b;
		mExpr = expr;
	}

	public static FoldOpInit Get(Init start, Init list, Init a, Init b, Init expr, RecTy type)
	{
		let records = type.mRecords;
		int[7] key = .(Key(.FoldOp), Id(start), Id(list), Id(a), Id(b), Id(expr), Id(type));
		if (let found = records.mPool.Find(.(&key, 7)))
			return (.)found;
		let init = new:(records.mAlloc) FoldOpInit(start, list, a, b, expr, type);
		records.mPool.Add(records.mAlloc, init, .(&key, 7));
		return init;
	}

	public Init Fold(Record current)
	{
		let list = mList as ListInit;
		if (list == null)
			return this;
		Init result = mStart;
		for (let element in list.Elements)
		{
			let resolver = scope MapResolver(current);
			resolver.Set(mA, result);
			resolver.Set(mB, element);
			result = mExpr.Resolve(resolver);
		}
		return result;
	}

	public override bool IsComplete => false;

	public override Init Resolve(Resolver resolver)
	{
		let start = mStart.Resolve(resolver);
		let list = mList.Resolve(resolver);
		let expr = mExpr.Resolve(scope ShadowResolver(resolver, mA, mB));
		if ((start == mStart) && (list == mList) && (expr == mExpr))
			return this;
		return Get(start, list, mA, mB, expr, mType).Fold(resolver.mRecord);
	}

	public override Init GetBit(int bit) => BitReference(bit);

	public override void ToString(String strBuffer)
	{
		strBuffer.AppendF("!foldl({}, {}, ", mStart, mList);
		mA.AppendUnquoted(strBuffer);
		strBuffer.Append(", ");
		mB.AppendUnquoted(strBuffer);
		strBuffer.Append(", ");
		mExpr.ToString(strBuffer);
		strBuffer.Append(')');
	}
}

/// The operators with a type and one operand: '!isa<type>(value)', '!exists<type>(name)' and '!instances<type>(regex)'.
abstract class TypeOpInit : TypedInit
{
	protected RecTy mCheckType;
	protected Init mOperand;

	protected this(RecTy checkType, Init operand, RecTy type) : base(type)
	{
		mCheckType = checkType;
		mOperand = operand;
	}

	public override bool IsComplete => false;
	public override Init GetBit(int bit) => BitReference(bit);
	protected abstract StringView OpName { get; }

	public override void ToString(String strBuffer)
	{
		strBuffer.AppendF("{}<{}>({})", OpName, mCheckType, mOperand);
	}
}

class IsAOpInit : TypeOpInit
{
	this(RecTy checkType, Init operand) : base(checkType, operand, checkType.mRecords.mIntTy)
	{
	}

	protected override StringView OpName => "!isa";

	public static IsAOpInit Get(RecTy checkType, Init operand)
	{
		let records = checkType.mRecords;
		int[3] key = .(Key(.IsAOp), Id(checkType), Id(operand));
		if (let found = records.mPool.Find(.(&key, 3)))
			return (.)found;
		let init = new:(records.mAlloc) IsAOpInit(checkType, operand);
		records.mPool.Add(records.mAlloc, init, .(&key, 3));
		return init;
	}

	public Init Fold()
	{
		let typed = mOperand as TypedInit;
		if (typed == null)
			return this;
		if (typed.mType.IsConvertibleTo(mCheckType))
			return Records.GetInt(1);
		// An expression of a record type may still turn out to be a record of a derived class.
		if ((mCheckType.mKind == .Record) && !(mOperand is DefInit) && (mCheckType.IsConvertibleTo(typed.mType) || !mOperand.IsConcrete))
			return this;
		return Records.GetInt(0);
	}

	public override Init Resolve(Resolver resolver)
	{
		let operand = mOperand.Resolve(resolver);
		return (operand != mOperand) ? Get(mCheckType, operand).Fold() : this;
	}
}

class ExistsOpInit : TypeOpInit
{
	this(RecTy checkType, Init operand) : base(checkType, operand, checkType.mRecords.mIntTy)
	{
	}

	protected override StringView OpName => "!exists";

	public static ExistsOpInit Get(RecTy checkType, Init operand)
	{
		let records = checkType.mRecords;
		int[3] key = .(Key(.ExistsOp), Id(checkType), Id(operand));
		if (let found = records.mPool.Find(.(&key, 3)))
			return (.)found;
		let init = new:(records.mAlloc) ExistsOpInit(checkType, operand);
		records.mPool.Add(records.mAlloc, init, .(&key, 3));
		return init;
	}

	public Init Fold(Record current, bool isFinal = false)
	{
		let name = mOperand as StringInit;
		if (name == null)
			return this;
		let records = Records;
		if (let def = records.GetDef(name.mValue))
			return records.GetInt(def.GetDefInit().mType.IsA(mCheckType) ? 1 : 0);
		if ((current != null) && current.IsNamed(name))
			return isFinal ? records.GetInt(current.GetRecordTy().IsA(mCheckType) ? 1 : 0) : (Init)this;
		return isFinal ? records.GetInt(0) : (Init)this;
	}

	public override Init Resolve(Resolver resolver)
	{
		let operand = mOperand.Resolve(resolver);
		return ((operand != mOperand) || resolver.mIsFinal) ? Get(mCheckType, operand).Fold(resolver.mRecord, resolver.mIsFinal) : this;
	}
}

class InstancesOpInit : TypeOpInit
{
	this(RecTy checkType, Init operand) : base(checkType, operand, checkType.ListTy)
	{
	}

	protected override StringView OpName => "!instances";

	public static InstancesOpInit Get(RecTy checkType, Init operand)
	{
		let records = checkType.mRecords;
		int[3] key = .(Key(.InstancesOp), Id(checkType), Id(operand));
		if (let found = records.mPool.Find(.(&key, 3)))
			return (.)found;
		let init = new:(records.mAlloc) InstancesOpInit(checkType, operand);
		records.mPool.Add(records.mAlloc, init, .(&key, 3));
		return init;
	}

	public Init Fold(Record current, bool isFinal = false)
	{
		let pattern = mOperand as StringInit;
		if (((current != null) && !isFinal) || (pattern == null))
			return this;
		let records = Records;
		let regex = records.GetRegex(pattern.mValue);
		let result = scope List<Init>();
		for (let def in records.GetAllDerivedDefinitionsIfDefined(mCheckType.ToString(.. scope .())))
		{
			if (regex.Match(def.Name))
				result.Add(def.GetDefInit());
		}
		return ListInit.Get(result, mCheckType);
	}

	public override Init Resolve(Resolver resolver)
	{
		let operand = mOperand.Resolve(resolver);
		return ((operand != mOperand) || resolver.mIsFinal) ? Get(mCheckType, operand).Fold(resolver.mRecord, resolver.mIsFinal) : this;
	}
}
