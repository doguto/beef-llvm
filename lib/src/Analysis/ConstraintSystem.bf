// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ConstraintSystem.cpp and llvm/include/llvm/Analysis/ConstraintSystem.h
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// Linear inequalities over some values. In a row r, r[0] is a constant and r[i] the factor of the value with index i; it stands
/// for r[1] * x1 + r[2] * x2 + ... <= r[0].
class ConstraintSystem
{
	struct Entry : this(int64 mFactor, int mId)
	{
	}

	int mNumVariables;
	/// Without the zeros
	List<List<Entry>> mRows = new .() ~ DeleteContainerAndItems!(_);
	public Dictionary<Value, int> mIndices = new .() ~ delete _;

	public int Count => mRows.Count;

	public this()
	{
	}

	public this(Span<Value> values)
	{
		mNumVariables = values.Length;
		for (let value in values)
			mIndices[value] = mIndices.Count + 1;
	}

	// Arithmetic: these return true on overflow.

	public static bool Add(int64 a, int64 b, out int64 result)
	{
		result = a &+ b;
		return ((a ^ result) & (b ^ result)) < 0;
	}

	public static bool Subtract(int64 a, int64 b, out int64 result)
	{
		result = a &- b;
		return ((a ^ b) & (a ^ result)) < 0;
	}

	public static bool Multiply(int64 a, int64 b, out int64 result)
	{
		result = a &* b;
		if ((a == 0) || (b == 0))
			return false;
		if (((a == -1) && (b == int64.MinValue)) || ((b == -1) && (a == int64.MinValue)))
			return true;
		return result / b != a;
	}

	/// The opposite inequality. False if it cannot be represented.
	public static bool Negate(List<int64> row)
	{
		if (Add(row[0], 1, var first))
			return false;
		row[0] = first;
		return NegateOrEqual(row);
	}

	/// The inequality in the other direction, both allowing equality.
	public static bool NegateOrEqual(List<int64> row)
	{
		for (var factor in ref row)
		{
			if (Multiply(factor, -1, var product))
				return false;
			factor = product;
		}
		return true;
	}

	public static bool ToStrictLessThan(List<int64> row)
	{
		if (Subtract(row[0], 1, var first))
			return false;
		row[0] = first;
		return true;
	}

	// Rows

	static bool IsTrivial(List<int64> row)
	{
		for (int i = 1; i < row.Count; i++)
		{
			if (row[i] != 0)
				return false;
		}
		return true;
	}

	/// Returns false if the row says nothing about values.
	public bool AddRow(List<int64> row)
	{
		if (IsTrivial(row))
			return false;
		let entries = new List<Entry>();
		for (int i < row.Count)
		{
			if (row[i] != 0)
				entries.Add(.(row[i], i));
		}
		if (mRows.IsEmpty)
			mNumVariables = row.Count;
		mRows.Add(entries);
		return true;
	}

	/// The row may have more variables than those before.
	public bool AddRowFill(List<int64> row)
	{
		if (IsTrivial(row))
			return false;
		mNumVariables = Math.Max(row.Count, mNumVariables);
		return AddRow(row);
	}

	public void PopRow() { delete mRows.PopBack(); }
	public void PopVariables(int count) => mNumVariables -= count;

	static int64 GetLast(List<Entry> row, int id) => (!row.IsEmpty && (row.Back.mId == id)) ? row.Back.mFactor : 0;

	/// Removes the last variable by adding up all pairs of rows in which it has different signs. False if that becomes too much.
	bool Eliminate()
	{
		let last = mNumVariables - 1;
		let rest = scope List<List<Entry>>();
		defer { ClearAndDeleteItems!(rest); }
		int row = 0;
		while (row < mRows.Count)
		{
			if (GetLast(mRows[row], last) == 0)
			{
				row++;
				continue;
			}
			rest.Add(mRows[row]);
			mRows[row] = mRows.Back;
			mRows.PopBack();
		}
		for (int i < rest.Count)
		{
			for (int j = i + 1; j < rest.Count; j++)
			{
				var upperLast = GetLast(rest[j], last), lowerLast = GetLast(rest[i], last);
				if ((lowerLast < 0) == (upperLast < 0))
					continue;
				var lower = rest[i], upper = rest[j];
				if (upperLast < 0)
				{
					Swap!(lower, upper);
					Swap!(lowerLast, upperLast);
				}
				let sum = scope List<Entry>();
				int a = 0, b = 0;
				// What one row has more than the other is left out, as upstream does.
				while ((a < upper.Count) && (b < lower.Count))
				{
					let id = Math.Min(upper[a].mId, lower[b].mId);
					int64 upperFactor = 0, lowerFactor = 0;
					if (upper[a].mId == id)
						upperFactor = upper[a++].mFactor;
					if (lower[b].mId == id)
						lowerFactor = lower[b++].mFactor;
					if (Multiply(upperFactor, 0 &- lowerLast, let first))
						return false;
					if (Multiply(lowerFactor, upperLast, let second))
						return false;
					if (Add(first, second, let total))
						return false;
					if (total != 0)
						sum.Add(.(total, id));
				}
				if (sum.IsEmpty)
					continue;
				mRows.Add(new List<Entry>(sum.GetEnumerator()));
				if (mRows.Count > 500)
					return false;
			}
		}
		mNumVariables--;
		return true;
	}

	/// False only if the rows contradict each other. Uses up the system.
	bool MayHaveSolution()
	{
		while (!mRows.IsEmpty && (mNumVariables > 1))
		{
			if (!Eliminate())
				return true;
		}
		if (mRows.IsEmpty || (mNumVariables > 1))
			return true;
		for (let row in mRows)
		{
			if (!row.IsEmpty && (row[0].mId == 0) && (row[0].mFactor < 0))
				return false;
		}
		return true;
	}

	public bool IsImplied(List<int64> row)
	{
		// Without variables it is just a comparison with 0.
		if (IsTrivial(row))
			return row[0] >= 0;
		let negated = scope List<int64>(row.GetEnumerator());
		if (!Negate(negated))
			return false;
		// The condition holds if its opposite contradicts the rest.
		let system = scope ConstraintSystem();
		system.mNumVariables = mNumVariables;
		for (let old in mRows)
			system.mRows.Add(new List<Entry>(old.GetEnumerator()));
		system.AddRow(negated);
		return !system.MayHaveSolution();
	}
}
