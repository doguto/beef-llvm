// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/TileShapeInfo.h
using System;

namespace BeefLLVM.CodeGen;

/// The registers that hold the rows and the bytes in a row of a tile, and their values if they are constant.
struct TileShape
{
	const int64 cUnknown = -1;

	public Register mRow;
	public Register mCol;
	int64 mRowValue;
	int64 mColValue;

	public this(MachineRegisterInfo regInfo, Register row, Register col)
	{
		mRow = row;
		mCol = col;
		mRowValue = GetValue(regInfo, row);
		mColValue = GetValue(regInfo, col);
	}

	/// All definitions must have the same value. TODO: copy propagation.
	static int64 GetValue(MachineRegisterInfo regInfo, Register register)
	{
		for (let def in regInfo.Defs(register))
		{
			// An implicit value (MOV32r0 and similar ones) is not a valid shape.
			if (def.mParent.IsMoveImmediate)
				return def.mParent[1].IsImm ? def.mParent[1].Imm : cUnknown;
		}
		return cUnknown;
	}

	public bool Matches(TileShape other)
	{
		if ((mRow == other.mRow) && (mCol == other.mCol))
			return true;
		return (mRowValue != cUnknown) && (mColValue != cUnknown) && (mRowValue == other.mRowValue) && (mColValue == other.mColValue);
	}
}
