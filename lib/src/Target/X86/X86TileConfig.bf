// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86TileConfig.cpp and llvm/lib/Target/X86/X86FastTileConfig.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// Writes the shapes of the tile registers to the memory that PLDTILECFGV loads. Its format:
///      0      palette
///      1      start row
///     16-31   bytes per row of each tile, two bytes each
///     48-55   rows of each tile
/// Everything else must be zero.
static class X86TileConfig
{
	const int cNumTiles = 8;

	static int RowOffset(int tile) => 48 + tile;
	static int ColOffset(int tile) => 16 + tile * 2;

	/// Runs when tiles have got their registers and before others get theirs. The shapes are stored behind their definitions, or in front of everything if they are
	/// constant.
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (((X86MachineFunctionInfo)func.mInfo).mAMXProgModel != .ManagedRA)
			return;
		let regInfo = func.mRegInfo;
		let registerInfo = func.mRegisterInfo;
		let intervals = manager.Intervals;
		let map = manager.Allocation.mMap;
		if (map.mShapes.IsEmpty)
			return;
		int slot = int.MaxValue;
		FindSlot: for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.Opcode == X86.PLDTILECFGV)
				{
					slot = inst[0].Index;
					break FindSlot;
				}
			}
		}
		// Not to find one happens if the front end did not define the shapes early enough.
		if (slot == int.MaxValue)
			return;

		// Constants go behind the store of the palette.
		let entry = func.FirstBlock;
		MachineInstr last = null;
		let isBeforeLast = scope HashSet<MachineInstr>();
		for (let inst in entry.Instructions)
		{
			if ((inst.Opcode == X86.MOV8mi) && inst[0].IsFrameIndex && (inst[0].Index == slot))
			{
				last = inst;
				break;
			}
			isBeforeLast.Add(inst);
		}
		Runtime.Assert(last != null, "Cannot find an insertion point");

		Register[cNumTiles] tiles = default;
		for (int i < regInfo.NumVirtual)
		{
			let register = Register.Virtual(i);
			if (regInfo.IsUnusedNoDebug(register) || (regInfo.GetClass(register).mID != X86RegClass.TILE))
				continue;
			let physical = map.GetPhysical(register);
			if ((physical != 0) && !tiles[physical - X86.TMM0].IsValid)
				tiles[physical - X86.TMM0] = register;
		}

		for (int i < cNumTiles)
		{
			if (!tiles[i].IsValid)
				continue;
			let shape = map.mShapes[tiles[i]];
			for (let isRow in bool[?](true, false))
			{
				let register = isRow ? shape.mRow : shape.mCol;
				let offset = isRow ? RowOffset(i) : ColOffset(i);
				bool hasConstant = false;
				let defs = scope List<MachineInstr>();
				for (let def in regInfo.DefInstructions(register))
					defs.Add(def);
				for (let def in defs)
				{
					if (def.IsMoveImmediate)
					{
						// Several definitions must have the same value.
						if (hasConstant)
							continue;
						hasConstant = true;
						// MOV32r0 has no operand for the value.
						last = X86InstrInfo.AddFrameReference(func.Build(entry, last.mNext, isRow ? X86.MOV8mi : X86.MOV16mi), func, slot, offset)
							.Imm(def[1].IsImm ? def[1].Imm : 0);
						intervals.mIndexes.Insert(last);
						continue;
					}
					let size = registerInfo.GetRegSizeInBits(register, regInfo);
					let subReg = (size == (isRow ? 8 : 16)) ? 0 : isRow ? X86.sub_8bit : X86.sub_16bit;
					let after = isBeforeLast.Contains(def) ? last : def;
					let store = X86InstrInfo.AddFrameReference(func.Build(after.mParent, after.mNext, isRow ? X86.MOV8mr : X86.MOV16mr), func, slot, offset)
						.Use(register, subReg);
					let index = intervals.mIndexes.Insert(store);
					intervals.ExtendToIndices(intervals[register], SlotIndex[?](index.GetRegSlot()));
				}
			}
		}
	}

	/// Without optimization: runs when all registers are known. X86FastPreTileConfig makes sure that the shapes of the tiles behind a PLDTILECFGV are in registers.
	public static void RunFast(MachineFunction func, MachinePassManager manager)
	{
		if (((X86MachineFunctionInfo)func.mInfo).mAMXProgModel != .ManagedRA)
			return;
		let shapes = scope List<(int tile, MachineInstr def)>();
		for (let block in func.Blocks)
		{
			shapes.Clear();
			for (var inst = block.LastBundle; inst != null; inst = inst.PrevBundle)
			{
				if (inst.Opcode != X86.PLDTILECFGV)
				{
					if (!inst.IsDebugInstr && !inst.IsCopy && (inst.mOperands.Count >= 3) && inst.mDesc.Has(.Pseudo) && inst[0].IsReg &&
						IsTile(inst[0].Reg))
						shapes.Add(((int)inst[0].Reg.Physical - X86.TMM0, inst));
					continue;
				}
				let slot = inst[0].Index;
				for (let (tile, def) in shapes)
				{
					let row = func.mRegisterInfo.GetSubReg(def[1].Reg.Physical, X86.sub_8bit);
					func.Build(block, inst, TargetOpcode.IMPLICIT_DEF).Def(row);
					X86InstrInfo.AddFrameReference(func.Build(block, inst, X86.MOV8mr), func, slot, RowOffset(tile)).Use(row);
					X86InstrInfo.AddFrameReference(func.Build(block, inst, X86.MOV16mr), func, slot, ColOffset(tile)).Use(def[2].Reg);
				}
				shapes.Clear();
			}
		}
	}

	static bool IsTile(Register register) => register.IsPhysical && (register.Physical >= X86.TMM0) && (register.Physical <= X86.TMM7);
}
