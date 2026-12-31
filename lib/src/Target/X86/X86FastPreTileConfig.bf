// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FastPreTileConfig.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// The counterpart of X86PreTileConfig for code without optimization. Tiles are only in registers between a PLDTILECFGV and the next one, or the end of the block.
/// All others are in stack slots, and PHIs of tiles become PHIs of the address and the shape.
class X86FastPreTileConfig
{
	struct ConvertedPHI
	{
		public Register mRow;
		public Register mCol;
		public Register mAddress;
	}

	readonly MachineFunction mFunc;
	readonly MachineRegisterInfo mRegInfo;
	MachineBasicBlock mBlock;
	int mConfigSlot = -1;
	Dictionary<Register, int> mSlots = new .() ~ delete _;
	HashSet<Register> mLiveAcrossBlocks = new .() ~ delete _;
	Dictionary<MachineInstr, ConvertedPHI> mConverted = new .() ~ delete _;

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (((X86MachineFunctionInfo)func.mInfo).mAMXProgModel == .ManagedRA)
			scope X86FastPreTileConfig(func).Run();
	}

	this(MachineFunction func)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
	}

	void Run()
	{
		for (let block in mFunc.Blocks)
			CanonicalizePHIs(block);
		// The canonical PHIs do not depend on others of the same block.
		for (let block in GraphUtils.GetReversePostOrder(mFunc.FirstBlock, .. scope List<MachineBasicBlock>()))
		{
			ConvertPHIs(block);
			Configure(block);
		}
		if (mConfigSlot != -1)
			X86PreTileConfig.InitializeConfig(mFunc, mFunc.FirstBlock.FirstNonPHI, mConfigSlot);
	}

	Register CreateRegister(uint16 regClass) => mRegInfo.CreateVirtual(mFunc.mRegisterInfo.GetRegClass(regClass));

	int GetSlot(Register register)
	{
		if (!mSlots.TryGetValue(register, var slot))
		{
			let regClass = mRegInfo.GetClass(register);
			slot = mFunc.mFrame.CreateSpillObject(regClass.mSpillSize / 8, (.)regClass.mSpillAlignment / 8);
			mSlots[register] = slot;
		}
		return slot;
	}

	/// Whether a comes first. Null stands for the end of the block.
	static bool Dominates(MachineBasicBlock block, MachineInstr a, MachineInstr b)
	{
		if (b == null)
			return true;
		var inst = block.mFirst;
		while ((inst != a) && (inst != b))
			inst = inst.NextBundle;
		return inst == a;
	}

	bool IsTile(Register register) => register.IsVirtual ? (mRegInfo.GetClass(register).mID == X86RegClass.TILE) :
		((register.mID >= X86.TMM0) && (register.mID <= X86.TMM7));

	bool IsTileDef(MachineInstr inst) => !inst.IsDebugInstr && (inst.mOperands.Count >= 3) && inst.mDesc.Has(.Pseudo) && inst[0].IsReg && IsTile(inst[0].Reg);

	bool HasTileOperand(MachineInstr inst)
	{
		for (let operand in ref inst.mOperands)
		{
			if (operand.IsReg && operand.Reg.IsVirtual && IsTile(operand.Reg))
				return true;
		}
		return false;
	}

	/// Whether a tile is needed after the configuration has been loaded again, or in another block.
	bool MayLiveOut(Register register, MachineInstr config)
	{
		if (mLiveAcrossBlocks.Contains(register))
			return true;
		for (let user in mRegInfo.UseInstructionsNoDebug(register))
		{
			if ((user.mParent != mBlock) || ((config != null) && Dominates(mBlock, config, user)))
			{
				mLiveAcrossBlocks.Add(register);
				return true;
			}
		}
		return false;
	}

	/// The operands 1 and 2 of the result have the shape of a tile.
	MachineInstr GetShape(Register tile)
	{
		var def = mRegInfo.GetUniqueDef(tile);
		while (!IsTileDef(def))
		{
			Runtime.Assert(def.IsCopy, "Unexpected MI when get shape.");
			def = mRegInfo.GetUniqueDef(def[1].Reg);
		}
		return def;
	}

	/// Loads a tile in front of its user.
	void Reload(MachineInstr user, Register original, MachineInstr shape)
	{
		let slot = GetSlot(original);
		let block = user.mParent;
		let tile = user.IsCopy ? user[0].Reg : mRegInfo.CreateVirtual(mRegInfo.GetClass(original));
		let stride = CreateRegister(X86RegClass.GR64_NOSP);
		mFunc.Build(block, user, X86.MOV64ri).Def(stride).Imm(64);
		let load = X86InstrInfo.AddFrameReference(mFunc.Build(block, user, X86.PTILELOADDV).Def(tile).Use(shape[1].Reg).Use(shape[2].Reg), mFunc, slot);
		load[5].Reg = stride;
		load[5].IsKill = true;
		shape[1].IsKill = false;
		shape[2].IsKill = false;
		if (user.IsCopy)
		{
			user.Erase();
			return;
		}
		for (var operand in ref user.mOperands)
		{
			if (operand.IsReg && (operand.Reg == original))
				operand.Reg = tile;
		}
	}

	/// The tile of a PHI is loaded from an address which another PHI selects. The three new PHIs are for the row, the column and the address.
	void ConvertPHI(MachineBasicBlock block, MachineInstr phi)
	{
		// 1. Create PHIs behind the old one.
		ConvertedPHI converted;
		converted.mAddress = CreateRegister(X86RegClass.GR64_NOSP);
		let addressPHI = mFunc.Build(block, phi.NextBundle, TargetOpcode.PHI).Def(converted.mAddress);
		converted.mRow = CreateRegister(X86RegClass.GR16);
		let rowPHI = mFunc.Build(block, phi.NextBundle, TargetOpcode.PHI).Def(converted.mRow);
		converted.mCol = CreateRegister(X86RegClass.GR16);
		let colPHI = mFunc.Build(block, phi.NextBundle, TargetOpcode.PHI).Def(converted.mCol);
		mConverted[phi] = converted;

		for (int i = 1; i < phi.mOperands.Count; i += 2)
		{
			let tile = phi[i].Reg;
			// Mark it as live out, so that it will be spilled.
			mLiveAcrossBlocks.Add(tile);
			let source = phi[i + 1].Block;
			let def = mRegInfo.GetUniqueDef(tile);
			ConvertedPHI incoming = default;
			if (def.IsPHI)
			{
				if (!mConverted.TryGetValue(def, out incoming))
				{
					ConvertPHI(def.mParent, def);
					let load = mRegInfo.GetUniqueDef(tile);
					Runtime.Assert(load.Opcode == X86.PTILELOADDV, "a PHI of tiles must have become a load");
					incoming.mRow = load[1].Reg;
					incoming.mCol = load[2].Reg;
					incoming.mAddress = load[3].Reg;
				}
			}
			else
			{
				let shape = GetShape(tile);
				shape[1].IsKill = false;
				shape[2].IsKill = false;
				incoming.mRow = shape[1].Reg;
				incoming.mCol = shape[2].Reg;
				let slot = GetSlot(tile);
				incoming.mAddress = CreateRegister(X86RegClass.GR64_NOSP);
				mFunc.Build(def.mParent, def, X86.LEA64r).Def(incoming.mAddress).Frame(slot).Imm(1).Reg(.None).Imm(0).Reg(.None);
			}
			rowPHI.Use(incoming.mRow).Block(source);
			colPHI.Use(incoming.mCol).Block(source);
			addressPHI.Use(incoming.mAddress).Block(source);
		}

		// 2. Load the tile behind the PHIs.
		let place = block.FirstNonPHI;
		let stride = CreateRegister(X86RegClass.GR64_NOSP);
		mFunc.Build(block, place, X86.MOV64ri).Def(stride).Imm(64);
		mFunc.Build(block, place, X86.PTILELOADDV).Def(phi[0].Reg).Use(converted.mRow).Use(converted.mCol).Use(converted.mAddress).Imm(1)
			.Use(stride, .Kill).Imm(0).Reg(.None);
		mConverted.Remove(phi);
		phi.Erase();
	}

	void CollectPHIs(MachineBasicBlock block, List<MachineInstr> phis)
	{
		for (let phi in block.PHIs)
		{
			if (phi[0].Reg.IsVirtual && IsTile(phi[0].Reg))
				phis.Add(phi);
		}
	}

	/// PHIs of a loop with one block can depend on each other:
	///   def t1 = phi(t0 bb0, t2 loop)
	///   def t2 = phi(t3 bb0, t4 loop)
	/// Then t1 gets the incoming value of t2.
	void CanonicalizePHIs(MachineBasicBlock block)
	{
		let phis = scope List<MachineInstr>();
		CollectPHIs(block, phis);
		while (!phis.IsEmpty)
		{
			let phi = phis.PopBack();
			for (int i = 1; i < phi.mOperands.Count; i += 2)
			{
				let def = mRegInfo.GetUniqueDef(phi[i].Reg);
				if ((phi[i + 1].Block != block) || !def.IsPHI)
					continue;
				for (int j = 1; j < def.mOperands.Count; j += 2)
				{
					// Upstream looks at the blocks of the first PHI here.
					if (phi[j + 1].Block != block)
						continue;
					phi[i].Reg = def[j].Reg;
					break;
				}
				break;
			}
		}
	}

	void ConvertPHIs(MachineBasicBlock block)
	{
		let phis = scope List<MachineInstr>();
		CollectPHIs(block, phis);
		while (!phis.IsEmpty)
		{
			mConverted.Clear();
			ConvertPHI(block, phis.PopBack());
		}
	}

	/// Loads the configuration behind the shapes and in front of the tiles, once for the end of the block and again above each call.
	void Configure(MachineBasicBlock block)
	{
		mBlock = block;
		MachineInstr lastShape = null, lastConfig = null;
		bool needsConfig = false;

		void LoadConfig(MachineInstr before)
		{
			if (mConfigSlot == -1)
				mConfigSlot = mFunc.mFrame.CreateObject(X86PreTileConfig.cConfigSize, X86PreTileConfig.cConfigAlign);
			lastConfig = X86InstrInfo.AddFrameReference(mFunc.Build(block, before, X86.PLDTILECFGV), mFunc, mConfigSlot);
			lastShape = null;
		}
		void AddShape(Register register)
		{
			let def = mRegInfo.GetUniqueDef(register);
			if ((def.mParent == block) && ((lastShape == null) || Dominates(block, lastShape, def)))
				lastShape = def;
		}

		for (var inst = block.LastBundle; (inst != null) && !inst.IsPHI; inst = inst.PrevBundle)
		{
			// Tiles need a configuration in front of them.
			if (HasTileOperand(inst))
				needsConfig = true;
			// The ABI says that all tiles are volatile across calls.
			if (inst.IsCall && needsConfig)
			{
				MachineInstr before;
				if ((lastShape != null) && Dominates(block, inst, lastShape))
					before = lastShape.NextBundle;
				else
				{
					// The call can overwrite registers with shapes. So the load goes directly in front of the first instruction with tiles.
					before = inst;
					while ((before != null) && !HasTileOperand(before))
						before = before.NextBundle;
				}
				LoadConfig(before);
				needsConfig = false;
				continue;
			}
			if (!IsTileDef(inst))
				continue;
			// ===============================
			//   tile def 1
			//   shape of tile 2
			//   PLDTILECFGV
			//   tile def 2
			// ===============================
			if ((lastShape != null) && Dominates(block, inst, lastShape))
				LoadConfig(lastShape.NextBundle);
			AddShape(inst[1].Reg);
			AddShape(inst[2].Reg);

			let tile = inst[0].Reg;
			if (MayLiveOut(tile, lastConfig))
				mFunc.mInstrInfo.StoreRegToStackSlot(block, inst.NextBundle, tile, false, GetSlot(tile), mRegInfo.GetClass(tile), .None, .None);
			for (let user in mRegInfo.UseInstructions(tile))
			{
				if ((user.mParent == block) ? ((lastConfig == null) || !Dominates(block, lastConfig, user)) : user.IsPHI)
					continue;
				Reload(user, tile, inst);
				// Upstream wants to go on with the next user, but the reload has changed the list it follows, so that the loop always ends here. It relies on
				// X86LowerAMXType, which gives each tile only one user in code without optimization.
				break;
			}
		}
		// Shapes that come from another block are there at the start.
		if (needsConfig)
			LoadConfig(((lastShape == null) || lastShape.IsPHI) ? block.FirstNonPHI : lastShape.NextBundle);
	}
}
