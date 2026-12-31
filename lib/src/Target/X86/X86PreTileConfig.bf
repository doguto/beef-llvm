// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86PreTileConfig.cpp
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Puts PLDTILECFGV, which loads the configuration of the tiles, in front of the instructions that need tiles, and behind the calls that destroy it. The memory it
/// loads from is cleared at the start of the function. X86TileConfig writes the shapes to it when the registers are known.
///
/// All shapes must be known at each place, so that the instructions that compute them may have to move up. Loops should not contain a load if possible.
class X86PreTileConfig
{
	public const int cConfigSize = 64;
	public const uint64 cConfigAlign = 4;

	/// A place behind an instruction, or behind the PHIs of a block.
	struct Place
	{
		public MachineBasicBlock mBlock;
		public MachineInstr mInst;
		public int mPosition;

		public this(MachineBasicBlock block, MachineInstr inst, int position)
		{
			mBlock = block;
			mInst = inst;
			mPosition = position;
		}

		public this(MachineInstr inst)
		{
			mBlock = inst.mParent;
			mInst = inst;
			mPosition = 1;
			for (var previous = inst.mPrev; previous != null; previous = previous.mPrev)
				mPosition++;
		}

		public this(MachineBasicBlock block)
		{
			mBlock = block;
			mInst = null;
			mPosition = 0;
			for (let phi in block.PHIs)
			{
				mInst = phi;
				mPosition++;
			}
		}

		public bool IsValid => mBlock != null;
		public bool Matches(Place other) => (mBlock == other.mBlock) && (mInst == other.mInst);
	}

	class BlockInfo
	{
		public Place mFirstAMX;
		public Place mLastCall;
		public bool mHasTilesLiveIn;
		public bool mForbidsConfig;
		public bool mNeedsConfigLiveIn;
	}

	readonly MachineFunction mFunc;
	readonly MachineRegisterInfo mRegInfo;
	readonly MachineLoopInfo mLoops;
	HashSet<MachineInstr> mVisited = new .() ~ delete _;
	Dictionary<MachineBasicBlock, BlockInfo> mInfos = new .() ~ DeleteDictionaryAndValues!(_);
	/// The instructions that define shapes, in the order of the block.
	Dictionary<MachineBasicBlock, List<Place>> mShapes = new .() ~ DeleteDictionaryAndValues!(_);
	List<MachineBasicBlock> mShapeBlocks = new .() ~ delete _;

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (((X86MachineFunctionInfo)func.mInfo).mAMXProgModel != .ManagedRA)
			return;
		if (!scope X86PreTileConfig(func, manager.Loops).Run())
			manager.mError.AppendF($"{func.mSource.mName}: Failed to config tile register, please define the shape earlier");
	}

	this(MachineFunction func, MachineLoopInfo loops)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mLoops = loops;
		for (let block in func.Blocks)
			mInfos[block] = new .();
	}

	/// Clears the configuration in memory, and chooses the only palette.
	public static void InitializeConfig(MachineFunction func, MachineInstr before, int slot)
	{
		let block = func.FirstBlock;
		let subtarget = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		Register Zero(uint16 regClass, int opcode)
		{
			let zero = func.mRegInfo.CreateVirtual(func.mRegisterInfo.GetRegClass(regClass));
			func.Build(block, before, opcode).Def(zero);
			return zero;
		}
		void Store(Register zero, int opcode, int size)
		{
			for (int offset = 0; offset < cConfigSize; offset += size)
				X86InstrInfo.AddFrameReference(func.Build(block, before, opcode), func, slot, offset).Use(zero);
		}
		if (subtarget.HasAVX512)
			Store(Zero(X86RegClass.VR512, X86.AVX512_512_SET0), X86.VMOVUPSZmr, 64);
		else if (subtarget.HasAVX2)
			Store(Zero(X86RegClass.VR256, X86.AVX_SET0), X86.VMOVUPSYmr, 32);
		else
			Store(Zero(X86RegClass.VR128, X86.V_SET0), subtarget.HasAVX ? X86.VMOVUPSmr : X86.MOVUPSmr, 16);
		X86InstrInfo.AddFrameReference(func.Build(block, before, X86.MOV8mi), func, slot).Imm(1);
	}

	bool IsBackEdge(MachineBasicBlock header, MachineBasicBlock bottom) => mLoops.IsHeader(header) && mLoops.GetLoop(header).Contains(bottom);

	/// Whether a call does not keep all tiles.
	static bool IsDestructiveCall(MachineInstr inst)
	{
		if (!inst.IsCall)
			return false;
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsRegMask)
				continue;
			for (int i < 8)
			{
				if (operand.Clobbers((.)(X86.TMM0 + i)))
					return true;
			}
			return false;
		}
		return false;
	}

	/// Whether an instruction needs the configuration. Remembers the shape if it defines a tile.
	bool IsAMXInstruction(MachineInstr inst)
	{
		if (inst.IsPHI || inst.IsDebugInstr || (inst.mOperands.Count < 3))
			return false;
		switch (inst.Opcode)
		{
		case X86.PTILESTOREDV, X86.PTCVTROWD2PSrreV, X86.PTCVTROWD2PSrriV, X86.PTCVTROWPS2BF16HrreV, X86.PTCVTROWPS2BF16HrriV, X86.PTCVTROWPS2BF16LrreV,
			X86.PTCVTROWPS2BF16LrriV, X86.PTCVTROWPS2PHHrreV, X86.PTCVTROWPS2PHHrriV, X86.PTCVTROWPS2PHLrreV, X86.PTCVTROWPS2PHLrriV, X86.PTILEMOVROWrreV,
			X86.PTILEMOVROWrriV:
			return true;
		}
		if (!inst[0].IsReg || !inst[0].Reg.IsVirtual || (mRegInfo.GetClass(inst[0].Reg).mID != X86RegClass.TILE))
			return false;
		CollectShape(inst);
		return true;
	}

	void RecordShape(MachineInstr inst)
	{
		let place = Place(inst);
		if (!mShapes.TryGetValue(place.mBlock, var places))
		{
			places = new .();
			mShapes[place.mBlock] = places;
			mShapeBlocks.Add(place.mBlock);
		}
		int i = 0;
		while ((i < places.Count) && (places[i].mPosition < place.mPosition))
			i++;
		if ((i == places.Count) || !places[i].Matches(place))
			places.Insert(i, place);
	}

	void CollectShape(MachineInstr inst)
	{
		let worklist = scope List<Register>();
		worklist.Add(inst[1].Reg);
		worklist.Add(inst[2].Reg);
		while (!worklist.IsEmpty)
		{
			let def = mRegInfo.GetUniqueDef(worklist.PopBack());
			if (def.IsMoveImmediate || !mVisited.Add(def))
				continue;
			if (!def.IsPHI)
			{
				RecordShape(def);
				continue;
			}
			for (int i = 1; i < def.mOperands.Count; i += 2)
			{
				// A PHI of a loop is a shape itself.
				if (IsBackEdge(def.mParent, def[i + 1].Block))
					RecordShape(def);
				else
					worklist.Add(def[i].Reg);
			}
		}
	}

	/// Moves the shapes behind the first instruction with tiles in front of it.
	bool HoistShapes(MachineBasicBlock block)
	{
		let shapes = mShapes[block];
		let first = mInfos[block].mFirstAMX;
		for (let shape in shapes)
		{
			if (shape.mPosition < first.mPosition)
				continue;
			let inst = shape.mInst;
			// Instructions that use memory cannot move easily.
			if (inst.mDesc.Has(.MayLoad) || inst.mDesc.Has(.MayStore))
				return false;
			for (let operand in ref inst.mOperands)
			{
				if (!operand.IsReg || operand.IsDef || !operand.Reg.IsVirtual)
					continue;
				let def = mRegInfo.GetUniqueDef(operand.Reg);
				if ((def.mParent == block) && (Place(def).mPosition > first.mPosition))
					return false;
			}
			inst.RemoveFromParent();
			block.Insert(inst, first.mInst);
		}
		// Only the last one matters from now on.
		shapes.Clear();
		shapes.Add(.(first.mInst.mPrev));
		return true;
	}

	/// Returns false if a shape is not known where it is needed.
	bool Run()
	{
		let needed = scope List<Place>();
		void AddUnique(List<Place> places, Place place)
		{
			for (let other in places)
			{
				if (other.Matches(place))
					return;
			}
			places.Add(place);
		}
		bool Contains(List<Place> places, Place place)
		{
			for (let other in places)
			{
				if (other.Matches(place))
					return true;
			}
			return false;
		}

		let liveIn = scope List<MachineBasicBlock>();
		for (let block in mFunc.Blocks)
		{
			let info = mInfos[block];
			int position = 0;
			for (let inst in block.Instructions)
			{
				position++;
				if (IsAMXInstruction(inst))
				{
					// The configuration is loaded behind the last call, or else in front of the block.
					if (info.mLastCall.IsValid)
						AddUnique(needed, info.mLastCall);
					else
						info.mNeedsConfigLiveIn = true;
					if (!info.mFirstAMX.IsValid)
						info.mFirstAMX = .(block, inst, position);
				}
				else if (IsDestructiveCall(inst))
					info.mLastCall = .(block, inst, position);
			}
			if (info.mNeedsConfigLiveIn)
			{
				if (block == mFunc.FirstBlock)
					AddUnique(needed, .(block));
				else
					liveIn.Add(block);
			}
			if (info.mFirstAMX.IsValid || info.mHasTilesLiveIn)
			{
				for (let successor in block.mSuccessors)
				{
					if (!IsBackEdge(successor, block))
						mInfos[successor].mHasTilesLiveIn = true;
				}
			}
		}
		// Go up to the places where the configuration can be loaded.
		while (!liveIn.IsEmpty)
		{
			let block = liveIn.PopBack();
			for (let predecessor in block.mPredecessors)
			{
				let info = mInfos[predecessor];
				if (info.mLastCall.IsValid)
					AddUnique(needed, info.mLastCall);
				else if (!info.mNeedsConfigLiveIn)
				{
					info.mNeedsConfigLiveIn = true;
					if (predecessor == mFunc.FirstBlock)
						AddUnique(needed, .(predecessor));
					else
						liveIn.Add(predecessor);
				}
			}
		}
		if (needed.IsEmpty)
			return true;

		// The configuration must not be loaded where shapes can still change below.
		let worklist = scope List<MachineBasicBlock>();
		for (let block in mShapeBlocks)
		{
			let info = mInfos[block];
			// TODO: Hoist shapes across blocks.
			if (info.mHasTilesLiveIn)
				return false;
			if (info.mFirstAMX.IsValid && (info.mFirstAMX.mPosition < mShapes[block].Back.mPosition) && !HoistShapes(block))
				return false;
			worklist.Add(block);
		}
		while (!worklist.IsEmpty)
		{
			let block = worklist.PopBack();
			for (let predecessor in block.mPredecessors)
			{
				let info = mInfos[predecessor];
				if (info.mForbidsConfig || IsBackEdge(block, predecessor))
					continue;
				info.mForbidsConfig = true;
				worklist.Add(predecessor);
			}
		}

		let done = scope List<Place>();
		let slot = mFunc.mFrame.CreateObject(cConfigSize, cConfigAlign);
		for (let start in needed)
		{
			let points = scope List<Place>();
			let places = scope List<Place>();
			places.Add(start);
			while (!places.IsEmpty)
			{
				let place = places.PopBack();
				if (Contains(done, place))
					continue;
				if (!mInfos[place.mBlock].mForbidsConfig)
				{
					AddUnique(points, place);
					continue;
				}
				// All paths to instructions with tiles get their own load.
				done.Add(place);
				for (let successor in place.mBlock.mSuccessors)
				{
					if (mInfos[successor].mNeedsConfigLiveIn)
						places.Add(.(successor));
				}
			}
			for (var point in points)
			{
				// Behind the last shape
				if (mShapes.TryGetValue(point.mBlock, let shapes) && (point.mPosition < shapes.Back.mPosition))
					point = shapes.Back;
				if (Contains(done, point))
					continue;
				done.Add(point);
				let after = point.mInst ?? point.mBlock.mFirst;
				X86InstrInfo.AddFrameReference(mFunc.Build(point.mBlock, after?.mNext, X86.PLDTILECFGV), mFunc, slot);
			}
		}
		InitializeConfig(mFunc, mFunc.FirstBlock.mFirst, slot);
		return true;
	}
}
