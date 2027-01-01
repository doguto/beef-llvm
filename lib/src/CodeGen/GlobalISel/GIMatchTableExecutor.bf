// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/GlobalISel/{GIMatchTableExecutor,GIMatchTableExecutorImpl}.h and llvm/lib/CodeGen/GlobalISel/GIMatchTableExecutor.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Runs a table that says which generic instructions become which instructions of the target. The commands are the ones that the tables of x86 have;
/// the others end the program.
abstract class GIMatchTableExecutor
{
	protected uint8[] mTable;
	protected Span<LLT> mTypeObjects;
	readonly Dictionary<LLT, int> mTypeIDs = new .() ~ delete _;

	public MachineFunction mFunc;
	protected MachineRegisterInfo mRegInfo;
	protected TargetRegisterInfo mRegisterInfo;
	protected TargetInstrInfo mInstrInfo;
	protected RegisterBankInfo mBanks;

	// What the rule that is tried has seen
	protected readonly List<MachineInstr> mInsts = new .() ~ delete _;
	readonly List<List<MachineOperand>> mRenderers = new .() ~ DeleteContainerAndItems!(_);
	readonly List<Register> mTemps = new .() ~ delete _;
	readonly List<MachineInstr> mOuts = new .() ~ delete _;
	readonly List<uint32> mOnFail = new .() ~ delete _;

	public this(uint8[] table, Span<LLT> types)
	{
		mTable = table;
		mTypeObjects = types;
		for (int i < types.Length)
			mTypeIDs[types[i]] = i;
	}

	/// To be called before the instructions of a function are selected.
	public virtual void SetupMF(MachineFunction func)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mRegisterInfo = func.mRegisterInfo;
		mInstrInfo = func.mInstrInfo;
		mBanks = func.mSubtarget.RegBankInfo;
	}

	// What the target knows

	protected abstract bool HasFeatures(int set);
	protected abstract bool TestImmediate(int predicate, int64 value);
	protected abstract bool TestImmediate(int predicate, APFloat value);
	protected abstract bool TestInstr(int predicate, MachineInstr inst);
	/// Adds the operands that take the place of one, if it has the form that the pattern asks for.
	protected abstract bool SelectComplex(int pattern, MachineOperand operand, List<MachineOperand> operands);
	/// Runs code that both checks the rest of a rule and applies it to mInsts. Returns false if it changed nothing.
	protected virtual bool RunCustomAction(int action)
	{
		Runtime.FatalError("the match table has an action that is not supported");
	}

	// Conditions

	bool IsOperandImmEqual(MachineOperand operand, int64 value)
	{
		if (!operand.IsReg || !operand.Reg.IsValid)
			return false;
		let known = GISel.GetIConstantVRegValWithLookThrough(operand.Reg, mRegInfo);
		if (known.HasValue)
			return known.Value.mValue.SExtValue == value;
		let splat = GISel.GetIConstantSplatVal(operand.Reg, mRegInfo);
		return splat.HasValue && (splat.Value.SExtValue == value);
	}

	/// Whether inst may be folded into another instruction. This only looks at a few instructions.
	static bool IsObviouslySafeToFold(MachineInstr inst, MachineInstr into)
	{
		// Neighbours are already together.
		if (inst.mNext == into)
			return true;
		if (inst.IsConvergent && (inst.mParent != into.mParent))
			return false;
		if (inst.IsLoadFoldBarrier)
			return false;
		// A load can only pass instructions that do not write to memory.
		if (inst.MayLoad && (inst.mParent == into.mParent))
		{
			if (inst.MemOperands.IsEmpty)
				return false;
			let memory = inst.MemOperands[0];
			if (memory.IsAtomic || memory.IsVolatile)
				return false;
			const int cMaxInstrs = 20;
			int count = 0;
			for (var each = inst; (each != null) && (each != into); each = each.mNext)
			{
				if (each.IsDebugInstr)
					continue;
				if (each.IsLoadFoldBarrier || (count++ == cMaxInstrs))
					return false;
			}
			return true;
		}
		return !inst.MayLoad;
	}

	static bool IsAtLeastOrStrongerThan(AtomicOrdering ordering, AtomicOrdering other)
	{
		Runtime.Assert(other <= .Unordered, "the match table asks for an ordering that has no code yet");
		return ordering >= other;
	}

	// Reading the table

	uint64 ReadULEB(ref int position)
	{
		uint64 value = mTable[position++];
		if (value < 128)
			return value;
		value -= 128;
		for (int shift = 7; true; shift += 7)
		{
			let next = mTable[position++];
			value |= (uint64)(next & 127) << shift;
			if (next < 128)
				return value;
		}
	}

	int ReadIndex(ref int position) => (int)ReadULEB(ref position);

	uint64 Read(ref int position, int size)
	{
		uint64 value = 0;
		for (int i < size)
			value |= (uint64)mTable[position++] << (i * 8);
		return value;
	}

	void Render(MachineInstr root, MachineInstr.Flags flags, bool noFPException)
	{
		for (let inst in mOuts)
		{
			inst.mFlags |= flags;
			// The new instruction may raise an exception by its description although the old one could not.
			if (noFPException && inst.MayRaiseFPException)
				inst.mFlags |= .NoFPExcept;
		}
	}

	void SetOut(int index, MachineInstr inst)
	{
		while (mOuts.Count <= index)
			mOuts.Add(null);
		mOuts[index] = inst;
	}

	/// Replaces root and the instructions that it uses by the first rule that fits. Returns false if there is none.
	protected bool ExecuteMatchTable(MachineInstr root, GISelChangeObserver observer = null)
	{
		mInsts.Clear();
		mInsts.Add(root);
		mOuts.Clear();
		mOnFail.Clear();
		let builder = scope MachineIRBuilder(root);
		let noFPException = !root.mDesc.Has(.MayRaiseFPException);
		let flags = root.mFlags;
		int position = 0;
		mixin Fail()
		{
			// The next alternative.
			if (mOnFail.IsEmpty)
				return false;
			position = (int)mOnFail.PopBack();
			continue;
		}
		mixin Check(bool condition)
		{
			if (!condition)
				Fail!();
		}
		while (true)
		{
			let command = (GIMatchOpcode)mTable[position++];
			switch (command)
			{
			case .Try:
				mOnFail.Add((uint32)Read(ref position, 4));
			case .SwitchOpcode:
				let inst = mInsts[ReadIndex(ref position)];
				let lower = (int)Read(ref position, 2);
				let upper = (int)Read(ref position, 2);
				let others = (uint32)Read(ref position, 4);
				let opcode = inst.Opcode;
				uint32 target = 0;
				if ((opcode >= lower) && (opcode < upper))
				{
					int entry = position + (opcode - lower) * 4;
					target = (uint32)Read(ref entry, 4);
				}
				if (target == 0)
					position = others;
				else
				{
					position = target;
					mOnFail.Add(others);
				}
			case .SwitchType:
				let inst = mInsts[ReadIndex(ref position)];
				let operand = inst[ReadIndex(ref position)];
				let lower = (int)Read(ref position, 2);
				let upper = (int)Read(ref position, 2);
				let others = (uint32)Read(ref position, 4);
				uint32 target = 0;
				if (operand.IsReg && mTypeIDs.TryGetValue(mRegInfo.GetType(operand.Reg), let type) && (type >= lower) && (type < upper))
				{
					int entry = position + (type - lower) * 4;
					target = (uint32)Read(ref entry, 4);
				}
				if (target == 0)
					position = others;
				else
				{
					position = target;
					mOnFail.Add(others);
				}
			case .RecordInsn, .RecordInsnIgnoreCopies:
				let index = ReadIndex(ref position);
				let inst = mInsts[ReadIndex(ref position)];
				let operand = inst[ReadIndex(ref position)];
				Check!(operand.IsReg && !operand.Reg.IsPhysical);
				let def = (command == .RecordInsnIgnoreCopies) ? GISel.GetDefIgnoringCopies(operand.Reg, mRegInfo) : mRegInfo.GetVirtualDef(operand.Reg);
				if (index < mInsts.Count)
					mInsts[index] = def;
				else
					mInsts.Add(def);
			case .CheckFeatures:
				let set = (int)Read(ref position, 2);
				Check!(HasFeatures(set));
			case .CheckSimplePredicate:
				// Tells whether a rule was turned off by an option, which this does not have.
				position += 2;
			case .MIFlags:
				let inst = mInsts[ReadIndex(ref position)];
				let wanted = (MachineInstr.Flags)Read(ref position, 4);
				Check!((inst.mFlags & wanted) == wanted);
			case .CheckOpcode, .CheckOpcodeIsEither:
				let inst = mInsts[ReadIndex(ref position)];
				let first = (int)Read(ref position, 2);
				let second = (command == .CheckOpcodeIsEither) ? (int)Read(ref position, 2) : -1;
				Check!((inst.Opcode == first) || (inst.Opcode == second));
			case .CheckNumOperands:
				let inst = mInsts[ReadIndex(ref position)];
				let count = ReadIndex(ref position);
				Check!(inst.NumOperands == count);
			case .CheckI64ImmPredicate:
				let inst = mInsts[ReadIndex(ref position)];
				let predicate = (int)Read(ref position, 2);
				let operand = inst[1];
				Check!(TestImmediate(predicate, (operand.mKind == .CImmediate) ? operand.CImm.mValue.SExtValue : operand.Imm));
			case .CheckAPFloatImmPredicate:
				let inst = mInsts[ReadIndex(ref position)];
				let predicate = (int)Read(ref position, 2);
				Check!(TestImmediate(predicate, inst[1].FPImm.mValue));
			case .CheckIsBuildVectorAllOnes:
				Check!(GISel.IsBuildVectorAllOnes(mInsts[ReadIndex(ref position)], mRegInfo));
			case .CheckIsBuildVectorAllZeros:
				Check!(GISel.IsBuildVectorAllZeros(mInsts[ReadIndex(ref position)], mRegInfo));
			case .CheckCxxInsnPredicate:
				let inst = mInsts[ReadIndex(ref position)];
				let predicate = (int)Read(ref position, 2);
				Check!(TestInstr(predicate, inst));
			case .CheckAtomicOrdering, .CheckAtomicOrderingOrStrongerThan:
				let inst = mInsts[ReadIndex(ref position)];
				let ordering = (AtomicOrdering)mTable[position++];
				Check!(inst.HasOneMemOperand);
				let merged = inst.MemOperands[0].MergedOrdering;
				Check!((command == .CheckAtomicOrdering) ? (merged == ordering) : IsAtLeastOrStrongerThan(merged, ordering));
			case .CheckMemorySizeEqualTo:
				let inst = mInsts[ReadIndex(ref position)];
				let memory = ReadIndex(ref position);
				let size = (int)Read(ref position, 4);
				Check!((inst.MemOperands.Length > memory) && (inst.MemOperands[memory].mType.Bytes == size));
			case .CheckMemorySizeEqualToLLT, .CheckMemorySizeLessThanLLT, .CheckMemorySizeGreaterThanLLT:
				let inst = mInsts[ReadIndex(ref position)];
				let memory = ReadIndex(ref position);
				let operand = inst[ReadIndex(ref position)];
				Check!(operand.IsReg && (inst.MemOperands.Length > memory));
				let memoryBits = inst.MemOperands[memory].mType.Bytes * 8;
				let bits = mRegInfo.GetType(operand.Reg).Bits;
				Check!((command == .CheckMemorySizeEqualToLLT) ? (memoryBits == bits) : (command == .CheckMemorySizeLessThanLLT) ? (memoryBits < bits) :
					(memoryBits > bits));
			case .RootCheckType, .CheckType:
				let inst = (command == .RootCheckType) ? root : mInsts[ReadIndex(ref position)];
				let operand = inst[ReadIndex(ref position)];
				let type = (int8)mTable[position++];
				Check!(operand.IsReg && (mRegInfo.GetType(operand.Reg) == mTypeObjects[type]));
			case .CheckPointerToAny:
				let inst = mInsts[ReadIndex(ref position)];
				let operand = inst[ReadIndex(ref position)];
				var bits = ReadIndex(ref position);
				Check!(operand.IsReg);
				let type = mRegInfo.GetType(operand.Reg);
				Check!(type.IsPointer);
				if (bits == 0)
					bits = mFunc.DataLayout.PointerBits(type.AddressSpace);
				Check!(type.Bits == bits);
			case .RootCheckRegBankForClass, .CheckRegBankForClass:
				let inst = (command == .RootCheckRegBankForClass) ? root : mInsts[ReadIndex(ref position)];
				let operand = inst[ReadIndex(ref position)];
				let regClass = (int)Read(ref position, 2);
				Check!(operand.IsReg && (mBanks.GetRegBankFromRegClass(mRegisterInfo.GetRegClass(regClass)) == mBanks.GetRegBank(operand.Reg, mRegInfo, mRegisterInfo)));
			case .CheckComplexPattern:
				let inst = mInsts[ReadIndex(ref position)];
				let operand = inst[ReadIndex(ref position)];
				let renderer = (int)Read(ref position, 2);
				let pattern = (int)Read(ref position, 2);
				while (mRenderers.Count <= renderer)
					mRenderers.Add(new .());
				mRenderers[renderer].Clear();
				Check!(SelectComplex(pattern, operand, mRenderers[renderer]));
			case .CheckConstantInt, .CheckConstantInt8:
				let inst = mInsts[ReadIndex(ref position)];
				let operand = inst[ReadIndex(ref position)];
				let value = (command == .CheckConstantInt8) ? (int64)(int8)mTable[position++] : (int64)Read(ref position, 8);
				Check!(operand.IsReg);
				let bits = mRegInfo.GetType(operand.Reg).ScalarBits;
				Check!((bits <= 64) && (bits > 0));
				Check!(IsOperandImmEqual(operand, (value << (64 - bits)) >> (64 - bits)));
			case .CheckLiteralInt:
				let inst = mInsts[ReadIndex(ref position)];
				let operand = inst[ReadIndex(ref position)];
				let value = (int64)Read(ref position, 8);
				Check!((operand.IsImm && (operand.Imm == value)) || ((operand.mKind == .CImmediate) && (operand.CImm.mValue == (uint64)value)));
			case .CheckIntrinsicID:
				let inst = mInsts[ReadIndex(ref position)];
				let operand = inst[ReadIndex(ref position)];
				let value = (int)Read(ref position, 2);
				Check!((operand.mKind == .IntrinsicID) && (operand.Index == value));
			case .CheckCmpPredicate:
				let inst = mInsts[ReadIndex(ref position)];
				let operand = inst[ReadIndex(ref position)];
				let value = (int)Read(ref position, 2);
				Check!((operand.mKind == .Predicate) && (operand.Index == value));
			case .CheckIsMBB:
				let inst = mInsts[ReadIndex(ref position)];
				Check!(inst[ReadIndex(ref position)].mKind == .Block);
			case .CheckIsImm:
				let inst = mInsts[ReadIndex(ref position)];
				Check!(inst[ReadIndex(ref position)].IsImm);
			case .CheckIsSafeToFold:
				let count = (int)mTable[position++];
				bool safe = true;
				for (int i = 1; safe && (i <= count); i++)
					safe = IsObviouslySafeToFold(mInsts[i], root);
				Check!(safe);
			case .CheckIsSameOperand, .CheckIsSameOperandIgnoreCopies:
				let inst = mInsts[ReadIndex(ref position)];
				let operand = inst[ReadIndex(ref position)];
				let otherInst = mInsts[ReadIndex(ref position)];
				let other = otherInst[ReadIndex(ref position)];
				if ((command == .CheckIsSameOperandIgnoreCopies) && operand.IsReg && other.IsReg &&
					(GISel.GetSrcRegIgnoringCopies(operand.Reg, mRegInfo) == GISel.GetSrcRegIgnoringCopies(other.Reg, mRegInfo)))
					continue;
				Check!(operand.IsIdenticalTo(other));
			case .CheckCanReplaceReg:
				let inst = mInsts[ReadIndex(ref position)];
				let old = inst[ReadIndex(ref position)].Reg;
				let newInst = mInsts[ReadIndex(ref position)];
				Check!(GISel.CanReplaceReg(old, newInst[ReadIndex(ref position)].Reg, mRegInfo));
			case .Reject:
				Fail!();

			case .ReplaceReg:
				let inst = mInsts[ReadIndex(ref position)];
				let old = inst[ReadIndex(ref position)].Reg;
				let newInst = mInsts[ReadIndex(ref position)];
				let replacement = newInst[ReadIndex(ref position)].Reg;
				observer?.ChangingAllUsesOfReg(mRegInfo, old);
				mRegInfo.ReplaceRegister(old, replacement);
				observer?.FinishedChangingAllUsesOfReg();
			case .DoneWithCustomAction:
				Check!(RunCustomAction((int)Read(ref position, 2)));
				return true;

			case .MutateOpcode:
				let inst = mInsts[ReadIndex(ref position)];
				let index = ReadIndex(ref position);
				inst.mDesc = mInstrInfo.Get((int)Read(ref position, 2));
				SetOut(index, inst);
			case .BuildRootMI, .BuildMI:
				let index = (command == .BuildRootMI) ? 0 : ReadIndex(ref position);
				SetOut(index, builder.BuildInstr((int32)Read(ref position, 2)));
			case .RootToRootCopy:
				mOuts[0].Add(root[ReadIndex(ref position)]);
			case .Copy:
				let output = mOuts[ReadIndex(ref position)];
				let inst = mInsts[ReadIndex(ref position)];
				output.Add(inst[ReadIndex(ref position)]);
			case .CopySubReg:
				let output = mOuts[ReadIndex(ref position)];
				let inst = mInsts[ReadIndex(ref position)];
				let reg = inst[ReadIndex(ref position)].Reg;
				output.Use(reg, (int)Read(ref position, 2));
			case .AddImplicitDef:
				let output = mOuts[ReadIndex(ref position)];
				let register = (MCRegister)Read(ref position, 2);
				output.Def(register, (RegState)Read(ref position, 2) | .Implicit);
			case .AddImplicitUse:
				let output = mOuts[ReadIndex(ref position)];
				output.Use((MCRegister)Read(ref position, 2), .Implicit);
			case .AddRegister:
				let output = mOuts[ReadIndex(ref position)];
				let register = (MCRegister)Read(ref position, 2);
				output.Reg(register, (RegState)Read(ref position, 2));
			case .SetImplicitDefDead:
				let output = mOuts[ReadIndex(ref position)];
				let index = output.NumExplicitOperands + ReadIndex(ref position);
				output[index].IsDead = true;
			case .AddSimpleTempRegister, .AddTempRegister, .AddTempSubRegister:
				let output = mOuts[ReadIndex(ref position)];
				let temp = mTemps[ReadIndex(ref position)];
				let state = (command != .AddSimpleTempRegister) ? (RegState)Read(ref position, 2) : RegState.None;
				output.Reg(temp, state, (command == .AddTempSubRegister) ? (int)Read(ref position, 2) : 0);
			case .AddImm8:
				let output = mOuts[ReadIndex(ref position)];
				output.Imm((int8)mTable[position++]);
			case .AddImm:
				let output = mOuts[ReadIndex(ref position)];
				output.Imm((int64)Read(ref position, 8));
			case .ComplexRenderer:
				let output = mOuts[ReadIndex(ref position)];
				for (let operand in mRenderers[(int)Read(ref position, 2)])
					output.Add(operand);
			case .CopyConstantAsSImm:
				let output = mOuts[ReadIndex(ref position)];
				let operand = mInsts[ReadIndex(ref position)][1];
				output.Imm((operand.mKind == .CImmediate) ? operand.CImm.mValue.SExtValue : operand.Imm);
			case .ConstrainOperandRC:
				let output = mOuts[ReadIndex(ref position)];
				let index = ReadIndex(ref position);
				let regClass = mRegisterInfo.GetRegClass((int)Read(ref position, 2));
				GISel.ConstrainOperandRegClass(mFunc, mRegisterInfo, mRegInfo, mInstrInfo, mBanks, output, regClass, &output[index]);
			case .RootConstrainSelectedInstOperands, .ConstrainSelectedInstOperands:
				let output = mOuts[(command == .RootConstrainSelectedInstOperands) ? 0 : ReadIndex(ref position)];
				GISel.ConstrainSelectedInstRegOperands(output, mInstrInfo, mRegisterInfo, mBanks);
			case .MergeMemOperands:
				let output = mOuts[ReadIndex(ref position)];
				let count = (int)mTable[position++];
				for (int i < count)
				{
					for (let memory in mInsts[ReadIndex(ref position)].MemOperands)
						output.With(memory, mFunc);
				}
			case .MakeTempReg:
				let index = ReadIndex(ref position);
				let type = (int8)mTable[position++];
				while (mTemps.Count <= index)
					mTemps.Add(.None);
				mTemps[index] = mRegInfo.CreateGeneric(mTypeObjects[type]);
			case .Coverage:
				Read(ref position, 4);
			case .EraseRootFromParent_Done:
				root.Erase();
				Render(root, flags, noFPException);
				return true;
			case .Done:
				Render(root, flags, noFPException);
				return true;
			default:
				Runtime.FatalError("the match table has a command that is not supported");
			}
		}
	}
}
