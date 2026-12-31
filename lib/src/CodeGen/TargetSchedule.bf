// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/TargetSchedule.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Answers questions about latencies and resources with the scheduling model of the processor.
class TargetSchedModel
{
	public readonly MCSchedModel mModel;
	readonly TargetSubtargetInfo mSubtarget;
	readonly TargetInstrInfo mInstrInfo;
	/// By resource: how much a cycle of one of its units is worth. Counts of resources with these factors can be compared.
	public readonly int32[] mResourceFactors ~ delete _;
	public readonly int32 mMicroOpFactor;
	/// What a cycle is worth.
	public readonly int32 mLatencyFactor;

	public this(TargetSubtargetInfo subtarget)
	{
		mSubtarget = subtarget;
		mModel = subtarget.SchedModel;
		mInstrInfo = subtarget.InstrInfo;
		var multiple = mModel.mIssueWidth;
		for (let resource in mModel.mResources)
		{
			if ((resource != null) && (resource.mNumUnits > 0))
				multiple = multiple / GreatestCommonDivisor(multiple, resource.mNumUnits) * resource.mNumUnits;
		}
		mLatencyFactor = multiple;
		mMicroOpFactor = multiple / mModel.mIssueWidth;
		mResourceFactors = new .[mModel.mResources.Count];
		for (int i < mResourceFactors.Count)
		{
			let units = mModel.mResources[i]?.mNumUnits ?? 0;
			mResourceFactors[i] = (units != 0) ? multiple / units : 0;
		}
	}

	static int32 GreatestCommonDivisor(int32 a, int32 b) => (b == 0) ? a : GreatestCommonDivisor(b, a % b);

	public bool HasClasses => mModel.HasClasses && CodeGenTuning.sUsesSchedModel;

	/// Null if the model does not know the instruction.
	public MCSchedClass GetClass(MachineInstr inst)
	{
		if (!HasClasses)
			return null;
		var result = mModel.GetClass(mModel.mOpcodeClasses[inst.Opcode]);
		while (result?.mVariants != null)
		{
			int32 next = 0;
			for (let variant in result.mVariants)
			{
				if (!mSubtarget.HoldsSchedPredicate(variant.mCondition, inst))
					continue;
				next = variant.mClass;
				break;
			}
			result = mModel.GetClass(next);
		}
		return result;
	}

	/// The class is that of the instruction.
	public int32 GetNumMicroOps(MachineInstr inst, MCSchedClass schedClass) => (schedClass != null) ? schedClass.mNumMicroOps : inst.IsTransient ? 0 : 1;

	int32 GetDefaultLatency(MachineInstr inst)
	{
		if (inst.IsTransient)
			return 0;
		if (inst.MayLoad)
			return mModel.mLoadLatency;
		return mInstrInfo.IsHighLatencyDef(inst.Opcode) ? mModel.mHighLatency : 1;
	}

	/// Latencies that are not known are taken as long.
	static int32 Cap(int32 cycles) => (cycles >= 0) ? cycles : 1000;

	public int32 GetLatency(MachineInstr inst)
	{
		if (inst.IsBundle)
			return 1;
		let schedClass = GetClass(inst);
		return (schedClass != null) ? Cap(schedClass.Latency) : GetDefaultLatency(inst);
	}

	/// How long it takes from the start of an instruction until one that uses its result can start. The user may be null.
	public int32 GetOperandLatency(MachineInstr def, int defOperand, MachineInstr user, int useOperand)
	{
		let schedClass = GetClass(def);
		int number = 0;
		for (int i < defOperand)
		{
			if (def.mOperands[i].IsReg && def.mOperands[i].IsDef)
				number++;
		}
		if ((schedClass == null) || (number >= schedClass.mLatencies.Count))
			return GetDefaultLatency(def);
		let (cycles, write) = schedClass.mLatencies[number];
		let latency = Cap(cycles);
		if (user == null)
			return latency;
		let userClass = GetClass(user);
		if ((userClass == null) || userClass.mReadAdvances.IsEmpty)
			return latency;
		int use = 0;
		for (int i < useOperand)
		{
			let operand = ref user.mOperands[i];
			if (operand.IsReg && operand.ReadsReg && !operand.IsDef)
				use++;
		}
		return Math.Max(latency - userClass.GetReadAdvance(use, write), 0);
	}

	/// How long it takes from the start of an instruction until a later one can start that defines the same register.
	public int32 GetOutputLatency(MachineInstr def)
	{
		if (!mModel.IsOutOfOrder)
			return 1;
		let schedClass = GetClass(def);
		if (schedClass != null)
		{
			for (let write in schedClass.mWrites)
			{
				if (mModel.mResources[write.mResource].mBufferSize == 0)
					return 1;
			}
		}
		return 0;
	}
}
