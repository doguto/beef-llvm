// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/TargetLowering.h (TargetLowering) and llvm/lib/CodeGen/SelectionDAG/TargetLowering.cpp
using System;
using BeefLLVM.ADT;
using BeefLLVM.Support;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// How a target lowers IR to a SelectionDAG and makes the graph legal.
abstract class TargetLowering : TargetLoweringBase
{
	public this(TargetMachine machine, MCRegisterInfo registerInfo) : base(machine, registerInfo)
	{
	}

	// Questions about costs and what the target has. The answers here are those of a target that says nothing.

	public virtual bool HasVectorBlend => false;
	public virtual bool IsSExtCheaperThanZExt(EVT from, EVT to) => false;
	/// Whether zeros extend a value for free.
	public virtual bool IsZExtFree(EVT from, EVT to) => false;
	/// Whether an offset can be part of the address of a symbol.
	/// The register for llvm.read_register and llvm.write_register, or none.
	public virtual Register GetRegisterByName(StringView name, EVT type, MachineFunction func) => Runtime.FatalError("Named registers not implemented for this target");
	public virtual bool IsOffsetFoldingLegal(GlobalAddressSDNode address) => mTM.ShouldAssumeDSOLocal(address.mGlobal) && !mTM.IsPositionIndependent;
	public virtual bool IsVScaleKnownToBeAPowerOfTwo => false;
	/// The preferred order of a node, .None for that of the scheduler.
	public virtual SchedPreference GetSchedulingPreference(SDNode node) => .None;
	/// What a function with the strictfp attribute may change at a call.
	public virtual Span<MCRegister> GetRoundingControlRegisters() => .();
	/// For instructions with HasPostISelHook, right after they were made.
	public virtual void AdjustInstrPostInstrSelection(MachineInstr inst, SDNode node) =>
		CodeGenError.Fatal("an instruction asks for a post-isel hook that the target does not have");
	/// How atomic operations extend results that are narrower than the register.
	public virtual int32 ExtendForAtomicOps => ISD.ZERO_EXTEND;

	// What is known about values. A target answers for its own nodes and intrinsics.

	/// The constant that a load gets from the constant pool.
	public virtual Constant GetTargetConstantFromLoad(LoadSDNode load) => null;
	public virtual void ComputeKnownBitsForTargetNode(SDValue op, ref KnownBits known, APInt demanded, SelectionDAG dag, int depth) => known.ResetAll();
	public virtual void ComputeKnownBitsForFrameIndex(int index, ref KnownBits known, MachineFunction func) =>
		known.mZero.SetLowBits(APInt(64, func.mFrame[index].mAlign).LogBase2);
	public virtual int ComputeNumSignBitsForTargetNode(SDValue op, APInt demanded, SelectionDAG dag, int depth) => 1;
	public virtual bool IsSplatValueForTargetNode(SDValue op, APInt demanded, ref APInt undefs, SelectionDAG dag, int depth) => false;
	public virtual bool IsKnownNeverNaNForTargetNode(SDValue op, APInt demanded, SelectionDAG dag, bool isSignaling, int depth) => false;
	public virtual bool CanCreateUndefOrPoisonForTargetNode(SDValue op, APInt demanded, SelectionDAG dag, bool poisonOnly, bool considerFlags, int depth) => true;
	public virtual bool IsGuaranteedNotToBeUndefOrPoisonForTargetNode(SDValue op, APInt demanded, SelectionDAG dag, bool poisonOnly, int depth)
	{
		if (CanCreateUndefOrPoisonForTargetNode(op, demanded, dag, poisonOnly, true, depth))
			return false;
		for (let operand in op.mNode.Operands)
		{
			if (!dag.IsGuaranteedNotToBeUndefOrPoison(operand, poisonOnly, depth + 1))
				return false;
		}
		return true;
	}
}
