// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/CodeMetrics.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// Sums up what stands in the way of copying code, and its size.
struct CodeMetrics
{
	public enum ConvergenceKind
	{
		case None, Controlled, ExtendedLoop, Uncontrolled;
	}

	public bool mCannotDuplicate, mIsRecursive;
	public ConvergenceKind mConvergence;
	public int mNumInsts, mNumCalls, mNumInlineCandidates;

	/// The loop is the one around the code, if there is one.
	public void Add(BasicBlock block, HashSet<Value> ephemerals, bool prepareForLTO = false, Loop loop = null) mut
	{
		for (let inst in block.Instructions)
		{
			if (ephemerals.Contains(inst))
				continue;
			if (let call = inst as CallBase)
				AddCall(call, prepareForLTO, loop) ;
			if (inst.mType.IsToken && !IsConvergenceControl(inst) && inst.IsUsedOutsideOfBlock(block))
				mCannotDuplicate = true;
			mNumInsts += GetSize(inst);
		}
		mCannotDuplicate |= block.Terminator.mOpcode == .IndirectBr;
	}

	void AddCall(CallBase call, bool prepareForLTO, Loop loop) mut
	{
		if (let func = call.CalledFunction)
		{
			let isLowered = IsLoweredToCall(func);
			if (isLowered && !call.HasFnAttr(.NoInline) && (prepareForLTO || (func.mLinkage.IsLocal && func.HasOneUse)))
				mNumInlineCandidates++;
			mIsRecursive |= func == call.Func;
			if (isLowered)
				mNumCalls++;
		}
		else if (!(call.Callee is InlineAsm))
			mNumCalls++;
		mCannotDuplicate |= call.CannotDuplicate;
		if ((mConvergence > .Controlled) || !call.IsConvergent)
			return;
		if (!IsConvergenceControl(call) && !HasControlToken(call))
			mConvergence = .Uncontrolled;
		else
		{
			mConvergence = .Controlled;
			if ((loop == null) || !IsConvergenceControl(call))
				return;
			for (let use in call.Uses)
			{
				if (!loop.Contains(((Instruction)use.mUser).mParent))
					mConvergence = .ExtendedLoop;
			}
		}
	}

	static bool HasControlToken(CallBase call)
	{
		if (call.mBundles == null)
			return false;
		for (let bundle in call.mBundles)
		{
			if (bundle.mTag == "convergencectrl")
				return true;
		}
		return false;
	}

	static bool IsConvergenceControl(Instruction inst)
	{
		switch ((inst as CallBase)?.IntrinsicID)
		{
		case .ExperimentalConvergenceAnchor, .ExperimentalConvergenceEntry, .ExperimentalConvergenceLoop: return true;
		default: return false;
		}
	}

	/// Whether a call of the function stays one, as far as its name tells.
	public static bool IsLoweredToCall(IRFunction func)
	{
		if (func.mIntrinsic != null)
			return false;
		if (func.mLinkage.IsLocal || !func.HasName)
			return true;
		var name = func.Name;
		switch (name)
		{
		case "exp10", "exp10f", "exp10l", "pow", "powf", "powl", "exp2", "exp2l", "exp2f", "floor", "floorf", "ceil", "round", "ffs", "ffsl", "abs",
			"labs", "llabs": return false;
		}
		if (name.EndsWith('f') || name.EndsWith('l'))
			name.RemoveFromEnd(1);
		switch (name)
		{
		case "copysign", "fabs", "fmin", "fmax", "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh", "sqrt": return false;
		default: return true;
		}
	}

	/// The size of an instruction compared to a simple one, for a target without special knowledge.
	/// (TargetTransformInfoImplCRTPBase::getInstructionCost)
	public static int GetSize(Instruction inst)
	{
		let layout = inst.mParent.mFunc.mModule.mDataLayout;
		switch (inst.mOpcode)
		{
		case .PHI, .ExtractValue, .Freeze: return 0;
		case .Alloca: return ((AllocaInst)inst).IsStatic ? 0 : 1;
		case .UDiv, .SDiv, .URem, .SRem, .FDiv, .FRem: return 4;
		case .Call, .Invoke, .CallBr:
			let call = (CallBase)inst;
			if (call.CalledFunction?.mIntrinsic == null)
				return call.mNumArgs + 1;
			switch (call.IntrinsicID)
			{
			case .Annotation, .Assume, .Sideeffect, .Pseudoprobe, .ArithmeticFence, .InvariantStart, .InvariantEnd, .LaunderInvariantGroup,
				.StripInvariantGroup, .IsConstant, .LifetimeStart, .LifetimeEnd, .ExperimentalNoaliasScopeDecl, .Objectsize, .PtrAnnotation,
				.VarAnnotation, .ExperimentalGcResult, .ExperimentalGcRelocate, .ThreadlocalAddress: return 0;
			default: return 1;
			}
		case .GetElementPtr:
			let gep = (GetElementPtrInst)inst;
			var offset = APInt(layout.IndexBits(gep.GetOperand(0).mType.ScalarType.AddressSpace), 0);
			return (!(gep.GetOperand(0).StripPointerCasts() is GlobalValue) && gep.AccumulateConstantOffset(layout, ref offset) && offset.IsZero) ? 0 : 1;
		case .Trunc: return !inst.mType.IsScalableVector && layout.IsLegalInteger((int)layout.SizeInBits(inst.mType)) ? 0 : 1;
		case .BitCast: return (inst.mType == inst.GetOperand(0).mType) ? 0 : 1;
		case .PtrToInt, .IntToPtr:
			let number = (inst.mOpcode == .PtrToInt) ? inst.mType : inst.GetOperand(0).mType;
			let pointer = (inst.mOpcode == .PtrToInt) ? inst.GetOperand(0).mType : inst.mType;
			let bits = number.ScalarSizeInBits, pointerBits = layout.PointerBits(pointer.ScalarType.AddressSpace);
			return (layout.IsLegalInteger(bits) && ((inst.mOpcode == .PtrToInt) ? (bits >= pointerBits) : (bits <= pointerBits))) ? 0 : 1;
		default: return 1;
		}
	}

	/// Finds the values in the loop, or in the whole function without one, that are only computed for assumptions.
	public static void GetEphemeralValues(Loop loop, AssumptionCache assumptions, HashSet<Value> result)
	{
		let visited = scope HashSet<Value>();
		let work = scope List<Instruction>();
		void AddOperands(Instruction inst)
		{
			for (int i < inst.NumOperands)
			{
				let operand = inst.GetOperand(i) as Instruction;
				if ((operand != null) && visited.Add(operand) && !operand.MayHaveSideEffects && !operand.IsTerminator)
					work.Add(operand);
			}
		}
		for (let assume in assumptions.GetAssumptions(.. scope .()))
		{
			if (((loop == null) || loop.Contains(assume.mParent)) && result.Add(assume))
				AddOperands(assume);
		}
		for (int i = 0; i < work.Count; i++)
		{
			let inst = work[i];
			bool isEphemeral = true;
			for (let use in inst.Uses)
				isEphemeral &= (use.mUser is Instruction) && result.Contains((Instruction)use.mUser);
			if (!isEphemeral)
				continue;
			result.Add(inst);
			AddOperands(inst);
		}
	}
}
