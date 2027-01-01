// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (what the builder of graphs asks)
using System;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	const int cBrMergingBaseCost = 2;
	const int cBrMergingCcmpBias = 6;
	const int cBrMergingLikelyBias = 0;
	const int cBrMergingUnlikelyBias = -1;

	public override CondMergingParams GetJumpConditionMergingParams(bool isAnd, Value lhs, Value rhs)
	{
		var baseCost = cBrMergingBaseCost;
		// Conditional comparisons merge better.
		if (mSubtarget.HasCCMP)
			baseCost += cBrMergingCcmpBias;
		bool IsEqual(Value value) => ((value as CmpInst)?.mOpcode == .ICmp) && (((CmpInst)value).mPredicate == .IEQ);
		if (IsEqual(lhs) && IsEqual(rhs))
		{
			// a == b && a == c is fast here.
			if (isAnd)
				baseCost++;
			// An or of == does not become an operation with bits, unlike one of !=.
			else if (!mSubtarget.HasCCMP)
				return .(-1, -1, -1);
		}
		return .(baseCost, cBrMergingLikelyBias, cBrMergingUnlikelyBias);
	}

	public override MachineJumpTableInfo.EntryKind GetJumpTableEncoding()
	{
		// Offsets from the GOT.
		if (mSubtarget.IsPICStyleGOT)
			return .Custom32;
		// The text can be too large for 32 bits.
		if (mTM.IsPositionIndependent && (mTM.mCodeModel == .Large) && !mSubtarget.IsTargetCOFF)
			return .LabelDifference64;
		return base.GetJumpTableEncoding();
	}

	public override bool IsFMAFasterThanFMulAndFAdd(MachineFunction func, EVT type)
	{
		if (mSubtarget.UseSoftFloat || !(mSubtarget.HasFMA || mSubtarget.HasFMA4))
			return false;
		let scalar = type.Scalar;
		return (scalar == MVT.f32) || (scalar == MVT.f64) || ((scalar == MVT.f16) && mSubtarget.HasFP16);
	}

	public override MVT HasFastEqualityCompare(int bits)
	{
		let type = MVT.Integer(bits);
		if ((type != .Invalid) && IsTypeLegal(type))
			return type;
		// PMOVMSKB can handle this.
		if ((bits == 128) && IsTypeLegal(MVT.v16i8))
			return .v16i8;
		if ((bits == 256) && IsTypeLegal(MVT.v32i8))
			return .v32i8;
		return .Invalid;
	}

	/// In "call $1" and "jmp $1", the operand is an address and not a place in memory that holds one.
	public override bool IsInlineAsmTargetBranch(StringView text, int operandNo)
	{
		let plain = scope $" ${operandNo}";
		let withModifier = scope $" ${{{operandNo}:";
		for (let line in text.Split("\n\t"))
		{
			var index = line.EndsWith(plain) ? (line.Length - plain.Length) : -1;
			if (index < 0)
				index = line.IndexOf(scope $"{plain},");
			if (index < 0)
				index = line.IndexOf(withModifier);
			if (index < 0)
				continue;
			// Remove the operand and the label. The mnemonic can have the size of an operand behind it.
			var name = line.Substring(0, index);
			name = name.Substring(name.LastIndexOf(':') + 1);
			int length = 0;
			while ((length < name.Length) && name[length].IsLetter)
				length++;
			name = name.Substring(0, length);
			return name.Equals("call", true) || name.Equals("jmp", true);
		}
		return false;
	}

	/// The flags of 0 - mask for a vector of one i1.
	static SDValue GetFlagsOfCmpZeroFori1(SelectionDAG dag, SDLoc loc, SDValue mask)
	{
		let value = dag.GetZExtOrTrunc(dag.GetBitcast(MVT.i1, mask), loc, MVT.i8);
		return dag.GetNode(X86ISD.SUB, loc, dag.GetVTList(MVT.i8, MVT.i32), SDValue[?](dag.GetConstant(0, loc, MVT.i8), value)).GetValue(1);
	}

	/// Makes a CFCMOV that loads.
	public override SDValue VisitMaskedLoad(SelectionDAG dag, SDLoc loc, SDValue chain, MachineMemOperand mmo, out SDValue load, SDValue pointer, SDValue passThru, SDValue mask)
	{
		let type = passThru.Type.Scalar;
		let types = dag.GetVTList(type, MVT.Other);
		let scalar = passThru.IsUndef ? dag.GetConstant(0, loc, type) : dag.GetBitcast(type, passThru);
		let flags = GetFlagsOfCmpZeroFori1(dag, loc, mask);
		let condition = dag.GetTargetConstant((uint64)X86.COND_NE, loc, MVT.i8);
		load = dag.GetMemIntrinsicNode(X86ISD.CLOAD, loc, types, SDValue[?](chain, pointer, scalar, condition, flags), type, mmo);
		return dag.GetBitcast(passThru.Type, load);
	}

	public override SDValue VisitMaskedStore(SelectionDAG dag, SDLoc loc, SDValue chain, MachineMemOperand mmo, SDValue pointer, SDValue value, SDValue mask)
	{
		let type = value.Type.Scalar;
		let types = dag.GetVTList(MVT.Other);
		let scalar = dag.GetBitcast(type, value);
		let flags = GetFlagsOfCmpZeroFori1(dag, loc, mask);
		let condition = dag.GetTargetConstant((uint64)X86.COND_NE, loc, MVT.i8);
		return dag.GetMemIntrinsicNode(X86ISD.CSTORE, loc, types, SDValue[?](chain, scalar, pointer, condition, flags), type, mmo);
	}

	public override Register GetExceptionPointerRegister(Constant personality) => .((EHPersonality.Classify(personality) == .CoreCLR) ?
		(mSubtarget.IsTarget64BitLP64 ? X86.RDX : X86.EDX) : (mSubtarget.IsTarget64BitLP64 ? X86.RAX : X86.EAX));
	public override bool NeedsFixedCatchObjects => mSubtarget.IsTargetWin64;
	public override Register GetExceptionSelectorRegister(Constant personality) =>
		// Funclet personalities don't use selectors (the runtime does the selection).
		EHPersonality.Classify(personality).IsFunclet ? default(Register) : Register(mSubtarget.IsTarget64BitLP64 ? X86.RDX : X86.EDX);
}
