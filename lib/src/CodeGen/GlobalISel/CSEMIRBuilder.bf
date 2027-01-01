// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/GlobalISel/CSEMIRBuilder.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Uses instructions of the block again instead of making the same ones, and folds constants.
class CSEMIRBuilder : MachineIRBuilder
{
	public this()
	{
	}
	public this(MachineFunction func) : base(func)
	{
	}

	/// Whether an instruction stands in front of another one of its block, which is null for the end.
	bool Dominates(MachineInstr a, MachineInstr b)
	{
		if (b == null)
			return true;
		var inst = a.mParent.mFirst;
		while ((inst != a) && (inst != b))
			inst = inst.NextBundle;
		return inst == a;
	}

	/// An instruction with the profile, which is made to stand in front of the place of the builder, or null.
	MachineInstr GetDominatingInstrForID(GISelProfile profile)
	{
		let inst = mCSEInfo.Find(profile);
		if (inst == null)
			return null;
		if (inst == mPosition)
		{
			// Move the insert point ahead of the instruction so any future uses of this builder will have the def ready.
			SetInsertPt(mBlock, inst.NextBundle);
		}
		else if (!Dominates(inst, mPosition))
		{
			inst.mDebugLoc = DebugInfo.GetMergedLocation(mDebugLoc, inst.mDebugLoc);
			mBlock.Splice(mPosition, mBlock, inst, inst.NextBundle);
		}
		return inst;
	}

	bool CanPerformCSEForOpc(int opcode) => (mCSEInfo != null) && mCSEInfo.ShouldCSE(opcode);

	void ProfileDstOp(DstOp op, GISelProfile profile)
	{
		switch (op.mKind)
		{
		case .Class: profile.AddType(op.mRegClass);
		case .Reg: profile.AddRegister(op.Reg);
		case .Type: profile.AddType(op.GetType(mRegInfo));
		case .Attributes: profile.AddType(op.Attributes);
		}
	}

	void ProfileSrcOp(SrcOp op, GISelProfile profile)
	{
		switch (op.mKind)
		{
		case .Imm: profile.AddImmediate(op.Imm);
		case .Predicate: profile.AddImmediate((int64)op.Predicate);
		case .Reg: profile.AddOperand(.Use(op.Reg));
		}
	}

	MachineInstr MemoizeMI(MachineInstr inst)
	{
		mCSEInfo.Insert(inst);
		return inst;
	}

	/// Whether an instruction that is there already can give the results. A copy to a single register always works.
	static bool CheckCopyToDefsPossible(Span<DstOp> dsts)
	{
		if (dsts.Length == 1)
			return true;
		for (let dst in dsts)
		{
			if ((dst.mKind != .Type) && (dst.mKind != .Class))
				return false;
		}
		return true;
	}

	MachineInstr GenerateCopiesIfRequired(Span<DstOp> dsts, MachineInstr inst)
	{
		if ((dsts.Length == 1) && (dsts[0].mKind == .Reg))
			return BuildCopy(dsts[0].Reg, inst[0].Reg);
		// Merge the debug location we wanted to emit into the instruction we're CSE'ing with. Debug locations are not part of the profile.
		if (mDebugLoc != null)
		{
			mObserver?.ChangingInstr(inst);
			inst.mDebugLoc = DebugInfo.GetMergedLocation(inst.mDebugLoc, mDebugLoc);
			mObserver?.ChangedInstr(inst);
		}
		return inst;
	}

	public override MachineInstr BuildInstr(int opc, Span<DstOp> dstOps, Span<SrcOp> srcOps, MachineInstr.Flags flag = .None)
	{
		switch (opc)
		{
		case TargetOpcode.G_ICMP:
			let srcTy = srcOps[1].GetType(mRegInfo);
			let dstTy = dstOps[0].GetType(mRegInfo);
			let boolExtOp = GetBoolExtOp(srcTy.IsVector, false);
			let csts = scope List<APInt>();
			if (GISel.ConstantFoldICmp(srcOps[0].Predicate, srcOps[1].Reg, srcOps[2].Reg, dstTy.ScalarBits, boolExtOp, mRegInfo, csts))
			{
				if (srcTy.IsVector)
					return BuildBuildVectorConstant(dstOps[0], csts);
				return BuildConstant(dstOps[0], csts[0]);
			}
		case TargetOpcode.G_ADD, TargetOpcode.G_PTR_ADD, TargetOpcode.G_AND, TargetOpcode.G_ASHR, TargetOpcode.G_LSHR, TargetOpcode.G_MUL, TargetOpcode.G_OR,
			TargetOpcode.G_SHL, TargetOpcode.G_SUB, TargetOpcode.G_XOR, TargetOpcode.G_UDIV, TargetOpcode.G_SDIV, TargetOpcode.G_UREM, TargetOpcode.G_SREM,
			TargetOpcode.G_SMIN, TargetOpcode.G_SMAX, TargetOpcode.G_UMIN, TargetOpcode.G_UMAX:
			// Try to constant fold these.
			let srcTy = srcOps[0].GetType(mRegInfo);
			if ((opc == TargetOpcode.G_PTR_ADD) && DataLayout.IsNonIntegral(srcTy.AddressSpace))
				break;
			if (srcTy.IsVector)
			{
				// Try to constant fold vector constants.
				let vecCst = scope List<APInt>();
				if (GISel.ConstantFoldVectorBinop(opc, srcOps[0].Reg, srcOps[1].Reg, mRegInfo, vecCst))
					return BuildBuildVectorConstant(dstOps[0], vecCst);
				break;
			}
			let cst = GISel.ConstantFoldBinOp(opc, srcOps[0].Reg, srcOps[1].Reg, mRegInfo);
			if (cst.HasValue)
				return BuildConstant(dstOps[0], cst.Value);
		case TargetOpcode.G_FADD, TargetOpcode.G_FSUB, TargetOpcode.G_FMUL, TargetOpcode.G_FDIV, TargetOpcode.G_FREM, TargetOpcode.G_FMINNUM,
			TargetOpcode.G_FMAXNUM, TargetOpcode.G_FMINNUM_IEEE, TargetOpcode.G_FMAXNUM_IEEE, TargetOpcode.G_FMINIMUM, TargetOpcode.G_FMAXIMUM,
			TargetOpcode.G_FCOPYSIGN:
			// Try to constant fold these.
			let cst = GISel.ConstantFoldFPBinOp(opc, srcOps[0].Reg, srcOps[1].Reg, mRegInfo);
			if (cst.HasValue)
				return BuildFConstant(dstOps[0], cst.Value);
		case TargetOpcode.G_SEXT_INREG:
			let dst = dstOps[0];
			let src0 = srcOps[0];
			let src1 = srcOps[1];
			let maybeCst = GISel.ConstantFoldExtOp(opc, src0.Reg, (uint64)src1.Imm, mRegInfo);
			if (maybeCst.HasValue)
				return BuildConstant(dst, maybeCst.Value);
		case TargetOpcode.G_SITOFP, TargetOpcode.G_UITOFP:
			// Try to constant fold these.
			let cst = GISel.ConstantFoldIntToFloat(opc, dstOps[0].GetType(mRegInfo), srcOps[0].Reg, mRegInfo);
			if (cst.HasValue)
				return BuildFConstant(dstOps[0], cst.Value);
		case TargetOpcode.G_CTLZ, TargetOpcode.G_CTTZ:
			let maybeCsts = scope List<int>();
			if (!GISel.ConstantFoldCountZeros(srcOps[0].Reg, mRegInfo, opc == TargetOpcode.G_CTLZ, maybeCsts))
				break;
			if (maybeCsts.Count == 1)
				return BuildConstant(dstOps[0], maybeCsts[0]);
			// This was a vector constant. Build a G_BUILD_VECTOR for them.
			let constantRegs = scope List<Register>();
			let vecTy = dstOps[0].GetType(mRegInfo);
			for (let cst in maybeCsts)
				constantRegs.Add(BuildConstant(vecTy.ScalarType, cst)[0].Reg);
			return BuildBuildVector(dstOps[0], constantRegs);
		default:
			break;
		}
		if (!CanPerformCSEForOpc(opc))
			return base.BuildInstr(opc, dstOps, srcOps, flag);
		// If we can CSE this instruction, but involves generating copies to multiple regs, give up. This frequently happens to UNMERGEs.
		if (!CheckCopyToDefsPossible(dstOps))
		{
			let inst = base.BuildInstr(opc, dstOps, srcOps, flag);
			// CSEInfo would have tracked this instruction. Remove it from the temporary insts.
			mCSEInfo.HandleRemoveInst(inst);
			return inst;
		}
		let profile = scope GISelProfile(mRegInfo);
		profile.Start(mBlock, opc);
		for (let dst in dstOps)
			ProfileDstOp(dst, profile);
		for (let src in srcOps)
			ProfileSrcOp(src, profile);
		profile.AddFlags(flag);
		let found = GetDominatingInstrForID(profile);
		if (found != null)
			return GenerateCopiesIfRequired(dstOps, found);
		return MemoizeMI(base.BuildInstr(opc, dstOps, srcOps, flag));
	}

	MachineInstr FindConstant(int opcode, DstOp result, MachineOperand value)
	{
		let profile = scope GISelProfile(mRegInfo);
		profile.Start(mBlock, opcode);
		ProfileDstOp(result, profile);
		profile.AddOperand(value);
		let found = GetDominatingInstrForID(profile);
		return (found != null) ? GenerateCopiesIfRequired(scope DstOp[](result), found) : null;
	}

	public override MachineInstr BuildConstant(DstOp result, ConstantInt value)
	{
		if (!CanPerformCSEForOpc(TargetOpcode.G_CONSTANT))
			return base.BuildConstant(result, value);
		// For vectors, CSE the element only for now.
		let type = result.GetType(mRegInfo);
		if (type.IsVector)
			return BuildSplatBuildVector(result, BuildConstant(type.Element, value));
		return FindConstant(TargetOpcode.G_CONSTANT, result, .CImm(value)) ?? MemoizeMI(base.BuildConstant(result, value));
	}

	public override MachineInstr BuildFConstant(DstOp result, ConstantFP value)
	{
		if (!CanPerformCSEForOpc(TargetOpcode.G_FCONSTANT))
			return base.BuildFConstant(result, value);
		// For vectors, CSE the element only for now.
		let type = result.GetType(mRegInfo);
		if (type.IsVector)
			return BuildSplatBuildVector(result, BuildFConstant(type.Element, value));
		return FindConstant(TargetOpcode.G_FCONSTANT, result, .FPImm(value)) ?? MemoizeMI(base.BuildFConstant(result, value));
	}
}
