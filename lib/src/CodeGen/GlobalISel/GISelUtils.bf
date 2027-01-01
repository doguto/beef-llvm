// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/GlobalISel/Utils.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// An integer constant and the register that has it.
struct ValueAndVReg
{
	public APInt mValue;
	public Register mVReg;

	public this(APInt value, Register register)
	{
		mValue = value;
		mVReg = register;
	}
}

struct FPValueAndVReg
{
	public APFloat mValue;
	public Register mVReg;

	public this(APFloat value, Register register)
	{
		mValue = value;
		mVReg = register;
	}
}

struct DefinitionAndSourceRegister
{
	public MachineInstr mMI;
	public Register mReg;

	public this(MachineInstr inst, Register register)
	{
		mMI = inst;
		mReg = register;
	}
}

enum UndefPoisonKind
{
	case PoisonOnly = 1, UndefOnly = 2, UndefOrPoison = 3;
}

/// Functions that the passes of GlobalISel share.
static class GISel
{
	/// -pass-remarks-missed: whether to say on the standard error output what cannot be compiled this way if that does not end the program.
	public static bool sRemarks;

	/// Marks a function that cannot be compiled this way. Ends the program unless there is another way.
	public static void ReportFailure(MachineFunction mf, StringView message, MachineInstr inst = null)
	{
		mf.SetProperty(.FailedISel);
		let isFatal = mf.TargetMachine.mOptions.mGlobalISelAbort;
		if (!isFatal && !sRemarks)
			return;
		let text = scope String(message);
		if (inst != null)
		{
			text.Append(": ");
			MIRPrinter.PrintInst(inst, text);
		}
		text.AppendF($" (in function: {mf.mSource.Name})");
		if (isFatal)
			CodeGenError.Fatal(text);
		Console.Error.WriteLine(scope $"remark: <unknown>:0:0: {text}");
	}

	/// The flags that a machine instruction for an instruction of the IR can have. (MachineInstr::copyFlagsFromInstruction)
	public static MachineInstr.Flags CopyFlags(Instruction inst)
	{
		MachineInstr.Flags result = .None;
		let flags = inst.mFlags;
		void Take(InstFlags flag, MachineInstr.Flags machineFlag)
		{
			if ((flags & flag) != 0)
				result |= machineFlag;
		}
		// An instruction only has flags that its opcode allows, but fast-math flags stay unused if the type is not a floating-point one.
		Take(.NSW, .NoSWrap);
		Take(.NUW, .NoUWrap);
		Take(.NUSW, .NoUSWrap);
		Take(.InBounds, .InBounds);
		Take(.InBounds, .NoUSWrap);
		Take(.NonNeg, .NonNeg);
		Take(.Disjoint, .Disjoint);
		Take(.SameSign, .SameSign);
		Take(.Exact, .IsExact);
		if (inst.IsFPMathOperator)
		{
			Take(.NoNaNs, .FmNoNans);
			Take(.NoInfs, .FmNoInfs);
			Take(.NoSignedZeros, .FmNsz);
			Take(.AllowReciprocal, .FmArcp);
			Take(.AllowContract, .FmContract);
			Take(.ApproxFunc, .FmAfn);
			Take(.Reassoc, .FmReassoc);
		}
		if (inst.GetMetadata((.)MDKind.Unpredictable) != null)
			result |= .Unpredictable;
		return result;
	}

	static bool HasUndefElement(Span<int32> mask)
	{
		for (let element in mask)
		{
			if (element < 0)
				return true;
		}
		return false;
	}

	public static IRType GetFPType(Context context, FloatKind kind)
	{
		for (let type in IRType[?](context.GetSimple(.Half), context.GetSimple(.BFloat), context.FloatType, context.DoubleType, context.GetSimple(.X86FP80),
			context.GetSimple(.FP128), context.GetSimple(.PPCFP128)))
		{
			if (type.FloatKind == kind)
				return type;
		}
		Runtime.FatalError("no type has these floating point numbers");
	}

	public static uint64 Gcd(uint64 a, uint64 b)
	{
		var a, b;
		while (b != 0)
			(a, b) = (b, a % b);
		return a;
	}

	public static FloatKind FloatKindOf(LLT type)
	{
		switch (type.ScalarBits)
		{
		case 16: return .Half;
		case 32: return .Single;
		case 64: return .Double;
		case 80: return .X87Extended;
		case 128: return .Quad;
		default: Runtime.FatalError("Invalid FP type size.");
		}
	}

	public static bool CanReplaceReg(Register dstReg, Register srcReg, MachineRegisterInfo mri)
	{
		// Give up if either DstReg or SrcReg is a physical register, or if the types don't match.
		if (dstReg.IsPhysical || srcReg.IsPhysical || (mri.GetType(dstReg) != mri.GetType(srcReg)))
			return false;
		// Replace if either DstReg has no constraints or the register constraints match.
		let dstClass = mri.GetClass(dstReg), srcClass = mri.GetClass(srcReg);
		let dstBank = mri.GetBank(dstReg);
		if (((dstClass == null) && (dstBank == null)) || ((dstClass == srcClass) && (dstBank == mri.GetBank(srcReg))))
			return true;
		// Otherwise match if the Src is already a regclass that is covered by the Dst RegBank.
		return (dstBank != null) && (srcClass != null) && dstBank.Covers(srcClass);
	}

	static ValueAndVReg? LookThrough(Register vReg, MachineRegisterInfo mri, bool lookThroughInstrs, bool lookThroughAnyExt, bool takesFloat)
	{
		var vReg;
		let seenOpcodes = scope List<(int opcode, int bits)>();
		MachineInstr mi;
		while (true)
		{
			mi = mri.GetVirtualDef(vReg);
			if (mi == null)
				return null;
			if ((mi.Opcode == TargetOpcode.G_CONSTANT) || (takesFloat && (mi.Opcode == TargetOpcode.G_FCONSTANT)))
				break;
			if (!lookThroughInstrs)
				return null;
			switch (mi.Opcode)
			{
			case TargetOpcode.G_ANYEXT, TargetOpcode.G_TRUNC, TargetOpcode.G_SEXT, TargetOpcode.G_ZEXT:
				if ((mi.Opcode == TargetOpcode.G_ANYEXT) && !lookThroughAnyExt)
					return null;
				seenOpcodes.Add((mi.Opcode, mri.GetType(mi[0].Reg).Bits));
				vReg = mi[1].Reg;
			case TargetOpcode.COPY:
				vReg = mi[1].Reg;
				if (vReg.IsPhysical)
					return null;
			case TargetOpcode.G_INTTOPTR:
				vReg = mi[1].Reg;
			default:
				return null;
			}
		}
		var value = mi[1].IsCImm ? mi[1].CImm.mValue : mi[1].FPImm.mValue.mBits;
		for (int i = seenOpcodes.Count - 1; i >= 0; i--)
		{
			let (opcode, bits) = seenOpcodes[i];
			switch (opcode)
			{
			case TargetOpcode.G_TRUNC: value = value.Trunc(bits);
			case TargetOpcode.G_ZEXT: value = value.ZExt(bits);
			default: value = value.SExt(bits);
			}
		}
		return ValueAndVReg(value, vReg);
	}

	public static ValueAndVReg? GetIConstantVRegValWithLookThrough(Register vReg, MachineRegisterInfo mri, bool lookThroughInstrs = true) =>
		LookThrough(vReg, mri, lookThroughInstrs, false, false);

	public static ValueAndVReg? GetAnyConstantVRegValWithLookThrough(Register vReg, MachineRegisterInfo mri, bool lookThroughInstrs = true,
		bool lookThroughAnyExt = false) => LookThrough(vReg, mri, lookThroughInstrs, lookThroughAnyExt, true);

	public static FPValueAndVReg? GetFConstantVRegValWithLookThrough(Register vReg, MachineRegisterInfo mri, bool lookThroughInstrs = true)
	{
		let found = LookThrough(vReg, mri, lookThroughInstrs, false, true);
		if (!found.HasValue || (mri.GetVirtualDef(found.Value.mVReg).Opcode != TargetOpcode.G_FCONSTANT))
			return null;
		return FPValueAndVReg(APFloat(FloatKindOf(.Scalar(found.Value.mValue.Width)), found.Value.mValue), found.Value.mVReg);
	}

	public static DefinitionAndSourceRegister? GetDefSrcRegIgnoringCopies(Register reg, MachineRegisterInfo mri)
	{
		var defSrcReg = reg;
		var defMI = mri.GetVirtualDef(reg);
		if ((defMI == null) || !mri.GetType(reg).IsValid)
			return null;
		while ((defMI.Opcode == TargetOpcode.COPY) || ((defMI.Opcode >= TargetOpcode.PRE_ISEL_GENERIC_OPTIMIZATION_HINT_START) &&
			(defMI.Opcode <= TargetOpcode.PRE_ISEL_GENERIC_OPTIMIZATION_HINT_END)))
		{
			let srcReg = defMI[1].Reg;
			if (!mri.GetType(srcReg).IsValid)
				break;
			defMI = mri.GetVirtualDef(srcReg);
			defSrcReg = srcReg;
		}
		return DefinitionAndSourceRegister(defMI, defSrcReg);
	}

	public static APFloat GetAPFloatFromSize(double val, int size)
	{
		switch (size)
		{
		case 16: return APFloat.FromDouble(val).Convert(.Half);
		case 32: return APFloat.FromFloat((float)val);
		case 64: return APFloat.FromDouble(val);
		default: Runtime.FatalError("Unsupported FPConstant size");
		}
	}

	/// The elements of an operation on two vectors of constants. Returns false if some are not constant.
	public static bool ConstantFoldVectorBinop(int opcode, Register op1, Register op2, MachineRegisterInfo mri, List<APInt> result)
	{
		let srcVec2 = GetOpcodeDef(TargetOpcode.G_BUILD_VECTOR, op2, mri);
		let srcVec1 = GetOpcodeDef(TargetOpcode.G_BUILD_VECTOR, op1, mri);
		if ((srcVec1 == null) || (srcVec2 == null))
			return false;
		for (int i = 1; i < srcVec1.NumOperands; i++)
		{
			let folded = ConstantFoldBinOp(opcode, srcVec1[i].Reg, srcVec2[i].Reg, mri);
			if (!folded.HasValue)
				return false;
			result.Add(folded.Value);
		}
		return true;
	}

	/// The number of leading or trailing zeros of a constant, or of each element of a vector.
	public static bool ConstantFoldCountZeros(Register src, MachineRegisterInfo mri, bool leading, List<int> result)
	{
		bool Fold(Register reg)
		{
			let value = GetIConstantVRegVal(reg, mri);
			if (!value.HasValue)
				return false;
			result.Add(leading ? value.Value.CountLeadingZeros() : value.Value.CountTrailingZeros());
			return true;
		}

		if (!mri.GetType(src).IsVector)
			return Fold(src);
		let vector = GetOpcodeDef(TargetOpcode.G_BUILD_VECTOR, src, mri);
		if (vector == null)
			return false;
		for (int i = 1; i < vector.NumOperands; i++)
		{
			if (!Fold(vector[i].Reg))
				return false;
		}
		return true;
	}

	public static bool ConstantFoldICmp(CmpPredicate pred, Register op1, Register op2, int dstBits, int extOp, MachineRegisterInfo mri, List<APInt> result)
	{
		bool Fold(Register lhs, Register rhs)
		{
			let rhsCst = GetIConstantVRegVal(rhs, mri);
			if (!rhsCst.HasValue)
				return false;
			let lhsCst = GetIConstantVRegVal(lhs, mri);
			if (!lhsCst.HasValue)
				return false;
			let a = lhsCst.Value, b = rhsCst.Value;
			bool holds;
			switch (pred)
			{
			case .IEQ: holds = a == b;
			case .INE: holds = a != b;
			case .IUGT: holds = a.UGt(b);
			case .IUGE: holds = a.UGe(b);
			case .IULT: holds = a.ULt(b);
			case .IULE: holds = a.ULe(b);
			case .ISGT: holds = a.SGt(b);
			case .ISGE: holds = a.SGe(b);
			case .ISLT: holds = a.SLt(b);
			case .ISLE: holds = a.SLe(b);
			default: return false;
			}
			result.Add(!holds ? .Zero(dstBits) : (extOp == TargetOpcode.G_SEXT) ? .AllOnes(dstBits) : .One(dstBits));
			return true;
		}

		if (!mri.GetType(op1).IsVector)
			return Fold(op1, op2);
		let bv1 = GetOpcodeDef(TargetOpcode.G_BUILD_VECTOR, op1, mri);
		let bv2 = GetOpcodeDef(TargetOpcode.G_BUILD_VECTOR, op2, mri);
		if ((bv1 == null) || (bv2 == null))
			return false;
		for (int i = 1; i < bv1.NumOperands; i++)
		{
			if (!Fold(bv1[i].Reg, bv2[i].Reg))
				return false;
		}
		return true;
	}

	public static uint64 InferAlignFromPtrInfo(MachineFunction mf, MachinePointerInfo pointer)
	{
		if (pointer.mPseudo?.mKind == .FixedStack)
			return MathExtras.CommonAlignment(mf.mFrame[pointer.mPseudo.mFrameIndex].mAlign, (uint64)pointer.mOffset);
		if (pointer.mValue != null)
			return pointer.mValue.GetPointerAlignment(mf.DataLayout);
		return 1;
	}

	/// The index of the only element that a shuffle takes, 0 if all are undefined, or -1.
	public static int GetSplatIndex(MachineInstr shuffle)
	{
		int splat = -1;
		for (let element in shuffle[3].Shuffle)
		{
			if (element < 0)
				continue;
			if ((splat >= 0) && (element != splat))
				return -1;
			splat = element;
		}
		return Math.Max(splat, 0);
	}

	/// The type with the least number of bits that both types divide.
	public static LLT GetLCMType(LLT origTy, LLT targetTy)
	{
		if (origTy.Bits == targetTy.Bits)
			return origTy;
		int Lcm(int a, int b) => a / (int)Gcd((.)a, (.)b) * b;
		if (origTy.IsVector && targetTy.IsVector)
		{
			let origElt = origTy.Element;
			if (origElt.Bits == targetTy.Element.Bits)
				return .Vector(Lcm(origTy.Count, targetTy.Count), origElt);
			return .Vector(Lcm(origTy.Bits, targetTy.Bits) / origElt.Bits, origElt);
		}
		if (origTy.IsVector || targetTy.IsVector)
		{
			let vecTy = origTy.IsVector ? origTy : targetTy;
			let scalarTy = origTy.IsVector ? targetTy : origTy;
			let origEltTy = origTy.ScalarType;
			// Prefer scalar type from OrigTy.
			if (vecTy.ScalarBits == scalarTy.Bits)
				return .Vector(vecTy.Count, origEltTy);
			return .Vector(Lcm(vecTy.Bits, scalarTy.Bits) / origEltTy.Bits, origEltTy);
		}
		let bits = Lcm(origTy.Bits, targetTy.Bits);
		// Preserve pointer types.
		if (bits == origTy.Bits)
			return origTy;
		return (bits == targetTy.Bits) ? targetTy : .Scalar(bits);
	}

	/// Erases instructions, and those that are dead then.
	public static void EraseInstrs(Span<MachineInstr> dead, MachineRegisterInfo mri)
	{
		let chain = scope GISelWorkList();
		void Erase(MachineInstr inst)
		{
			for (let operand in inst.ExplicitUses)
			{
				if (operand.IsReg && operand.Reg.IsVirtual)
				{
					let defined = mri.GetVirtualDef(operand.Reg);
					if (defined != null)
						chain.Insert(defined);
				}
			}
			chain.Remove(inst);
			inst.Erase();
		}
		for (let inst in dead)
			Erase(inst);
		while (!chain.IsEmpty)
		{
			let inst = chain.Pop();
			if (IsTriviallyDead(inst, mri))
				Erase(inst);
		}
	}
	public static void EraseInstr(MachineInstr inst, MachineRegisterInfo mri) => EraseInstrs(scope MachineInstr[](inst), mri);

	public static Register ConstrainRegToClass(MachineRegisterInfo mri, TargetInstrInfo tii, RegisterBankInfo rbi, Register reg, TargetRegisterClass regClass)
	{
		if (RegisterBankInfo.ConstrainGenericRegister(reg, regClass, mri) == null)
			return mri.CreateVirtual(regClass);
		return reg;
	}

	public static Register ConstrainOperandRegClass(MachineFunction mf, TargetRegisterInfo tri, MachineRegisterInfo mri, TargetInstrInfo tii, RegisterBankInfo rbi,
		MachineInstr insertPt, TargetRegisterClass regClass, MachineOperand* regMO)
	{
		let reg = regMO.Reg;
		// Assume physical registers are properly constrained.
		// Save the old register class to check whether
		// the change notifications will be required.
		// TODO: A better approach would be to pass
		// the observers to constrainRegToClass().
		let oldRegClass = mri.GetClassOrNull(reg);
		let constrainedReg = ConstrainRegToClass(mri, tii, rbi, reg, regClass);
		// If we created a new virtual register because the class is not compatible
		// then create a copy between the new and the old register.
		if (constrainedReg != reg)
		{
			let insertIt = insertPt;
			let mbb = insertPt.mParent;
			// FIXME: The copy needs to have the classes constrained for its operands.
			// Use operand's regbank to get the class for old register (Reg).
			if (regMO.IsUse)
				mf.Build(mbb, insertIt, TargetOpcode.COPY, insertPt.mDebugLoc).Def(constrainedReg).Use(reg);
			else
				mf.Build(mbb, insertIt.NextBundle, TargetOpcode.COPY, insertPt.mDebugLoc).Def(reg).Use(constrainedReg);
			let observer = mf.mObserver as GISelChangeObserver;
			if (observer != null)
				observer.ChangingInstr(regMO.mParent);
			regMO.Reg = constrainedReg;
			if (observer != null)
				observer.ChangedInstr(regMO.mParent);
		}
		else if (oldRegClass != mri.GetClassOrNull(reg))
		{
			let observer = mf.mObserver as GISelChangeObserver;
			if (observer != null)
			{
				if (!regMO.IsDef)
				{
					let regDef = mri.GetVirtualDef(reg);
					observer.ChangedInstr(regDef);
				}
				observer.ChangingAllUsesOfReg(mri, reg);
				observer.FinishedChangingAllUsesOfReg();
			}
		}
		return constrainedReg;
	}

	public static Register ConstrainOperandRegClass(MachineFunction mf, TargetRegisterInfo tri, MachineRegisterInfo mri, TargetInstrInfo tii, RegisterBankInfo rbi,
		MachineInstr insertPt, MCInstrDesc ii, MachineOperand* regMO, int opIdx)
	{
		let reg = regMO.Reg;
		// Assume physical registers are properly constrained.
		var opRC = tii.GetRegClass(ii, opIdx);
		// Some of the target independent instructions, like COPY, may not impose any
		// register class constraints on some of their operands: If it's a use, we can
		// skip constraining as the instruction defining the register would constrain
		// it.
		if (opRC != null)
		{
			opRC = tri.GetAllocatableClass(opRC);
		}
		if (opRC == null)
		{
			// FIXME: Just bailing out like this here could be not enough, unless we
			// expect the users of this function to do the right thing for PHIs and
			// COPY:
			//   v1 = COPY v0
			//   v2 = COPY v1
			// v1 here may end up not being constrained at all. Please notice that to
			// reproduce the issue we likely need a destination pattern of a selection
			// rule producing such extra copies, not just an input GMIR with them as
			// every existing target using selectImpl handles copies before calling it
			// and they never reach this function.
			return reg;
		}
		return ConstrainOperandRegClass(mf, tri, mri, tii, rbi, insertPt, opRC, regMO);
	}

	public static bool ConstrainSelectedInstRegOperands(MachineInstr i, TargetInstrInfo tii, TargetRegisterInfo tri, RegisterBankInfo rbi)
	{
		let mbb = i.mParent;
		let mf = mbb.mFunc;
		let mri = mf.mRegInfo;
		for (int opI < i.NumExplicitOperands)
		{
			let mo = &i[opI];
			// There's nothing to be done on non-register operands.
			if (!mo.IsReg)
				continue;
			let reg = mo.Reg;
			// Physical registers don't need to be constrained.
			if (reg.IsPhysical)
				continue;
			// Register operands with a value of 0 (e.g. predicate operands) don't need
			// to be constrained.
			if (reg == 0)
				continue;
			// If the operand is a vreg, we should constrain its regclass, and only
			// insert COPYs if that's impossible.
			// constrainOperandRegClass does that for us.
			ConstrainOperandRegClass(mf, tri, mri, tii, rbi, i, i.mDesc, mo, opI);
			// Tie uses to defs as indicated in MCInstrDesc if this hasn't already been
			// done.
			if (mo.IsUse)
			{
				let defIdx = i.mDesc.GetTiedTo(opI);
				if ((defIdx != -1) && !i.IsRegTiedToUse(defIdx))
					i.TieOperands(defIdx, opI);
			}
		}
		return true;
	}

	public static bool IsTriviallyDead(MachineInstr mi, MachineRegisterInfo mri)
	{
		// Instructions without side-effects are dead iff they only define dead regs.
		// This function is hot and this loop returns early in the common case,
		// so only perform additional checks before this if absolutely necessary.
		for (let mo in mi.mOperands)
		{
			if (!mo.IsReg || !mo.IsDef)
				continue;
			let reg = mo.Reg;
			if (reg.IsPhysical || !mri.HasNoUsesNoDebug(reg))
				return false;
		}
		return mi.WouldBeTriviallyDead;
	}

	public static int GetInverseGMinMaxOpcode(int32 minMaxOpc)
	{
		switch (minMaxOpc)
		{
		case TargetOpcode.G_SMIN:
			return TargetOpcode.G_SMAX;
		case TargetOpcode.G_SMAX:
			return TargetOpcode.G_SMIN;
		case TargetOpcode.G_UMIN:
			return TargetOpcode.G_UMAX;
		case TargetOpcode.G_UMAX:
			return TargetOpcode.G_UMIN;
		default:
			Runtime.FatalError("unrecognized opcode");
		}
	}

	public static APInt? GetIConstantVRegVal(Register vReg, MachineRegisterInfo mri)
	{
		let valAndVReg = GetIConstantVRegValWithLookThrough(vReg, mri, false);
		if (!valAndVReg.HasValue)
			return null;
		return valAndVReg.Value.mValue;
	}

	public static APInt GetIConstantFromReg(Register reg, MachineRegisterInfo mri)
	{
		let constValue = mri.GetVirtualDef(reg);
		return constValue[1].CImm.mValue;
	}

	public static int64? GetIConstantVRegSExtVal(Register vReg, MachineRegisterInfo mri)
	{
		let val = GetIConstantVRegVal(vReg, mri);
		if (val.HasValue && (val.Value.Width <= 64))
			return val.Value.SExtValue;
		return null;
	}

	public static bool IsIConstant(MachineInstr mi)
	{
		if (mi == null)
			return false;
		return mi.Opcode == TargetOpcode.G_CONSTANT;
	}

	public static bool IsFConstant(MachineInstr mi)
	{
		if (mi == null)
			return false;
		return mi.Opcode == TargetOpcode.G_FCONSTANT;
	}

	public static bool IsAnyConstant(MachineInstr mi)
	{
		if (mi == null)
			return false;
		int opc = mi.Opcode;
		return (opc == TargetOpcode.G_CONSTANT) || (opc == TargetOpcode.G_FCONSTANT);
	}

	public static ConstantFP GetConstantFPVRegVal(Register vReg, MachineRegisterInfo mri)
	{
		let mi = mri.GetVirtualDef(vReg);
		if (TargetOpcode.G_FCONSTANT != mi.Opcode)
			return null;
		return mi[1].FPImm;
	}

	public static MachineInstr GetDefIgnoringCopies(Register reg, MachineRegisterInfo mri)
	{
		let defSrcReg = GetDefSrcRegIgnoringCopies(reg, mri);
		return defSrcReg.HasValue ? defSrcReg.Value.mMI : null;
	}

	public static Register GetSrcRegIgnoringCopies(Register reg, MachineRegisterInfo mri)
	{
		let defSrcReg = GetDefSrcRegIgnoringCopies(reg, mri);
		return defSrcReg.HasValue ? defSrcReg.Value.mReg : Register.None;
	}

	public static void ExtractParts(Register reg, LLT ty, int numParts, List<Register> vRegs, MachineIRBuilder mirBuilder, MachineRegisterInfo mri)
	{
		for (int i < numParts)
			vRegs.Add(mri.CreateGeneric(ty));
		mirBuilder.BuildUnmerge(vRegs, reg);
	}

	public static bool ExtractParts(Register reg, LLT regTy, LLT mainTy, ref LLT leftoverTy, List<Register> vRegs, List<Register> leftoverRegs,
		MachineIRBuilder mirBuilder, MachineRegisterInfo mri)
	{
		int regSize = regTy.Bits;
		int mainSize = mainTy.Bits;
		int numParts = regSize / mainSize;
		int leftoverSize = regSize - (numParts * mainSize);
		// Use an unmerge when possible.
		if (leftoverSize == 0)
		{
			for (int i < numParts)
				vRegs.Add(mri.CreateGeneric(mainTy));
			mirBuilder.BuildUnmerge(vRegs, reg);
			return true;
		}
		// Try to use unmerge for irregular vector split where possible
		// For example when splitting a <6 x i32> into <4 x i32> with <2 x i32>
		// leftover, it becomes:
		//  <2 x i32> %2, <2 x i32>%3, <2 x i32> %4 = G_UNMERGE_VALUE <6 x i32> %1
		//  <4 x i32> %5 = G_CONCAT_VECTOR <2 x i32> %2, <2 x i32> %3
		if (regTy.IsVector && mainTy.IsVector)
		{
			int regNumElts = regTy.Count;
			int mainNumElts = mainTy.Count;
			int leftoverNumElts = regNumElts % mainNumElts;
			// If can unmerge to LeftoverTy, do it
			if (((mainNumElts % leftoverNumElts) == 0) && ((regNumElts % leftoverNumElts) == 0) && (regTy.ScalarBits == mainTy.ScalarBits) && (leftoverNumElts > 1))
			{
				leftoverTy = LLT.Vector(leftoverNumElts, regTy.Element);
				// Unmerge the SrcReg to LeftoverTy vectors
				let unmergeValues = scope List<Register>();
				ExtractParts(reg, leftoverTy, regNumElts / leftoverNumElts, unmergeValues, mirBuilder, mri);
				// Find how many LeftoverTy makes one MainTy
				int leftoverPerMain = mainNumElts / leftoverNumElts;
				int numOfLeftoverVal = (regNumElts % mainNumElts) / leftoverNumElts;
				// Create as many MainTy as possible using unmerged value
				let mergeValues = scope List<Register>();
				for (int i < unmergeValues.Count - numOfLeftoverVal)
				{
					mergeValues.Add(unmergeValues[i]);
					if (mergeValues.Count == leftoverPerMain)
					{
						vRegs.Add(mirBuilder.BuildMergeLikeInstr(mainTy, mergeValues)[0].Reg);
						mergeValues.Clear();
					}
				}
				// Populate LeftoverRegs with the leftovers
				for (int i = unmergeValues.Count - numOfLeftoverVal; i < unmergeValues.Count; i++)
					leftoverRegs.Add(unmergeValues[i]);
				return true;
			}
		}
		// Perform irregular split. Leftover is last element of RegPieces.
		if (mainTy.IsVector)
		{
			let regPieces = scope List<Register>();
			ExtractVectorParts(reg, mainTy.Count, regPieces, mirBuilder, mri);
			for (int i < regPieces.Count - 1)
				vRegs.Add(regPieces[i]);
			leftoverRegs.Add(regPieces[regPieces.Count - 1]);
			leftoverTy = mri.GetType(leftoverRegs[0]);
			return true;
		}
		leftoverTy = LLT.Scalar(leftoverSize);
		// For irregular sizes, extract the individual parts.
		for (int i < numParts)
		{
			let newReg = mri.CreateGeneric(mainTy);
			vRegs.Add(newReg);
			mirBuilder.BuildExtract(newReg, reg, (uint64)(mainSize * i));
		}
		for (int offset = mainSize * numParts; offset < regSize; offset += leftoverSize)
		{
			let newReg = mri.CreateGeneric(leftoverTy);
			leftoverRegs.Add(newReg);
			mirBuilder.BuildExtract(newReg, reg, (uint64)offset);
		}
		return true;
	}

	public static void ExtractVectorParts(Register reg, int numElts, List<Register> vRegs, MachineIRBuilder mirBuilder, MachineRegisterInfo mri)
	{
		let regTy = mri.GetType(reg);
		let eltTy = regTy.Element;
		let narrowTy = (numElts == 1) ? eltTy : LLT.Vector(numElts, eltTy);
		int regNumElts = regTy.Count;
		int leftoverNumElts = regNumElts % numElts;
		int numNarrowTyPieces = regNumElts / numElts;
		// Perfect split without leftover
		if (leftoverNumElts == 0)
			return ExtractParts(reg, narrowTy, numNarrowTyPieces, vRegs, mirBuilder, mri);
		// Irregular split. Provide direct access to all elements for artifact
		// combiner using unmerge to elements. Then build vectors with NumElts
		// elements. Remaining element(s) will be (used to build vector) Leftover.
		let elts = scope List<Register>();
		ExtractParts(reg, eltTy, regNumElts, elts, mirBuilder, mri);
		int offset = 0;
		// Requested sub-vectors of NarrowTy.
		for (int i = 0; i < numNarrowTyPieces; ++i, offset += numElts)
		{
			let pieces = Span<Register>(&elts[offset], numElts);
			vRegs.Add(mirBuilder.BuildMergeLikeInstr(narrowTy, pieces)[0].Reg);
		}
		// Leftover element(s).
		if (leftoverNumElts == 1)
			vRegs.Add(elts[offset]);
		else
		{
			let leftoverTy = LLT.Vector(leftoverNumElts, eltTy);
			let pieces = Span<Register>(&elts[offset], leftoverNumElts);
			vRegs.Add(mirBuilder.BuildMergeLikeInstr(leftoverTy, pieces)[0].Reg);
		}
	}

	public static MachineInstr GetOpcodeDef(int opcode, Register reg, MachineRegisterInfo mri)
	{
		let defMI = GetDefIgnoringCopies(reg, mri);
		return ((defMI != null) && (defMI.Opcode == opcode)) ? defMI : null;
	}

	public static APInt? ConstantFoldBinOp(int opcode, Register op1, Register op2, MachineRegisterInfo mri)
	{
		let maybeOp2Cst = GetAnyConstantVRegValWithLookThrough(op2, mri, false);
		if (!maybeOp2Cst.HasValue)
			return null;
		let maybeOp1Cst = GetAnyConstantVRegValWithLookThrough(op1, mri, false);
		if (!maybeOp1Cst.HasValue)
			return null;
		let c1 = maybeOp1Cst.Value.mValue;
		let c2 = maybeOp2Cst.Value.mValue;
		switch (opcode)
		{
		case TargetOpcode.G_ADD:
			return c1 + c2;
		case TargetOpcode.G_PTR_ADD:
			return c1 + c2.SExtOrTrunc(c1.Width);
		case TargetOpcode.G_AND:
			return c1 & c2;
		case TargetOpcode.G_ASHR:
			return c1.AShr(c2);
		case TargetOpcode.G_LSHR:
			return c1.LShr(c2);
		case TargetOpcode.G_MUL:
			return c1 * c2;
		case TargetOpcode.G_OR:
			return c1 | c2;
		case TargetOpcode.G_SHL:
			return c1.Shl(c2);
		case TargetOpcode.G_SUB:
			return c1 - c2;
		case TargetOpcode.G_XOR:
			return c1 ^ c2;
		case TargetOpcode.G_UDIV:
			if (c2.IsZero)
				break;
			return c1.UDiv(c2);
		case TargetOpcode.G_SDIV:
			if (c2.IsZero)
				break;
			return c1.SDiv(c2);
		case TargetOpcode.G_UREM:
			if (c2.IsZero)
				break;
			return c1.URem(c2);
		case TargetOpcode.G_SREM:
			if (c2.IsZero)
				break;
			return c1.SRem(c2);
		case TargetOpcode.G_SMIN:
			return APInt.SMin(c1, c2);
		case TargetOpcode.G_SMAX:
			return APInt.SMax(c1, c2);
		case TargetOpcode.G_UMIN:
			return APInt.UMin(c1, c2);
		case TargetOpcode.G_UMAX:
			return APInt.UMax(c1, c2);
		default:
			break;
		}
		return null;
	}

	public static APFloat? ConstantFoldFPBinOp(int opcode, Register op1, Register op2, MachineRegisterInfo mri)
	{
		let op2Cst = GetConstantFPVRegVal(op2, mri);
		if (op2Cst == null)
			return null;
		let op1Cst = GetConstantFPVRegVal(op1, mri);
		if (op1Cst == null)
			return null;
		let c1 = op1Cst.mValue;
		let c2 = op2Cst.mValue;
		switch (opcode)
		{
		case TargetOpcode.G_FADD:
			return c1.Add(c2);
		case TargetOpcode.G_FSUB:
			return c1.Sub(c2);
		case TargetOpcode.G_FMUL:
			return c1.Mul(c2);
		case TargetOpcode.G_FDIV:
			return c1.Div(c2);
		case TargetOpcode.G_FREM:
			return c1.Rem(c2);
		case TargetOpcode.G_FCOPYSIGN:
			return c1.CopySign(c2);
		case TargetOpcode.G_FMINNUM:
			if (c1.IsSignaling || c2.IsSignaling)
				return null;
			return APFloat.MinNum(c1, c2);
		case TargetOpcode.G_FMAXNUM:
			if (c1.IsSignaling || c2.IsSignaling)
				return null;
			return APFloat.MaxNum(c1, c2);
		case TargetOpcode.G_FMINIMUM:
			return APFloat.Minimum(c1, c2);
		case TargetOpcode.G_FMAXIMUM:
			return APFloat.Maximum(c1, c2);
		case TargetOpcode.G_FMINNUM_IEEE, TargetOpcode.G_FMAXNUM_IEEE:
			break;
		default:
			break;
		}
		return null;
	}

	public static bool IsKnownNeverNaN(Register val, MachineRegisterInfo mri, bool sNaN = false)
	{
		let defMI = mri.GetVirtualDef(val);
		if (defMI == null)
			return false;
		if (defMI.HasFlag(MachineInstr.Flags.FmNoNans))
			return true;
		// If the value is a constant, we can obviously see if it is a NaN or not.
		let fpVal = GetConstantFPVRegVal(val, mri);
		if (fpVal != null)
			return !fpVal.mValue.IsNaN || (sNaN && !fpVal.mValue.IsSignaling);
		if (defMI.Opcode == TargetOpcode.G_BUILD_VECTOR)
		{
			for (let op in defMI.ExplicitUses)
			{
				if (!IsKnownNeverNaN(op.Reg, mri, sNaN))
					return false;
			}
			return true;
		}
		switch (defMI.Opcode)
		{
		case TargetOpcode.G_FADD, TargetOpcode.G_FSUB, TargetOpcode.G_FMUL, TargetOpcode.G_FDIV, TargetOpcode.G_FREM, TargetOpcode.G_FSIN, TargetOpcode.G_FCOS,
			TargetOpcode.G_FTAN, TargetOpcode.G_FACOS, TargetOpcode.G_FASIN, TargetOpcode.G_FATAN, TargetOpcode.G_FATAN2, TargetOpcode.G_FCOSH,
			TargetOpcode.G_FSINH, TargetOpcode.G_FTANH, TargetOpcode.G_FMA, TargetOpcode.G_FMAD:
			if (sNaN)
				return true;
			// TODO: Need isKnownNeverInfinity
			return false;
		case TargetOpcode.G_FMINNUM_IEEE, TargetOpcode.G_FMAXNUM_IEEE:
			if (sNaN)
				return true;
			// This can return a NaN if either operand is an sNaN, or if both operands
			// are NaN.
			return (IsKnownNeverNaN(defMI[1].Reg, mri) && IsKnownNeverNaN(defMI[2].Reg, mri, true)) || (IsKnownNeverNaN(defMI[1].Reg, mri, true) &&
				IsKnownNeverNaN(defMI[2].Reg, mri));
		case TargetOpcode.G_FMINNUM, TargetOpcode.G_FMAXNUM:
			// Only one needs to be known not-nan, since it will be returned if the
			// other ends up being one.
			return IsKnownNeverNaN(defMI[1].Reg, mri, sNaN) || IsKnownNeverNaN(defMI[2].Reg, mri, sNaN);
		default:
			break;
		}
		if (sNaN)
		{
			// FP operations quiet. For now, just handle the ones inserted during
			// legalization.
			switch (defMI.Opcode)
			{
			case TargetOpcode.G_FPEXT, TargetOpcode.G_FPTRUNC, TargetOpcode.G_FCANONICALIZE:
				return true;
			default:
				return false;
			}
		}
		return false;
	}

	public static APInt? ConstantFoldExtOp(int opcode, Register op1, uint64 imm, MachineRegisterInfo mri)
	{
		let maybeOp1Cst = GetIConstantVRegVal(op1, mri);
		if (maybeOp1Cst.HasValue)
		{
			switch (opcode)
			{
			case TargetOpcode.G_SEXT_INREG:
				let ty = mri.GetType(op1);
				return maybeOp1Cst.Value.Trunc((int)imm).SExt(ty.ScalarBits);
			default:
				break;
			}
		}
		return null;
	}

	public static APInt? ConstantFoldCastOp(int opcode, LLT dstTy, Register op0, MachineRegisterInfo mri)
	{
		let val = GetIConstantVRegVal(op0, mri);
		if (!val.HasValue)
			return val;
		let dstSize = dstTy.ScalarBits;
		switch (opcode)
		{
		case TargetOpcode.G_SEXT:
			return val.Value.SExt(dstSize);
		case TargetOpcode.G_ZEXT, TargetOpcode.G_ANYEXT:
			return val.Value.ZExt(dstSize);
		default:
			break;
		}
		Runtime.FatalError("unexpected cast opcode to constant fold");
	}

	public static APFloat? ConstantFoldIntToFloat(int opcode, LLT dstTy, Register src, MachineRegisterInfo mri)
	{
		let maybeSrcVal = GetIConstantVRegVal(src, mri);
		if (maybeSrcVal.HasValue)
		{
			return APFloat.FromInt(FloatKindOf(dstTy), maybeSrcVal.Value, opcode == TargetOpcode.G_SITOFP);
		}
		return null;
	}

	public static bool IsKnownToBeAPowerOfTwo(Register reg, MachineRegisterInfo mri, GISelValueTracking type = null)
	{
		let defSrcReg = GetDefSrcRegIgnoringCopies(reg, mri);
		if (!defSrcReg.HasValue)
			return false;
		let mi = defSrcReg.Value.mMI;
		let ty = mri.GetType(reg);
		switch (mi.Opcode)
		{
		case TargetOpcode.G_CONSTANT:
			let bitWidth = ty.ScalarBits;
			let ci = mi[1].CImm;
			return ci.mValue.ZExtOrTrunc(bitWidth).IsPowerOf2;
		case TargetOpcode.G_SHL:
			// A left-shift of a constant one will have exactly one bit set because
			// shifting the bit off the end is undefined.
			// TODO: Constant splat
			let constLHS = GetIConstantVRegVal(mi[1].Reg, mri);
			if (constLHS.HasValue)
			{
				if (constLHS.Value == 1)
					return true;
			}
		case TargetOpcode.G_LSHR:
			let constLHS = GetIConstantVRegVal(mi[1].Reg, mri);
			if (constLHS.HasValue)
			{
				if (constLHS.Value.IsSignedMin)
					return true;
			}
		case TargetOpcode.G_BUILD_VECTOR:
			// TODO: Probably should have a recursion depth guard since you could have
			// bitcasted vector elements.
			for (let mo in mi.mOperands.Slice(1))
			{
				if (!IsKnownToBeAPowerOfTwo(mo.Reg, mri, type))
					return false;
			}
			return true;
		case TargetOpcode.G_BUILD_VECTOR_TRUNC:
			// Only handle constants since we would need to know if number of leading
			// zeros is greater than the truncation amount.
			let bitWidth = ty.ScalarBits;
			for (let mo in mi.mOperands.Slice(1))
			{
				let constValue = GetIConstantVRegVal(mo.Reg, mri);
				if (!constValue.HasValue || !(constValue.Value.ZExtOrTrunc(bitWidth).IsPowerOf2))
					return false;
			}
			return true;
		default:
			break;
		}
		if (type == null)
			return false;
		// More could be done here, though the above checks are enough
		// to handle some common cases.
		// Fall back to computeKnownBits to catch other known cases.
		let known = type.GetKnownBits(reg);
		return (known.CountMaxPopulation == 1) && (known.CountMinPopulation == 1);
	}

	public static LLT GetCoverTy(LLT origTy, LLT targetTy)
	{
		if ((origTy.IsScalableVector && targetTy.IsFixedVector) || (origTy.IsFixedVector && targetTy.IsScalableVector))
			Runtime.FatalError("getCoverTy not implemented between fixed and scalable vectors.");
		if (!origTy.IsVector || !targetTy.IsVector || (origTy == targetTy) || (origTy.ScalarBits != targetTy.ScalarBits))
			return GetLCMType(origTy, targetTy);
		let origTyNumElts = origTy.Count;
		let targetTyNumElts = targetTy.Count;
		if ((origTyNumElts % targetTyNumElts) == 0)
			return origTy;
		let numElts = (origTyNumElts + targetTyNumElts - 1) / targetTyNumElts * targetTyNumElts;
		return LLT.ScalarOrVector(numElts, origTy.Element);
	}

	public static LLT GetGCDType(LLT origTy, LLT targetTy)
	{
		if (origTy.Bits == targetTy.Bits)
			return origTy;
		if (origTy.IsVector && targetTy.IsVector)
		{
			let origElt = origTy.Element;
			// TODO: The docstring for this function says the intention is to use this
			// function to build MERGE/UNMERGE instructions. It won't be the case that
			// we generate a MERGE/UNMERGE between fixed and scalable vector types. We
			// could implement getGCDType between the two in the future if there was a
			// need, but it is not worth it now as this function should not be used in
			// that way.
			int gcd = (int)Gcd((uint64)origTy.Bits, (uint64)targetTy.Bits);
			if (gcd == origElt.Bits)
				return LLT.ScalarOrVector(1, origElt);
			// Cannot produce original element type, but both have vscale in common.
			if (gcd < origElt.Bits)
				return LLT.ScalarOrVector(1, LLT.Scalar(gcd));
			return LLT.Vector(gcd / origElt.Bits, origElt);
		}
		// If one type is vector and the element size matches the scalar size, then
		// the gcd is the scalar type.
		if (origTy.IsVector && (origTy.Element.Bits == targetTy.Bits))
			return origTy.Element;
		if (targetTy.IsVector && (targetTy.Element.Bits == origTy.Bits))
			return origTy;
		// At this point, both types are either scalars of different type or one is a
		// vector and one is a scalar. If both types are scalars, the GCD type is the
		// GCD between the two scalar sizes. If one is vector and one is scalar, then
		// the GCD type is the GCD between the scalar and the vector element size.
		let origScalar = origTy.ScalarType;
		let targetScalar = targetTy.ScalarType;
		int gcd = (int)Gcd((uint64)origScalar.Bits, (uint64)targetScalar.Bits);
		return LLT.Scalar(gcd);
	}

	public static bool IsBuildVectorOp(int opcode) => (opcode == TargetOpcode.G_BUILD_VECTOR) || (opcode == TargetOpcode.G_BUILD_VECTOR_TRUNC);

	public static ValueAndVReg? GetAnyConstantSplat(Register vReg, MachineRegisterInfo mri, bool allowUndef = false)
	{
		let mi = GetDefIgnoringCopies(vReg, mri);
		if (mi == null)
			return null;
		let isConcatVectorsOp = mi.Opcode == TargetOpcode.G_CONCAT_VECTORS;
		if (!IsBuildVectorOp(mi.Opcode) && !isConcatVectorsOp)
			return null;
		ValueAndVReg? splatValAndReg = null;
		for (let op in mi.ExplicitUses)
		{
			let element = op.Reg;
			// If we have a G_CONCAT_VECTOR, we recursively look into the
			// vectors that we're concatenating to see if they're splats.
			let elementValAndReg = isConcatVectorsOp ? GetAnyConstantSplat(element, mri, allowUndef) : GetAnyConstantVRegValWithLookThrough(element, mri, true,
				true);
			// If AllowUndef, treat undef as value that will result in a constant splat.
			if (!elementValAndReg.HasValue)
			{
				if (allowUndef && GInstr.Is(mri.GetVirtualDef(element), .GImplicitDef))
					continue;
				return null;
			}
			// Record splat value
			if (!splatValAndReg.HasValue)
				splatValAndReg = elementValAndReg;
			// Different constant than the one already recorded, not a constant splat.
			if (splatValAndReg.Value.mValue != elementValAndReg.Value.mValue)
				return null;
		}
		return splatValAndReg;
	}

	/// end anonymous namespace
	public static bool IsBuildVectorConstantSplat(Register reg, MachineRegisterInfo mri, int64 splatValue, bool allowUndef = false)
	{
		let splatValAndReg = GetAnyConstantSplat(reg, mri, allowUndef);
		if (splatValAndReg.HasValue)
			return splatValAndReg.Value.mValue.SExtValue == splatValue;
		return false;
	}

	public static bool IsBuildVectorConstantSplat(Register reg, MachineRegisterInfo mri, APInt splatValue, bool allowUndef = false)
	{
		let splatValAndReg = GetAnyConstantSplat(reg, mri, allowUndef);
		if (splatValAndReg.HasValue)
		{
			if (splatValAndReg.Value.mValue.Width < splatValue.Width)
				return APInt.IsSameValue(splatValAndReg.Value.mValue.SExt(splatValue.Width), splatValue);
			return APInt.IsSameValue(splatValAndReg.Value.mValue, splatValue.SExt(splatValAndReg.Value.mValue.Width));
		}
		return false;
	}

	public static bool IsBuildVectorConstantSplat(MachineInstr mi, MachineRegisterInfo mri, int64 splatValue,
		bool allowUndef) => IsBuildVectorConstantSplat(mi[0].Reg, mri, splatValue, allowUndef);

	public static bool IsBuildVectorConstantSplat(MachineInstr mi, MachineRegisterInfo mri, APInt splatValue,
		bool allowUndef) => IsBuildVectorConstantSplat(mi[0].Reg, mri, splatValue, allowUndef);

	public static APInt? GetIConstantSplatVal(Register reg, MachineRegisterInfo mri)
	{
		let splatValAndReg = GetAnyConstantSplat(reg, mri, false);
		if (splatValAndReg.HasValue)
		{
			let valAndVReg = GetIConstantVRegValWithLookThrough(splatValAndReg.Value.mVReg, mri);
			if (valAndVReg.HasValue)
				return valAndVReg.Value.mValue;
		}
		return null;
	}

	public static APInt? GetIConstantSplatVal(MachineInstr mi, MachineRegisterInfo mri) => GetIConstantSplatVal(mi[0].Reg, mri);

	public static int64? GetIConstantSplatSExtVal(Register reg, MachineRegisterInfo mri)
	{
		let splatValAndReg = GetAnyConstantSplat(reg, mri, false);
		if (splatValAndReg.HasValue)
			return GetIConstantVRegSExtVal(splatValAndReg.Value.mVReg, mri);
		return null;
	}

	public static int64? GetIConstantSplatSExtVal(MachineInstr mi, MachineRegisterInfo mri) => GetIConstantSplatSExtVal(mi[0].Reg, mri);

	public static FPValueAndVReg? GetFConstantSplat(Register vReg, MachineRegisterInfo mri, bool allowUndef = true)
	{
		let splatValAndReg = GetAnyConstantSplat(vReg, mri, allowUndef);
		if (splatValAndReg.HasValue)
			return GetFConstantVRegValWithLookThrough(splatValAndReg.Value.mVReg, mri);
		return null;
	}

	public static bool IsBuildVectorAllZeros(MachineInstr mi, MachineRegisterInfo mri, bool allowUndef = false) => IsBuildVectorConstantSplat(mi, mri, 0, allowUndef);

	public static bool IsBuildVectorAllOnes(MachineInstr mi, MachineRegisterInfo mri, bool allowUndef = false) => IsBuildVectorConstantSplat(mi, mri, -1, allowUndef);

	public static bool IsConstantScalar(MachineInstr mi, MachineRegisterInfo mri, bool allowFP = true, bool allowOpaqueConstants = true)
	{
		switch (mi.Opcode)
		{
		case TargetOpcode.G_CONSTANT, TargetOpcode.G_IMPLICIT_DEF:
			return true;
		case TargetOpcode.G_FCONSTANT:
			return allowFP;
		case TargetOpcode.G_GLOBAL_VALUE, TargetOpcode.G_FRAME_INDEX, TargetOpcode.G_BLOCK_ADDR, TargetOpcode.G_JUMP_TABLE:
			return allowOpaqueConstants;
		default:
			return false;
		}
	}

	public static bool IsConstantOrConstantVector(MachineInstr mi, MachineRegisterInfo mri)
	{
		let def = mi[0].Reg;
		let c = GetIConstantVRegValWithLookThrough(def, mri);
		if (c.HasValue)
			return true;
		let bv = GInstr.As(mi, .GBuildVector);
		if (bv == null)
			return false;
		for (int srcIdx < (bv.NumOperands - 1))
		{
			if (GetIConstantVRegValWithLookThrough(bv[srcIdx + 1].Reg, mri).HasValue || (GetOpcodeDef(TargetOpcode.G_IMPLICIT_DEF, bv[srcIdx + 1].Reg, mri) != null))
				continue;
			return false;
		}
		return true;
	}

	public static bool IsConstantOrConstantVector(MachineInstr mi, MachineRegisterInfo mri, bool allowFP, bool allowOpaqueConstants)
	{
		if (IsConstantScalar(mi, mri, allowFP, allowOpaqueConstants))
			return true;
		if (!IsBuildVectorOp(mi.Opcode))
			return false;
		let numOps = mi.NumOperands;
		for (int i = 1; i < numOps; i++)
		{
			let elementDef = mri.GetVirtualDef(mi[i].Reg);
			if (!IsConstantScalar(elementDef, mri, allowFP, allowOpaqueConstants))
				return false;
		}
		return true;
	}

	public static APInt? IsConstantOrConstantSplatVector(MachineInstr mi, MachineRegisterInfo mri)
	{
		let def = mi[0].Reg;
		let c = GetIConstantVRegValWithLookThrough(def, mri);
		if (c.HasValue)
			return c.Value.mValue;
		let maybeCst = GetIConstantSplatSExtVal(mi, mri);
		if (!maybeCst.HasValue)
			return null;
		let scalarSize = mri.GetType(def).ScalarBits;
		return APInt(scalarSize, (uint64)maybeCst.Value, true);
	}

	public static APFloat? IsConstantOrConstantSplatVectorFP(MachineInstr mi, MachineRegisterInfo mri)
	{
		let def = mi[0].Reg;
		let fpConst = GetFConstantVRegValWithLookThrough(def, mri);
		if (fpConst.HasValue)
			return fpConst.Value.mValue;
		let maybeCstFP = GetFConstantSplat(def, mri, false);
		if (!maybeCstFP.HasValue)
			return null;
		return maybeCstFP.Value.mValue;
	}

	public static bool IsNullOrNullSplat(MachineInstr mi, MachineRegisterInfo mri, bool allowUndefs = false)
	{
		switch (mi.Opcode)
		{
		case TargetOpcode.G_IMPLICIT_DEF:
			return allowUndefs;
		case TargetOpcode.G_CONSTANT:
			return mi[1].CImm.IsNullValue;
		case TargetOpcode.G_FCONSTANT:
			let fpImm = mi[1].FPImm;
			return fpImm.mValue.IsPosZero;
		default:
			if (!allowUndefs)
				return false;
			return IsBuildVectorAllZeros(mi, mri);
		}
	}

	public static bool IsAllOnesOrAllOnesSplat(MachineInstr mi, MachineRegisterInfo mri, bool allowUndefs = false)
	{
		switch (mi.Opcode)
		{
		case TargetOpcode.G_IMPLICIT_DEF:
			return allowUndefs;
		case TargetOpcode.G_CONSTANT:
			return mi[1].CImm.mValue.IsAllOnes;
		default:
			if (!allowUndefs)
				return false;
			return IsBuildVectorAllOnes(mi, mri);
		}
	}

	public static bool MatchUnaryPredicate(MachineRegisterInfo mri, Register reg, delegate bool(ConstantInt) match, bool allowUndefs = false)
	{
		let defined = GetDefIgnoringCopies(reg, mri);
		if (allowUndefs && (defined.Opcode == TargetOpcode.G_IMPLICIT_DEF))
			return match(null);
		// TODO: Also handle fconstant
		if (defined.Opcode == TargetOpcode.G_CONSTANT)
			return match(defined[1].CImm);
		if (defined.Opcode != TargetOpcode.G_BUILD_VECTOR)
			return false;
		for (int i = 1; i < defined.NumOperands; i++)
		{
			let srcElt = defined[i].Reg;
			let srcDef = GetDefIgnoringCopies(srcElt, mri);
			if (allowUndefs && (srcDef.Opcode == TargetOpcode.G_IMPLICIT_DEF))
			{
				if (!match(null))
					return false;
				continue;
			}
			if ((srcDef.Opcode != TargetOpcode.G_CONSTANT) || !match(srcDef[1].CImm))
				return false;
		}
		return true;
	}

	public static bool IsConstTrueVal(TargetLowering tli, int64 val, bool isVector, bool isFP)
	{
		switch (tli.GetBooleanContents(isVector, isFP))
		{
		case BooleanContent.Undefined:
			return (val & 0x1) != 0;
		case BooleanContent.ZeroOrOne:
			return val == 1;
		case BooleanContent.ZeroOrNegativeOne:
			return val == -1;
		}
	}

	public static bool IsConstFalseVal(TargetLowering tli, int64 val, bool isVector, bool isFP)
	{
		switch (tli.GetBooleanContents(isVector, isFP))
		{
		case BooleanContent.Undefined:
			return (~val & 0x1) != 0;
		case BooleanContent.ZeroOrOne, BooleanContent.ZeroOrNegativeOne:
			return val == 0;
		}
	}

	public static int64 GetICmpTrueVal(TargetLowering tli, bool isVector, bool isFP)
	{
		switch (tli.GetBooleanContents(isVector, isFP))
		{
		case BooleanContent.Undefined, BooleanContent.ZeroOrOne:
			return 1;
		case BooleanContent.ZeroOrNegativeOne:
			return -1;
		}
	}

	public static bool IsPreISelGenericFloatingPointOpcode(int opc)
	{
		switch (opc)
		{
		case TargetOpcode.G_FABS, TargetOpcode.G_FADD, TargetOpcode.G_FCANONICALIZE, TargetOpcode.G_FCEIL, TargetOpcode.G_FCONSTANT, TargetOpcode.G_FCOPYSIGN,
			TargetOpcode.G_FCOS, TargetOpcode.G_FDIV, TargetOpcode.G_FEXP2, TargetOpcode.G_FEXP, TargetOpcode.G_FFLOOR, TargetOpcode.G_FLOG10,
			TargetOpcode.G_FLOG2, TargetOpcode.G_FLOG, TargetOpcode.G_FMA, TargetOpcode.G_FMAD, TargetOpcode.G_FMAXIMUM, TargetOpcode.G_FMAXIMUMNUM,
			TargetOpcode.G_FMAXNUM, TargetOpcode.G_FMAXNUM_IEEE, TargetOpcode.G_FMINIMUM, TargetOpcode.G_FMINIMUMNUM, TargetOpcode.G_FMINNUM,
			TargetOpcode.G_FMINNUM_IEEE, TargetOpcode.G_FMUL, TargetOpcode.G_FNEARBYINT, TargetOpcode.G_FNEG, TargetOpcode.G_FPEXT, TargetOpcode.G_FPOW,
			TargetOpcode.G_FPTRUNC, TargetOpcode.G_FREM, TargetOpcode.G_FRINT, TargetOpcode.G_FSIN, TargetOpcode.G_FTAN, TargetOpcode.G_FACOS,
			TargetOpcode.G_FASIN, TargetOpcode.G_FATAN, TargetOpcode.G_FATAN2, TargetOpcode.G_FCOSH, TargetOpcode.G_FSINH, TargetOpcode.G_FTANH,
			TargetOpcode.G_FSQRT, TargetOpcode.G_FSUB, TargetOpcode.G_INTRINSIC_ROUND, TargetOpcode.G_INTRINSIC_ROUNDEVEN, TargetOpcode.G_INTRINSIC_TRUNC:
			return true;
		default:
			return false;
		}
	}

	/// Shifts return poison if shiftwidth is larger than the bitwidth.
	public static bool ShiftAmountKnownInRange(Register shiftAmount, MachineRegisterInfo mri)
	{
		let ty = mri.GetType(shiftAmount);
		if (ty.IsScalableVector)
			return false;
		// Can't tell, just return false to be safe
		if (ty.IsScalar)
		{
			let val = GetIConstantVRegValWithLookThrough(shiftAmount, mri);
			if (!val.HasValue)
				return false;
			return val.Value.mValue.ULt((uint64)ty.ScalarBits);
		}
		let bv = GetOpcodeDef(TargetOpcode.G_BUILD_VECTOR, shiftAmount, mri);
		if (bv == null)
			return false;
		let sources = (bv.NumOperands - 1);
		for (int i < sources)
		{
			let val = GetIConstantVRegValWithLookThrough(bv[i + 1].Reg, mri);
			if (!val.HasValue)
				return false;
			if (!val.Value.mValue.ULt((uint64)ty.ScalarBits))
				return false;
		}
		return true;
	}

	public static bool IncludesPoison(UndefPoisonKind kind) => (((int)kind) & ((int)UndefPoisonKind.PoisonOnly)) != 0;

	public static bool IncludesUndef(UndefPoisonKind kind) => (((int)kind) & ((int)UndefPoisonKind.UndefOnly)) != 0;

	public static bool CanCreateUndefOrPoison(Register reg, MachineRegisterInfo mri, bool considerFlagsAndMetadata, UndefPoisonKind kind)
	{
		let regDef = mri.GetVirtualDef(reg);
		if (considerFlagsAndMetadata && IncludesPoison(kind))
		{
			let gmi = GInstr.As(regDef, .GenericMachineInstr);
			if (gmi != null)
			{
				if (((gmi.mFlags & (.NoUWrap | .NoSWrap | .IsExact | .Disjoint | .NonNeg | .FmNoNans | .FmNoInfs | .SameSign | .InBounds)) != 0))
					return true;
			}
		}
		// Check whether opcode is a poison/undef-generating operation.
		switch (regDef.Opcode)
		{
		case TargetOpcode.G_BUILD_VECTOR, TargetOpcode.G_CONSTANT_FOLD_BARRIER:
			return false;
		case TargetOpcode.G_SHL, TargetOpcode.G_ASHR, TargetOpcode.G_LSHR:
			return IncludesPoison(kind) && !ShiftAmountKnownInRange(regDef[2].Reg, mri);
		case TargetOpcode.G_FPTOSI, TargetOpcode.G_FPTOUI:
			return true;
		case TargetOpcode.G_CTLZ, TargetOpcode.G_CTTZ, TargetOpcode.G_ABS, TargetOpcode.G_CTPOP, TargetOpcode.G_BSWAP, TargetOpcode.G_BITREVERSE,
			TargetOpcode.G_FSHL, TargetOpcode.G_FSHR, TargetOpcode.G_SMAX, TargetOpcode.G_SMIN, TargetOpcode.G_SCMP, TargetOpcode.G_UMAX, TargetOpcode.G_UMIN,
			TargetOpcode.G_UCMP, TargetOpcode.G_PTRMASK, TargetOpcode.G_SADDO, TargetOpcode.G_SSUBO, TargetOpcode.G_UADDO, TargetOpcode.G_USUBO,
			TargetOpcode.G_SMULO, TargetOpcode.G_UMULO, TargetOpcode.G_SADDSAT, TargetOpcode.G_UADDSAT, TargetOpcode.G_SSUBSAT, TargetOpcode.G_USUBSAT,
			TargetOpcode.G_SBFX, TargetOpcode.G_UBFX:
			return false;
		case TargetOpcode.G_SSHLSAT, TargetOpcode.G_USHLSAT:
			return IncludesPoison(kind) && !ShiftAmountKnownInRange(regDef[2].Reg, mri);
		case TargetOpcode.G_INSERT_VECTOR_ELT:
			let insert = regDef;
			if (IncludesPoison(kind))
			{
				let index = GetIConstantVRegValWithLookThrough(insert[3].Reg, mri);
				if (!index.HasValue)
					return true;
				let vecTy = mri.GetType(insert[1].Reg);
				return index.Value.mValue.UGe((uint64)vecTy.Count);
			}
			return false;
		case TargetOpcode.G_EXTRACT_VECTOR_ELT:
			let extract = regDef;
			if (IncludesPoison(kind))
			{
				let index = GetIConstantVRegValWithLookThrough(extract[2].Reg, mri);
				if (!index.HasValue)
					return true;
				let vecTy = mri.GetType(extract[1].Reg);
				return index.Value.mValue.UGe((uint64)vecTy.Count);
			}
			return false;
		case TargetOpcode.G_SHUFFLE_VECTOR:
			let shuffle = regDef;
						return IncludesPoison(kind) && HasUndefElement(shuffle[3].Shuffle);
		case TargetOpcode.G_FNEG, TargetOpcode.G_PHI, TargetOpcode.G_SELECT, TargetOpcode.G_UREM, TargetOpcode.G_SREM, TargetOpcode.G_FREEZE,
			TargetOpcode.G_ICMP, TargetOpcode.G_FCMP, TargetOpcode.G_FADD, TargetOpcode.G_FSUB, TargetOpcode.G_FMUL, TargetOpcode.G_FDIV, TargetOpcode.G_FREM,
			TargetOpcode.G_PTR_ADD:
			return false;
		default:
			return !GInstr.Is(regDef, .GCastOp) && !GInstr.Is(regDef, .GBinOp);
		}
	}

	public static bool IsGuaranteedNotToBeUndefOrPoison(Register reg, MachineRegisterInfo mri, int depth, UndefPoisonKind kind)
	{
		if (depth >= 6)
			return false;
		let regDef = mri.GetVirtualDef(reg);
		switch (regDef.Opcode)
		{
		case TargetOpcode.G_FREEZE:
			return true;
		case TargetOpcode.G_IMPLICIT_DEF:
			return !IncludesUndef(kind);
		case TargetOpcode.G_CONSTANT, TargetOpcode.G_FCONSTANT:
			return true;
		case TargetOpcode.G_BUILD_VECTOR:
			let bv = regDef;
			let numSources = (bv.NumOperands - 1);
			for (int i < numSources)
			{
				if (!IsGuaranteedNotToBeUndefOrPoison(bv[i + 1].Reg, mri, depth + 1, kind))
					return false;
			}
			return true;
		case TargetOpcode.G_PHI:
			let phi = regDef;
			let numIncoming = ((phi.NumOperands - 1) / 2);
			for (int i < numIncoming)
			{
				if (!IsGuaranteedNotToBeUndefOrPoison((phi[i * 2 + 1].Reg), mri, depth + 1, kind))
					return false;
			}
			return true;
		default:
			bool UsesAreGood()
			{
				for (let mo in regDef.ExplicitUses)
				{
					if (mo.IsReg && !IsGuaranteedNotToBeUndefOrPoison(mo.Reg, mri, depth + 1, kind))
						return false;
				}
				return true;
			}
			return !CanCreateUndefOrPoison(reg, mri, true, kind) && UsesAreGood();
		}
	}

	public static bool CanCreateUndefOrPoison(Register reg, MachineRegisterInfo mri, bool considerFlagsAndMetadata) => CanCreateUndefOrPoison(reg, mri,
		considerFlagsAndMetadata, UndefPoisonKind.UndefOrPoison);

	public static bool CanCreatePoison(Register reg, MachineRegisterInfo mri, bool considerFlagsAndMetadata = true) => CanCreateUndefOrPoison(reg, mri,
		considerFlagsAndMetadata, UndefPoisonKind.PoisonOnly);

	public static bool IsGuaranteedNotToBeUndefOrPoison(Register reg, MachineRegisterInfo mri, int depth) => IsGuaranteedNotToBeUndefOrPoison(reg, mri, depth,
		UndefPoisonKind.UndefOrPoison);

	public static bool IsGuaranteedNotToBePoison(Register reg, MachineRegisterInfo mri, int depth) => IsGuaranteedNotToBeUndefOrPoison(reg, mri, depth,
		UndefPoisonKind.PoisonOnly);

	public static bool IsGuaranteedNotToBeUndef(Register reg, MachineRegisterInfo mri, int depth) => IsGuaranteedNotToBeUndefOrPoison(reg, mri, depth,
		UndefPoisonKind.UndefOnly);

	/// The type of a value of the IR, which must have a size.
	public static LLT GetLLTForType(IRType type, DataLayout layout)
	{
		if (type.IsVector)
		{
			let element = GetLLTForType(type.ElementType, layout);
			return ((type.NumElements == 1) && !type.IsScalableVector) ? element : LLT.Vector((.)type.NumElements, element, type.IsScalableVector);
		}
		if (type.IsPointer)
			return LLT.Pointer(type.AddressSpace, layout.PointerBits(type.AddressSpace));
		if (type.IsToken)
			return LLT.Token;
		return LLT.Scalar((.)layout.SizeInBits(type));
	}

	static void SalvageDebugInfoForValue(MachineRegisterInfo mri, MachineInstr mi, MachineInstr user)
	{
		// The register is an address if the second operand is a number.
		if (user[1].IsImm)
			return;
		let ops = scope List<uint64>();
		if (mi.Opcode == TargetOpcode.G_TRUNC)
		{
			let type = mri.GetType(mi[1].Reg);
			if (!type.IsScalar)
				return;
			DIExpr.AppendExtOps(ops, type.Bits, mri.GetType(mi[0].Reg).Bits, false);
		}
		else if (!mi.IsCopy)
			return;
		let expression = DIExpr.AppendOpsToArg((MDNode)user.DebugExpression.Metadata, ops, 0, true);
		// Longer ones would make the information too large.
		if (DIExpr.GetNumElements(expression) > 128)
			return;
		user[0].Reg = mi[1].Reg;
		user[0].SubReg = mi[1].SubReg;
		user.DebugExpression.Metadata = expression;
	}

	/// Keeps what debug information says about an instruction that is about to go away.
	public static void SalvageDebugInfo(MachineRegisterInfo mri, MachineInstr mi)
	{
		for (let def in mi.ExplicitDefs)
		{
			let users = scope List<MachineInstr>();
			for (let user in mri.UseInstructions(def.Reg))
			{
				if (user.IsNonListDebugValue && (user.NumOperands == 4))
					users.Add(user);
			}
			for (let user in users)
				SalvageDebugInfoForValue(mri, mi, user);
		}
	}

	public static IRType GetTypeForLLT(LLT ty, Context c)
	{
		if (ty.IsVector)
			return c.GetVector(c.GetInt(ty.ScalarBits), (.)ty.Count);
		return c.GetInt(ty.Bits);
	}

	public static bool IsAssertMI(MachineInstr mi)
	{
		switch (mi.Opcode)
		{
		case TargetOpcode.G_ASSERT_ALIGN, TargetOpcode.G_ASSERT_SEXT, TargetOpcode.G_ASSERT_ZEXT:
			return true;
		default:
			return false;
		}
	}
}
