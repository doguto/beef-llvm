// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/{Instruction.def,InstrTypes.h,FMF.h}
using System;

namespace BeefLLVM.IR;

enum Opcode
{
	case Ret, Br, Switch, IndirectBr, Invoke, Resume, Unreachable, CleanupRet, CatchRet, CatchSwitch, CallBr;
	case FNeg;
	case Add, FAdd, Sub, FSub, Mul, FMul, UDiv, SDiv, FDiv, URem, SRem, FRem, Shl, LShr, AShr, And, Or, Xor;
	case Alloca, Load, Store, GetElementPtr, Fence, AtomicCmpXchg, AtomicRMW;
	case Trunc, ZExt, SExt, FPToUI, FPToSI, UIToFP, SIToFP, FPTrunc, FPExt, PtrToInt, PtrToAddr, IntToPtr, BitCast, AddrSpaceCast;
	case CleanupPad, CatchPad;
	case ICmp, FCmp, PHI, Call, Select, VAArg, ExtractElement, InsertElement, ShuffleVector, ExtractValue, InsertValue, LandingPad, Freeze;

	const StringView[?] cNames = .(
		"ret", "br", "switch", "indirectbr", "invoke", "resume", "unreachable", "cleanupret", "catchret", "catchswitch", "callbr",
		"fneg",
		"add", "fadd", "sub", "fsub", "mul", "fmul", "udiv", "sdiv", "fdiv", "urem", "srem", "frem", "shl", "lshr", "ashr", "and", "or", "xor",
		"alloca", "load", "store", "getelementptr", "fence", "cmpxchg", "atomicrmw",
		"trunc", "zext", "sext", "fptoui", "fptosi", "uitofp", "sitofp", "fptrunc", "fpext", "ptrtoint", "ptrtoaddr", "inttoptr", "bitcast", "addrspacecast",
		"cleanuppad", "catchpad",
		"icmp", "fcmp", "phi", "call", "select", "va_arg", "extractelement", "insertelement", "shufflevector", "extractvalue", "insertvalue", "landingpad", "freeze");

	public StringView Name => cNames[(int)this];

	public static bool FromName(StringView name, out Opcode opcode)
	{
		for (int i < cNames.Count)
		{
			if (cNames[i] == name)
			{
				opcode = (.)i;
				return true;
			}
		}
		opcode = default;
		return false;
	}

	public bool IsTerminator => this <= .CallBr;
	public bool IsBinaryOp => (this >= .Add) && (this <= .Xor);
	public bool IsCast => (this >= .Trunc) && (this <= .AddrSpaceCast);
	public bool IsShift => (this >= .Shl) && (this <= .AShr);
	public bool IsIntDivRem => (this == .UDiv) || (this == .SDiv) || (this == .URem) || (this == .SRem);
	public bool IsFloatBinaryOp => (this == .FAdd) || (this == .FSub) || (this == .FMul) || (this == .FDiv) || (this == .FRem);
	public bool IsCommutative => (this == .Add) || (this == .FAdd) || (this == .Mul) || (this == .FMul) || (this == .And) || (this == .Or) || (this == .Xor);
	/// Carries nuw and nsw.
	public bool CanWrap => (this == .Add) || (this == .Sub) || (this == .Mul) || (this == .Shl) || (this == .Trunc);
	public bool CanBeExact => (this == .UDiv) || (this == .SDiv) || (this == .LShr) || (this == .AShr);
	public bool CanBeNonNeg => (this == .ZExt) || (this == .UIToFP);
}

/// Optional markers on instructions and constant expressions.
enum InstFlags : uint32
{
	None = 0,
	NUW = 1,
	NSW = 2,
	Exact = 4,
	Disjoint = 8,
	InBounds = 0x10,
	NUSW = 0x20,
	NonNeg = 0x40,
	SameSign = 0x80,
	Reassoc = 0x100,
	NoNaNs = 0x200,
	NoInfs = 0x400,
	NoSignedZeros = 0x800,
	AllowReciprocal = 0x1000,
	AllowContract = 0x2000,
	ApproxFunc = 0x4000,
	FastMath = 0x7F00,
	Volatile = 0x8000
}

enum CmpPredicate
{
	case FFalse, OEQ, OGT, OGE, OLT, OLE, ONE, ORD, UNO, UEQ, UGT, UGE, ULT, ULE, UNE, FTrue;
	case IEQ, INE, IUGT, IUGE, IULT, IULE, ISGT, ISGE, ISLT, ISLE;

	const StringView[?] cNames = .("false", "oeq", "ogt", "oge", "olt", "ole", "one", "ord", "uno", "ueq", "ugt", "uge", "ult", "ule", "une", "true",
		"eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle");

	public bool IsInt => this >= .IEQ;
	public StringView Name => cNames[(int)this];
	public bool IsSigned => this >= .ISGT;
	public bool IsUnsigned => (this >= .IUGT) && (this <= .IULE);
	public bool IsEquality => (this == .IEQ) || (this == .INE);

	public static bool FromName(StringView name, bool isInt, out CmpPredicate predicate)
	{
		int first = isInt ? (int)CmpPredicate.IEQ : 0;
		int end = isInt ? cNames.Count : (int)CmpPredicate.IEQ;
		for (int i = first; i < end; i++)
		{
			if (cNames[i] == name)
			{
				predicate = (.)i;
				return true;
			}
		}
		predicate = default;
		return false;
	}

	/// The predicate that is true exactly when this one is false.
	public CmpPredicate Inverse
	{
		get
		{
			// Float predicates are bit sets of {equal, greater, less, unordered}.
			if (!IsInt)
				return (.)((int)this ^ 15);
			switch (this)
			{
			case .IEQ: return .INE;
			case .INE: return .IEQ;
			case .IUGT: return .IULE;
			case .IUGE: return .IULT;
			case .IULT: return .IUGE;
			case .IULE: return .IUGT;
			case .ISGT: return .ISLE;
			case .ISGE: return .ISLT;
			case .ISLT: return .ISGE;
			default: return .ISGT;
			}
		}
	}

	/// The predicate that gives the same result with the operands exchanged.
	public CmpPredicate Swapped
	{
		get
		{
			if (!IsInt)
			{
				int bits = (int)this;
				return (.)((bits & 9) | ((bits & 2) << 1) | ((bits & 4) >> 1));
			}
			switch (this)
			{
			case .IUGT: return .IULT;
			case .IUGE: return .IULE;
			case .IULT: return .IUGT;
			case .IULE: return .IUGE;
			case .ISGT: return .ISLT;
			case .ISGE: return .ISLE;
			case .ISLT: return .ISGT;
			case .ISLE: return .ISGE;
			default: return this;
			}
		}
	}
}

enum AtomicOrdering
{
	case NotAtomic, Unordered, Monotonic, Acquire, Release, AcquireRelease, SequentiallyConsistent;

	const StringView[?] cNames = .("not_atomic", "unordered", "monotonic", "acquire", "release", "acq_rel", "seq_cst");
	public StringView Name => cNames[(int)this];

	public static bool FromName(StringView name, out AtomicOrdering ordering)
	{
		for (int i = 1; i < cNames.Count; i++)
		{
			if (cNames[i] == name)
			{
				ordering = (.)i;
				return true;
			}
		}
		ordering = .NotAtomic;
		return false;
	}
}

enum RMWOperation
{
	case Xchg, Add, Sub, And, Nand, Or, Xor, Max, Min, UMax, UMin, FAdd, FSub, FMax, FMin, FMaximum, FMinimum, UIncWrap, UDecWrap, USubCond, USubSat;

	const StringView[?] cNames = .("xchg", "add", "sub", "and", "nand", "or", "xor", "max", "min", "umax", "umin", "fadd", "fsub", "fmax", "fmin",
		"fmaximum", "fminimum", "uinc_wrap", "udec_wrap", "usub_cond", "usub_sat");
	public StringView Name => cNames[(int)this];
	public bool IsFloat => (this >= .FAdd) && (this <= .FMinimum);

	public static bool FromName(StringView name, out RMWOperation operation)
	{
		for (int i < cNames.Count)
		{
			if (cNames[i] == name)
			{
				operation = (.)i;
				return true;
			}
		}
		operation = default;
		return false;
	}
}
