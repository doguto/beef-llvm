// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/TargetLowering.h (what CodeGenPrepare asks a target)
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Enum that describes what type of support for selects the target has.
enum SelectSupportKind
{
	/// The target supports scalar selects (ex: cmov).
	case ScalarValSelect;
	/// The target supports selects with a scalar condition and vector values (ex: cmov).
	case ScalarCondVectorVal;
	/// The target supports vector selects with a vector mask (ex: x86 blends).
	case VectorMaskSelect;
}

extension TargetLowering
{
	/// Whether an extension of a load can be folded into the load.
	public bool IsExtLoad(MemoryInst load, Instruction ext, DataLayout layout)
	{
		let vt = GetValueType(layout, ext.mType);
		let loadVT = GetValueType(layout, load.mType);
		// If the load has other users and the truncate is not free, the ext
		// probably isn't free.
		if (!load.HasOneUse && (IsTypeLegal(loadVT) || !IsTypeLegal(vt)) && !IsTruncateFree(ext.mType, load.mType))
			return false;
		// Check whether the target supports casts folded into loads.
		return IsLoadExtLegal((ext.mOpcode == .ZExt) ? LoadExtType.ZExtLoad : LoadExtType.SExtLoad, vt, loadVT);
	}

	/// Whether to combine an extension with a load through instructions in between.
	public virtual bool EnableExtLdPromotion => false;
	public virtual bool IsSelectSupported(SelectSupportKind kind) => true;
	/// Return true if the heuristic to prefer icmp eq zero should be used in code gen prepare.
	public virtual bool PreferZeroCompareBranch => false;
	/// Return true if the pointer arguments to the call should be aligned by aligning the object whose address is being passed.
	/// If so then minSize is set to the minimum size the object must be to be aligned and prefAlign is set to the preferred
	/// alignment.
	public virtual bool ShouldAlignPointerArgs(CallBase call, out uint64 minSize, out uint64 prefAlign)
	{
		minSize = 0;
		prefAlign = 1;
		return false;
	}

	/// CodeGenPrepare sinks address calculations into the same BB as Load/Store
	/// instructions reading the address. This allows as much computation as
	/// possible to be done in the address mode for that operand. This hook lets
	/// targets also pass back when this should be done on intrinsics which
	/// load/store.
	public virtual bool GetAddrModeArguments(CallBase call, List<Value> ops, out IRType accessType)
	{
		accessType = null;
		return false;
	}

	/// Returns true if the targets addressing mode can target thread local storage (TLS).
	public virtual bool AddressingModeSupportsTLS(GlobalValue global) => false;
	/// Return the prefered common base offset.
	public virtual int64 GetPreferredLargeGEPBaseOffset(int64 minOffset, int64 maxOffset) => 0;
	/// Whether GEPs with offsets that no instruction can hold should share a new base.
	public virtual bool ShouldConsiderGEPOffsetSplit => false;

	/// Given a shuffle vector representing a vector splat, return a new
	/// scalar type of size equal to its scalar type if the new type is more
	/// profitable. Returns null otherwise. For example under MVE float splats
	/// are converted to integer to prevent the need to move from SPR to GPR
	/// registers.
	public virtual IRType ShouldConvertSplatType(ShuffleVectorInst shuffle) => null;

	/// Try to optimize extending or truncating conversion instructions (like zext, trunc, fptoui, uitofp) for the target.
	public virtual bool OptimizeExtendOrTruncateConversion(Instruction inst, Loop loop, TargetTransformInfo target) => false;

	/// Get the maximum supported factor for interleaved memory accesses.
	public virtual int MaxSupportedInterleaveFactor => 2;
	/// Replaces a load whose lanes the shuffles take apart. Lane i of shuffle s is lane i * factor + indices[s] of the load.
	public virtual bool LowerInterleavedLoad(MemoryInst load, Span<ShuffleVectorInst> shuffles, Span<int32> indices, int factor) => false;
	/// Replaces a store of what a shuffle puts together.
	public virtual bool LowerInterleavedStore(MemoryInst store, ShuffleVectorInst shuffle, int factor) => false;

	/// Return true if the target may be able emit the call instruction as a tail
	/// call. This is used by optimization passes to determine if it's profitable
	/// to duplicate return instructions to enable tailcall optimization.
	public virtual bool MayBeEmittedAsTailCall(CallBase call) => false;

	/// Get the ISD node that corresponds to the Instruction class opcode, or 0.
	public static int32 InstructionOpcodeToISD(Opcode opcode)
	{
		switch (opcode)
		{
		case .FNeg: return ISD.FNEG;
		case .Add: return ISD.ADD;
		case .FAdd: return ISD.FADD;
		case .Sub: return ISD.SUB;
		case .FSub: return ISD.FSUB;
		case .Mul: return ISD.MUL;
		case .FMul: return ISD.FMUL;
		case .UDiv: return ISD.UDIV;
		case .SDiv: return ISD.SDIV;
		case .FDiv: return ISD.FDIV;
		case .URem: return ISD.UREM;
		case .SRem: return ISD.SREM;
		case .FRem: return ISD.FREM;
		case .Shl: return ISD.SHL;
		case .LShr: return ISD.SRL;
		case .AShr: return ISD.SRA;
		case .And: return ISD.AND;
		case .Or: return ISD.OR;
		case .Xor: return ISD.XOR;
		case .Load: return ISD.LOAD;
		case .Store: return ISD.STORE;
		case .Trunc: return ISD.TRUNCATE;
		case .ZExt: return ISD.ZERO_EXTEND;
		case .SExt: return ISD.SIGN_EXTEND;
		case .FPToUI: return ISD.FP_TO_UINT;
		case .FPToSI: return ISD.FP_TO_SINT;
		case .UIToFP: return ISD.UINT_TO_FP;
		case .SIToFP: return ISD.SINT_TO_FP;
		case .FPTrunc: return ISD.FP_ROUND;
		case .FPExt: return ISD.FP_EXTEND;
		case .PtrToAddr, .PtrToInt, .IntToPtr, .BitCast: return ISD.BITCAST;
		case .AddrSpaceCast: return ISD.ADDRSPACECAST;
		case .ICmp, .FCmp: return ISD.SETCC;
		case .Select: return ISD.SELECT;
		case .ExtractElement: return ISD.EXTRACT_VECTOR_ELT;
		case .InsertElement: return ISD.INSERT_VECTOR_ELT;
		case .ShuffleVector: return ISD.VECTOR_SHUFFLE;
		case .ExtractValue, .InsertValue: return ISD.MERGE_VALUES;
		case .Freeze: return ISD.FREEZE;
		default: return 0;
		}
	}
}
