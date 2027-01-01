// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/GlobalISel/GenericMachineInstrs.h
using System;
using BeefLLVM.Support;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// The groups of generic instructions, which are classes upstream. Here an instruction has only its opcode, and this tells whether it is in a group.
static class GInstr
{
	public enum Class : uint8
	{
		case GenericMachineInstr, GMemOperation, GLoadStore, GIndexedLoad, GIndexedExtLoad, GIndexedAnyExtLoad, GIndexedStore, GAnyLoad, GLoad, GExtLoad,
			GSExtLoad, GZExtLoad, GStore, GUnmerge, GMergeLikeInstr, GMerge, GConcatVectors, GBuildVector, GBuildVectorTrunc, GShuffleVector, GPtrAdd,
			GImplicitDef, GSelect, GAnyCmp, GICmp, GFCmp, GBinOpCarryOut, GAddSubCarryOut, GAddCarryOut, GSubCarryOut, GAddSubCarryInOut, GVecReduce, GPhi,
			GBinOp, GIntBinOp, GFBinOp, GLogicalBinOp, GAdd, GAnd, GOr, GExtractVectorElement, GInsertVectorElement, GExtractSubvector, GInsertSubvector, GFreeze,
			GCastOp, GSext, GZext, GAnyExt, GTrunc, GVScale, GStepVector, GSub, GMul, GShl, GSUCmp, GExtOp, GExtOrTruncOp, GSplatVector;
	}

	public static bool Is(MachineInstr inst, Class group)
	{
		switch (group)
		{
		case .GenericMachineInstr: return inst.IsPreISelGenericOpcode;
		case .GMemOperation: return inst.IsPreISelGenericOpcode && inst.HasOneMemOperand;
		case .GLoadStore:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_LOAD, TargetOpcode.G_STORE, TargetOpcode.G_ZEXTLOAD, TargetOpcode.G_SEXTLOAD: return true;
			default: return false;
			}
		case .GIndexedLoad: return inst.Opcode == TargetOpcode.G_INDEXED_LOAD;
		case .GIndexedExtLoad:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_INDEXED_SEXTLOAD, TargetOpcode.G_INDEXED_ZEXTLOAD: return true;
			default: return false;
			}
		case .GIndexedAnyExtLoad:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_INDEXED_LOAD, TargetOpcode.G_INDEXED_ZEXTLOAD, TargetOpcode.G_INDEXED_SEXTLOAD: return true;
			default: return false;
			}
		case .GIndexedStore: return inst.Opcode == TargetOpcode.G_INDEXED_STORE;
		case .GAnyLoad:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_LOAD, TargetOpcode.G_ZEXTLOAD, TargetOpcode.G_SEXTLOAD: return true;
			default: return false;
			}
		case .GLoad: return inst.Opcode == TargetOpcode.G_LOAD;
		case .GExtLoad:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_SEXTLOAD, TargetOpcode.G_ZEXTLOAD: return true;
			default: return false;
			}
		case .GSExtLoad: return inst.Opcode == TargetOpcode.G_SEXTLOAD;
		case .GZExtLoad: return inst.Opcode == TargetOpcode.G_ZEXTLOAD;
		case .GStore: return inst.Opcode == TargetOpcode.G_STORE;
		case .GUnmerge: return inst.Opcode == TargetOpcode.G_UNMERGE_VALUES;
		case .GMergeLikeInstr:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_MERGE_VALUES, TargetOpcode.G_CONCAT_VECTORS, TargetOpcode.G_BUILD_VECTOR: return true;
			default: return false;
			}
		case .GMerge: return inst.Opcode == TargetOpcode.G_MERGE_VALUES;
		case .GConcatVectors: return inst.Opcode == TargetOpcode.G_CONCAT_VECTORS;
		case .GBuildVector: return inst.Opcode == TargetOpcode.G_BUILD_VECTOR;
		case .GBuildVectorTrunc: return inst.Opcode == TargetOpcode.G_BUILD_VECTOR_TRUNC;
		case .GShuffleVector: return inst.Opcode == TargetOpcode.G_SHUFFLE_VECTOR;
		case .GPtrAdd: return inst.Opcode == TargetOpcode.G_PTR_ADD;
		case .GImplicitDef: return inst.Opcode == TargetOpcode.G_IMPLICIT_DEF;
		case .GSelect: return inst.Opcode == TargetOpcode.G_SELECT;
		case .GAnyCmp:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_ICMP, TargetOpcode.G_FCMP: return true;
			default: return false;
			}
		case .GICmp: return inst.Opcode == TargetOpcode.G_ICMP;
		case .GFCmp: return inst.Opcode == TargetOpcode.G_FCMP;
		case .GBinOpCarryOut:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_UADDO, TargetOpcode.G_SADDO, TargetOpcode.G_USUBO, TargetOpcode.G_SSUBO, TargetOpcode.G_UADDE,
				TargetOpcode.G_SADDE, TargetOpcode.G_USUBE, TargetOpcode.G_SSUBE, TargetOpcode.G_UMULO, TargetOpcode.G_SMULO: return true;
			default: return false;
			}
		case .GAddSubCarryOut:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_UADDO, TargetOpcode.G_SADDO, TargetOpcode.G_USUBO, TargetOpcode.G_SSUBO, TargetOpcode.G_UADDE,
				TargetOpcode.G_SADDE, TargetOpcode.G_USUBE, TargetOpcode.G_SSUBE: return true;
			default: return false;
			}
		case .GAddCarryOut:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_UADDO, TargetOpcode.G_SADDO: return true;
			default: return false;
			}
		case .GSubCarryOut:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_USUBO, TargetOpcode.G_SSUBO: return true;
			default: return false;
			}
		case .GAddSubCarryInOut:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_UADDE, TargetOpcode.G_SADDE, TargetOpcode.G_USUBE, TargetOpcode.G_SSUBE: return true;
			default: return false;
			}
		case .GVecReduce:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_VECREDUCE_FADD, TargetOpcode.G_VECREDUCE_FMUL, TargetOpcode.G_VECREDUCE_FMAX, TargetOpcode.G_VECREDUCE_FMIN,
				TargetOpcode.G_VECREDUCE_FMAXIMUM, TargetOpcode.G_VECREDUCE_FMINIMUM, TargetOpcode.G_VECREDUCE_ADD, TargetOpcode.G_VECREDUCE_MUL,
				TargetOpcode.G_VECREDUCE_AND, TargetOpcode.G_VECREDUCE_OR, TargetOpcode.G_VECREDUCE_XOR, TargetOpcode.G_VECREDUCE_SMAX,
				TargetOpcode.G_VECREDUCE_SMIN, TargetOpcode.G_VECREDUCE_UMAX, TargetOpcode.G_VECREDUCE_UMIN: return true;
			default: return false;
			}
		case .GPhi: return inst.Opcode == TargetOpcode.G_PHI;
		case .GBinOp:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_ADD, TargetOpcode.G_SUB, TargetOpcode.G_MUL, TargetOpcode.G_SDIV, TargetOpcode.G_UDIV, TargetOpcode.G_SREM,
				TargetOpcode.G_UREM, TargetOpcode.G_SMIN, TargetOpcode.G_SMAX, TargetOpcode.G_UMIN, TargetOpcode.G_UMAX, TargetOpcode.G_FMINNUM,
				TargetOpcode.G_FMAXNUM, TargetOpcode.G_FMINNUM_IEEE, TargetOpcode.G_FMAXNUM_IEEE, TargetOpcode.G_FMINIMUM,
				TargetOpcode.G_FMAXIMUM, TargetOpcode.G_FADD, TargetOpcode.G_FSUB, TargetOpcode.G_FMUL, TargetOpcode.G_FDIV, TargetOpcode.G_FPOW,
				TargetOpcode.G_AND, TargetOpcode.G_OR, TargetOpcode.G_XOR: return true;
			default: return false;
			}
		case .GIntBinOp:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_ADD, TargetOpcode.G_SUB, TargetOpcode.G_MUL, TargetOpcode.G_SDIV, TargetOpcode.G_UDIV, TargetOpcode.G_SREM,
				TargetOpcode.G_UREM, TargetOpcode.G_SMIN, TargetOpcode.G_SMAX, TargetOpcode.G_UMIN, TargetOpcode.G_UMAX: return true;
			default: return false;
			}
		case .GFBinOp:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_FMINNUM, TargetOpcode.G_FMAXNUM, TargetOpcode.G_FMINNUM_IEEE, TargetOpcode.G_FMAXNUM_IEEE, TargetOpcode.G_FMINIMUM,
				TargetOpcode.G_FMAXIMUM, TargetOpcode.G_FADD, TargetOpcode.G_FSUB, TargetOpcode.G_FMUL, TargetOpcode.G_FDIV, TargetOpcode.G_FPOW: return true;
			default: return false;
			}
		case .GLogicalBinOp:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_AND, TargetOpcode.G_OR, TargetOpcode.G_XOR: return true;
			default: return false;
			}
		case .GAdd: return inst.Opcode == TargetOpcode.G_ADD;
		case .GAnd: return inst.Opcode == TargetOpcode.G_AND;
		case .GOr: return inst.Opcode == TargetOpcode.G_OR;
		case .GExtractVectorElement: return inst.Opcode == TargetOpcode.G_EXTRACT_VECTOR_ELT;
		case .GInsertVectorElement: return inst.Opcode == TargetOpcode.G_INSERT_VECTOR_ELT;
		case .GExtractSubvector: return inst.Opcode == TargetOpcode.G_EXTRACT_SUBVECTOR;
		case .GInsertSubvector: return inst.Opcode == TargetOpcode.G_INSERT_SUBVECTOR;
		case .GFreeze: return inst.Opcode == TargetOpcode.G_FREEZE;
		case .GCastOp:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_ADDRSPACE_CAST, TargetOpcode.G_FPEXT, TargetOpcode.G_FPTOSI, TargetOpcode.G_FPTOUI, TargetOpcode.G_FPTOSI_SAT,
				TargetOpcode.G_FPTOUI_SAT, TargetOpcode.G_FPTRUNC, TargetOpcode.G_INTTOPTR, TargetOpcode.G_PTRTOINT, TargetOpcode.G_SEXT,
				TargetOpcode.G_SITOFP, TargetOpcode.G_TRUNC, TargetOpcode.G_TRUNC_SSAT_S, TargetOpcode.G_TRUNC_SSAT_U,
				TargetOpcode.G_TRUNC_USAT_U, TargetOpcode.G_UITOFP, TargetOpcode.G_ZEXT, TargetOpcode.G_ANYEXT: return true;
			default: return false;
			}
		case .GSext: return inst.Opcode == TargetOpcode.G_SEXT;
		case .GZext: return inst.Opcode == TargetOpcode.G_ZEXT;
		case .GAnyExt: return inst.Opcode == TargetOpcode.G_ANYEXT;
		case .GTrunc: return inst.Opcode == TargetOpcode.G_TRUNC;
		case .GVScale: return inst.Opcode == TargetOpcode.G_VSCALE;
		case .GStepVector: return inst.Opcode == TargetOpcode.G_STEP_VECTOR;
		case .GSub: return inst.Opcode == TargetOpcode.G_SUB;
		case .GMul: return inst.Opcode == TargetOpcode.G_MUL;
		case .GShl: return inst.Opcode == TargetOpcode.G_SHL;
		case .GSUCmp:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_SCMP, TargetOpcode.G_UCMP: return true;
			default: return false;
			}
		case .GExtOp:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_SEXT, TargetOpcode.G_ZEXT, TargetOpcode.G_ANYEXT: return true;
			default: return false;
			}
		case .GExtOrTruncOp:
			switch (inst.Opcode)
			{
			case TargetOpcode.G_SEXT, TargetOpcode.G_ZEXT, TargetOpcode.G_ANYEXT, TargetOpcode.G_TRUNC: return true;
			default: return false;
			}
		case .GSplatVector: return inst.Opcode == TargetOpcode.G_SPLAT_VECTOR;
		}
	}

	/// The instruction if it is in the group, otherwise null.
	public static MachineInstr As(MachineInstr inst, Class group) => ((inst != null) && Is(inst, group)) ? inst : null;
}
