// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineVerifier.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The rules for the operands of single generic instructions.
extension MachineVerifier
{
	LLT TypeOf(MachineInstr inst, int operand) => inst[operand].IsReg ? mRegInfo.GetType(inst[operand].Reg) : LLT.None;

	/// Whether a class that can hold the type has the register. The size of such a copy isn't checked: classes for several types share registers.
	bool HasClassFor(MCRegister register, LLT type)
	{
		for (int i < mRegisterInfo.NumRegClasses)
		{
			let regClass = mRegisterInfo.GetRegClass(i);
			if (!regClass.Contains(register))
				continue;
			for (let name in regClass.mTypes)
			{
				if ((Enum.Parse<MVT>(name, true) case .Ok(let known)) && ((known == .Untyped) || (LLT.Of(known) == type)))
					return true;
			}
		}
		return false;
	}

	/// Whether two operands agree in being vectors and in the number of elements.
	bool VerifyElementMatch(LLT a, LLT b, MachineInstr inst)
	{
		if (a.IsVector != b.IsVector)
		{
			Report("operand types must be all-vector or all-scalar", inst);
			return false;
		}
		if (a.IsVector && !HasSameCount(a, b))
		{
			Report("operand types must preserve number of vector elements", inst);
			return false;
		}
		return true;
	}

	static bool HasSameCount(LLT a, LLT b) => (a.Count == b.Count) && (a.IsScalableVector == b.IsScalableVector);

	void VerifyIntrinsic(MachineInstr inst)
	{
		ref MachineOperand id = ref inst[inst.NumExplicitDefs];
		if (id.mKind != .IntrinsicID)
		{
			Report("G_INTRINSIC first src operand must be an intrinsic ID", inst);
			return;
		}
		if (id.Index == 0)
			return;
		let intrinsic = id.Intrinsic;
		let opcode = inst.Opcode;
		let name = mInstrInfo.GetName(opcode);
		let isPure = (opcode == TargetOpcode.G_INTRINSIC) || (opcode == TargetOpcode.G_INTRINSIC_CONVERGENT);
		if (isPure != intrinsic.DoesNotAccessMemory)
		{
			Report(scope $"{name}{isPure ? " used with intrinsic that accesses memory" : " used with readnone intrinsic"}", inst);
			return;
		}
		let isConvergent = (opcode == TargetOpcode.G_INTRINSIC_CONVERGENT) || (opcode == TargetOpcode.G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS);
		if (isConvergent != intrinsic.IsConvergent)
			Report(scope $"{name}{isConvergent ? " used with a non-convergent intrinsic" : " used with a convergent intrinsic"}", inst);
	}

	void VerifyAssertExt(MachineInstr inst)
	{
		let name = (inst.Opcode == TargetOpcode.G_ASSERT_ZEXT) ? "G_ASSERT_ZEXT" : "G_ASSERT_SEXT";
		if (!inst[2].IsImm)
		{
			Report(scope $"{name} expects an immediate operand #2", inst);
			return;
		}
		let dest = inst[0].Reg;
		let source = inst[1].Reg;
		let size = inst[2].Imm;
		if (size <= 0)
		{
			Report(scope $"{name} size must be >= 1", inst);
			return;
		}
		if (size >= mRegInfo.GetType(source).ScalarBits)
		{
			Report(scope $"{name} size must be less than source bit width", inst);
			return;
		}
		let banks = mFunc.mSubtarget.RegBankInfo;
		let sourceBank = banks?.GetRegBank(source, mRegInfo, mRegisterInfo);
		let destBank = banks?.GetRegBank(dest, mRegInfo, mRegisterInfo);
		// Only the source may have a bank already.
		if ((destBank != null) && (sourceBank != destBank))
		{
			Report(scope $"{name} cannot change register bank", inst);
			return;
		}
		let destClass = mRegInfo.GetClass(dest);
		if ((destClass != null) && (destClass != mRegInfo.GetClass(source)))
			Report(scope $"{name} source and destination register classes must match", inst);
	}

	void VerifyMemory(MachineInstr inst)
	{
		let opcode = inst.Opcode;
		let value = TypeOf(inst, 0);
		if (!TypeOf(inst, 1).IsPointer)
			Report("Generic memory instruction must access a pointer", inst);
		if (inst.MemOperands.Length != 1)
		{
			Report("Generic instruction accessing memory must have one mem operand", inst);
			return;
		}
		let memory = inst.MemOperands[0];
		let type = memory.mType;
		// Nothing holds for sure when only one of the sizes depends on vscale.
		let isComparable = type.IsValid && (type.IsScalableVector == value.IsScalableVector);
		switch (opcode)
		{
		case TargetOpcode.G_ZEXTLOAD, TargetOpcode.G_SEXTLOAD:
			if (isComparable && (type.Bits >= value.Bits))
				Report("Generic extload must have a narrower memory type", inst);
		case TargetOpcode.G_LOAD:
			if (isComparable && (type.Bytes > value.Bytes))
				Report("load memory size cannot exceed result size", inst);
			if (memory.mRanges != null)
			{
				let bound = MDConst.Extract(memory.mRanges.mOperands[0]);
				if ((type.ScalarType != LLT.Scalar(bound.mValue.Width)) || (value.IsScalar != type.IsScalar) ||
					(value.IsVector && (value.Count != type.Count)))
					Report("range is incompatible with the result type", inst);
			}
		default:
			if (isComparable && (value.Bytes < type.Bytes))
				Report("store memory size cannot exceed value size", inst);
		}
		let order = memory.mOrdering;
		if (opcode == TargetOpcode.G_STORE)
		{
			if ((order == .Acquire) || (order == .AcquireRelease))
				Report("atomic store cannot use acquire ordering", inst);
		}
		else if ((order == .Release) || (order == .AcquireRelease))
			Report("atomic load cannot use release ordering", inst);
	}

	void VerifyPointerCast(MachineInstr inst)
	{
		var dest = TypeOf(inst, 0);
		var source = TypeOf(inst, 1);
		if (!dest.IsValid || !source.IsValid)
			return;
		VerifyElementMatch(dest, source, inst);
		dest = dest.ScalarType;
		source = source.ScalarType;
		switch (inst.Opcode)
		{
		case TargetOpcode.G_INTTOPTR:
			if (!dest.IsPointer)
				Report("inttoptr result type must be a pointer", inst);
			if (source.IsPointer)
				Report("inttoptr source type must not be a pointer", inst);
		case TargetOpcode.G_PTRTOINT:
			if (!source.IsPointer)
				Report("ptrtoint source type must be a pointer", inst);
			if (dest.IsPointer)
				Report("ptrtoint result type must not be a pointer", inst);
		default:
			if (!source.IsPointer || !dest.IsPointer)
				Report("addrspacecast types must be pointers", inst);
			else if (source.AddressSpace == dest.AddressSpace)
				Report("addrspacecast must convert different address spaces", inst);
		}
	}

	void VerifyUnmerge(MachineInstr inst)
	{
		let destCount = inst.NumOperands - 1;
		let dest = TypeOf(inst, 0);
		for (int i = 1; i < destCount; i++)
		{
			if (TypeOf(inst, i) != dest)
			{
				Report("G_UNMERGE_VALUES destination types do not match", inst);
				break;
			}
		}
		let source = TypeOf(inst, destCount);
		let isSizeRight = source.Bits == destCount * dest.Bits;
		if (dest.IsVector)
		{
			if (!source.IsVector || ((source.ScalarType != dest.ScalarType) && !source.IsPointerOrPointerVector) ||
				(source.IsScalableVector != dest.IsScalableVector) || !isSizeRight)
				Report("G_UNMERGE_VALUES source operand does not match vector destination operands", inst);
		}
		else if (!isSizeRight)
			Report(source.IsVector ? "G_UNMERGE_VALUES vector source operand does not match scalar destination operands" :
				"G_UNMERGE_VALUES scalar source operand does not match scalar destination operands", inst);
	}

	/// Reports each source from the third operand on whose type differs from the first one's.
	void VerifySameSources(MachineInstr inst, StringView message)
	{
		let type = TypeOf(inst, 1);
		for (int i = 2; i < inst.NumOperands; i++)
		{
			if (TypeOf(inst, i) != type)
				Report(message, inst);
		}
	}

	/// Of G_INSERT_SUBVECTOR and G_EXTRACT_SUBVECTOR.
	void VerifySubvector(MachineInstr inst)
	{
		let isInsert = inst.Opcode == TargetOpcode.G_INSERT_SUBVECTOR;
		let name = isInsert ? "G_INSERT_SUBVECTOR" : "G_EXTRACT_SUBVECTOR";
		StringView message = default;
		let indexOperand = isInsert ? 3 : 2;
		if (!inst[1].IsReg)
			message = scope:: $"{name} first source must be a register";
		else if (isInsert && !inst[2].IsReg)
			message = "G_INSERT_SUBVECTOR second source must be a register";
		else if (!inst[indexOperand].IsImm)
			message = scope:: $"{name} index must be an immediate";
		if (!message.IsEmpty)
		{
			Report(message, inst);
			return;
		}
		let dest = TypeOf(inst, 0);
		let source = TypeOf(inst, isInsert ? 2 : 1);
		let whole = isInsert ? dest : source;
		let part = isInsert ? source : dest;
		let index = (uint64)inst[indexOperand].Imm;
		if (!dest.IsVector)
			message = "Destination type must be a vector";
		else if (!source.IsVector)
			message = isInsert ? "Second source must be a vector" : "Source must be a vector";
		else if (dest.Element != source.Element)
			message = "Element type of vectors must be the same";
		else if (source.IsScalableVector != dest.IsScalableVector)
			message = "Vector types must both be fixed or both be scalable";
		else if (part.Count > whole.Count)
			message = isInsert ? "Second source must be smaller than destination vector" : "Destination vector must be smaller than source vector";
		else if (index % (.)part.Count != 0)
			message = isInsert ? "Index must be a multiple of the second source vector's minimum vector length" :
				"Index must be a multiple of the destination vector's minimum vector length";
		else if ((index >= (.)whole.Count) || (index + (.)part.Count > (.)whole.Count))
			message = isInsert ? "Subvector type and index must not cause insert to overrun the vector being inserted into" :
				"Destination type and index must not cause extract to overrun the source vector";
		if (!message.IsEmpty)
			Report(message, inst);
	}

	void VerifyShuffle(MachineInstr inst)
	{
		if (!inst[3].IsShuffleMask)
		{
			Report("Incorrect mask operand type for G_SHUFFLE_VECTOR", inst);
			return;
		}
		let dest = TypeOf(inst, 0);
		let source = TypeOf(inst, 1);
		if (source != TypeOf(inst, 2))
			Report("Source operands must be the same type", inst);
		StringView message = default;
		if (source.ScalarType != dest.ScalarType)
			message = "G_SHUFFLE_VECTOR cannot change element type";
		else if (!source.IsVector)
			message = "G_SHUFFLE_VECTOR must have vector src";
		else if (!dest.IsVector)
			message = "G_SHUFFLE_VECTOR must have vector dst";
		if (!message.IsEmpty)
		{
			Report(message, inst);
			return;
		}
		let mask = inst[3].Shuffle;
		if (mask.Length != dest.Count)
			Report("Wrong result type for shufflemask", inst);
		for (let index in mask)
		{
			if (index >= 2 * source.Count)
				Report("Out of bounds shuffle index", inst);
		}
	}

	void VerifyMemoryCopy(MachineInstr inst)
	{
		let memory = inst.MemOperands;
		if (memory.Length != 2)
		{
			Report("memcpy/memmove must have 2 memory operands", inst);
			return;
		}
		if (!memory[0].IsStore || memory[0].IsLoad || memory[1].IsStore || !memory[1].IsLoad)
		{
			Report("wrong memory operand types", inst);
			return;
		}
		if (memory[0].Size != memory[1].Size)
			Report("inconsistent memory operand sizes", inst);
		let dest = TypeOf(inst, 0);
		let source = TypeOf(inst, 1);
		if (!dest.IsPointer || !source.IsPointer)
		{
			Report("memory instruction operand must be a pointer", inst);
			return;
		}
		if (dest.AddressSpace != memory[0].AddressSpace)
			Report("inconsistent store address space", inst);
		if (source.AddressSpace != memory[1].AddressSpace)
			Report("inconsistent load address space", inst);
		if ((inst.Opcode != TargetOpcode.G_MEMCPY_INLINE) && (!inst[3].IsImm || ((inst[3].Imm & ~1) != 0)))
			Report("'tail' flag (operand 3) must be an immediate 0 or 1", inst);
	}

	void VerifyMemorySet(MachineInstr inst)
	{
		let memory = inst.MemOperands;
		let name = (inst.Opcode == TargetOpcode.G_MEMSET) ? "memset" : "bzero";
		if (memory.Length != 1)
		{
			Report(scope $"{name} must have 1 memory operand", inst);
			return;
		}
		if (!memory[0].IsStore || memory[0].IsLoad)
		{
			Report(scope $"{name} memory operand must be a store", inst);
			return;
		}
		let dest = TypeOf(inst, 0);
		if (!dest.IsPointer)
		{
			Report(scope $"{name} operand must be a pointer", inst);
			return;
		}
		if (dest.AddressSpace != memory[0].AddressSpace)
			Report(scope $"inconsistent {name} address space", inst);
		ref MachineOperand tail = ref inst[inst.NumOperands - 1];
		if (!tail.IsImm || ((tail.Imm & ~1) != 0))
			Report("'tail' flag (last operand) must be an immediate 0 or 1", inst);
	}

	void VerifyPrefetch(MachineInstr inst)
	{
		if (!TypeOf(inst, 0).IsPointer)
			Report("addr operand must be a pointer", inst, 0);
		else if (!inst[1].IsImm || ((uint64)inst[1].Imm >= 2))
			Report("rw operand must be an immediate 0-1", inst, 1);
		else if (!inst[2].IsImm || ((uint64)inst[2].Imm >= 4))
			Report("locality operand must be an immediate 0-3", inst, 2);
		else if (!inst[3].IsImm || ((uint64)inst[3].Imm >= 2))
			Report("cache type operand must be an immediate 0-1", inst, 3);
	}

	/// What holds for one generic opcode. The instruction has all operands that its description names.
	void VerifyGenericOperands(MachineInstr inst)
	{
		let opcode = inst.Opcode;
		let dest = (inst.NumOperands > 0) ? TypeOf(inst, 0) : LLT.None;
		let source = (inst.NumOperands > 1) ? TypeOf(inst, 1) : LLT.None;
		switch (opcode)
		{
		case TargetOpcode.G_ASSERT_SEXT, TargetOpcode.G_ASSERT_ZEXT: VerifyAssertExt(inst);
		case TargetOpcode.G_CONSTANT:
			if (dest.IsVector)
				Report("Instruction cannot use a vector result type", inst);
			if (!inst[1].IsCImm)
				Report("G_CONSTANT operand must be cimm", inst);
			else if (inst[1].CImm.mValue.Width != dest.Bits)
				Report("inconsistent constant size", inst);
		case TargetOpcode.G_FCONSTANT:
			if (dest.IsVector)
				Report("Instruction cannot use a vector result type", inst);
			if (!inst[1].IsFPImm)
				Report("G_FCONSTANT operand must be fpimm", inst);
			else if (inst[1].FPImm.mValue.mKind.SizeInBits != dest.Bits)
				Report("inconsistent constant size", inst);
		case TargetOpcode.G_LOAD, TargetOpcode.G_STORE, TargetOpcode.G_ZEXTLOAD, TargetOpcode.G_SEXTLOAD: VerifyMemory(inst);
		case TargetOpcode.G_PHI:
			for (int i = 1; i < inst.NumOperands; i++)
			{
				if (!dest.IsValid || (inst[i].IsReg && (TypeOf(inst, i) != dest)))
				{
					Report("Generic Instruction G_PHI has operands with incompatible/missing types", inst);
					break;
				}
			}
		case TargetOpcode.G_BITCAST:
			if (!dest.IsValid || !source.IsValid)
				break;
			if (source.IsPointer != dest.IsPointer)
				Report("bitcast cannot convert between pointers and other types", inst);
			if ((source.Bits != dest.Bits) || (source.IsScalableVector != dest.IsScalableVector))
				Report("bitcast sizes must match", inst);
			if (source == dest)
				Report("bitcast must change the type", inst);
		case TargetOpcode.G_INTTOPTR, TargetOpcode.G_PTRTOINT, TargetOpcode.G_ADDRSPACE_CAST: VerifyPointerCast(inst);
		case TargetOpcode.G_PTR_ADD:
			let offset = TypeOf(inst, 2);
			if (!dest.IsValid || !source.IsValid || !offset.IsValid)
				break;
			if (!source.IsPointerOrPointerVector)
				Report("gep first operand must be a pointer", inst);
			if (offset.IsPointerOrPointerVector)
				Report("gep offset operand must not be a pointer", inst);
			// The index size counts in whole bytes.
			if (source.IsPointerOrPointerVector && (offset.ScalarBits != (mFunc.mSource.mModule.mDataLayout.IndexBits(source.AddressSpace) + 7) / 8 * 8))
				Report("gep offset operand must match index size for address space", inst);
		case TargetOpcode.G_PTRMASK:
			let mask = TypeOf(inst, 2);
			if (!dest.IsValid || !source.IsValid || !mask.IsValid)
				break;
			if (!dest.IsPointerOrPointerVector)
				Report("ptrmask result type must be a pointer", inst);
			if (!mask.ScalarType.IsScalar)
				Report("ptrmask mask type must be an integer", inst);
			VerifyElementMatch(dest, mask, inst);
		case TargetOpcode.G_SEXT, TargetOpcode.G_ZEXT, TargetOpcode.G_ANYEXT, TargetOpcode.G_FPEXT, TargetOpcode.G_TRUNC, TargetOpcode.G_TRUNC_SSAT_S,
			TargetOpcode.G_TRUNC_SSAT_U, TargetOpcode.G_TRUNC_USAT_U, TargetOpcode.G_FPTRUNC:
			if (!dest.IsValid || !source.IsValid)
				break;
			if (dest.IsPointerOrPointerVector || source.IsPointerOrPointerVector)
				Report("Generic extend/truncate can not operate on pointers", inst);
			VerifyElementMatch(dest, source, inst);
			let isExtension = (opcode == TargetOpcode.G_SEXT) || (opcode == TargetOpcode.G_ZEXT) || (opcode == TargetOpcode.G_ANYEXT) || (opcode == TargetOpcode.G_FPEXT);
			if (isExtension && (dest.ScalarBits <= source.ScalarBits))
				Report("Generic extend has destination type no larger than source", inst);
			else if (!isExtension && (dest.ScalarBits >= source.ScalarBits))
				Report("Generic truncate has destination type no smaller than source", inst);
		case TargetOpcode.G_SELECT:
			// One condition may select whole vectors.
			if (dest.IsValid && source.IsVector)
				VerifyElementMatch(dest, source, inst);
		case TargetOpcode.G_MERGE_VALUES:
			if (dest.IsVector || source.IsVector)
				Report("G_MERGE_VALUES cannot operate on vectors", inst);
			if (dest.Bits != source.Bits * (inst.NumOperands - 1))
				Report("G_MERGE_VALUES result size is inconsistent", inst);
			VerifySameSources(inst, "G_MERGE_VALUES source types do not match");
		case TargetOpcode.G_UNMERGE_VALUES: VerifyUnmerge(inst);
		case TargetOpcode.G_BUILD_VECTOR:
			if (!dest.IsVector || source.IsVector)
			{
				Report("G_BUILD_VECTOR must produce a vector from scalar operands", inst);
				break;
			}
			if (dest.Element != source)
				Report("G_BUILD_VECTOR result element type must match source type", inst);
			if (dest.Count != inst.NumOperands - 1)
				Report("G_BUILD_VECTOR must have an operand for each element", inst);
			VerifySameSources(inst, "G_BUILD_VECTOR source operand types are not homogeneous");
		case TargetOpcode.G_BUILD_VECTOR_TRUNC:
			if (!dest.IsVector || source.IsVector)
				Report("G_BUILD_VECTOR_TRUNC must produce a vector from scalar operands", inst);
			VerifySameSources(inst, "G_BUILD_VECTOR_TRUNC source operand types are not homogeneous");
			if (source.Bits <= dest.ScalarBits)
				Report("G_BUILD_VECTOR_TRUNC source operand types are not larger than dest elt type", inst);
		case TargetOpcode.G_CONCAT_VECTORS:
			if (!dest.IsVector || !source.IsVector)
				Report("G_CONCAT_VECTOR requires vector source and destination operands", inst);
			if (inst.NumOperands < 3)
				Report("G_CONCAT_VECTOR requires at least 2 source operands", inst);
			VerifySameSources(inst, "G_CONCAT_VECTOR source operand types are not homogeneous");
			if ((dest.Count != source.Count * (inst.NumOperands - 1)) || (dest.IsScalableVector != source.IsScalableVector))
				Report("G_CONCAT_VECTOR num dest and source elements should match", inst);
		case TargetOpcode.G_ICMP, TargetOpcode.G_FCMP:
			let compared = TypeOf(inst, 2);
			if ((dest.IsVector != compared.IsVector) || (dest.IsVector && !HasSameCount(dest, compared)))
				Report("Generic vector icmp/fcmp must preserve number of lanes", inst);
		case TargetOpcode.G_SCMP, TargetOpcode.G_UCMP:
			if (source.IsPointerOrPointerVector)
				Report("Generic scmp/ucmp does not support pointers as operands", inst);
			else if (dest.IsPointerOrPointerVector)
				Report("Generic scmp/ucmp does not support pointers as a result", inst);
			else if (dest.ScalarBits < 2)
				Report("Result type must be at least 2 bits wide", inst);
			else if ((dest.IsVector != source.IsVector) || (dest.IsVector && !HasSameCount(dest, source)))
				Report("Generic vector scmp/ucmp must preserve number of lanes", inst);
		case TargetOpcode.G_EXTRACT:
			if (!inst[1].IsReg)
				Report("extract source must be a register", inst);
			else if (!inst[2].IsImm)
				Report("extract offset must be a constant", inst);
			else
			{
				if (source.Bits == dest.Bits)
					Report("extract source must be larger than result", inst);
				if ((uint64)(dest.Bits + inst[2].Imm) > (.)source.Bits)
					Report("extract reads past end of register", inst);
			}
		case TargetOpcode.G_INSERT:
			if (!inst[2].IsReg)
				Report("insert source must be a register", inst);
			else if (!inst[3].IsImm)
				Report("insert offset must be a constant", inst);
			else
			{
				let inserted = TypeOf(inst, 2).Bits;
				if (dest.Bits <= inserted)
					Report("inserted size must be smaller than total register", inst);
				if ((uint64)(inserted + inst[3].Imm) > (.)dest.Bits)
					Report("insert writes past end of register", inst);
			}
		case TargetOpcode.G_JUMP_TABLE:
			if (!inst[1].IsJumpTable)
				Report("G_JUMP_TABLE source operand must be a jump table index", inst);
			if (!dest.IsPointer)
				Report("G_JUMP_TABLE dest operand must have a pointer type", inst);
		case TargetOpcode.G_BRJT:
			if (!dest.IsPointer)
				Report("G_BRJT src operand 0 must be a pointer type", inst);
			if (!inst[1].IsJumpTable)
				Report("G_BRJT src operand 1 must be a jump table index", inst);
			if (!inst[2].IsReg || TypeOf(inst, 2).IsPointer)
				Report("G_BRJT src operand 2 must be a scalar reg type", inst);
		case TargetOpcode.G_INTRINSIC, TargetOpcode.G_INTRINSIC_W_SIDE_EFFECTS, TargetOpcode.G_INTRINSIC_CONVERGENT,
			TargetOpcode.G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS: VerifyIntrinsic(inst);
		case TargetOpcode.G_SEXT_INREG:
			if (!inst[2].IsImm)
			{
				Report("G_SEXT_INREG expects an immediate operand #2", inst);
				break;
			}
			if (inst[2].Imm <= 0)
				Report("G_SEXT_INREG size must be >= 1", inst);
			if (inst[2].Imm >= source.ScalarBits)
				Report("G_SEXT_INREG size must be less than source bit width", inst);
		case TargetOpcode.G_BSWAP:
			if ((dest.ScalarBits % 16) != 0)
				Report("G_BSWAP size must be a multiple of 16 bits", inst);
		case TargetOpcode.G_VSCALE:
			if (!inst[1].IsCImm)
				Report("G_VSCALE operand must be cimm", inst);
			else if (inst[1].CImm.mValue.IsZero)
				Report("G_VSCALE immediate cannot be zero", inst);
		case TargetOpcode.G_STEP_VECTOR:
			if (!inst[1].IsCImm)
				Report("operand must be cimm", inst);
			else if (!inst[1].CImm.mValue.IsStrictlyPositive)
				Report("step must be > 0", inst);
			else if (!dest.IsScalableVector)
				Report("Destination type must be a scalable vector", inst);
			else if (!dest.Element.IsScalar)
				Report("Destination element type must be scalar", inst);
			else if (inst[1].CImm.mValue.Width != dest.ScalarBits)
				Report("step bitwidth differs from result type element bitwidth", inst);
		case TargetOpcode.G_INSERT_SUBVECTOR, TargetOpcode.G_EXTRACT_SUBVECTOR: VerifySubvector(inst);
		case TargetOpcode.G_SHUFFLE_VECTOR: VerifyShuffle(inst);
		case TargetOpcode.G_SPLAT_VECTOR:
			if (!dest.IsScalableVector)
				Report("Destination type must be a scalable vector", inst);
			else if (!source.IsScalar && !source.IsPointer)
				Report("Source type must be a scalar or pointer", inst);
			else if (dest.ScalarBits > source.Bits)
				Report("Element type of the destination must be the same size or smaller than the source type", inst);
		case TargetOpcode.G_EXTRACT_VECTOR_ELT:
			if (!dest.IsScalar && !dest.IsPointer)
				Report("Destination type must be a scalar or pointer", inst);
			else if (!source.IsVector)
				Report("First source must be a vector", inst);
			else if (TypeOf(inst, 2).Bits != IndexWidth)
				Report("Index type must match VectorIdxTy", inst);
		case TargetOpcode.G_INSERT_VECTOR_ELT:
			let element = TypeOf(inst, 2);
			if (!dest.IsVector)
				Report("Destination type must be a vector", inst);
			else if (source != dest)
				Report("Destination type and vector type must match", inst);
			else if (!element.IsScalar && !element.IsPointer)
				Report("Inserted element must be a scalar or pointer", inst);
			else if (TypeOf(inst, 3).Bits != IndexWidth)
				Report("Index type must match VectorIdxTy", inst);
		case TargetOpcode.G_DYN_STACKALLOC:
			if (!dest.IsPointer)
				Report("dst operand 0 must be a pointer type", inst);
			else if (!source.IsScalar)
				Report("src operand 1 must be a scalar reg type", inst);
			else if (!inst[2].IsImm)
				Report("src operand 2 must be an immediate type", inst);
		case TargetOpcode.G_MEMCPY_INLINE, TargetOpcode.G_MEMCPY, TargetOpcode.G_MEMMOVE: VerifyMemoryCopy(inst);
		case TargetOpcode.G_BZERO, TargetOpcode.G_MEMSET: VerifyMemorySet(inst);
		case TargetOpcode.G_UBSANTRAP:
			if (!inst[0].IsImm)
				Report("Crash kind must be an immediate", inst, 0);
			else if ((inst[0].Imm < -128) || (inst[0].Imm > 127))
				Report("Crash kind must be 8 bit wide", inst, 0);
		case TargetOpcode.G_VECREDUCE_SEQ_FADD, TargetOpcode.G_VECREDUCE_SEQ_FMUL:
			if (!dest.IsScalar)
				Report("Vector reduction requires a scalar destination type", inst);
			if (!source.IsScalar)
				Report("Sequential FADD/FMUL vector reduction requires a scalar 1st operand", inst);
			if (!TypeOf(inst, 2).IsVector)
				Report("Sequential FADD/FMUL vector reduction must have a vector 2nd operand", inst);
		case TargetOpcode.G_VECREDUCE_FADD, TargetOpcode.G_VECREDUCE_FMUL, TargetOpcode.G_VECREDUCE_FMAX, TargetOpcode.G_VECREDUCE_FMIN,
			TargetOpcode.G_VECREDUCE_FMAXIMUM, TargetOpcode.G_VECREDUCE_FMINIMUM, TargetOpcode.G_VECREDUCE_ADD, TargetOpcode.G_VECREDUCE_MUL,
			TargetOpcode.G_VECREDUCE_AND, TargetOpcode.G_VECREDUCE_OR, TargetOpcode.G_VECREDUCE_XOR, TargetOpcode.G_VECREDUCE_SMAX,
			TargetOpcode.G_VECREDUCE_SMIN, TargetOpcode.G_VECREDUCE_UMAX, TargetOpcode.G_VECREDUCE_UMIN:
			if (!dest.IsScalar)
				Report("Vector reduction requires a scalar destination type", inst);
		case TargetOpcode.G_SBFX, TargetOpcode.G_UBFX:
			if (dest.IsVector)
				Report("Bitfield extraction is not supported on vectors", inst);
		case TargetOpcode.G_SHL, TargetOpcode.G_LSHR, TargetOpcode.G_ASHR, TargetOpcode.G_ROTR, TargetOpcode.G_ROTL:
			if (source.IsVector != TypeOf(inst, 2).IsVector)
				Report("Shifts and rotates require operands to be either all scalars or all vectors", inst);
		case TargetOpcode.G_LLROUND, TargetOpcode.G_LROUND:
			if (!dest.IsValid || !source.IsValid)
				break;
			if (source.IsPointer || dest.IsPointer)
				Report(source.IsPointer ? "Source operand must not be a pointer type" : "Destination operand must not be a pointer type", inst);
			else if (source.IsScalar && !dest.IsScalar)
				Report("All register operands must have scalar types", inst);
			else if (source.IsVector)
				VerifyElementMatch(source, dest, inst);
		case TargetOpcode.G_IS_FPCLASS:
			if (!dest.ScalarType.IsScalar)
				Report("Destination must be a scalar or vector of scalars", inst);
			else if (!source.ScalarType.IsScalar)
				Report("Source must be a scalar or vector of scalars", inst);
			else if (VerifyElementMatch(dest, source, inst))
			{
				if (!inst[2].IsImm)
					Report("floating-point class set (operand 2) must be an immediate", inst);
				else if ((inst[2].Imm < 0) || (inst[2].Imm > 0x3FF))
					Report("Incorrect floating-point class set (operand 2)", inst);
			}
		case TargetOpcode.G_PREFETCH: VerifyPrefetch(inst);
		case TargetOpcode.G_ASSERT_ALIGN:
			if (inst[2].Imm < 1)
				Report("alignment immediate must be >= 1", inst);
		case TargetOpcode.G_CONSTANT_POOL:
			if (!inst[1].IsConstantPool)
				Report("Src operand 1 must be a constant pool index", inst);
			if (!dest.IsPointer)
				Report("Dst operand 0 must be a pointer", inst);
		case TargetOpcode.G_PTRAUTH_GLOBAL_VALUE:
			if (!source.IsPointer)
				Report("addr operand must be a pointer", inst, 1);
		case TargetOpcode.G_SMIN, TargetOpcode.G_SMAX, TargetOpcode.G_UMIN, TargetOpcode.G_UMAX:
			if (dest.IsPointerOrPointerVector)
				Report("Generic smin/smax/umin/umax does not support pointer operands", inst);
		}
	}

	int IndexWidth => mFunc.mSubtarget.TargetLowering.GetVectorIdxWidth(mFunc.mSource.mModule.mDataLayout);
}
