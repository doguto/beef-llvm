// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/InstrEmitter.h and InstrEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Makes machine instructions out of the selected nodes of a basic block. Debug values are not supported.
class InstrEmitter
{
	/// The smallest register class to which virtual registers are constrained. If more would be needed, there is a copy to a new register instead.
	const int cMinClassSize = 4;

	readonly MachineFunction mMF;
	readonly MachineRegisterInfo mRegInfo;
	readonly TargetInstrInfo mTII;
	readonly TargetRegisterInfo mTRI;
	readonly TargetLowering mTLI;
	public readonly MachineBasicBlock mBlock;
	/// The new instructions go in front of this one; null is the end of the block.
	public readonly MachineInstr mInsertPos;
	/// The registers of the values that are there already.
	Dictionary<SDValue, Register> mRegisters = new .() ~ delete _;

	public this(TargetLowering lowering, MachineBasicBlock block, MachineInstr insertPos)
	{
		mMF = block.mFunc;
		mRegInfo = mMF.mRegInfo;
		mTII = mMF.mInstrInfo;
		mTRI = mMF.mRegisterInfo;
		mTLI = lowering;
		mBlock = block;
		mInsertPos = insertPos;
	}

	/// The results of target nodes have register or immediate operands first, then an optional chain, and optional glue operands (which do
	/// not go into the resulting MachineInstr).
	public static int CountResults(SDNode node)
	{
		int count = node.NumValues;
		while ((count > 0) && (node.GetType(count - 1) == MVT.Glue))
			count--;
		if ((count > 0) && (node.GetType(count - 1) == MVT.Other))
			count--;
		return count;
	}

	/// The inputs to target nodes have any actual inputs first, followed by an optional chain operand, then an optional glue operand.
	/// Compute the number of actual operands that will go into the resulting MachineInstr.
	/// Also count physreg RegisterSDNode and RegisterMaskSDNode operands preceding the chain and glue. These operands may be implicit on the
	/// machine instr.
	static int CountOperands(SDNode node, int expectedUses, out int implicitUses)
	{
		int count = node.NumOperands;
		while ((count > 0) && (node[count - 1].Type == MVT.Glue))
			count--;
		if ((count > 0) && (node[count - 1].Opcode == ISD.DEACTIVATION_SYMBOL))
			count--;
		if ((count > 0) && (node[count - 1].Type == MVT.Other))
			count--;
		implicitUses = count - expectedUses;
		for (int i = count; i > expectedUses; i--)
		{
			let operand = node[i - 1].mNode;
			if (operand is RegisterMaskSDNode)
				continue;
			if (let register = operand as RegisterSDNode)
			{
				if (register.mRegister.IsPhysical)
					continue;
			}
			implicitUses = count - i;
			break;
		}
		return count;
	}

	/// An instruction that is not in the block yet.
	MachineInstr Build(int opcode, MDNode debugLoc) => new MachineInstr(mTII.Get(opcode), true, debugLoc);

	/// An instruction in its place.
	MachineInstr Emit(int opcode, MDNode debugLoc)
	{
		let inst = Build(opcode, debugLoc);
		mBlock.Insert(inst, mInsertPos);
		return inst;
	}

	void EmitCopy(Register dest, Register source, MDNode debugLoc) => Emit(TargetOpcode.COPY, debugLoc).Def(dest).Use(source);

	void SetRegister(SDValue value, Register register, bool isClone = false)
	{
		if (isClone)
			mRegisters.Remove(value);
		let isNew = mRegisters.TryAdd(value, register);
		Runtime.Assert(isNew, "Node emitted out of order - early");
	}

	/// The class for a type, or null if no register can hold it.
	TargetRegisterClass GetClassFor(MVT type) => mTLI.IsTypeLegal(type) ? mTLI.GetRegClassFor(type) : null;
	TargetRegisterClass GetOperandClass(MCInstrDesc desc, int operand)
	{
		if (operand >= desc.NumOperands)
			return null;
		let regClass = mTII.GetRegClass(desc, operand);
		return (regClass != null) ? mTRI.GetAllocatableClass(regClass) : null;
	}

	/// For a CopyFromReg node or an implicit physical register output.
	void EmitCopyFromReg(SDValue value, bool isClone, Register source)
	{
		if (source.IsVirtual)
		{
			// Just use the input register directly!
			SetRegister(value, source, isClone);
			return;
		}

		// If the node is only used by a CopyToReg and the dest reg is a vreg, use
		// the CopyToReg'd destination register instead of creating a new vreg.
		Register result = .None;
		bool matchesReg = true;
		let type = value.SimpleType;
		// Stick to the preferred register classes for legal types.
		var useClass = GetClassFor(type);
		for (let user in value.mNode.Users)
		{
			bool matches = true;
			if ((user.mOpcode == ISD.CopyToReg) && (user[2] == value))
			{
				let dest = ((RegisterSDNode)user[1].mNode).mRegister;
				if (dest.IsVirtual)
				{
					result = dest;
					matches = false;
				}
				else if (dest != source)
					matches = false;
			}
			else
			{
				for (int i < user.NumOperands)
				{
					if (user[i] != value)
						continue;
					if ((type == .Other) || (type == .Glue))
						continue;
					matches = false;
					if (user.IsMachineOpcode)
					{
						let desc = mTII.Get(user.MachineOpcode);
						let regClass = GetOperandClass(desc, i + desc.mNumDefs);
						if (useClass == null)
							useClass = regClass;
						else if (regClass != null)
						{
							// If multiple uses expect disjoint register classes, we emit
							// copies in AddRegisterOperand.
							if (let common = mTRI.GetCommonSubClass(useClass, regClass))
								useClass = common;
						}
					}
				}
			}
			matchesReg &= matches;
			if (result.IsValid)
				break;
		}

		let sourceClass = mTRI.GetMinimalClass(source.Physical, type);
		// Figure out the register class to create for the destreg.
		TargetRegisterClass destClass;
		if (result.IsValid)
			destClass = mRegInfo.GetClass(result);
		else
			destClass = useClass ?? sourceClass;

		// If all uses are reading from the src physical register and copying the
		// register is either impossible or very expensive, then don't create a copy.
		if (matchesReg && (sourceClass.mCopyCost < 0))
			result = source;
		else
		{
			// Create the reg, emit the copy.
			result = mRegInfo.CreateVirtual(destClass);
			EmitCopy(result, source, value.mNode.mDebugLoc);
		}
		SetRegister(value, result, isClone);
	}

	void CreateVirtualRegisters(SDNode node, MachineInstr inst, MCInstrDesc desc, bool isClone, bool isCloned)
	{
		let numResults = CountResults(node);
		let hasVariadicDefs = desc.IsVariadic && desc.Has(.VariadicOpsAreDefs);
		let count = (hasVariadicDefs || (node.MachineOpcode == TargetOpcode.STATEPOINT)) ? numResults : desc.mNumDefs;
		for (int i < count)
		{
			// If the specific node value is only used by a CopyToReg and the dest reg
			// is a vreg in the same register class, use the CopyToReg'd destination
			// register instead of creating a new vreg.
			Register result = .None;
			var regClass = GetOperandClass(desc, i);
			// Always let the value type influence the used register class. The
			// constraints on the instruction may be too lax to represent the value
			// type correctly. For example, a 64-bit float (X86::FR64) can't live in
			// the 32-bit float super-class (X86::FR32).
			if ((i < numResults) && mTLI.IsTypeLegal(node.GetSimpleType(i)))
			{
				var typeClass = mTLI.GetRegClassFor(node.GetSimpleType(i));
				if (regClass != null)
					typeClass = mTRI.GetCommonSubClass(regClass, typeClass);
				if (typeClass != null)
					regClass = typeClass;
			}
			if (desc.Has(.HasOptionalDef))
				CodeGenError.Fatal(scope $"an instruction with an optional definition ({mTII.GetName(desc.mOpcode)}) is not supported");

			if (!isClone && !isCloned)
			{
				for (let user in node.Users)
				{
					if ((user.mOpcode == ISD.CopyToReg) && (user[2] == SDValue(node, i)))
					{
						let register = ((RegisterSDNode)user[1].mNode).mRegister;
						if (register.IsVirtual && (mRegInfo.GetClass(register) == regClass))
						{
							result = register;
							break;
						}
					}
				}
			}
			if (!result.IsValid)
			{
				Runtime.Assert(regClass != null, "Isn't a register operand!");
				result = mRegInfo.CreateVirtual(regClass);
			}
			inst.Def(result);

			// If this def corresponds to a result of the SDNode insert the VRBase into
			// the lookup map.
			if (i < numResults)
				SetRegister(.(node, i), result, isClone);
		}
	}

	static bool IsImplicitDef(SDValue value) => value.IsMachineOpcode && (value.MachineOpcode == TargetOpcode.IMPLICIT_DEF);

	/// The virtual register corresponding to the specified result of the specified node.
	Register GetRegister(SDValue value)
	{
		if (IsImplicitDef(value))
		{
			// Add an IMPLICIT_DEF instruction before every use.
			// IMPLICIT_DEF can produce any type of result so its MCInstrDesc
			// does not include operand register class info.
			let register = mRegInfo.CreateVirtual(mTLI.GetRegClassFor(value.SimpleType));
			Emit(TargetOpcode.IMPLICIT_DEF, value.mNode.mDebugLoc).Def(register);
			return register;
		}
		let isKnown = mRegisters.TryGetValue(value, let known);
		Runtime.Assert(isKnown, "Node emitted out of order - late");
		return known;
	}

	static bool IsConvergenceControl(SDValue value)
	{
		if (!value.IsMachineOpcode)
			return false;
		switch (value.MachineOpcode)
		{
		case TargetOpcode.CONVERGENCECTRL_ANCHOR, TargetOpcode.CONVERGENCECTRL_ENTRY, TargetOpcode.CONVERGENCECTRL_LOOP,
			TargetOpcode.CONVERGENCECTRL_GLUE:
			return true;
		default:
			return false;
		}
	}

	/// Add the specified register as an operand to the specified machine instr. Insert register copies if the register is
	/// not in the required register class.
	void AddRegisterOperand(MachineInstr inst, SDValue value, int operandNo, MCInstrDesc desc, bool isClone, bool isCloned)
	{
		Runtime.Assert((value.Type != MVT.Other) && (value.Type != MVT.Glue), "Chain and glue operands should occur at end of operand list!");
		var register = GetRegister(value);

		// If the instruction requires a register in a different class, create
		// a new virtual register and copy the value into it, but first attempt to
		// shrink VReg's register class within reason.  For example, if VReg == GR32
		// and II requires a GR32_NOSP, just constrain VReg to GR32_NOSP.
		if ((desc != null) && (operandNo < desc.NumOperands))
		{
			var operandClass = mTII.GetRegClass(desc, operandNo);
			if (operandClass != null)
			{
				// Don't apply any RC size limit for IMPLICIT_DEF. Each use has a unique
				// virtual register.
				if (mRegInfo.ConstrainClass(register, operandClass, IsImplicitDef(value) ? 0 : cMinClassSize) == null)
				{
					operandClass = mTRI.GetAllocatableClass(operandClass);
					Runtime.Assert(operandClass != null, "Constraints cannot be fulfilled for allocation");
					let copy = mRegInfo.CreateVirtual(operandClass);
					EmitCopy(copy, register, inst.mDebugLoc);
					register = copy;
				}
			}
		}

		// If this value has only one use, that use is a kill. This is a
		// conservative approximation. InstrEmitter does trivial coalescing
		// with CopyFromReg nodes, so don't emit kill flags for them.
		// Avoid kill flags on Schedule cloned nodes, since there will be
		// multiple uses.
		// Tied operands are never killed, so we need to check that. And that
		// means we need to determine the index of the operand.
		// Don't kill convergence control tokens. Initially they are only used in glue
		// nodes, and the InstrEmitter later adds implicit uses on the users of the
		// glue node. This can sometimes make it seem like there is only one use,
		// which is the glue node itself.
		bool isKill = value.HasOneUse && !IsConvergenceControl(value) && (value.Opcode != ISD.CopyFromReg) && !(isClone || isCloned);
		if (isKill)
		{
			int index = inst.NumOperands;
			while ((index > 0) && inst[index - 1].IsReg && inst[index - 1].IsImplicit)
				index--;
			if (inst.mDesc.GetTiedTo(index) != -1)
				isKill = false;
		}
		inst.Use(register, isKill ? .Kill : .None);
	}

	/// Add the specified operand to the specified machine instr. desc specifies the instruction information for the node, or is null, and
	/// operandNo is the operand number (in the desc) that we are adding.
	void AddOperand(MachineInstr inst, SDValue value, int operandNo, MCInstrDesc desc, bool isClone, bool isCloned)
	{
		if (value.IsMachineOpcode)
		{
			AddRegisterOperand(inst, value, operandNo, desc, isClone, isCloned);
			return;
		}
		if (let node = value.mNode as ConstantSDNode)
		{
			if (node.APIntValue.SignificantBits <= 64)
				inst.Imm(node.SExtValue);
			else
				inst.Add(.CImm(node.mValue));
		}
		else if (let node = value.mNode as ConstantFPSDNode)
			inst.Add(.FPImm(node.mValue));
		else if (let node = value.mNode as RegisterSDNode)
		{
			var register = node.mRegister;
			let operandClass = (desc != null) ? GetOperandClass(desc, operandNo) : null;
			let typeClass = GetClassFor(value.SimpleType);
			if ((typeClass != null) && (operandClass != null) && (typeClass != operandClass) && register.IsVirtual)
			{
				let copy = mRegInfo.CreateVirtual(operandClass);
				EmitCopy(copy, register, node.mDebugLoc);
				register = copy;
			}
			// Turn additional physreg operands into implicit uses on non-variadic
			// instructions. This is used by call and return instructions passing
			// arguments in registers.
			let isImplicit = (desc != null) && (operandNo >= desc.NumOperands) && !desc.IsVariadic;
			inst.Use(register, isImplicit ? .Implicit : .None);
		}
		else if (let node = value.mNode as RegisterMaskSDNode)
			inst.Add(.RegisterMask(node.mMask));
		else if (let node = value.mNode as GlobalAddressSDNode)
			inst.Add(.Global(node.mGlobal, node.mOffset, (uint16)node.mTargetFlags));
		else if (let node = value.mNode as BasicBlockSDNode)
			inst.Block(node.mBlock);
		else if (let node = value.mNode as FrameIndexSDNode)
			inst.Frame(node.mIndex);
		else if (let node = value.mNode as JumpTableSDNode)
			inst.Add(.JumpTable(node.mIndex, (uint16)node.mTargetFlags));
		else if (let node = value.mNode as ConstantPoolSDNode)
			inst.Add(.ConstantPool(mMF.mConstantPool.GetIndex(node.mValue, node.mAlign), node.mOffset, (uint16)node.mTargetFlags));
		else if (let node = value.mNode as ExternalSymbolSDNode)
			inst.Add(.External(node.mSymbol, (uint16)node.mTargetFlags));
		else if (let node = value.mNode as MCSymbolSDNode)
			inst.Add(.Symbol(node.mSymbol));
		else if (let node = value.mNode as BlockAddressSDNode)
			inst.Add(.BlockAddress(node.mAddress, node.mOffset, (uint16)node.mTargetFlags));
		else if (let node = value.mNode as TargetIndexSDNode)
			inst.Add(.TargetIndex(node.mIndex, node.mOffset, (uint16)node.mTargetFlags));
		else
			AddRegisterOperand(inst, value, operandNo, desc, isClone, isCloned);
	}

	/// A register with the value of the given one that can be used with the subregister.
	Register ConstrainForSubReg(Register register, int subIndex, MVT type, MDNode debugLoc)
	{
		let oldClass = mRegInfo.GetClass(register);
		var regClass = mTRI.GetSubClassWithSubReg(oldClass, subIndex);
		// RC is a sub-class of VRC that supports SubIdx.  Try to constrain VReg
		// within reason.
		if ((regClass != null) && (regClass != oldClass))
			regClass = mRegInfo.ConstrainClass(register, regClass, cMinClassSize);
		// VReg has been adjusted.  It can be used with SubIdx operands now.
		if (regClass != null)
			return register;
		// VReg couldn't be reasonably constrained.  Emit a COPY to a new virtual
		// register instead.
		regClass = mTRI.GetSubClassWithSubReg(mTLI.GetRegClassFor(type), subIndex);
		Runtime.Assert(regClass != null, "No legal register class for VT supports that SubIdx");
		let copy = mRegInfo.CreateVirtual(regClass);
		EmitCopy(copy, register, debugLoc);
		return copy;
	}

	void EmitSubregNode(SDNode node, bool isClone, bool isCloned)
	{
		Register result = .None;
		let opcode = node.MachineOpcode;
		// If the node is only used by a CopyToReg and the dest reg is a vreg, use
		// the CopyToReg'd destination register instead of creating a new vreg.
		for (let user in node.Users)
		{
			if ((user.mOpcode == ISD.CopyToReg) && (user[2].mNode == node))
			{
				let dest = ((RegisterSDNode)user[1].mNode).mRegister;
				if (dest.IsVirtual)
				{
					result = dest;
					break;
				}
			}
		}

		if (opcode == TargetOpcode.EXTRACT_SUBREG)
		{
			// EXTRACT_SUBREG is lowered as %dst = COPY %src:sub.  There are no
			// constraints on the %dst register, COPY can target all legal register
			// classes.
			let subIndex = (int)node.GetConstantOperand(1);
			let regClass = mTLI.GetRegClassFor(node.GetSimpleType(0));
			Register register;
			MachineInstr def;
			let registerNode = node[0].mNode as RegisterSDNode;
			if ((registerNode != null) && registerNode.mRegister.IsPhysical)
			{
				register = registerNode.mRegister;
				def = null;
			}
			else
			{
				register = (registerNode != null) ? registerNode.mRegister : GetRegister(node[0]);
				def = mRegInfo.GetVirtualDef(register);
			}

			if ((def != null) && mTII.IsCoalescableExtInstr(def, var source, ?, var defSubIndex) && (subIndex == defSubIndex) &&
				(regClass == mRegInfo.GetClass(source)))
			{
				// Optimize these:
				// r1025 = s/zext r1024, 4
				// r1026 = extract_subreg r1025, 4
				// to a copy
				// r1026 = copy r1024
				result = mRegInfo.CreateVirtual(regClass);
				EmitCopy(result, source, node.mDebugLoc);
				mRegInfo.ClearKillFlags(source);
			}
			else
			{
				// Reg may not support a SubIdx sub-register, and we may need to
				// constrain its register class or issue a COPY to a compatible register
				// class.
				if (register.IsVirtual)
					register = ConstrainForSubReg(register, subIndex, node[0].SimpleType, node.mDebugLoc);
				// Create the destreg if it is missing.
				if (!result.IsValid)
					result = mRegInfo.CreateVirtual(regClass);
				let copy = Emit(TargetOpcode.COPY, node.mDebugLoc).Def(result);
				if (register.IsVirtual)
					copy.Use(register, subIndex);
				else
					copy.Use(mTRI.GetSubReg(register.Physical, subIndex));
			}
		}
		else
		{
			let subIndex = (int)node[2].mNode.AsZExtValue;
			// Figure out the register class to create for the destreg.  It should be
			// the largest legal register class supporting SubIdx sub-registers.
			// RegisterCoalescer will constrain it further if it decides to eliminate
			// the INSERT_SUBREG instruction.
			//
			//   %dst = INSERT_SUBREG %src, %sub, SubIdx
			//
			// is lowered by TwoAddressInstructionPass to:
			//
			//   %dst = COPY %src
			//   %dst:SubIdx = COPY %sub
			//
			// There is no constraint on the %src register class.
			let regClass = mTRI.GetSubClassWithSubReg(mTLI.GetRegClassFor(node.GetSimpleType(0)), subIndex);
			Runtime.Assert(regClass != null, "No register class supports VT and SubIdx for INSERT_SUBREG");
			if (!result.IsValid || !regClass.HasSubClassEq(mRegInfo.GetClass(result)))
				result = mRegInfo.CreateVirtual(regClass);

			let inst = Build(opcode, node.mDebugLoc).Def(result);
			// If creating a subreg_to_reg, then the first input operand
			// is an implicit value immediate, otherwise it's a register
			if (opcode == TargetOpcode.SUBREG_TO_REG)
				inst.Imm((int64)node[0].mNode.AsZExtValue);
			else
				AddOperand(inst, node[0], 0, null, isClone, isCloned);
			// Add the subregister being inserted
			AddOperand(inst, node[1], 0, null, isClone, isCloned);
			inst.Imm(subIndex);
			mBlock.Insert(inst, mInsertPos);
		}
		SetRegister(.(node, 0), result);
	}

	/// COPY_TO_REGCLASS is just a normal copy, except that the destination register is constrained to be in a particular register class.
	void EmitCopyToRegClassNode(SDNode node)
	{
		// Create the new VReg in the destination class and emit a copy.
		let regClass = mTRI.GetAllocatableClass(mTRI.GetRegClass((int)node.GetConstantOperand(1)));
		let register = mRegInfo.CreateVirtual(regClass);
		let inst = Build(TargetOpcode.COPY, node.mDebugLoc).Def(register);
		AddOperand(inst, node[0], 1, inst.mDesc, false, false);
		mBlock.Insert(inst, mInsertPos);
		SetRegister(.(node, 0), register);
	}

	void EmitRegSequence(SDNode node, bool isClone, bool isCloned)
	{
		var regClass = mTRI.GetRegClass((int)node.GetConstantOperand(0));
		let register = mRegInfo.CreateVirtual(mTRI.GetAllocatableClass(regClass));
		let inst = Build(TargetOpcode.REG_SEQUENCE, node.mDebugLoc).Def(register);
		int count = node.NumOperands;
		// If the input pattern has a chain, then the root of the corresponding
		// output pattern will get a chain as well. This can happen to be a
		// REG_SEQUENCE (which is not "guarded" by countOperands/CountResults).
		if ((count > 0) && (node[count - 1].Type == MVT.Other))
			count--;
		Runtime.Assert((count & 1) == 1, "REG_SEQUENCE must have an odd number of operands!");
		for (int i = 1; i < count; i++)
		{
			if ((i & 1) == 0)
			{
				let registerNode = node[i - 1].mNode as RegisterSDNode;
				// Skip physical registers as they don't have a vreg to get and we'll
				// insert copies for them in TwoAddressInstructionPass anyway.
				if ((registerNode == null) || !registerNode.mRegister.IsPhysical)
				{
					let subIndex = (int)node[i].mNode.AsZExtValue;
					let part = GetRegister(node[i - 1]);
					let superClass = mTRI.GetMatchingSuperRegClass(regClass, mRegInfo.GetClass(part), subIndex);
					if ((superClass != null) && (superClass != regClass))
					{
						mRegInfo.SetClass(register, superClass);
						regClass = superClass;
					}
				}
			}
			AddOperand(inst, node[i], i + 1, inst.mDesc, isClone, isCloned);
		}
		mBlock.Insert(inst, mInsertPos);
		SetRegister(.(node, 0), register);
	}

	public void EmitNode(SDNode node, bool isClone, bool isCloned)
	{
		if (node.IsMachineOpcode)
			EmitMachineNode(node, isClone, isCloned);
		else
			EmitSpecialNode(node, isClone, isCloned);
	}

	static MachineInstr.Flags GetInstrFlags(SDNodeFlags flags)
	{
		(SDNodeFlags node, MachineInstr.Flags inst)[?] table = .((.NoSignedZeros, .FmNsz), (.AllowReciprocal, .FmArcp), (.NoNaNs, .FmNoNans), (.NoInfs, .FmNoInfs),
			(.AllowContract, .FmContract), (.ApproximateFuncs, .FmAfn), (.AllowReassociation, .FmReassoc), (.NoUnsignedWrap, .NoUWrap), (.NoSignedWrap, .NoSWrap),
			(.Exact, .IsExact), (.NoFPExcept, .NoFPExcept), (.Disjoint, .Disjoint), (.SameSign, .SameSign));
		MachineInstr.Flags result = .None;
		for (let entry in table)
		{
			if (flags.Has(entry.node))
				result |= entry.inst;
		}
		return result;
	}

	/// Generate machine code for a target-specific node and needed dependencies.
	void EmitMachineNode(SDNode node, bool isClone, bool isCloned)
	{
		let opcode = node.MachineOpcode;
		switch (opcode)
		{
		case TargetOpcode.EXTRACT_SUBREG, TargetOpcode.INSERT_SUBREG, TargetOpcode.SUBREG_TO_REG:
			EmitSubregNode(node, isClone, isCloned);
			return;
		case TargetOpcode.COPY_TO_REGCLASS:
			EmitCopyToRegClassNode(node);
			return;
		case TargetOpcode.REG_SEQUENCE:
			EmitRegSequence(node, isClone, isCloned);
			return;
		case TargetOpcode.IMPLICIT_DEF:
			// We want a unique VR for each IMPLICIT_DEF use.
			return;
		default:
		}

		let desc = mTII.Get(opcode);
		let numResults = CountResults(node);
		var numDefs = (int)desc.mNumDefs;
		Span<MCRegister> scratchRegisters = .();
		// Handle STACKMAP and PATCHPOINT specially and then use the generic code.
		if ((opcode == TargetOpcode.STACKMAP) || (opcode == TargetOpcode.PATCHPOINT))
		{
			// Stackmaps do not have arguments and do not preserve their calling convention. However, to simplify runtime support, they clobber the same scratch
			// registers as AnyRegCC.
			var convention = CallingConv.cAnyReg;
			if (opcode == TargetOpcode.PATCHPOINT)
			{
				convention = (.)node[PatchPointOpers.cCallConv].mNode.AsZExtValue;
				numDefs = numResults;
			}
			scratchRegisters = mTLI.GetScratchRegisters(convention);
		}
		else if (opcode == TargetOpcode.STATEPOINT)
			numDefs = numResults;
		let nodeOperands = CountOperands(node, desc.NumOperands - numDefs, let implicitUses);
		let hasVariadicDefs = desc.IsVariadic && desc.Has(.VariadicOpsAreDefs);
		let hasPhysRegOuts = (numResults > numDefs) && !desc.mImplicitDefs.IsEmpty && !hasVariadicDefs;
		let instOperands = nodeOperands + numResults;
		Runtime.Assert((instOperands >= desc.NumOperands) &&
			(desc.IsVariadic || (instOperands <= desc.NumOperands + desc.mImplicitDefs.Length + implicitUses)),
			scope $"#operands for dag node of {mTII.GetName(opcode)} doesn't match .td file!");

		let inst = Build(opcode, node.mDebugLoc);
		if (node.mFlags.Has(.Unpredictable))
			inst.SetFlag(.Unpredictable);
		// Add result register values for things that are defined by this
		// instruction.
		if (numResults > 0)
		{
			CreateVirtualRegisters(node, inst, desc, isClone, isCloned);
			inst.mFlags |= GetInstrFlags(node.mFlags);
		}

		// Emit all of the actual operands of this instruction, adding them to the
		// instruction as appropriate.
		let numSkip = Math.Max(numDefs - numResults, 0);
		for (int i = numSkip; i < nodeOperands; i++)
			AddOperand(inst, node[i], i - numSkip + numDefs, desc, isClone, isCloned);
		// Add scratch registers as implicit def and early clobber
		for (let register in scratchRegisters)
			inst.Reg(register, .Define | .Implicit | .EarlyClobber);

		inst.SetMemOperands(node.mMemOperands, mMF);
		inst.CFIType = node.mCFIType;
		mBlock.Insert(inst, mInsertPos);

		// The MachineInstr may also define physregs instead of virtregs.  These
		// physreg values can reach other instructions in different ways:
		//
		// 1. When there is a use of a Node value beyond the explicitly defined
		//    virtual registers, we emit a CopyFromReg for one of the implicitly
		//    defined physregs.  This only happens when HasPhysRegOuts is true.
		//
		// 2. A CopyFromReg reading a physreg may be glued to this instruction.
		//
		// 3. A glued instruction may implicitly use a physreg.
		//
		// 4. A glued instruction may use a RegisterSDNode operand.
		//
		// Collect all the used physreg defs, and make sure that any unused physreg
		// defs are marked as dead.
		let used = scope List<Register>();

		// Additional results must be physical register defs.
		if (hasPhysRegOuts)
		{
			for (int i = numDefs; i < numResults; i++)
			{
				if (!node.HasAnyUseOfValue(i))
					continue;
				// This implicitly defined physreg has a use.
				Register register = desc.mImplicitDefs[i - numDefs];
				used.Add(register);
				EmitCopyFromReg(.(node, i), isClone, register);
			}
		}

		// Scan the glue chain for any used physregs.
		if (node.GetType(node.NumValues - 1) == MVT.Glue)
		{
			for (var user = node.GluedUser; user != null; user = user.GluedUser)
			{
				if (user.mOpcode == ISD.CopyFromReg)
				{
					let register = ((RegisterSDNode)user[1].mNode).mRegister;
					if (register.IsPhysical)
						used.Add(register);
					continue;
				}
				// Skip CopyToReg nodes that are internal to the glue chain.
				if (user.mOpcode == ISD.CopyToReg)
					continue;
				// Collect declared implicit uses.
				for (let register in mTII.Get(user.MachineOpcode).mImplicitUses)
					used.Add(register);
				// In addition to declared implicit uses, we must also check for
				// direct RegisterSDNode operands.
				for (let operand in user.Operands)
				{
					if (let registerNode = operand.mNode as RegisterSDNode)
					{
						if (registerNode.mRegister.IsPhysical)
							used.Add(registerNode.mRegister);
					}
				}
			}
		}

		// Add rounding control registers as implicit def for function call.
		if (desc.IsCall && mMF.mSource.HasFnAttribute(.StrictFP))
		{
			for (let register in mTLI.GetRoundingControlRegisters())
				used.Add(register);
		}

		// Finally mark unused registers as dead.
		if (!used.IsEmpty || !desc.mImplicitDefs.IsEmpty)
			inst.SetPhysRegsDeadExcept(used, mTRI);

		// STATEPOINT is too 'dynamic' to have meaningful machine description. We have to manually tie operands.
		if ((opcode == TargetOpcode.STATEPOINT) && (numDefs > 0))
		{
			int use = StatepointOpers(inst).FirstGCPointer;
			Runtime.Assert(use > 0, "Statepoint has Defs but no GC ptr list");
			for (int def = 0; def < numDefs; use = StackMaps.GetNextMetaArg(inst, use))
			{
				if (inst[use].IsReg)
					inst.TieOperands(def++, use);
			}
		}

		int count = node.NumOperands;
		if ((count != 0) && node[count - 1].IsMachineOpcode && (node[count - 1].MachineOpcode == TargetOpcode.CONVERGENCECTRL_GLUE))
		{
			inst.ImplicitUse(GetRegister(node[count - 1][0]));
			count--;
		}
		if (count != 0)
		{
			if (let symbol = node[count - 1].mNode as DeactivationSymbolSDNode)
				inst.DeactivationSymbol = symbol.mGlobal;
		}

		// Run post-isel target hook to adjust this instruction if needed.
		if (desc.Has(.HasPostISelHook))
			mTLI.AdjustInstrPostInstrSelection(inst, node);
	}

	/// Generate machine code for a target-independent node and needed dependencies.
	void EmitSpecialNode(SDNode node, bool isClone, bool isCloned)
	{
		let debugLoc = node.mDebugLoc;
		switch (node.mOpcode)
		{
		case ISD.EntryToken, ISD.MERGE_VALUES, ISD.TokenFactor, ISD.DEACTIVATION_SYMBOL:
		case ISD.CopyToReg:
			let dest = ((RegisterSDNode)node[1].mNode).mRegister;
			let value = node[2];
			if (dest.IsVirtual && IsImplicitDef(value))
			{
				// Instead building a COPY to that vreg destination, build an
				// IMPLICIT_DEF instruction instead.
				Emit(TargetOpcode.IMPLICIT_DEF, debugLoc).Def(dest);
				break;
			}
			let registerNode = value.mNode as RegisterSDNode;
			let source = (registerNode != null) ? registerNode.mRegister : GetRegister(value);
			if (source != dest)
				EmitCopy(dest, source, debugLoc);
		case ISD.CopyFromReg:
			EmitCopyFromReg(.(node, 0), isClone, ((RegisterSDNode)node[1].mNode).mRegister);
		case ISD.EH_LABEL, ISD.ANNOTATION_LABEL:
			Emit((node.mOpcode == ISD.EH_LABEL) ? TargetOpcode.EH_LABEL : TargetOpcode.ANNOTATION_LABEL, debugLoc).Add(.Symbol(((LabelSDNode)node).mLabel));
		case ISD.LIFETIME_START, ISD.LIFETIME_END:
			Emit((node.mOpcode == ISD.LIFETIME_START) ? TargetOpcode.LIFETIME_START : TargetOpcode.LIFETIME_END, debugLoc)
				.Frame(((FrameIndexSDNode)node[1].mNode).mIndex);
		case ISD.PSEUDO_PROBE:
			let probe = (PseudoProbeSDNode)node;
			// The 0 stands for the probe of a block.
			Emit(TargetOpcode.PSEUDO_PROBE, debugLoc).Imm((int64)probe.mGuid).Imm((int64)probe.mIndex).Imm(0).Imm(probe.mAttributes);
		case ISD.INLINEASM, ISD.INLINEASM_BR:
			EmitInlineAsm(node, isClone, isCloned);
		default:
			Runtime.FatalError(scope $"This target-independent node should have been selected: {node.mOpcode}");
		}
	}

	void EmitInlineAsm(SDNode node, bool isClone, bool isCloned)
	{
		int count = node.NumOperands;
		// Ignore the glue operand.
		if (node[count - 1].Type == MVT.Glue)
			count--;
		let inst = Build((node.mOpcode == ISD.INLINEASM_BR) ? TargetOpcode.INLINEASM_BR : TargetOpcode.INLINEASM, node.mDebugLoc);
		// The operands of the node are: chain, text, !srcloc, flags, and the groups of operands.
		inst.Add(.External(((ExternalSymbolSDNode)node[1].mNode).mSymbol));
		inst.Imm((int64)node.GetConstantOperand(3));

		// Where the flags of the groups are.
		let groups = scope List<int>();
		// Remember registers that are part of early-clobber defs.
		let earlyClobbers = scope List<Register>();
		for (int i = 4; i < count;)
		{
			let bits = (int64)node.GetConstantOperand(i);
			let flag = InlineAsmFlag(bits);
			let end = i + 1 + flag.mCount;
			groups.Add(inst.NumOperands);
			inst.Imm(bits);
			i++;
			switch (flag.mKind)
			{
			case .RegDef:
				for (; i < end; i++)
				{
					let register = ((RegisterSDNode)node[i].mNode).mRegister;
					// FIXME: Add dead flags for physical and virtual registers defined.
					// For now, mark physical register defs as implicit to help fast
					// regalloc. This makes inline asm look a lot like calls.
					inst.Def(register, register.IsPhysical ? .Implicit : .None);
				}
			case .RegDefEarlyClobber, .Clobber:
				for (; i < end; i++)
				{
					let register = ((RegisterSDNode)node[i].mNode).mRegister;
					inst.Def(register, register.IsPhysical ? .EarlyClobber | .Implicit : .EarlyClobber);
					earlyClobbers.Add(register);
				}
			case .RegUse, .Imm, .Mem:
				// The addressing mode has been selected, just add all of the
				// operands to the machine instruction.
				for (; i < end; i++)
					AddOperand(inst, node[i], 0, null, isClone, isCloned);
				// Manually set isTied bits.
				if ((flag.mKind == .RegUse) && (flag.MatchedGroup >= 0))
				{
					let def = groups[flag.MatchedGroup] + 1;
					let use = groups.Back + 1;
					for (int j < flag.mCount)
						inst.TieOperands(def + j, use + j);
				}
			case .Func:
				for (; i < end; i++)
				{
					AddOperand(inst, node[i], 0, null, isClone, isCloned);
					// Adjust Target Flags for function reference.
					if (let global = node[i].mNode as GlobalAddressSDNode)
						inst[inst.NumOperands - 1].TargetFlags = (uint16)mMF.mSubtarget.ClassifyGlobalFunctionReference(global.mGlobal);
				}
			}
		}

		// GCC inline assembly allows input operands to also be early-clobber
		// output operands (so long as the operand is written only after it's
		// used), but this does not match the semantics of our early-clobber flag.
		// If an early-clobber operand register is also an input operand register,
		// then remove the early-clobber flag.
		for (let register in earlyClobbers)
		{
			if (inst.ReadsRegister(register, mTRI))
				inst[inst.FindDef(register, mTRI)].IsEarlyClobber = false;
		}

		// Get the mdnode from the asm if it exists and add it to the instruction.
		if (let location = ((MDNodeSDNode)node[2].mNode).mMD)
			inst.Add(.Metadata(location));

		// Add rounding control registers as implicit def for inline asm.
		if (mMF.mSource.HasFnAttribute(.StrictFP))
		{
			for (let register in mTLI.GetRoundingControlRegisters())
				inst.ImplicitDef(register);
		}
		mBlock.Insert(inst, mInsertPos);
	}
}
