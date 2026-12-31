// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (inline assembly)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	static MCRegisterClass Class(uint16 id) => X86MCTargetDesc.RegisterInfo.GetRegClass(id);

	/// Whether all registers of a class are in the other one too.
	static bool IsSubClass(MCRegisterClass regClass, MCRegisterClass of)
	{
		if (regClass.mRegSize != of.mRegSize)
			return false;
		for (let register in regClass.mRegisters)
		{
			if (!of.Contains(register))
				return false;
		}
		return true;
	}

	/// Outputs like {@ccz} are conditions.
	static int ParseConstraintCode(StringView constraint)
	{
		switch (constraint)
		{
		case "{@cca}", "{@ccnbe}": return X86.COND_A;
		case "{@ccae}", "{@ccnb}", "{@ccnc}": return X86.COND_AE;
		case "{@ccb}", "{@ccc}", "{@ccnae}": return X86.COND_B;
		case "{@ccbe}", "{@ccna}": return X86.COND_BE;
		case "{@cce}", "{@ccz}": return X86.COND_E;
		case "{@ccg}", "{@ccnle}": return X86.COND_G;
		case "{@ccge}", "{@ccnl}": return X86.COND_GE;
		case "{@ccl}", "{@ccnge}": return X86.COND_L;
		case "{@ccle}", "{@ccng}": return X86.COND_LE;
		case "{@ccne}", "{@ccnz}": return X86.COND_NE;
		case "{@ccno}": return X86.COND_NO;
		case "{@ccnp}": return X86.COND_NP;
		case "{@ccns}": return X86.COND_NS;
		case "{@cco}": return X86.COND_O;
		case "{@ccp}": return X86.COND_P;
		case "{@ccs}": return X86.COND_S;
		default: return X86.COND_INVALID;
		}
	}

	public override int GetInlineAsmMemConstraint(StringView constraint) =>
		(constraint == "v") ? InlineAsmFlag.FindMemConstraint(constraint) : base.GetInlineAsmMemConstraint(constraint);

	/// Given a constraint letter, return the type of constraint for this target.
	public override ConstraintType GetConstraintType(StringView constraint)
	{
		if (constraint.Length == 1)
		{
			switch (constraint[0])
			{
			case 'R', 'q', 'Q', 'f', 't', 'u', 'y', 'x', 'v', 'l', 'k':
				return .RegisterClass;
			case 'a', 'b', 'c', 'd', 'S', 'D', 'A':
				return .Register;
			case 'I', 'J', 'K', 'N', 'G', 'L', 'M':
				return .Immediate;
			case 'C', 'e', 'Z':
				return .Other;
			default:
				break;
			}
		}
		else if (constraint.Length == 2)
		{
			switch (constraint[0])
			{
			case 'W':
				if (constraint[1] != 's')
					break;
				return .Other;
			case 'Y':
				switch (constraint[1])
				{
				case 'z':
					return .Register;
				case 'i', 'm', 'k', 't', '2':
					return .RegisterClass;
				default:
					break;
				}
			case 'j':
				switch (constraint[1])
				{
				case 'r', 'R':
					return .RegisterClass;
				default:
					break;
				}
			default:
				break;
			}
		}
		else if (ParseConstraintCode(constraint) != X86.COND_INVALID)
			return .Other;
		return base.GetConstraintType(constraint);
	}

	/// Examine constraint type and operand type and determine a weight value.
	/// This object must already have been set up with the operand type
	/// and the current alternative constraint selected.
	public override int GetSingleConstraintMatchWeight(AsmLoweringInfo info, StringView constraint)
	{
		var wt = cWeightInvalid;
		let callOperandVal = info.mValue;
		// If we don't have a value, we can't do a match,
		// but allow it at the lowest weight.
		if (callOperandVal == null)
			return cWeightDefault;
		let ty = callOperandVal.mType;
		// Look at the constraint type.
		switch (constraint[0])
		{
		case 'R', 'q', 'Q', 'a', 'b', 'c', 'd', 'S', 'D', 'A':
			if (callOperandVal.mType.IsInteger)
				wt = cWeightSpecificReg;
		case 'f', 't', 'u':
			if (ty.IsFloatingPoint)
				wt = cWeightSpecificReg;
		case 'y':
			if ((ty.PrimitiveSizeInBits == 64) && mSubtarget.HasMMX)
				wt = cWeightSpecificReg;
		case 'Y':
			if (constraint.Length != 2)
				break;
			switch (constraint[1])
			{
			// XMM0
			case 'z':
				if (((ty.PrimitiveSizeInBits == 128) && mSubtarget.HasSSE1) || ((ty.PrimitiveSizeInBits == 256) &&
					mSubtarget.HasAVX) || ((ty.PrimitiveSizeInBits == 512) && mSubtarget.HasAVX512))
					return cWeightSpecificReg;
				return cWeightInvalid;
			// Conditional OpMask regs (AVX512)
			case 'k':
				if ((ty.PrimitiveSizeInBits == 64) && mSubtarget.HasAVX512)
					return cWeightRegister;
				return cWeightInvalid;
			// Any MMX reg
			case 'm':
				if ((ty.PrimitiveSizeInBits == 64) && mSubtarget.HasMMX)
					return cWeightSpecificReg;
				return cWeightInvalid;
			// Any SSE reg when ISA >= SSE2, same as 'x'
			case 'i', 't', '2':
				if (!mSubtarget.HasSSE2)
					return cWeightInvalid;
			default:
				return cWeightInvalid;
			}
		case 'j':
			if (constraint.Length != 2)
				break;
			switch (constraint[1])
			{
			case 'r', 'R':
				if (callOperandVal.mType.IsInteger)
					wt = cWeightSpecificReg;
			default:
				return cWeightInvalid;
			}
		case 'v':
			if ((ty.PrimitiveSizeInBits == 512) && mSubtarget.HasAVX512)
				wt = cWeightRegister;
			fallthrough;
		case 'x':
			if (((ty.PrimitiveSizeInBits == 128) && mSubtarget.HasSSE1) || ((ty.PrimitiveSizeInBits == 256) && mSubtarget.HasAVX))
				wt = cWeightRegister;
		case 'k':
			if ((ty.PrimitiveSizeInBits == 64) && mSubtarget.HasAVX512)
				wt = cWeightRegister;
		case 'I':
			if (let c = info.mValue as ConstantInt)
			{
				if (c.ZExtValue <= 31)
					wt = cWeightConstant;
			}
		case 'J':
			if (let c = callOperandVal as ConstantInt)
			{
				if (c.ZExtValue <= 63)
					wt = cWeightConstant;
			}
		case 'K':
			if (let c = callOperandVal as ConstantInt)
			{
				if ((c.SExtValue >= -0x80) && (c.SExtValue <= 0x7f))
					wt = cWeightConstant;
			}
		case 'L':
			if (let c = callOperandVal as ConstantInt)
			{
				if ((c.ZExtValue == 0xff) || (c.ZExtValue == 0xffff))
					wt = cWeightConstant;
			}
		case 'M':
			if (let c = callOperandVal as ConstantInt)
			{
				if (c.ZExtValue <= 3)
					wt = cWeightConstant;
			}
		case 'N':
			if (let c = callOperandVal as ConstantInt)
			{
				if (c.ZExtValue <= 0xff)
					wt = cWeightConstant;
			}
		case 'G', 'C':
			if (callOperandVal is ConstantFP)
				wt = cWeightConstant;
		case 'e':
			if (let c = callOperandVal as ConstantInt)
			{
				if ((c.SExtValue >= -0x80000000) && (c.SExtValue <= 0x7fffffff))
					wt = cWeightConstant;
			}
		case 'Z':
			if (let c = callOperandVal as ConstantInt)
			{
				if (c.ZExtValue <= 0xffffffff)
					wt = cWeightConstant;
			}
		default:
			wt = base.GetSingleConstraintMatchWeight(info, constraint);
			// Upstream falls through to the registers.
			if (callOperandVal.mType.IsInteger)
				wt = cWeightSpecificReg;
		}
		return wt;
	}

	/// Try to replace an X constraint, which matches anything, with another that
	/// has more specific requirements based on the type of the corresponding
	/// operand.
	public override StringView LowerXConstraint(EVT constraintVT)
	{
		// FP X constraints get lowered to SSE1/2 registers if available, otherwise
		// 'f' like normal targets.
		if (constraintVT.IsFloatingPoint)
		{
			if (mSubtarget.HasSSE1)
				return "x";
		}
		return base.LowerXConstraint(constraintVT);
	}

	/// Lower @cc targets via setcc.
	public override SDValue LowerAsmOutputForConstraint(ref SDValue chain, ref SDValue glue, SDLoc loc, AsmLoweringInfo opInfo, SelectionDAG dag)
	{
		let cond = ParseConstraintCode(opInfo.mCode);
		if (cond == X86.COND_INVALID)
			return default;
		// Check that return type is valid.
		if (EVT(opInfo.mType).IsVector || !EVT(opInfo.mType).IsInteger || (EVT(opInfo.mType).Bits < 8))
			CodeGenError.Fatal("Glue output operand is of invalid type");
		// Get EFLAGS register. Only update chain when copyfrom is glued.
		if (glue.mNode != null)
		{
			glue = dag.GetCopyFromReg(chain, loc, .(X86.EFLAGS), .i32, glue);
			chain = glue.GetValue(1);
		}
		else
			glue = dag.GetCopyFromReg(chain, loc, .(X86.EFLAGS), .i32);
		// Extract CC code.
		let cc = GetSetCC(cond, glue, loc, dag);
		// Extend to 32-bits
		let result = dag.GetNode(ISD.ZERO_EXTEND, loc, EVT(opInfo.mType), cc);
		return result;
	}

	/// Lower the specified operand into the Ops vector.
	/// If it is invalid, don't add anything to Ops.
	public override void LowerAsmOperandForConstraint(SDValue op, StringView constraint, List<SDValue> ops, SelectionDAG dag)
	{
		var op;
		SDValue result = default;
		let constraintLetter = constraint[0];
		switch (constraintLetter)
		{
		case 'I':
			if (let c = op.mNode as ConstantSDNode)
			{
				if (c.ZExtValue <= 31)
				{
					result = dag.GetTargetConstant(c.ZExtValue, .(op.mNode), op.Type);
					break;
				}
			}
			return;
		case 'J':
			if (let c = op.mNode as ConstantSDNode)
			{
				if (c.ZExtValue <= 63)
				{
					result = dag.GetTargetConstant(c.ZExtValue, .(op.mNode), op.Type);
					break;
				}
			}
			return;
		case 'K':
			if (let c = op.mNode as ConstantSDNode)
			{
				if (MathExtras.IsIntN(8, c.SExtValue))
				{
					result = dag.GetTargetConstant(c.ZExtValue, .(op.mNode), op.Type);
					break;
				}
			}
			return;
		case 'L':
			if (let c = op.mNode as ConstantSDNode)
			{
				if ((c.ZExtValue == 0xff) || (c.ZExtValue == 0xffff) || (mSubtarget.Is64Bit && (c.ZExtValue == 0xffffffff)))
				{
					result = dag.GetSignedTargetConstant(c.SExtValue, .(op.mNode), op.Type);
					break;
				}
			}
			return;
		case 'M':
			if (let c = op.mNode as ConstantSDNode)
			{
				if (c.ZExtValue <= 3)
				{
					result = dag.GetTargetConstant(c.ZExtValue, .(op.mNode), op.Type);
					break;
				}
			}
			return;
		case 'N':
			if (let c = op.mNode as ConstantSDNode)
			{
				if (c.ZExtValue <= 255)
				{
					result = dag.GetTargetConstant(c.ZExtValue, .(op.mNode), op.Type);
					break;
				}
			}
			return;
		case 'O':
			if (let c = op.mNode as ConstantSDNode)
			{
				if (c.ZExtValue <= 127)
				{
					result = dag.GetTargetConstant(c.ZExtValue, .(op.mNode), op.Type);
					break;
				}
			}
			return;
		case 'e':
			// 32-bit signed value
			if (let c = op.mNode as ConstantSDNode)
			{
				if (MathExtras.IsIntN(32, c.SExtValue))
				{
					// Widen to 64 bits here to get it sign extended.
					result = dag.GetSignedTargetConstant(c.SExtValue, .(op.mNode), .i64);
					break;
				}
				// FIXME gcc accepts some relocatable values here too, but only in certain
				// memory models; it's complicated.
			}
			return;
		case 'W':
			// Op is a BlockAddressSDNode or a GlobalAddressSDNode with an optional
			// offset.
			if (let ba = op.mNode as BlockAddressSDNode)
				ops.Add(dag.GetTargetBlockAddress(ba.mAddress, op.Type));
			else
			{
				int64 offset = 0;
				if ((op.mNode.mOpcode == ISD.ADD) && (op.mNode[1].mNode is ConstantSDNode))
				{
					offset = ((ConstantSDNode)op.mNode[1].mNode).SExtValue;
					op = op.mNode[0];
				}
				if (let ga = op.mNode as GlobalAddressSDNode)
					ops.Add(dag.GetTargetGlobalAddress(ga.mGlobal, .(op.mNode), ga.GetType(0), offset));
			}
			return;
		case 'Z':
			// 32-bit unsigned value
			if (let c = op.mNode as ConstantSDNode)
			{
				if (c.ZExtValue <= uint32.MaxValue)
				{
					result = dag.GetTargetConstant(c.ZExtValue, .(op.mNode), op.Type);
					break;
				}
			}
			// FIXME gcc accepts some relocatable values here too, but only in certain
			// memory models; it's complicated.
			return;
		case 'i':
			// Literal immediates are always ok.
			if (let cst = op.mNode as ConstantSDNode)
			{
				let isBool = cst.APIntValue.Width == 1;
				let bCont = GetBooleanContents(.i64);
				let extOpc = (isBool && (bCont != .ZeroOrNegativeOne)) ? ISD.ZERO_EXTEND : ISD.SIGN_EXTEND;
				let loc = SDLoc(op.mNode);
				result = (extOpc == ISD.ZERO_EXTEND) ? dag.GetTargetConstant(cst.ZExtValue, loc, .i64) : dag.GetSignedTargetConstant(cst.SExtValue, loc, .i64);
				break;
			}
			// In any sort of PIC mode addresses need to be computed at runtime by
			// adding in a register or some sort of table lookup.  These can't
			// be used as immediates. BlockAddresses and BasicBlocks are fine though.
			if ((mSubtarget.IsPICStyleGOT || mSubtarget.IsPICStyleStubPIC) && !((op.mNode is BlockAddressSDNode) || (op.mNode is BasicBlockSDNode)))
				return;
			// If we are in non-pic codegen mode, we allow the address of a global (with
			// an optional displacement) to be used with 'i'.
			if (let ga = op.mNode as GlobalAddressSDNode)
			{
				if (X86II.IsGlobalStubReference(mSubtarget.ClassifyGlobalReference(ga.mGlobal)))
					return;
			}
		default:
			break;
		}
		if (result.mNode != null)
		{
			ops.Add(result);
			return;
		}
		return base.LowerAsmOperandForConstraint(op, constraint, ops, dag);
	}

	/// Check if \p RC is a general purpose register class.
	/// I.e., GR* or one of their variant.
	static bool IsGRClass(MCRegisterClass rc) => IsSubClass(rc, Class(X86RegClass.GR8)) || IsSubClass(rc, Class(X86RegClass.GR16)) ||
		IsSubClass(rc, Class(X86RegClass.GR32)) || IsSubClass(rc, Class(X86RegClass.GR64)) || IsSubClass(rc, Class(X86RegClass.LOW32_ADDR_ACCESS_RBP));

	/// Check if \p RC is a vector register class.
	/// I.e., FR* / VR* or one of their variant.
	static bool IsFRClass(MCRegisterClass rc) => IsSubClass(rc, Class(X86RegClass.FR16X)) || IsSubClass(rc, Class(X86RegClass.FR32X)) ||
		IsSubClass(rc, Class(X86RegClass.FR64X)) || IsSubClass(rc, Class(X86RegClass.VR128X)) || IsSubClass(rc, Class(X86RegClass.VR256X)) || IsSubClass(rc, Class(X86RegClass.VR512));

	/// Check if \p RC is a mask register class.
	/// I.e., VK* or one of their variant.
	static bool IsVKClass(MCRegisterClass rc) => IsSubClass(rc, Class(X86RegClass.VK1)) || IsSubClass(rc, Class(X86RegClass.VK2)) ||
		IsSubClass(rc, Class(X86RegClass.VK4)) || IsSubClass(rc, Class(X86RegClass.VK8)) || IsSubClass(rc, Class(X86RegClass.VK16)) || IsSubClass(rc, Class(X86RegClass.VK32)) ||
		IsSubClass(rc, Class(X86RegClass.VK64));

	static bool UseEGPRInlineAsm(X86Subtarget subtarget) => subtarget.HasEGPR && subtarget.UseInlineAsmGPR32;

	public override (Register register, MCRegisterClass regClass) GetRegForInlineAsmConstraint(StringView constraint, MVT type)
	{
		// First, see if this is a constraint that directly corresponds to an LLVM
		// register class.
		if (constraint.Length == 1)
		{
			// GCC Constraint Letters
			switch (constraint[0])
			{
			// 'A' means [ER]AX + [ER]DX.
			case 'A':
				if (mSubtarget.Is64Bit)
					return (X86.RAX, Class(X86RegClass.GR64_AD));
				return (X86.EAX, Class(X86RegClass.GR32_AD));
			// TODO: Slight differences here in allocation order and leaving
			// RIP in the class. Do they matter any more here than they do
			// in the normal allocation?
			case 'k':
				if (mSubtarget.HasAVX512)
				{
					if ((type == .v1i1) || (type == .i1))
						return (default, Class(X86RegClass.VK1));
					if ((type == .v8i1) || (type == .i8))
						return (default, Class(X86RegClass.VK8));
					if ((type == .v16i1) || (type == .i16))
						return (default, Class(X86RegClass.VK16));
				}
				if (mSubtarget.HasBWI)
				{
					if ((type == .v32i1) || (type == .i32))
						return (default, Class(X86RegClass.VK32));
					if ((type == .v64i1) || (type == .i64))
						return (default, Class(X86RegClass.VK64));
				}
			case 'q':
				if (mSubtarget.Is64Bit)
				{
					if ((type == .i8) || (type == .i1))
						return (0, UseEGPRInlineAsm(mSubtarget) ? Class(X86RegClass.GR8) : Class(X86RegClass.GR8_NOREX2));
					if (type == .i16)
						return (0, UseEGPRInlineAsm(mSubtarget) ? Class(X86RegClass.GR16) : Class(X86RegClass.GR16_NOREX2));
					if ((type == .i32) || (type == .f32))
						return (0, UseEGPRInlineAsm(mSubtarget) ? Class(X86RegClass.GR32) : Class(X86RegClass.GR32_NOREX2));
					if ((type != .f80) && !EVT(type).IsVector)
						return (0, UseEGPRInlineAsm(mSubtarget) ? Class(X86RegClass.GR64) : Class(X86RegClass.GR64_NOREX2));
					break;
				}
				fallthrough;
			// 32-bit fallthrough
			case 'Q':
				if ((type == .i8) || (type == .i1))
					return (default, Class(X86RegClass.GR8_ABCD_L));
				if (type == .i16)
					return (default, Class(X86RegClass.GR16_ABCD));
				if ((type == .i32) || (type == .f32) || (!EVT(type).IsVector && !mSubtarget.Is64Bit))
					return (default, Class(X86RegClass.GR32_ABCD));
				if ((type != .f80) && !EVT(type).IsVector)
					return (default, Class(X86RegClass.GR64_ABCD));
			case 'r', 'l':
				if ((type == .i8) || (type == .i1))
					return (0, UseEGPRInlineAsm(mSubtarget) ? Class(X86RegClass.GR8) : Class(X86RegClass.GR8_NOREX2));
				if (type == .i16)
					return (0, UseEGPRInlineAsm(mSubtarget) ? Class(X86RegClass.GR16) : Class(X86RegClass.GR16_NOREX2));
				if ((type == .i32) || (type == .f32) || (!EVT(type).IsVector && !mSubtarget.Is64Bit))
					return (0, UseEGPRInlineAsm(mSubtarget) ? Class(X86RegClass.GR32) : Class(X86RegClass.GR32_NOREX2));
				if ((type != .f80) && !EVT(type).IsVector)
					return (0, UseEGPRInlineAsm(mSubtarget) ? Class(X86RegClass.GR64) : Class(X86RegClass.GR64_NOREX2));
			case 'R':
				if ((type == .i8) || (type == .i1))
					return (default, Class(X86RegClass.GR8_NOREX));
				if (type == .i16)
					return (default, Class(X86RegClass.GR16_NOREX));
				if ((type == .i32) || (type == .f32) || (!EVT(type).IsVector && !mSubtarget.Is64Bit))
					return (default, Class(X86RegClass.GR32_NOREX));
				if ((type != .f80) && !EVT(type).IsVector)
					return (default, Class(X86RegClass.GR64_NOREX));
			case 'f':
				if ((type == .f32) && !IsScalarFPTypeInSSEReg(type))
					return (default, Class(X86RegClass.RFP32));
				if ((type == .f64) && !IsScalarFPTypeInSSEReg(type))
					return (default, Class(X86RegClass.RFP64));
				if ((type == .f32) || (type == .f64) || (type == .f80))
					return (default, Class(X86RegClass.RFP80));
			case 'y':
				if (!mSubtarget.HasMMX)
					break;
				return (default, Class(X86RegClass.VR64));
			case 'v', 'x':
				if (!mSubtarget.HasSSE1)
					break;
				let vConstraint = constraint[0] == 'v';
				switch (type)
				{
				// Scalar SSE types.
				case .f16:
					if (vConstraint && mSubtarget.HasFP16)
						return (default, Class(X86RegClass.FR16X));
				case .f32, .i32:
					if (vConstraint && mSubtarget.HasVLX)
						return (default, Class(X86RegClass.FR32X));
					return (default, Class(X86RegClass.FR32));
				case .f64, .i64:
					if (vConstraint && mSubtarget.HasVLX)
						return (default, Class(X86RegClass.FR64X));
					return (default, Class(X86RegClass.FR64));
				case .i128:
					if (mSubtarget.Is64Bit)
					{
						if (vConstraint && mSubtarget.HasVLX)
							return (default, Class(X86RegClass.VR128X));
						return (default, Class(X86RegClass.VR128));
					}
				// Vector types and fp128.
				case .v8f16:
					if (!mSubtarget.HasFP16)
						break;
					if (vConstraint)
						return (default, Class(X86RegClass.VR128X));
					return (default, Class(X86RegClass.VR128));
				case .v8bf16:
					if (!mSubtarget.HasBF16 || !mSubtarget.HasVLX)
						break;
					if (vConstraint)
						return (default, Class(X86RegClass.VR128X));
					return (default, Class(X86RegClass.VR128));
				case .f128:
					if (!mSubtarget.Is64Bit)
						break;
					fallthrough;
				case .v16i8, .v8i16, .v4i32, .v2i64, .v4f32, .v2f64:
					if (vConstraint && mSubtarget.HasVLX)
						return (default, Class(X86RegClass.VR128X));
					return (default, Class(X86RegClass.VR128));
				// AVX types.
				case .v16f16:
					if (!mSubtarget.HasFP16)
						break;
					if (vConstraint)
						return (default, Class(X86RegClass.VR256X));
					return (default, Class(X86RegClass.VR256));
				case .v16bf16:
					if (!mSubtarget.HasBF16 || !mSubtarget.HasVLX)
						break;
					if (vConstraint)
						return (default, Class(X86RegClass.VR256X));
					return (default, Class(X86RegClass.VR256));
				case .v32i8, .v16i16, .v8i32, .v4i64, .v8f32, .v4f64:
					if (vConstraint && mSubtarget.HasVLX)
						return (default, Class(X86RegClass.VR256X));
					if (mSubtarget.HasAVX)
						return (default, Class(X86RegClass.VR256));
				case .v32f16:
					if (!mSubtarget.HasFP16)
						break;
					if (vConstraint)
						return (default, Class(X86RegClass.VR512));
					return (default, Class(X86RegClass.VR512_0_15));
				case .v32bf16:
					if (!mSubtarget.HasBF16)
						break;
					if (vConstraint)
						return (default, Class(X86RegClass.VR512));
					return (default, Class(X86RegClass.VR512_0_15));
				case .v64i8, .v32i16, .v8f64, .v16f32, .v16i32, .v8i64:
					if (!mSubtarget.HasAVX512)
						break;
					if (vConstraint)
						return (default, Class(X86RegClass.VR512));
					return (default, Class(X86RegClass.VR512_0_15));
				default:
					break;
				}
			default:
				break;
			}
		}
		else if ((constraint.Length == 2) && (constraint[0] == 'Y'))
		{
			switch (constraint[1])
			{
			case 'i', 't', '2':
				return GetRegForInlineAsmConstraint("x", type);
			case 'm':
				if (!mSubtarget.HasMMX)
					break;
				return (default, Class(X86RegClass.VR64));
			case 'z':
				if (!mSubtarget.HasSSE1)
					break;
				switch (type)
				{
				// Scalar SSE types.
				case .f16:
					if (!mSubtarget.HasFP16)
						break;
					return (X86.XMM0, Class(X86RegClass.FR16X));
				case .f32, .i32:
					return (X86.XMM0, Class(X86RegClass.FR32));
				case .f64, .i64:
					return (X86.XMM0, Class(X86RegClass.FR64));
				case .v8f16:
					if (!mSubtarget.HasFP16)
						break;
					return (X86.XMM0, Class(X86RegClass.VR128));
				case .v8bf16:
					if (!mSubtarget.HasBF16 || !mSubtarget.HasVLX)
						break;
					return (X86.XMM0, Class(X86RegClass.VR128));
				case .f128, .v16i8, .v8i16, .v4i32, .v2i64, .v4f32, .v2f64:
					return (X86.XMM0, Class(X86RegClass.VR128));
				// AVX types.
				case .v16f16:
					if (!mSubtarget.HasFP16)
						break;
					return (X86.YMM0, Class(X86RegClass.VR256));
				case .v16bf16:
					if (!mSubtarget.HasBF16 || !mSubtarget.HasVLX)
						break;
					return (X86.YMM0, Class(X86RegClass.VR256));
				case .v32i8, .v16i16, .v8i32, .v4i64, .v8f32, .v4f64:
					if (mSubtarget.HasAVX)
						return (X86.YMM0, Class(X86RegClass.VR256));
				case .v32f16:
					if (!mSubtarget.HasFP16)
						break;
					return (X86.ZMM0, Class(X86RegClass.VR512_0_15));
				case .v32bf16:
					if (!mSubtarget.HasBF16)
						break;
					return (X86.ZMM0, Class(X86RegClass.VR512_0_15));
				case .v64i8, .v32i16, .v8f64, .v16f32, .v16i32, .v8i64:
					if (mSubtarget.HasAVX512)
						return (X86.ZMM0, Class(X86RegClass.VR512_0_15));
				default:
					break;
				}
			case 'k':
				if (mSubtarget.HasAVX512)
				{
					if ((type == .v1i1) || (type == .i1))
						return (default, Class(X86RegClass.VK1WM));
					if ((type == .v8i1) || (type == .i8))
						return (default, Class(X86RegClass.VK8WM));
					if ((type == .v16i1) || (type == .i16))
						return (default, Class(X86RegClass.VK16WM));
				}
				if (mSubtarget.HasBWI)
				{
					if ((type == .v32i1) || (type == .i32))
						return (default, Class(X86RegClass.VK32WM));
					if ((type == .v64i1) || (type == .i64))
						return (default, Class(X86RegClass.VK64WM));
				}
			default:
				break;
			}
		}
		else if ((constraint.Length == 2) && (constraint[0] == 'j'))
		{
			switch (constraint[1])
			{
			case 'r':
				if ((type == .i8) || (type == .i1))
					return (default, Class(X86RegClass.GR8_NOREX2));
				if (type == .i16)
					return (default, Class(X86RegClass.GR16_NOREX2));
				if ((type == .i32) || (type == .f32))
					return (default, Class(X86RegClass.GR32_NOREX2));
				if ((type != .f80) && !EVT(type).IsVector)
					return (default, Class(X86RegClass.GR64_NOREX2));
			case 'R':
				if ((type == .i8) || (type == .i1))
					return (default, Class(X86RegClass.GR8));
				if (type == .i16)
					return (default, Class(X86RegClass.GR16));
				if ((type == .i32) || (type == .f32))
					return (default, Class(X86RegClass.GR32));
				if ((type != .f80) && !EVT(type).IsVector)
					return (default, Class(X86RegClass.GR64));
			default:
				break;
			}
		}
		if (ParseConstraintCode(constraint) != X86.COND_INVALID)
			return (default, Class(X86RegClass.GR32));
		// Use the default implementation in TargetLowering to convert the register
		// constraint into a member of a register class.
				var res = base.GetRegForInlineAsmConstraint(constraint, type);
		// Not found as a standard register?
		if (res.regClass == null)
		{
			// Only match x87 registers if the VT is one SelectionDAGBuilder can convert
			// to/from f80.
			if ((type == .Other) || (type == .f32) || (type == .f64) || (type == .f80))
			{
				// Map st(0) -> st(7) -> ST0
				if ((constraint.Length == 7) && (constraint[0] == '{') && (constraint[1].ToLower == 's') && (constraint[2].ToLower == 't') &&
					(constraint[3] == '(') &&
					((constraint[4] >= '0') && (constraint[4] <= '7')) && (constraint[5] == ')') && (constraint[6] == '}'))
				{
					// st(7) is not allocatable and thus not a member of RFP80. Return
					// singleton class in cases where we have a reference to it.
					if (constraint[4] == '7')
						return (X86.FP7, Class(X86RegClass.RFP80_7));
					return ((.)(X86.FP0 + (int)(constraint[4] - '0')), Class(X86RegClass.RFP80));
				}
				// GCC allows "st(0)" to be called just plain "st".
				if (constraint.Equals("{st}", true))
					return (X86.FP0, Class(X86RegClass.RFP80));
			}
			// flags -> EFLAGS
			if (constraint.Equals("{flags}", true))
				return (X86.EFLAGS, Class(X86RegClass.CCR));
			// dirflag -> DF
			// Only allow for clobber.
			if (constraint.Equals("{dirflag}", true) && (type == .Other))
				return (X86.DF, Class(X86RegClass.DFCCR));
			// fpsr -> FPSW
			// Only allow for clobber.
			if (constraint.Equals("{fpsr}", true) && (type == .Other))
				return (X86.FPSW, Class(X86RegClass.FPCCR));
			return res;
		}
		// Make sure it isn't a register that requires 64-bit mode.
		if (!mSubtarget.Is64Bit && (IsFRClass(res.regClass) || IsGRClass(res.regClass)) && (mRegisterInfo.GetEncodingValue(res.register.Physical) >= 8))
		{
			// Register requires REX prefix, but we're in 32-bit mode.
			return (default, null);
		}
		// Make sure it isn't a register that requires AVX512.
		if (!mSubtarget.HasAVX512 && IsFRClass(res.regClass) && ((mRegisterInfo.GetEncodingValue(res.register.Physical) & 0x10) != 0))
		{
			// Register requires EVEX prefix.
			return (default, null);
		}
		// Otherwise, check to see if this is a register class of the wrong value
		// type.  For example, we want to map "{ax},i32" -> {eax}, we don't want it to
		// turn into {ax},{dx}.
		// MVT::Other is used to specify clobber names.
		if (IsTypeLegalForClass(res.regClass, type) || (type == .Other))
			return res;
		// Correct type already, nothing to do.
		// Get a matching integer of the correct size. i.e. "ax" with MVT::32 should
		// return "eax". This should even work for things like getting 64bit integer
		// registers when given an f64 type.
		let classValue = res.regClass;
		// The generic code will match the first register class that contains the
		// given register. Thus, based on the ordering of the tablegened file,
		// the "plain" GR classes might not come first.
		// Therefore, use a helper method.
		if (IsGRClass(classValue))
		{
			int size = EVT(type).Bits;
			if (size == 1)
				size = 8;
			if ((size != 8) && (size != 16) && (size != 32) && (size != 64))
				return (default, null);
			var destReg = Register(X86Operand.GetSubSuperRegister(res.register.Physical, size));
			if (destReg.IsValid)
			{
				let is64Bit = mSubtarget.Is64Bit;
				let rc = (size == 8) ? (is64Bit ? Class(X86RegClass.GR8) : Class(X86RegClass.GR8_NOREX)) : ((size == 16) ? (is64Bit ? Class(X86RegClass.GR16) : Class(X86RegClass.GR16_NOREX)) : ((size == 32) ?
					(is64Bit ? Class(X86RegClass.GR32) : Class(X86RegClass.GR32_NOREX)) : (is64Bit ? Class(X86RegClass.GR64) : null)));
				if ((size == 64) && !is64Bit)
				{
					// Model GCC's behavior here and select a fixed pair of 32-bit
					// registers.
					switch (destReg.Physical)
					{
					case X86.RAX:
						return (X86.EAX, Class(X86RegClass.GR32_AD));
					case X86.RDX:
						return (X86.EDX, Class(X86RegClass.GR32_DC));
					case X86.RCX:
						return (X86.ECX, Class(X86RegClass.GR32_CB));
					case X86.RBX:
						return (X86.EBX, Class(X86RegClass.GR32_BSI));
					case X86.RSI:
						return (X86.ESI, Class(X86RegClass.GR32_SIDI));
					case X86.RDI:
						return (X86.EDI, Class(X86RegClass.GR32_DIBP));
					case X86.RBP:
						return (X86.EBP, Class(X86RegClass.GR32_BPSP));
					default:
						return (default, null);
					}
				}
				if ((rc != null) && rc.Contains(destReg.Physical))
					return (destReg, rc);
				return res;
			}
			// No register found/type mismatch.
			return (default, null);
		}
		else if (IsFRClass(classValue))
		{
			// Handle references to XMM physical registers that got mapped into the
			// wrong class.  This can happen with constraints like {xmm0} where the
			// target independent register mapper will just pick the first match it can
			// find, ignoring the required type.
			// TODO: Handle f128 and i128 in FR128RegClass after it is tested well.
			if (type == .f16)
				res.regClass = Class(X86RegClass.FR16X);
			else if ((type == .f32) || (type == .i32))
				res.regClass = Class(X86RegClass.FR32X);
			else if ((type == .f64) || (type == .i64))
				res.regClass = Class(X86RegClass.FR64X);
			else if (IsTypeLegalForClass(Class(X86RegClass.VR128X), type))
				res.regClass = Class(X86RegClass.VR128X);
			else if (IsTypeLegalForClass(Class(X86RegClass.VR256X), type))
				res.regClass = Class(X86RegClass.VR256X);
			else if (IsTypeLegalForClass(Class(X86RegClass.VR512), type))
				res.regClass = Class(X86RegClass.VR512);
			else
			{
				// Type mismatch and not a clobber: Return an error;
				res.register = default;
				res.regClass = null;
			}
		}
		else if (IsVKClass(classValue))
		{
			if ((type == .v1i1) || (type == .i1))
				res.regClass = Class(X86RegClass.VK1);
			else if ((type == .v8i1) || (type == .i8))
				res.regClass = Class(X86RegClass.VK8);
			else if ((type == .v16i1) || (type == .i16))
				res.regClass = Class(X86RegClass.VK16);
			else if ((type == .v32i1) || (type == .i32))
				res.regClass = Class(X86RegClass.VK32);
			else if ((type == .v64i1) || (type == .i64))
				res.regClass = Class(X86RegClass.VK64);
			else
			{
				// Type mismatch and not a clobber: Return an error;
				res.register = default;
				res.regClass = null;
			}
		}
		return res;
	}

}
