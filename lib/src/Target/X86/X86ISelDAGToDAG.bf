// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelDAGToDAG.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// This corresponds to X86AddressMode, but uses SDValue's instead of register
/// numbers for the leaves of the matched tree.
struct X86ISelAddressMode
{
	public enum BaseType
	{
		case RegBase, FrameIndexBase;
	}

	public BaseType mBaseType = .RegBase;
	// This is really a union, discriminated by BaseType!
	public SDValue mBaseReg;
	public int mBaseFrameIndex = 0;
	public int mScale = 1;
	public SDValue mIndexReg;
	public int32 mDisp = 0;
	public SDValue mSegment;
	public GlobalValue mGV = null;
	public Constant mCP = null;
	public BlockAddress mBlockAddr = null;
	/// Null if there is none.
	public StringView mES = default;
	public MCSymbol mMCSym = null;
	public int mJT = -1;
	/// CP alignment.
	public uint64 mAlignment = 0;
	/// X86II::MO_*
	public uint16 mSymbolFlags = X86II.MO_NO_FLAG;
	public bool mNegateIndex = false;

	public this()
	{
		mBaseReg = default;
		mIndexReg = default;
		mSegment = default;
	}

	public bool HasSymbolicDisplacement => (mGV != null) || (mCP != null) || (mES.Ptr != null) || (mMCSym != null) || (mJT != -1) || (mBlockAddr != null);
	public bool HasBaseOrIndexReg => (mBaseType == .FrameIndexBase) || mIndexReg.IsValid || mBaseReg.IsValid;

	/// Return true if this addressing mode is already RIP-relative.
	public bool IsRIPRelative
	{
		get
		{
			if (mBaseType != .RegBase)
				return false;
			let register = mBaseReg.mNode as RegisterSDNode;
			return (register != null) && (register.mRegister == X86.RIP);
		}
	}

	public void SetBaseReg(SDValue reg) mut
	{
		mBaseType = .RegBase;
		mBaseReg = reg;
	}
}

/// ISel - X86-specific code to select X86 machine instructions for
/// SelectionDAG operations.
class X86DAGToDAGISel : SelectionDAGISel
{
	// Options of the command line at their defaults
	const bool cAndImmShrink = true;

	/// Decoded from lib/data/x86-dag-isel.txt when the first function is selected.
	static uint8[] sMatcherTable ~ delete _;

	/// Keep a pointer to the X86Subtarget around so that we can
	/// make the right decision when generating code for different targets.
	X86Subtarget mSubtarget;
	/// If true, selector should try to optimize for minimum code size.
	bool mOptForMinSize;
	bool mOptForSize;
	/// Disable direct TLS access through segment registers.
	bool mIndirectTlsSegRefs;
	bool[cPatternPredicates] mPatternPredicates;

	public this(TargetMachine tm, CodeGenOptLevel optLevel) : base(tm, optLevel)
	{
	}

	/// Sets what depends on the function. The selector works on one function after the other.
	public override void SetFunction(MachineFunction func, SelectionDAG dag)
	{
		base.SetFunction(func, dag);
		mSubtarget = ((X86CodeGenSubtarget)func.mSubtarget).mFeatures;
		mIndirectTlsSegRefs = func.mSource.HasFnAttribute("indirect-tls-seg-refs");
		mOptForMinSize = Source.HasMinSize;
		mOptForSize = dag.ShouldOptForSize;
		ComputePatternPredicates();
		if (sMatcherTable == null)
			sMatcherTable = LoadMatcherTable();
	}

	protected override void SetOptForSize(bool optForSize)
	{
		base.SetOptForSize(optForSize);
		if (mOptForSize == optForSize)
			return;
		mOptForSize = optForSize;
		ComputePatternPredicates();
	}

	IRFunction Source => mMF.mSource;
	bool ImportCallOptimization => Source.mModule.GetModuleFlag("import-call-optimization") != null;
	bool HasFramePointer => mMF.mFrameLowering.HasFP(mMF);

	void SelectCode(SDNode n) => SelectCodeCommon(n, sMatcherTable.Ptr, sMatcherTable.Count);

	/// Convenience method where P is also root.
	bool TryFoldLoad(SDNode p, SDValue n, ref SDValue baseValue, ref SDValue scale, ref SDValue index, ref SDValue disp, ref SDValue segment) => TryFoldLoad(p,
		p, n, ref baseValue, ref scale, ref index, ref disp, ref segment);

	/// Implement addressing mode selection for inline asm expressions.
	void GetAddressOperands(ref X86ISelAddressMode am, SDLoc loc, MVT type, ref SDValue baseValue, ref SDValue scale, ref SDValue index, ref SDValue disp,
		ref SDValue segment)
	{
		if (am.mBaseType == .FrameIndexBase)
			baseValue = mDAG.GetTargetFrameIndex(am.mBaseFrameIndex, mTLI.GetPointerTy(mDAG.mDataLayout));
		else if (am.mBaseReg.mNode != null)
			baseValue = am.mBaseReg;
		else
			baseValue = mDAG.GetRegister(Register(0), type);
		scale = GetI8Imm(am.mScale, loc);
		// Negate the index if needed.
		if (am.mNegateIndex)
		{
			int32 negOpc = 0;
			switch (type)
			{
			case MVT.i64:
				negOpc = mSubtarget.HasNDD ? X86.NEG64r_ND : X86.NEG64r;
			case MVT.i32:
				negOpc = mSubtarget.HasNDD ? X86.NEG32r_ND : X86.NEG32r;
			case MVT.i16:
				negOpc = mSubtarget.HasNDD ? X86.NEG16r_ND : X86.NEG16r;
			case MVT.i8:
				negOpc = mSubtarget.HasNDD ? X86.NEG8r_ND : X86.NEG8r;
			default:
				Runtime.FatalError("Unsupported VT!");
			}
			let neg = SDValue(mDAG.GetMachineNode(negOpc, loc, type, MVT.i32, am.mIndexReg), 0);
			am.mIndexReg = neg;
		}
		if (am.mIndexReg.mNode != null)
			index = am.mIndexReg;
		else
			index = mDAG.GetRegister(Register(0), type);
		// These are 32-bit even in 64-bit mode since RIP-relative offset
		// is 32-bit.
		if (am.mGV != null)
			disp = mDAG.GetTargetGlobalAddress(am.mGV, SDLoc(), MVT.i32, am.mDisp, am.mSymbolFlags);
		else if (am.mCP != null)
			disp = mDAG.GetTargetConstantPool(am.mCP, MVT.i32, am.mAlignment, am.mDisp, am.mSymbolFlags);
		else if (am.mES.Ptr != null)
			disp = mDAG.GetTargetExternalSymbol(am.mES, MVT.i32, am.mSymbolFlags);
		else if (am.mMCSym != null)
			disp = mDAG.GetMCSymbol(am.mMCSym, MVT.i32);
		else if (am.mJT != -1)
			disp = mDAG.GetTargetJumpTable(am.mJT, MVT.i32, am.mSymbolFlags);
		else if (am.mBlockAddr != null)
			disp = mDAG.GetTargetBlockAddress(am.mBlockAddr, MVT.i32, am.mDisp, am.mSymbolFlags);
		else
			disp = mDAG.GetSignedTargetConstant(am.mDisp, loc, MVT.i32);
		if (am.mSegment.mNode != null)
			segment = am.mSegment;
		else
			segment = mDAG.GetRegister(Register(0), MVT.i16);
	}

	/// Utility function to determine whether it is AMX SDNode right after
	/// lowering but before ISEL.
	bool IsAMXSDNode(SDNode n)
	{
		// Check if N is AMX SDNode:
		// 1. check result type;
		// 2. check operand type;
		for (int idx < n.NumValues)
		{
			if (n.GetType(idx) == MVT.x86amx)
				return true;
		}
		for (int idx < n.NumOperands)
		{
			let op = n[idx];
			if (op.Type == MVT.x86amx)
				return true;
		}
		return false;
	}

	/// Utility function to determine whether we should avoid selecting
	/// immediate forms of instructions for better code size or not.
	/// At a high level, we'd like to avoid such instructions when
	/// we have similar constants used within the same basic block
	/// that can be kept in a register.
	bool ShouldAvoidImmediateInstFormsForSize(SDNode n)
	{
		uint32 useCount = 0;
		// Do not want to hoist if we're not optimizing for size.
		// TODO: We'd like to remove this restriction.
		// See the comment in X86InstrInfo.td for more info.
		if (!mDAG.ShouldOptForSize)
			return false;
		// Walk all the users of the immediate.
		for (let user in n.Users)
		{
			if (useCount >= 2)
				break;
			// This user is already selected. Count it as a legitimate use and
			// move on.
			if (user.IsMachineOpcode)
			{
				useCount++;
				continue;
			}
			// We want to count stores of immediates as real uses.
			if ((user.mOpcode == ISD.STORE) && (user[1].mNode == n))
			{
				useCount++;
				continue;
			}
			// We don't currently match users that have > 2 operands (except
			// for stores, which are handled above)
			// Those instruction won't match in ISEL, for now, and would
			// be counted incorrectly.
			// This may change in the future as we add additional instruction
			// types.
			if (user.NumOperands != 2)
				continue;
			// If this is a sign-extended 8-bit integer immediate used in an ALU
			// instruction, there is probably an opcode encoding to save space.
			let c = n as ConstantSDNode;
			if ((c != null) && MathExtras.IsIntN(8, c.SExtValue))
				continue;
			// Immediates that are used for offsets as part of stack
			// manipulation should be left alone. These are typically
			// used to indicate SP offsets for argument passing and
			// will get pulled into stores/pushes (implicitly).
			if ((user.mOpcode == X86ISD.ADD) || (user.mOpcode == ISD.ADD) || (user.mOpcode == X86ISD.SUB) || (user.mOpcode == ISD.SUB))
			{
				// Find the other operand of the add/sub.
				var otherOp = user[0];
				if (otherOp.mNode == n)
					otherOp = user[1];
				// Don't count if the other operand is SP.
				RegisterSDNode regNode = null;
				if ((otherOp.mNode.mOpcode == ISD.CopyFromReg) && (let regNode = otherOp.mNode[1].mNode as RegisterSDNode))
				{
					if ((regNode.mRegister == X86.ESP) || (regNode.mRegister == X86.RSP))
						continue;
				}
			}
			// ... otherwise, count this and move on.
			useCount++;
		}
		// If we have more than 1 use, then recommend for hoisting.
		return useCount > 1;
	}

	/// Return a target constant with the specified value of type i8.
	SDValue GetI8Imm(int imm, SDLoc loc) => mDAG.GetTargetConstant((uint64)imm, loc, MVT.i8);

	/// Return a target constant with the specified value, of type i32.
	SDValue GetI32Imm(int imm, SDLoc loc) => mDAG.GetTargetConstant((uint64)imm, loc, MVT.i32);

	/// Return a target constant with the specified value, of type i64.
	SDValue GetI64Imm(uint64 imm, SDLoc loc) => mDAG.GetTargetConstant(imm, loc, MVT.i64);

	SDValue GetExtractVEXTRACTImmediate(SDNode n, int vecWidth, SDLoc loc)
	{
		let index = n.GetConstantOperand(1);
		let vecVT = n[0].SimpleType;
		return GetI8Imm((int)((index * (uint64)vecVT.ScalarBits) / (uint64)vecWidth), loc);
	}

	SDValue GetInsertVINSERTImmediate(SDNode n, int vecWidth, SDLoc loc)
	{
		let index = n.GetConstantOperand(2);
		let vecVT = n.GetSimpleType(0);
		return GetI8Imm((int)((index * (uint64)vecVT.ScalarBits) / (uint64)vecWidth), loc);
	}

	SDValue GetPermuteVINSERTCommutedImmediate(SDNode n, int vecWidth, SDLoc loc)
	{
		let index = n.GetConstantOperand(2);
		let vecVT = n.GetSimpleType(0);
		uint64 insertIdx = (index * (uint64)vecVT.ScalarBits) / (uint64)vecWidth;
		// vinsert(0,sub,vec) -> [sub0][vec1] -> vperm2x128(0x30,vec,sub)
		// vinsert(1,sub,vec) -> [vec0][sub0] -> vperm2x128(0x02,vec,sub)
		return GetI8Imm((insertIdx != 0) ? 0x02 : 0x30, loc);
	}

	SDValue GetSBBZero(SDNode n)
	{
		SDLoc loc = n;
		let type = n.GetSimpleType(0);
		// Create zero.
		var vts = mDAG.GetVTList(MVT.i32, MVT.i32);
		var zero = SDValue(mDAG.GetMachineNode(X86.MOV32r0, loc, vts, Span<SDValue>()), 0);
		if (type == MVT.i64)
		{
			zero = SDValue(mDAG.GetMachineNode(TargetOpcode.SUBREG_TO_REG, loc, MVT.i64, mDAG.GetTargetConstant(0, loc, MVT.i64), zero,
				mDAG.GetTargetConstant(X86.sub_32bit, loc, MVT.i32)), 0);
		}
		// Copy flags to the EFLAGS register and glue it to next node.
		int32 opcode = n.mOpcode;
		int flagOpIndex = (opcode == X86ISD.SBB) ? 2 : 1;
		let eflags = mDAG.GetCopyToReg(mDAG.EntryNode, loc, Register(X86.EFLAGS), n[flagOpIndex], SDValue());
		// Create a 64-bit instruction if the result is 64-bits otherwise use the
		// 32-bit version.
		int32 opc = (type == MVT.i64) ? X86.SBB64rr : X86.SBB32rr;
		let sbbvt = (type == MVT.i64) ? MVT.i64 : MVT.i32;
		vts = mDAG.GetVTList(sbbvt, MVT.i32);
		return SDValue(mDAG.GetMachineNode(opc, loc, vts, SDValue[?](zero, zero, eflags, eflags.GetValue(1))), 0);
	}

	/// Helper to detect unneeded and instructions on shift amounts. Called
	/// from PatFrags in tablegen.
	bool IsUnneededShiftMask(SDNode n, int width)
	{
		let val = n.GetConstantOperandAPInt(1);
		if (val.CountTrailingOnes() >= width)
			return true;
		let mask = val | mDAG.ComputeKnownBits(n[0]).mZero;
		return mask.CountTrailingOnes() >= width;
	}

	/// Address-mode matching performs shift-of-and to and-of-shift
	/// reassociation in order to expose more scaled addressing
	/// opportunities.
	protected override bool ComplexPatternFuncMutatesDAG() => true;

	/// Indicates we should prefer to use a non-temporal load for this load.
	bool UseNonTemporalLoad(LoadSDNode n)
	{
		if (!n.IsNonTemporal)
			return false;
		int storeSize = n.mMemoryVT.StoreSize;
		if (n.Align < (uint64)storeSize)
			return false;
		switch (storeSize)
		{
		case 4, 8:
			return false;
		case 16:
			return mSubtarget.HasSSE41;
		case 32:
			return mSubtarget.HasAVX2;
		case 64:
			return mSubtarget.HasAVX512;
		default:
			Runtime.FatalError("Unsupported store size");
		}
	}

	/// Returns true if this masked compare can be implemented legally with this
	/// type.
	static bool IsLegalMaskCompare(SDNode n, X86Subtarget subtarget)
	{
		int32 opcode = n.mOpcode;
		if ((opcode == X86ISD.CMPM) || (opcode == X86ISD.CMPMM) || (opcode == X86ISD.STRICT_CMPM) || (opcode == ISD.SETCC) || (opcode == X86ISD.CMPMM_SAE) ||
			(opcode == X86ISD.VFPCLASS))
		{
			// We can get 256-bit 8 element types here without VLX being enabled. When
			// this happens we will use 512-bit operations and the mask will not be
			// zero extended.
			var opVT = n[0].Type;
			// The first operand of X86ISD::STRICT_CMPM is chain, so we need to get the
			// second operand.
			if (opcode == X86ISD.STRICT_CMPM)
				opVT = n[1].Type;
			if (opVT.Is256BitVector || opVT.Is128BitVector)
				return subtarget.HasVLX;
			return true;
		}
		// Scalar opcodes use 128 bit registers, but aren't subject to the VLX check.
		if ((opcode == X86ISD.VFPCLASSS) || (opcode == X86ISD.FSETCCM) || (opcode == X86ISD.FSETCCM_SAE))
			return true;
		return false;
	}

	/// Returns true if we can assume the writer of the mask has zero extended it
	/// for us.
	bool IsMaskZeroExtended(SDNode n)
	{
		// If this is an AND, check if we have a compare on either side. As long as
		// one side guarantees the mask is zero extended, the AND will preserve those
		// zeros.
		if (n.mOpcode == ISD.AND)
			return IsLegalMaskCompare(n[0].mNode, mSubtarget) || IsLegalMaskCompare(n[1].mNode, mSubtarget);
		return IsLegalMaskCompare(n, mSubtarget);
	}

	protected override bool IsProfitableToFold(SDValue n, SDNode u, SDNode root)
	{
		var n;
		if (mOptLevel == CodeGenOptLevel.None)
			return false;
		if (!n.HasOneUse)
			return false;
		if (n.Opcode != ISD.LOAD)
			return true;
		// Don't fold non-temporal loads if we have an instruction for them.
		if (UseNonTemporalLoad((LoadSDNode)n.mNode))
			return false;
		// If N is a load, do additional profitability checks.
		if (u == root)
		{
			switch (u.mOpcode)
			{
			case X86ISD.ADD, X86ISD.ADC, X86ISD.SUB, X86ISD.SBB, X86ISD.AND, X86ISD.XOR, X86ISD.OR, ISD.ADD, ISD.UADDO_CARRY, ISD.AND, ISD.OR, ISD.XOR:
				var op1 = u[1];
				// If the other operand is a 8-bit immediate we should fold the immediate
				// instead. This reduces code size.
				// e.g.
				// movl 4(%esp), %eax
				// addl $4, %eax
				// vs.
				// movl $4, %eax
				// addl 4(%esp), %eax
				// The former is 2 bytes shorter. In case where the increment is 1, then
				// the saving can be 4 bytes (by using incl %eax).
				if (let imm = op1.mNode as ConstantSDNode)
				{
					if (imm.APIntValue.IsSignedIntN(8))
						return false;
					// If this is a 64-bit AND with an immediate that fits in 32-bits,
					// prefer using the smaller and over folding the load. This is needed to
					// make sure immediates created by shrinkAndImmediate are always folded.
					// Ideally we would narrow the load during DAG combine and get the
					// best of both worlds.
					if ((u.mOpcode == ISD.AND) && (imm.APIntValue.Width == 64) && imm.APIntValue.IsIntN(32))
						return false;
					// If this really a zext_inreg that can be represented with a movzx
					// instruction, prefer that.
					// TODO: We could shrink the load and fold if it is non-volatile.
					if ((u.mOpcode == ISD.AND) && ((imm.ZExtValue == 255) || (imm.ZExtValue == 65535) || (imm.ZExtValue == 4294967295)))
						return false;
					// ADD/SUB with can negate the immediate and use the opposite operation
					// to fit 128 into a sign extended 8 bit immediate.
					if (((u.mOpcode == ISD.ADD) || (u.mOpcode == ISD.SUB)) && (-imm.APIntValue).IsSignedIntN(8))
						return false;
					if (((u.mOpcode == X86ISD.ADD) || (u.mOpcode == X86ISD.SUB)) && (-imm.APIntValue).IsSignedIntN(8) && HasNoCarryFlagUses(SDValue(u, 1)))
						return false;
				}
				// If the other operand is a TLS address, we should fold it instead.
				// This produces
				// movl    %gs:0, %eax
				// leal    i@NTPOFF(%eax), %eax
				// instead of
				// movl    $i@NTPOFF, %eax
				// addl    %gs:0, %eax
				// if the block also has an access to a second TLS address this will save
				// a load.
				// FIXME: This is probably also true for non-TLS addresses.
				if (op1.Opcode == X86ISD.Wrapper)
				{
					let val = op1[0];
					if (val.Opcode == ISD.TargetGlobalTLSAddress)
						return false;
				}
				// Don't fold load if this matches the BTS/BTR/BTC patterns.
				// BTS: (or X, (shl 1, n))
				// BTR: (and X, (rotl -2, n))
				// BTC: (xor X, (shl 1, n))
				if ((u.mOpcode == ISD.OR) || (u.mOpcode == ISD.XOR))
				{
					if ((u[0].Opcode == ISD.SHL) && SDPattern.IsOneConstant(u[0][0]))
						return false;
					if ((u[1].Opcode == ISD.SHL) && SDPattern.IsOneConstant(u[1][0]))
						return false;
				}
				if (u.mOpcode == ISD.AND)
				{
					let u0 = u[0];
					let u1 = u[1];
					if (u0.Opcode == ISD.ROTL)
					{
						let c = u0[0].mNode as ConstantSDNode;
						if ((c != null) && (c.SExtValue == -2))
							return false;
					}
					if (u1.Opcode == ISD.ROTL)
					{
						let c = u1[0].mNode as ConstantSDNode;
						if ((c != null) && (c.SExtValue == -2))
							return false;
					}
				}
			case ISD.SHL, ISD.SRA, ISD.SRL:
				if (u[1].mNode is ConstantSDNode)
					return false;
			default:
				break;
			}
		}
		// Prevent folding a load if this can implemented with an insert_subreg or
		// a move that implicitly zeroes.
		if ((root.mOpcode == ISD.INSERT_SUBVECTOR) && SDPattern.IsNullConstant(root[2]) && (root[0].IsUndef || SDPattern.IsBuildVectorAllZeros(root[0].mNode)))
			return false;
		return true;
	}

	/// Indicates it is profitable to form an AVX512 masked operation. Returning
	/// false will favor a masked register-register masked move or vblendm and the
	/// operation will be selected separately.
	bool IsProfitableToFormMaskedOp(SDNode n)
	{
		// If the operation has additional users, the operation will be duplicated.
		// Check the use count to prevent that.
		// FIXME: Are there cheap opcodes we might want to duplicate?
		return n[1].HasOneUse;
	}

	/// Replace the original chain operand of the call with
	/// load's chain operand and move load below the call's chain operand.
	static void MoveBelowOrigChain(SelectionDAG dag, SDValue load, SDValue call, SDValue origChain)
	{
		let ops = scope List<SDValue>();
		let chain = origChain[0];
		if (chain.mNode == load.mNode)
			ops.Add(load[0]);
		else
		{
			for (int i < chain.NumOperands)
			{
				if (chain[i].mNode == load.mNode)
					ops.Add(load[0]);
				else
					ops.Add(chain[i]);
			}
			let newChain = dag.GetNode(ISD.TokenFactor, load, MVT.Other, ops);
			ops.Clear();
			ops.Add(newChain);
		}
		for (int i = 1; i < origChain.mNode.NumOperands; i++)
			ops.Add(origChain.mNode[i]);
		dag.UpdateNodeOperands(origChain.mNode, ops);
		dag.UpdateNodeOperands(load.mNode, call[0], load[1], load[2]);
		ops.Clear();
		ops.Add(SDValue(load.mNode, 1));
		for (int i = 1; i < call.mNode.NumOperands; i++)
			ops.Add(call.mNode[i]);
		dag.UpdateNodeOperands(call.mNode, ops);
	}

	/// Return true if call address is a load and it can be
	/// moved below CALLSEQ_START and the chains leading up to the call.
	/// Return the CALLSEQ_START by reference as a second output.
	/// In the case of a tail call, there isn't a callseq node between the call
	/// chain and the load.
	static bool IsCalleeLoad(SDValue callee, ref SDValue chain, bool hasCallSeq)
	{
		// The transformation is somewhat dangerous if the call's chain was glued to
		// the call. After MoveBelowOrigChain the load is moved between the call and
		// the chain, this can create a cycle if the load is not folded. So it is
		// *really* important that we are sure the load will be folded.
		if ((callee.mNode == chain.mNode) || !callee.HasOneUse)
			return false;
		let ld = callee.mNode as LoadSDNode;
		if ((ld == null) || !ld.IsSimple || (ld.AddressingMode != MemIndexedMode.Unindexed) || (ld.ExtensionType != LoadExtType.NonExtLoad))
			return false;
		// Now let's find the callseq_start.
		while (hasCallSeq && (chain.Opcode != ISD.CALLSEQ_START))
		{
			if (!chain.HasOneUse)
				return false;
			chain = chain[0];
		}
		if (chain.NumOperands == 0)
			return false;
		// Since we are not checking for AA here, conservatively abort if the chain
		// writes to memory. It's not safe to move the callee (a load) across a store.
		if ((chain.mNode is MemSDNode) && ((MemSDNode)chain.mNode).WritesMemory)
			return false;
		if (chain[0].mNode == callee.mNode)
			return true;
		if ((chain[0].Opcode == ISD.TokenFactor) && callee.GetValue(1).IsOperandOf(chain[0].mNode) && callee.GetValue(1).HasOneUse)
			return true;
		return false;
	}

	static bool IsEndbrImm64(uint64 imm)
	{
		// There may be some other prefix bytes between 0xF3 and 0x0F1EFA.
		// i.g: 0xF3660F1EFA, 0xF3670F1EFA
		if ((imm & 0x00FFFFFF) != 0x0F1EFA)
			return false;
		uint8[?] optionalPrefixBytes = .(0x26, 0x2e, 0x36, 0x3e, 0x64, 0x65, 0x66, 0x67, 0xf0, 0xf2);
		int i = 24;
		// 24bit 0x0F1EFA has matched
		while (i < 64)
		{
			uint8 byte = (uint8)((imm >> i) & 0xFF);
			if (byte == 0xF3)
				return true;
			if (!optionalPrefixBytes.Contains(byte))
				return false;
			i += 8;
		}
		return false;
	}

	static bool NeedBWI(MVT type) => (type == MVT.v32i16) || (type == MVT.v32f16) || (type == MVT.v64i8);

	protected override void PreprocessISelDAG()
	{
		var madeChange = false;
		for (var i = mDAG.FirstNode; i != null; )
		{
			let n = i;
			i = n.mNextNode;
			// Preincrement iterator to avoid invalidation issues.
			// This is for CET enhancement.
			// ENDBR32 and ENDBR64 have specific opcodes:
			// ENDBR32: F3 0F 1E FB
			// ENDBR64: F3 0F 1E FA
			// And we want that attackers won’t find unintended ENDBR32/64
			// opcode matches in the binary
			// Here’s an example:
			// If the compiler had to generate asm for the following code:
			// a = 0xF30F1EFA
			// it could, for example, generate:
			// mov 0xF30F1EFA, dword ptr[a]
			// In such a case, the binary would include a gadget that starts
			// with a fake ENDBR64 opcode. Therefore, we split such generation
			// into multiple operations, let it not shows in the binary
			if (n.mOpcode == ISD.Constant)
			{
				let type = n.GetSimpleType(0);
				let imm = ((ConstantSDNode)n).SExtValue;
				int32 endbrImm = (int32)(uint32)(mSubtarget.Is64Bit ? 0xF30F1EFA : 0xF30F1EFB);
				if ((imm == endbrImm) || IsEndbrImm64((uint64)imm))
				{
					// Check that the cf-protection-branch is enabled.
					let cfProtectionBranch = mMF.mSource.mModule.GetModuleFlag("cf-protection-branch");
					if ((cfProtectionBranch != null) || CodeGenTuning.sEnableIndirectBranchTracking)
					{
						SDLoc loc = n;
						var complement = mDAG.GetConstant((uint64)~imm, loc, type, false, true);
						complement = mDAG.GetNot(loc, complement, type);
						mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 0), complement);
						i = n.mNextNode;
						madeChange = true;
						continue;
					}
				}
			}
			// If this is a target specific AND node with no flag usages, turn it back
			// into ISD::AND to enable test instruction matching.
			if ((n.mOpcode == X86ISD.AND) && !n.HasAnyUseOfValue(1))
			{
				let res = mDAG.GetNode(ISD.AND, n, n.GetType(0), n[0], n[1]);
				mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 0), res);
				i = n.mNextNode;
				madeChange = true;
				continue;
			}
			// Convert vector increment or decrement to sub/add with an all-ones
			// constant:
			// add X, <1, 1...> --> sub X, <-1, -1...>
			// sub X, <1, 1...> --> add X, <-1, -1...>
			// The all-ones vector constant can be materialized using a pcmpeq
			// instruction that is commonly recognized as an idiom (has no register
			// dependency), so that's better/smaller than loading a splat 1 constant.
			// But don't do this if it would inhibit a potentially profitable load
			// folding opportunity for the other operand. That only occurs with the
			// intersection of:
			// (1) The other operand (op0) is load foldable.
			// (2) The op is an add (otherwise, we are *creating* an add and can still
			//     load fold the other op).
			// (3) The target has AVX (otherwise, we have a destructive add and can't
			//     load fold the other op without killing the constant op).
			// (4) The constant 1 vector has multiple uses (so it is profitable to load
			//     into a register anyway).
			bool MayPreventLoadFold() => X86ISelHelpers.MayFoldLoad(n[0], mSubtarget) && (n.mOpcode == ISD.ADD) && mSubtarget.HasAVX && !n[1].HasOneUse;
			if (((n.mOpcode == ISD.ADD) || (n.mOpcode == ISD.SUB)) && n.GetSimpleType(0).IsVector && !MayPreventLoadFold())
			{
				APInt splatVal = default;
				if (!SDPattern.IsBuildVectorOfConstants(SDPattern.PeekThroughBitcasts(n[0]).mNode) && X86TargetLowering.IsConstantSplat(n[1], ref splatVal) && splatVal.IsOne)
				{
					SDLoc loc = n;
					let type = n.GetSimpleType(0);
					int numElts = type.Bits / 32;
					var allOnes = mDAG.GetAllOnesConstant(loc, MVT.Vector(MVT.i32, numElts));
					allOnes = mDAG.GetBitcast(type, allOnes);
					int32 newOpcode = (n.mOpcode == ISD.ADD) ? ISD.SUB : ISD.ADD;
					let res = mDAG.GetNode(newOpcode, loc, type, n[0], allOnes);
					mDAG.ReplaceAllUsesWith(n, res.mNode);
					i = n.mNextNode;
					madeChange = true;
					continue;
				}
			}
			switch (n.mOpcode)
			{
			case X86ISD.VBROADCAST:
				let type = n.GetSimpleType(0);
				// Emulate v32i16/v64i8 broadcast without BWI.
				if (!mSubtarget.HasBWI && NeedBWI(type))
				{
					let narrowVT = type.HalfCount;
					SDLoc loc = n;
					let narrowBCast = mDAG.GetNode(X86ISD.VBROADCAST, loc, narrowVT, n[0]);
					var res = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, type, mDAG.GetUndef(type), narrowBCast, mDAG.GetIntPtrConstant(0, loc));
					let index = narrowVT.Count;
					res = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, type, res, narrowBCast, mDAG.GetIntPtrConstant((uint64)index, loc));
					mDAG.ReplaceAllUsesWith(n, res.mNode);
					i = n.mNextNode;
					madeChange = true;
					continue;
				}
			case X86ISD.VBROADCAST_LOAD:
				let type = n.GetSimpleType(0);
				// Emulate v32i16/v64i8 broadcast without BWI.
				if (!mSubtarget.HasBWI && NeedBWI(type))
				{
					let narrowVT = type.HalfCount;
					let memNode = (MemSDNode)n;
					SDLoc loc = n;
					let vts = mDAG.GetVTList(narrowVT, MVT.Other);
					SDValue[?] ops = .(memNode.Chain, memNode.BasePtr);
					let narrowBCast = mDAG.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, vts, ops, memNode.mMemoryVT, memNode.mMMO);
					var res = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, type, mDAG.GetUndef(type), narrowBCast, mDAG.GetIntPtrConstant(0, loc));
					let index = narrowVT.Count;
					res = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, type, res, narrowBCast, mDAG.GetIntPtrConstant((uint64)index, loc));
					SDValue[?] to = .(res, narrowBCast.GetValue(1));
					mDAG.ReplaceAllUsesWith(n, to);
					i = n.mNextNode;
					madeChange = true;
					continue;
				}
			case ISD.LOAD:
				// If this is a XMM/YMM load of the same lower bits as another YMM/ZMM
				// load, then just extract the lower subvector and avoid the second load.
				let ld = (LoadSDNode)n;
				let type = n.GetSimpleType(0);
				if (!X86ISelHelpers.IsNormalLoad(ld) || !ld.IsSimple || !(type.Is128BitVector || type.Is256BitVector))
					break;
				var maxVT = type;
				SDNode maxLd = null;
				let ptr = ld.BasePtr;
				let chain = ld.Chain;
				for (let user in ptr.mNode.Users)
				{
					let userLd = user as LoadSDNode;
					let userVT = user.GetSimpleType(0);
					if ((user != n) && (userLd != null) && X86ISelHelpers.IsNormalLoad(user) && (userLd.BasePtr == ptr) && (userLd.Chain == chain) && !user.HasAnyUseOfValue(1) &&
						(userVT.Is256BitVector || userVT.Is512BitVector) && (userVT.Bits > type.Bits) && ((maxLd == null) || (userVT.Bits > maxVT.Bits)))
					{
						maxLd = user;
						maxVT = userVT;
					}
				}
				if (maxLd != null)
				{
					SDLoc loc = n;
					int numSubElts = type.Bits / maxVT.ScalarBits;
					let subVT = MVT.Vector(maxVT.Scalar, numSubElts);
					let extract = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, subVT, SDValue(maxLd, 0), mDAG.GetIntPtrConstant(0, loc));
					let res = mDAG.GetBitcast(type, extract);
					SDValue[?] to = .(res, SDValue(maxLd, 1));
					mDAG.ReplaceAllUsesWith(n, to);
					i = n.mNextNode;
					madeChange = true;
					continue;
				}
			case ISD.VSELECT:
				// Replace VSELECT with non-mask conditions with with BLENDV/VPTERNLOG.
				let eleVT = n[0].Type.Scalar;
				if (eleVT == MVT.i1)
					break;
				SDValue r = default;
				if (mSubtarget.HasVLX && (mDAG.ComputeNumSignBits(n[0]) == eleVT.Bits))
					r = mDAG.GetNode(X86ISD.VPTERNLOG, n, n.GetType(0), n[0], n[1], n[2], mDAG.GetTargetConstant(0xCA, n, MVT.i8));
				else
					r = mDAG.GetNode(X86ISD.BLENDV, n, n.GetType(0), n[0], n[1], n[2]);
				mDAG.ReplaceAllUsesWith(n, r.mNode);
				i = n.mNextNode;
				madeChange = true;
				continue;
			case ISD.FP_ROUND, ISD.STRICT_FP_ROUND, ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT:
				// Replace vector fp_to_s/uint with their X86 specific equivalent so we
				// don't need 2 sets of patterns.
				if (!(n.GetSimpleType(0).IsVector))
					break;
				int32 newOpc = 0;
				switch (n.mOpcode)
				{
				case ISD.FP_ROUND:
					newOpc = X86ISD.VFPROUND;
				case ISD.STRICT_FP_ROUND:
					newOpc = X86ISD.STRICT_VFPROUND;
				case ISD.STRICT_FP_TO_SINT:
					newOpc = X86ISD.STRICT_CVTTP2SI;
				case ISD.FP_TO_SINT:
					newOpc = X86ISD.CVTTP2SI;
				case ISD.STRICT_FP_TO_UINT:
					newOpc = X86ISD.STRICT_CVTTP2UI;
				case ISD.FP_TO_UINT:
					newOpc = X86ISD.CVTTP2UI;
				default:
					Runtime.FatalError("Unexpected opcode!");
				}
				SDValue res = default;
				if (n.IsStrictFPOpcode)
					res = mDAG.GetNode(newOpc, n, mDAG.GetVTList(n.GetType(0), MVT.Other), scope SDValue[] (n[0], n[1]));
				else
					res = mDAG.GetNode(newOpc, n, n.GetType(0), n[0]);
				mDAG.ReplaceAllUsesWith(n, res.mNode);
				i = n.mNextNode;
				madeChange = true;
				continue;
			case ISD.SHL, ISD.SRA, ISD.SRL:
				// Replace vector shifts with their X86 specific equivalent so we don't
				// need 2 sets of patterns.
				if (!(n.GetType(0).IsVector))
					break;
				int32 newOpc = 0;
				switch (n.mOpcode)
				{
				case ISD.SHL:
					newOpc = X86ISD.VSHLV;
				case ISD.SRA:
					newOpc = X86ISD.VSRAV;
				case ISD.SRL:
					newOpc = X86ISD.VSRLV;
				default:
					Runtime.FatalError("Unexpected opcode!");
				}
				let res = mDAG.GetNode(newOpc, n, n.GetType(0), n[0], n[1]);
				mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 0), res);
				i = n.mNextNode;
				madeChange = true;
				continue;
			case ISD.ANY_EXTEND, ISD.ANY_EXTEND_VECTOR_INREG:
				// Replace vector any extend with the zero extend equivalents so we don't
				// need 2 sets of patterns. Ignore vXi1 extensions.
				if (!(n.GetType(0).IsVector))
					break;
				int32 newOpc = 0;
				if (n[0].ScalarBits == 1)
					newOpc = ISD.SIGN_EXTEND;
				else
					newOpc = (n.mOpcode == ISD.ANY_EXTEND) ? ISD.ZERO_EXTEND : ISD.ZERO_EXTEND_VECTOR_INREG;
				let res = mDAG.GetNode(newOpc, n, n.GetType(0), n[0]);
				mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 0), res);
				i = n.mNextNode;
				madeChange = true;
				continue;
			case ISD.FCEIL, ISD.STRICT_FCEIL, ISD.FFLOOR, ISD.STRICT_FFLOOR, ISD.FTRUNC, ISD.STRICT_FTRUNC, ISD.FROUNDEVEN, ISD.STRICT_FROUNDEVEN, ISD.FNEARBYINT,
				ISD.STRICT_FNEARBYINT, ISD.FRINT, ISD.STRICT_FRINT:
				// Replace fp rounding with their X86 specific equivalent so we don't
				// need 2 sets of patterns.
				int imm = 0;
				switch (n.mOpcode)
				{
				case ISD.STRICT_FCEIL, ISD.FCEIL:
					imm = 0xA;
				case ISD.STRICT_FFLOOR, ISD.FFLOOR:
					imm = 0x9;
				case ISD.STRICT_FTRUNC, ISD.FTRUNC:
					imm = 0xB;
				case ISD.STRICT_FROUNDEVEN, ISD.FROUNDEVEN:
					imm = 0x8;
				case ISD.STRICT_FNEARBYINT, ISD.FNEARBYINT:
					imm = 0xC;
				case ISD.STRICT_FRINT, ISD.FRINT:
					imm = 0x4;
				default:
					Runtime.FatalError("Unexpected opcode!");
				}
				SDLoc loc = n;
				let isStrict = n.IsStrictFPOpcode;
				SDValue res = default;
				if (isStrict)
				{
					res = mDAG.GetNode(X86ISD.STRICT_VRNDSCALE, loc, mDAG.GetVTList(n.GetType(0), MVT.Other), scope SDValue[] (n[0], n[1], mDAG.GetTargetConstant((uint64)imm, loc,
						MVT.i32)));
				}
				else
					res = mDAG.GetNode(X86ISD.VRNDSCALE, loc, n.GetType(0), n[0], mDAG.GetTargetConstant((uint64)imm, loc, MVT.i32));
				mDAG.ReplaceAllUsesWith(n, res.mNode);
				i = n.mNextNode;
				madeChange = true;
				continue;
			case X86ISD.FANDN, X86ISD.FAND, X86ISD.FOR, X86ISD.FXOR:
				// Widen scalar fp logic ops to vector to reduce isel patterns.
				// FIXME: Can we do this during lowering/combine.
				let type = n.GetSimpleType(0);
				if (type.IsVector || (type == MVT.f128))
					break;
				let vecVT = (type == MVT.f64) ? MVT.v2f64 : ((type == MVT.f32) ? MVT.v4f32 : MVT.v8f16);
				SDLoc loc = n;
				var op0 = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, n[0]);
				var op1 = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, n[1]);
				SDValue res = default;
				if (mSubtarget.HasSSE2)
				{
					let intVT = vecVT.ChangeTypeToInteger();
					op0 = mDAG.GetNode(ISD.BITCAST, loc, intVT, op0);
					op1 = mDAG.GetNode(ISD.BITCAST, loc, intVT, op1);
					int32 opc = 0;
					switch (n.mOpcode)
					{
					case X86ISD.FANDN:
						opc = X86ISD.ANDNP;
					case X86ISD.FAND:
						opc = ISD.AND;
					case X86ISD.FOR:
						opc = ISD.OR;
					case X86ISD.FXOR:
						opc = ISD.XOR;
					default:
						Runtime.FatalError("Unexpected opcode!");
					}
					res = mDAG.GetNode(opc, loc, intVT, op0, op1);
					res = mDAG.GetNode(ISD.BITCAST, loc, vecVT, res);
				}
				else
					res = mDAG.GetNode(n.mOpcode, loc, vecVT, op0, op1);
				res = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, res, mDAG.GetIntPtrConstant(0, loc));
				mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 0), res);
				i = n.mNextNode;
				madeChange = true;
				continue;
			}
			if ((mOptLevel != CodeGenOptLevel.None) && !mSubtarget.UseIndirectThunkCalls && (((n.mOpcode == X86ISD.CALL) &&
				!mSubtarget.SlowTwoMemOps) || ((n.mOpcode == X86ISD.TC_RETURN) && (mSubtarget.Is64Bit || !(mTM.IsPositionIndependent)))))
			{
				/// Also try moving call address load from outside callseq_start to just
				/// before the call to allow it to be folded.
				///     [Load chain]
				///         ^
				///         |
				///       [Load]
				///       ^    ^
				///       |    |
				///      /      \--
				///     /          |
				///[CALLSEQ_START] |
				///     ^          |
				///     |          |
				/// [LOAD/C2Reg]   |
				///     |          |
				///      \        /
				///       \      /
				///       [CALL]
				let hasCallSeq = n.mOpcode == X86ISD.CALL;
				var chain = n[0];
				let load = n[1];
				if (!IsCalleeLoad(load, ref chain, hasCallSeq))
					continue;
				MoveBelowOrigChain(mDAG, load, SDValue(n, 0), chain);
				madeChange = true;
				continue;
			}
			// Lower fpround and fpextend nodes that target the FP stack to be store and
			// load to the stack.  This is a gross hack.  We would like to simply mark
			// these as being illegal, but when we do that, legalize produces these when
			// it expands calls, then expands these in the same legalize pass.  We would
			// like dag combine to be able to hack on these between the call expansion
			// and the node legalization.  As such this pass basically does "really
			// late" legalization of these inline with the X86 isel pass.
			// FIXME: This should only happen when not compiled with -O0.
			switch (n.mOpcode)
			{
			case ISD.FP_ROUND, ISD.FP_EXTEND:
				let srcVT = n[0].SimpleType;
				let dstVT = n.GetSimpleType(0);
				// If any of the sources are vectors, no fp stack involved.
				if (srcVT.IsVector || dstVT.IsVector)
					continue;
				// If the source and destination are SSE registers, then this is a legal
				// conversion that should not be lowered.
				let x86Lowering = (X86TargetLowering)mTLI;
				let srcIsSSE = x86Lowering.IsScalarFPTypeInSSEReg(srcVT);
				let dstIsSSE = x86Lowering.IsScalarFPTypeInSSEReg(dstVT);
				if (srcIsSSE && dstIsSSE)
					continue;
				if (!srcIsSSE && !dstIsSSE)
				{
					// If this is an FPStack extension, it is a noop.
					if (n.mOpcode == ISD.FP_EXTEND)
						continue;
					// If this is a value-preserving FPStack truncation, it is a noop.
					if (n.GetConstantOperand(1) != 0)
						continue;
				}
				// Here we could have an FP stack truncation or an FPStack <-> SSE convert.
				// FPStack has extload and truncstore.  SSE can fold direct loads into other
				// operations.  Based on this, decide what we want to do.
				let memVT = (n.mOpcode == ISD.FP_ROUND) ? dstVT : srcVT;
				var memTmp = mDAG.CreateStackTemporary(memVT);
				let spfi = ((FrameIndexSDNode)memTmp.mNode).mIndex;
				let mpi = MachinePointerInfo.FixedStack(mDAG.mMF, spfi);
				SDLoc loc = n;
				// FIXME: optimize the case where the src/dest is a load or store?
				let store = mDAG.GetTruncStore(mDAG.EntryNode, loc, n[0], memTmp, mpi, memVT);
				let result = mDAG.GetExtLoad(LoadExtType.ExtLoad, loc, dstVT, store, memTmp, mpi, memVT);
				// We're about to replace all uses of the FP_ROUND/FP_EXTEND with the
				// extload we created.  This will cause general havok on the dag because
				// anything below the conversion could be folded into other existing nodes.
				// To avoid invalidating 'I', back it up to the convert node.
				mDAG.ReplaceAllUsesOfValueWith(SDValue(n, 0), result);
			//The sequence of events for lowering STRICT_FP versions of these nodes requires
			//dealing with the chain differently, as there is already a preexisting chain.
			case ISD.STRICT_FP_ROUND, ISD.STRICT_FP_EXTEND:
				let srcVT = n[1].SimpleType;
				let dstVT = n.GetSimpleType(0);
				// If any of the sources are vectors, no fp stack involved.
				if (srcVT.IsVector || dstVT.IsVector)
					continue;
				// If the source and destination are SSE registers, then this is a legal
				// conversion that should not be lowered.
				let x86Lowering = (X86TargetLowering)mTLI;
				let srcIsSSE = x86Lowering.IsScalarFPTypeInSSEReg(srcVT);
				let dstIsSSE = x86Lowering.IsScalarFPTypeInSSEReg(dstVT);
				if (srcIsSSE && dstIsSSE)
					continue;
				if (!srcIsSSE && !dstIsSSE)
				{
					// If this is an FPStack extension, it is a noop.
					if (n.mOpcode == ISD.STRICT_FP_EXTEND)
						continue;
					// If this is a value-preserving FPStack truncation, it is a noop.
					if (n.GetConstantOperand(2) != 0)
						continue;
				}
				// Here we could have an FP stack truncation or an FPStack <-> SSE convert.
				// FPStack has extload and truncstore.  SSE can fold direct loads into other
				// operations.  Based on this, decide what we want to do.
				let memVT = (n.mOpcode == ISD.STRICT_FP_ROUND) ? dstVT : srcVT;
				var memTmp = mDAG.CreateStackTemporary(memVT);
				let spfi = ((FrameIndexSDNode)memTmp.mNode).mIndex;
				let mpi = MachinePointerInfo.FixedStack(mDAG.mMF, spfi);
				SDLoc loc = n;
				// FIXME: optimize the case where the src/dest is a load or store?
				//Since the operation is StrictFP, use the preexisting chain.
				SDValue store = default;
				SDValue result = default;
				if (!srcIsSSE)
				{
					let vts = mDAG.GetVTList(MVT.Other);
					SDValue[?] ops = .(n[0], n[1], memTmp);
					store = mDAG.GetMemIntrinsicNode(X86ISD.FST, loc, vts, ops, memVT, mpi, 0, .Store);
					if (n.mFlags.Has(.NoFPExcept))
					{
						var flags = store.mNode.mFlags;
						flags = flags.With(.NoFPExcept, true);
						store.mNode.mFlags = flags;
					}
				}
				else
					store = mDAG.GetStore(n[0], loc, n[1], memTmp, mpi);
				if (!dstIsSSE)
				{
					let vts = mDAG.GetVTList(dstVT, MVT.Other);
					SDValue[?] ops = .(store, memTmp);
					result = mDAG.GetMemIntrinsicNode(X86ISD.FLD, loc, vts, ops, memVT, mpi, 0, .Load);
					if (n.mFlags.Has(.NoFPExcept))
					{
						var flags = result.mNode.mFlags;
						flags = flags.With(.NoFPExcept, true);
						result.mNode.mFlags = flags;
					}
				}
				else
					result = mDAG.GetLoad(dstVT, loc, store, memTmp, mpi);
				// We're about to replace all uses of the FP_ROUND/FP_EXTEND with the
				// extload we created.  This will cause general havok on the dag because
				// anything below the conversion could be folded into other existing nodes.
				// To avoid invalidating 'I', back it up to the convert node.
				mDAG.ReplaceAllUsesWith(n, result.mNode);
			default:
				continue;
			}
			// Now that we did that, the node is dead.  Increment the iterator to the
			// next node to process, then delete N.
			i = n.mNextNode;
			madeChange = true;
		}
		// Remove any dead nodes that may have been left behind.
		if (madeChange)
			mDAG.RemoveDeadNodes();
	}

	/// Look for a redundant movzx/movsx that can occur after an 8-bit divrem.
	bool TryOptimizeRem8Extend(SDNode n)
	{
		int32 opc = (int32)n.MachineOpcode;
		if ((opc != X86.MOVZX32rr8) && (opc != X86.MOVSX32rr8) && (opc != X86.MOVSX64rr8))
			return false;
		let n0 = n[0];
		// We need to be extracting the lower bit of an extend.
		if (!n0.IsMachineOpcode || (n0.MachineOpcode != TargetOpcode.EXTRACT_SUBREG) || (n0.GetConstantOperand(1) != X86.sub_8bit))
			return false;
		// We're looking for either a movsx or movzx to match the original opcode.
		int32 expectedOpc = (opc == X86.MOVZX32rr8) ? X86.MOVZX32rr8_NOREX : X86.MOVSX32rr8_NOREX;
		let n00 = n0[0];
		if (!n00.IsMachineOpcode || (n00.MachineOpcode != expectedOpc))
			return false;
		if (opc == X86.MOVSX64rr8)
		{
			// If we had a sign extend from 8 to 64 bits. We still need to go from 32
			// to 64.
			let extend = mDAG.GetMachineNode(X86.MOVSX64rr32, n, MVT.i64, n00);
			ReplaceUses(n, extend);
		}
		else
		{
			// Ok we can drop this extend and just use the original extend.
			ReplaceUses(n, n00.mNode);
		}
		return true;
	}

	protected override void PostprocessISelDAG()
	{
		// Skip peepholes at -O0.
		if (mTM.mOptLevel == CodeGenOptLevel.None)
			return;
		SDNode position = null;
		var madeChange = false;
		while (position != mDAG.FirstNode)
		{
			position = (position == null) ? mDAG.LastNode : position.mPrevNode;
			let n = position;
			// Skip dead nodes and any non-machine opcodes.
			if (n.UseEmpty || !n.IsMachineOpcode)
				continue;
			if (TryOptimizeRem8Extend(n))
			{
				madeChange = true;
				continue;
			}
			int32 opc = (int32)n.MachineOpcode;
			switch (opc)
			{
			// ANDrr/rm + TESTrr+ -> TESTrr/TESTmr
			case X86.TEST8rr, X86.TEST16rr, X86.TEST32rr, X86.TEST64rr, X86.CTEST8rr, X86.CTEST16rr, X86.CTEST32rr, X86.CTEST64rr:
				let op0 = n[0];
				if ((op0 != n[1]) || !op0.mNode.HasNUsesOfValue(2, op0.mResNo) || !op0.IsMachineOpcode)
					continue;
				let and = n[0];
				switch (and.MachineOpcode)
				{
				case X86.AND8rr, X86.AND8rr_ND, X86.AND16rr, X86.AND16rr_ND, X86.AND32rr, X86.AND32rr_ND, X86.AND64rr, X86.AND64rr_ND:
					if (and.mNode.HasAnyUseOfValue(1))
						continue;
					let ops = scope List<SDValue>(n.Operands);
					ops[0] = and[0];
					ops[1] = and[1];
					let test = mDAG.GetMachineNode(opc, n, mDAG.GetVTList(MVT.i32), ops);
					ReplaceUses(n, test);
					madeChange = true;
					continue;
				case X86.AND8rm, X86.AND8rm_ND, X86.AND16rm, X86.AND16rm_ND, X86.AND32rm, X86.AND32rm_ND, X86.AND64rm, X86.AND64rm_ND:
					if (and.mNode.HasAnyUseOfValue(1))
						continue;
					int32 newOpc = 0;
					let isCTESTCC = (opc == X86.CTEST8rr) || (opc == X86.CTEST16rr) || (opc == X86.CTEST32rr) || (opc == X86.CTEST64rr);
					switch (and.MachineOpcode)
					{
					case X86.AND8rm, X86.AND8rm_ND:
						newOpc = isCTESTCC ? X86.CTEST8mr : X86.TEST8mr;
					case X86.AND16rm, X86.AND16rm_ND:
						newOpc = isCTESTCC ? X86.CTEST16mr : X86.TEST16mr;
					case X86.AND32rm, X86.AND32rm_ND:
						newOpc = isCTESTCC ? X86.CTEST32mr : X86.TEST32mr;
					case X86.AND64rm, X86.AND64rm_ND:
						newOpc = isCTESTCC ? X86.CTEST64mr : X86.TEST64mr;
					}
					// Need to swap the memory and register operand.
					let ops = scope List<SDValue>();
					for (int i = 1; i <= 5; i++)
						ops.Add(and[i]);
					ops.Add(and[0]);
					// CC, Cflags.
					if (isCTESTCC)
					{
						ops.Add(n[2]);
						ops.Add(n[3]);
					}
					// Chain of memory load
					ops.Add(and[6]);
					// Glue
					if (isCTESTCC)
						ops.Add(n[4]);
					let test = mDAG.GetMachineNode(newOpc, n, mDAG.GetVTList(MVT.i32, MVT.Other), ops);
					mDAG.SetNodeMemRefs(test, ((MachineSDNode)and.mNode).mMemOperands);
					ReplaceUses(and.GetValue(2), SDValue(test, 1));
					ReplaceUses(SDValue(n, 0), SDValue(test, 0));
					madeChange = true;
					continue;
				default:
					continue;
				}
			// Look for a KAND+KORTEST and turn it into KTEST if only the zero flag is
			// used. We're doing this late so we can prefer to fold the AND into masked
			// comparisons. Doing that can be better for the live range of the mask
			// register.
			case X86.KORTESTBkk, X86.KORTESTWkk, X86.KORTESTDkk, X86.KORTESTQkk:
				let op0 = n[0];
				if ((op0 != n[1]) || !n.IsOnlyUserOf(op0.mNode) || !op0.IsMachineOpcode || !OnlyUsesZeroFlag(SDValue(n, 0)))
					continue;
				switch (op0.MachineOpcode)
				{
				case X86.KANDBkk:
					break;
				case X86.KANDWkk:
					break;
				case X86.KANDDkk:
					break;
				case X86.KANDQkk:
					break;
				default:
					continue;
				}
				int32 newOpc = 0;
				switch (opc)
				{
				case X86.KORTESTBkk:
					newOpc = X86.KTESTBkk;
				case X86.KORTESTWkk:
					newOpc = X86.KTESTWkk;
				case X86.KORTESTDkk:
					newOpc = X86.KTESTDkk;
				case X86.KORTESTQkk:
					newOpc = X86.KTESTQkk;
				}
				// KANDW is legal with AVX512F, but KTESTW requires AVX512DQ. The other
				// KAND instructions and KTEST use the same ISA feature.
				if ((newOpc == X86.KTESTWkk) && !mSubtarget.HasDQI)
					continue;
				let kTest = mDAG.GetMachineNode(newOpc, n, MVT.i32, op0[0], op0[1]);
				ReplaceUses(n, kTest);
				madeChange = true;
				continue;
			// Attempt to remove vectors moves that were inserted to zero upper bits.
			case TargetOpcode.SUBREG_TO_REG:
				int subRegIdx = (int)n.GetConstantOperand(2);
				if ((subRegIdx != X86.sub_xmm) && (subRegIdx != X86.sub_ymm))
					continue;
				let move = n[1];
				if (!move.IsMachineOpcode)
					continue;
				// Make sure its one of the move opcodes we recognize.
				switch (move.MachineOpcode)
				{
				case X86.VMOVAPDrr:
					break;
				case X86.VMOVUPDrr:
					break;
				case X86.VMOVAPSrr:
					break;
				case X86.VMOVUPSrr:
					break;
				case X86.VMOVDQArr:
					break;
				case X86.VMOVDQUrr:
					break;
				case X86.VMOVAPDYrr:
					break;
				case X86.VMOVUPDYrr:
					break;
				case X86.VMOVAPSYrr:
					break;
				case X86.VMOVUPSYrr:
					break;
				case X86.VMOVDQAYrr:
					break;
				case X86.VMOVDQUYrr:
					break;
				case X86.VMOVAPDZ128rr:
					break;
				case X86.VMOVUPDZ128rr:
					break;
				case X86.VMOVAPSZ128rr:
					break;
				case X86.VMOVUPSZ128rr:
					break;
				case X86.VMOVDQA32Z128rr:
					break;
				case X86.VMOVDQU32Z128rr:
					break;
				case X86.VMOVDQA64Z128rr:
					break;
				case X86.VMOVDQU64Z128rr:
					break;
				case X86.VMOVAPDZ256rr:
					break;
				case X86.VMOVUPDZ256rr:
					break;
				case X86.VMOVAPSZ256rr:
					break;
				case X86.VMOVUPSZ256rr:
					break;
				case X86.VMOVDQA32Z256rr:
					break;
				case X86.VMOVDQU32Z256rr:
					break;
				case X86.VMOVDQA64Z256rr:
					break;
				case X86.VMOVDQU64Z256rr:
					break;
				default:
					continue;
				}
				let inValue = move[0];
				if (!inValue.IsMachineOpcode || (inValue.MachineOpcode <= TargetOpcode.GENERIC_OP_END))
					continue;
				// Make sure the instruction has a VEX, XOP, or EVEX prefix. This covers
				// the SHA instructions which use a legacy encoding.
				let tsFlags = mTII.Get(inValue.MachineOpcode).mTSFlags;
				if (((tsFlags & X86II.EncodingMask) != X86II.VEX) && ((tsFlags & X86II.EncodingMask) != X86II.EVEX) && ((tsFlags & X86II.EncodingMask) != X86II.XOP))
					continue;
				// Producing instruction is another vector instruction. We can drop the
				// move.
				mDAG.UpdateNodeOperands(n, n[0], inValue, n[2]);
				madeChange = true;
			default:
				continue;
			}
		}
		if (madeChange)
			mDAG.RemoveDeadNodes();
	}

	/// Emit any code that needs to be executed only in the main function.
	void EmitSpecialCodeForMain()
	{
		if (!mSubtarget.IsTargetCygMing)
			return;
		let call = scope CallLoweringInfo(mDAG);
		call.mChain = mDAG.Root;
		call.SetCallee(CallingConv.cC, mDAG.mContext.VoidType, mDAG.GetExternalSymbol("__main", mTLI.GetPointerTy(mDAG.mDataLayout)));
		mDAG.SetRoot(mTLI.LowerCallTo(call).chain);
	}

	protected override void EmitFunctionEntryCode()
	{
		// If this is main, emit special code for main.
		let f = mMF.mSource;
		if ((f.mLinkage == .External) && (f.Name == "main"))
			EmitSpecialCodeForMain();
	}

	static bool IsDispSafeForFrameIndexOrRegBase(int64 val) => MathExtras.IsIntN(31, val);

	bool FoldOffsetIntoAddress(uint64 offset, ref X86ISelAddressMode am)
	{
		// We may have already matched a displacement and the caller just added the
		// symbolic displacement. So we still need to do the checks even if Offset
		// is zero.
		int64 val = (int64)am.mDisp + (int64)offset;
		// Cannot combine ExternalSymbol displacements with integer offsets.
		if ((val != 0) && ((am.mES.Ptr != null) || (am.mMCSym != null)))
			return true;
		let m = mTM.mCodeModel;
		if (mSubtarget.Is64Bit)
		{
			if ((val != 0) && !X86ISelHelpers.IsOffsetSuitableForCodeModel(val, m, am.HasSymbolicDisplacement))
				return true;
			// In addition to the checks required for a register base, check that
			// we do not try to use an unsafe Disp with a frame index.
			if ((am.mBaseType == .FrameIndexBase) && !IsDispSafeForFrameIndexOrRegBase(val))
				return true;
			// In ILP32 (x32) mode, pointers are 32 bits and need to be zero-extended to
			// 64 bits. Instructions with 32-bit register addresses perform this zero
			// extension for us and we can safely ignore the high bits of Offset.
			// Instructions with only a 32-bit immediate address do not, though: they
			// sign extend instead. This means only address the low 2GB of address space
			// is directly addressable, we need indirect addressing for the high 2GB of
			// address space.
			// TODO: Some of the earlier checks may be relaxed for ILP32 mode as the
			// implicit zero extension of instructions would cover up any problem.
			// However, we have asserts elsewhere that get triggered if we do, so keep
			// the checks for now.
			// TODO: We would actually be able to accept these, as well as the same
			// addresses in LP64 mode, by adding the EIZ pseudo-register as an operand
			// to get an address size override to be emitted. However, this
			// pseudo-register is not part of any register class and therefore causes
			// MIR verification to fail.
			if (mSubtarget.IsTarget64BitILP32 && !IsDispSafeForFrameIndexOrRegBase((uint32)val) && !am.HasBaseOrIndexReg)
				return true;
		}
		else if (am.HasBaseOrIndexReg && !IsDispSafeForFrameIndexOrRegBase(val))
			return true;
		am.mDisp = (int32)val;
		return false;
	}

	bool MatchLoadInAddress(LoadSDNode n, ref X86ISelAddressMode am, bool allowSegmentRegForX32 = false)
	{
		let address = n[1];
		// load gs:0 -> GS segment register.
		// load fs:0 -> FS segment register.
		// This optimization is generally valid because the GNU TLS model defines that
		// gs:0 (or fs:0 on X86-64) contains its own address. However, for X86-64 mode
		// with 32-bit registers, as we get in ILP32 mode, those registers are first
		// zero-extended to 64 bits and then added it to the base address, which gives
		// unwanted results when the register holds a negative value.
		// For more information see http://people.redhat.com/drepper/tls.pdf
		if (SDPattern.IsNullConstant(address) && (am.mSegment.mNode == null) && !mIndirectTlsSegRefs &&
			(mSubtarget.IsTargetGlibc || mSubtarget.IsTargetMusl || mSubtarget.IsTargetAndroid || mSubtarget.IsTargetFuchsia))
		{
			if (mSubtarget.IsTarget64BitILP32 && !allowSegmentRegForX32)
				return true;
			switch (n.PointerInfo.mAddressSpace)
			{
			case X86AS.GS:
				am.mSegment = mDAG.GetRegister(Register(X86.GS), MVT.i16);
				return false;
			case X86AS.FS:
				am.mSegment = mDAG.GetRegister(Register(X86.FS), MVT.i16);
				return false;
			// Address space X86AS::SS is not handled here, because it is not used to
			// address TLS areas.
			}
		}
		return true;
	}

	/// Try to match X86ISD::Wrapper and X86ISD::WrapperRIP nodes into an addressing
	/// mode. These wrap things that will resolve down into a symbol reference.
	/// If no match is possible, this returns true, otherwise it returns false.
	bool MatchWrapper(SDValue n, ref X86ISelAddressMode am)
	{
		// If the addressing mode already has a symbol as the displacement, we can
		// never match another symbol.
		if (am.HasSymbolicDisplacement)
			return true;
		var isRIPRelTLS = false;
		let isRIPRel = n.Opcode == X86ISD.WrapperRIP;
		if (isRIPRel)
		{
			let val = n[0];
			if (val.Opcode == ISD.TargetGlobalTLSAddress)
				isRIPRelTLS = true;
		}
		// We can't use an addressing mode in the 64-bit large code model.
		// Global TLS addressing is an exception. In the medium code model,
		// we use can use a mode when RIP wrappers are present.
		// That signifies access to globals that are known to be "near",
		// such as the GOT itself.
		let m = mTM.mCodeModel;
		if (mSubtarget.Is64Bit && (m == CodeModel.Large) && !isRIPRelTLS)
			return true;
		// Base and index reg must be 0 in order to use %rip as base.
		if (isRIPRel && am.HasBaseOrIndexReg)
			return true;
		// Make a local copy in case we can't do this fold.
		let backup = am;
		int64 offset = 0;
		var n0 = n[0];
		if (let g = n0.mNode as GlobalAddressSDNode)
		{
			am.mGV = g.mGlobal;
			am.mSymbolFlags = (uint16)g.mTargetFlags;
			offset = g.mOffset;
		}
		else if (let cp = n0.mNode as ConstantPoolSDNode)
		{
			am.mCP = cp.mValue;
			am.mAlignment = cp.mAlign;
			am.mSymbolFlags = (uint16)cp.mTargetFlags;
			offset = cp.mOffset;
		}
		else if (let s = n0.mNode as ExternalSymbolSDNode)
		{
			am.mES = s.mSymbol;
			am.mSymbolFlags = (uint16)s.mTargetFlags;
		}
		else if (let s = n0.mNode as MCSymbolSDNode)
			am.mMCSym = s.mSymbol;
		else if (let j = n0.mNode as JumpTableSDNode)
		{
			am.mJT = j.mIndex;
			am.mSymbolFlags = (uint16)j.mTargetFlags;
		}
		else if (let ba = n0.mNode as BlockAddressSDNode)
		{
			am.mBlockAddr = ba.mAddress;
			am.mSymbolFlags = (uint16)ba.mTargetFlags;
			offset = ba.mOffset;
		}
		else
			Runtime.FatalError("Unhandled symbol reference node.");
		// Can't use an addressing mode with large globals.
		if (mSubtarget.Is64Bit && !isRIPRel && (am.mGV != null) && mTM.IsLargeGlobalValue(am.mGV))
		{
			am = backup;
			return true;
		}
		if (FoldOffsetIntoAddress((uint64)offset, ref am))
		{
			am = backup;
			return true;
		}
		if (isRIPRel)
			am.SetBaseReg(mDAG.GetRegister(Register(X86.RIP), MVT.i64));
		// Commit the changes now that we know this fold is safe.
		return false;
	}

	/// Add the specified node to the specified addressing mode, returning true if
	/// it cannot be done. This just pattern matches for the addressing mode.
	bool MatchAddress(SDValue n, ref X86ISelAddressMode am)
	{
		if (MatchAddressRecursively(n, ref am, 0))
			return true;
		// Post-processing: Make a second attempt to fold a load, if we now know
		// that there will not be any other register. This is only performed for
		// 64-bit ILP32 mode since 32-bit mode and 64-bit LP64 mode will have folded
		// any foldable load the first time.
		if (mSubtarget.IsTarget64BitILP32 && (am.mBaseType == .RegBase) && (am.mBaseReg.mNode != null) && (am.mIndexReg.mNode == null))
		{
			var saveBaseReg = am.mBaseReg;
			if (let loadN = saveBaseReg.mNode as LoadSDNode)
			{
				am.mBaseReg = SDValue();
				if (MatchLoadInAddress(loadN, ref am, true))
					am.mBaseReg = saveBaseReg;
			}
		}
		// Post-processing: Convert lea(,%reg,2) to lea(%reg,%reg), which has
		// a smaller encoding and avoids a scaled-index.
		if ((am.mScale == 2) && (am.mBaseType == .RegBase) && (am.mBaseReg.mNode == null))
		{
			am.mBaseReg = am.mIndexReg;
			am.mScale = 1;
		}
		// Post-processing: Convert foo to foo(%rip), even in non-PIC mode,
		// because it has a smaller encoding.
		if ((mTM.mCodeModel != CodeModel.Large) && ((am.mGV == null) || !mTM.IsLargeGlobalValue(am.mGV)) && mSubtarget.Is64Bit && (am.mScale == 1) &&
			(am.mBaseType == .RegBase) && (am.mBaseReg.mNode == null) && (am.mIndexReg.mNode == null) &&
			(am.mSymbolFlags == X86II.MO_NO_FLAG) && am.HasSymbolicDisplacement)
		{
			// However, when GV is a local function symbol and in the same section as
			// the current instruction, and AM.Disp is negative and near INT32_MIN,
			// referencing GV+Disp generates a relocation referencing the section symbol
			// with an even smaller offset, which might underflow. We should bail out if
			// the negative offset is too close to INT32_MIN. Actually, we are more
			// conservative here, using a smaller magic number also used by
			// isOffsetSuitableForCodeModel.
			if ((am.mGV is IRFunction) && (am.mDisp < ((-16 * 1024) * 1024)))
				return true;
			am.mBaseReg = mDAG.GetRegister(Register(X86.RIP), MVT.i64);
		}
		return false;
	}

	bool MatchAdd(ref SDValue n, ref X86ISelAddressMode am, int depth)
	{
		// Add an artificial use to this node so that we can keep track of
		// it if it gets CSE'd with a different node.
		let handle = scope HandleSDNode(n);
		let backup = am;
		if (!MatchAddressRecursively(n[0], ref am, depth + 1) && !MatchAddressRecursively(handle.Value[1], ref am, depth + 1))
			return false;
		am = backup;
		// Try again after commutating the operands.
		if (!MatchAddressRecursively(handle.Value[1], ref am, depth + 1) && !MatchAddressRecursively(handle.Value[0], ref am, depth + 1))
			return false;
		am = backup;
		// If we couldn't fold both operands into the address at the same time,
		// see if we can just put each operand into a register and fold at least
		// the add.
		if ((am.mBaseType == .RegBase) && (am.mBaseReg.mNode == null) && (am.mIndexReg.mNode == null))
		{
			n = handle.Value;
			am.mBaseReg = n[0];
			am.mIndexReg = n[1];
			am.mScale = 1;
			return false;
		}
		n = handle.Value;
		return true;
	}

	/// Insert a node into the DAG at least before the Pos node's position. This
	/// will reposition the node as needed, and will assign it a node ID that is <=
	/// the Pos node's ID. Note that this does *not* preserve the uniqueness of node
	/// IDs! The selection DAG must no longer depend on their uniqueness when this
	/// is used.
	static void InsertDAGNode(SelectionDAG dag, SDValue pos, SDValue n)
	{
		if ((n.mNode.mNodeID == -1) || (GetUninvalidatedNodeId(n.mNode) > GetUninvalidatedNodeId(pos.mNode)))
		{
			dag.RepositionNode(pos.mNode, n.mNode);
			// Mark Node as invalid for pruning as after this it may be a successor to a
			// selected node but otherwise be in the same position of Pos.
			// Conservatively mark it with the same -abs(Id) to assure node id
			// invariant is preserved.
			n.mNode.mNodeID = pos.mNode.mNodeID;
			InvalidateNodeId(n.mNode);
		}
	}

	/// Transform "(X >> (8-C1)) & (0xff << C1)" to "((X >> 8) & 0xff) << C1" if
	/// safe. This allows us to convert the shift and and into an h-register
	/// extract and a scaled index. Returns false if the simplification is
	/// performed.
	static bool FoldMaskAndShiftToExtract(SelectionDAG dag, SDValue n, uint64 mask, SDValue shift, SDValue x, ref X86ISelAddressMode am)
	{
		if ((shift.Opcode != ISD.SRL) || !(shift[1].mNode is ConstantSDNode) || !shift.HasOneUse)
			return true;
		int scaleLog = (int)(8 - shift.GetConstantOperand(1));
		if ((scaleLog <= 0) || (scaleLog >= 4) || (mask != (uint64)(0xff << scaleLog)))
			return true;
		let xvt = x.SimpleType;
		let type = n.SimpleType;
		SDLoc loc = n;
		let eight = dag.GetConstant(8, loc, MVT.i8);
		let newMask = dag.GetConstant(0xff, loc, xvt);
		let srl = dag.GetNode(ISD.SRL, loc, xvt, x, eight);
		let and = dag.GetNode(ISD.AND, loc, xvt, srl, newMask);
		let ext = dag.GetZExtOrTrunc(and, loc, type);
		let shlCount = dag.GetConstant((uint64)scaleLog, loc, MVT.i8);
		let shl = dag.GetNode(ISD.SHL, loc, type, ext, shlCount);
		// Insert the new nodes into the topological ordering. We must do this in
		// a valid topological ordering as nothing is going to go back and re-sort
		// these nodes. We continually insert before 'N' in sequence as this is
		// essentially a pre-flattened and pre-sorted sequence of nodes. There is no
		// hierarchy left to express.
		InsertDAGNode(dag, n, eight);
		InsertDAGNode(dag, n, newMask);
		InsertDAGNode(dag, n, srl);
		InsertDAGNode(dag, n, and);
		InsertDAGNode(dag, n, ext);
		InsertDAGNode(dag, n, shlCount);
		InsertDAGNode(dag, n, shl);
		dag.ReplaceAllUsesWith(n, shl);
		dag.RemoveDeadNode(n.mNode);
		am.mIndexReg = ext;
		am.mScale = 1 << scaleLog;
		return false;
	}

	/// Transforms "(X << C1) & C2" to "(X & (C2>>C1)) << C1" if safe and if this
	/// allows us to fold the shift into this addressing mode. Returns false if the
	/// transform succeeded.
	static bool FoldMaskedShiftToScaledMask(SelectionDAG dag, SDValue n, ref X86ISelAddressMode am)
	{
		var shift = n[0];
		// Use a signed mask so that shifting right will insert sign bits. These
		// bits will be removed when we shift the result left so it doesn't matter
		// what we use. This might allow a smaller immediate encoding.
		let mask = ((ConstantSDNode)n.mNode[1].mNode).SExtValue;
		// If we have an any_extend feeding the AND, look through it to see if there
		// is a shift behind it. But only if the AND doesn't use the extended bits.
		// FIXME: Generalize this to other ANY_EXTEND than i32 to i64?
		var foundAnyExtend = false;
		if ((shift.Opcode == ISD.ANY_EXTEND) && shift.HasOneUse && (shift[0].SimpleType == MVT.i32) && MathExtras.IsUIntN(32, ((uint64)mask)))
		{
			foundAnyExtend = true;
			shift = shift[0];
		}
		if ((shift.Opcode != ISD.SHL) || !(shift[1].mNode is ConstantSDNode))
			return true;
		var x = shift[0];
		// Not likely to be profitable if either the AND or SHIFT node has more
		// than one use (unless all uses are for address computation). Besides,
		// isel mechanism requires their node ids to be reused.
		if (!n.HasOneUse || !shift.HasOneUse)
			return true;
		// Verify that the shift amount is something we can fold.
		int shiftAmt = (int)shift.GetConstantOperand(1);
		if ((shiftAmt != 1) && (shiftAmt != 2) && (shiftAmt != 3))
			return true;
		let type = n.SimpleType;
		SDLoc loc = n;
		if (foundAnyExtend)
		{
			let newX = dag.GetNode(ISD.ANY_EXTEND, loc, type, x);
			InsertDAGNode(dag, n, newX);
			x = newX;
		}
		let newMask = dag.GetSignedConstant(mask >> shiftAmt, loc, type);
		let newAnd = dag.GetNode(ISD.AND, loc, type, x, newMask);
		let newShift = dag.GetNode(ISD.SHL, loc, type, newAnd, shift[1]);
		// Insert the new nodes into the topological ordering. We must do this in
		// a valid topological ordering as nothing is going to go back and re-sort
		// these nodes. We continually insert before 'N' in sequence as this is
		// essentially a pre-flattened and pre-sorted sequence of nodes. There is no
		// hierarchy left to express.
		InsertDAGNode(dag, n, newMask);
		InsertDAGNode(dag, n, newAnd);
		InsertDAGNode(dag, n, newShift);
		dag.ReplaceAllUsesWith(n, newShift);
		dag.RemoveDeadNode(n.mNode);
		am.mScale = 1 << shiftAmt;
		am.mIndexReg = newAnd;
		return false;
	}

	/// Implement some heroics to detect shifts of masked values where the mask can
	/// be replaced by extending the shift and undoing that in the addressing mode
	/// scale. Patterns such as (shl (srl x, c1), c2) are canonicalized into (and
	/// (srl x, SHIFT), MASK) by DAGCombines that don't know the shl can be done in
	/// the addressing mode. This results in code such as:
	///   int f(short *y, int *lookup_table) {
	///     ...
	///     return *y + lookup_table[*y >> 11];
	///   }
	/// Turning into:
	///   movzwl (%rdi), %eax
	///   movl %eax, %ecx
	///   shrl $11, %ecx
	///   addl (%rsi,%rcx,4), %eax
	/// Instead of:
	///   movzwl (%rdi), %eax
	///   movl %eax, %ecx
	///   shrl $9, %ecx
	///   andl $124, %rcx
	///   addl (%rsi,%rcx), %eax
	/// Note that this function assumes the mask is provided as a mask *after* the
	/// value is shifted. The input chain may or may not match that, but computing
	/// such a mask is trivial.
	static bool FoldMaskAndShiftToScale(SelectionDAG dag, SDValue n, uint64 mask, SDValue shift, SDValue x, ref X86ISelAddressMode am)
	{
		var x;
		if ((shift.Opcode != ISD.SRL) || !shift.HasOneUse || !(shift[1].mNode is ConstantSDNode))
			return true;
		// We need to ensure that mask is a continuous run of bits.
		int maskIdx = 0;
		int maskLen = 0;
		if (!MathExtras.IsShiftedMask(mask, ref maskIdx, ref maskLen))
			return true;
		int maskLZ = 64 - (maskIdx + maskLen);
		int shiftAmt = (int)shift.GetConstantOperand(1);
		// The amount of shift we're trying to fit into the addressing mode is taken
		// from the shifted mask index (number of trailing zeros of the mask).
		let amShiftAmt = maskIdx;
		// There is nothing we can do here unless the mask is removing some bits.
		// Also, the addressing mode can only represent shifts of 1, 2, or 3 bits.
		if ((amShiftAmt == 0) || (amShiftAmt > 3))
			return true;
		// Scale the leading zero count down based on the actual size of the value.
		// Also scale it down based on the size of the shift.
		int scaleDown = (64 - x.SimpleType.Bits) + shiftAmt;
		if (maskLZ < scaleDown)
			return true;
		maskLZ -= scaleDown;
		// The final check is to ensure that any masked out high bits of X are
		// already known to be zero. Otherwise, the mask has a semantic impact
		// other than masking out a couple of low bits. Unfortunately, because of
		// the mask, zero extensions will be removed from operands in some cases.
		// This code works extra hard to look through extensions because we can
		// replace them with zero extensions cheaply if necessary.
		var replacingAnyExtend = false;
		if (x.Opcode == ISD.ANY_EXTEND)
		{
			int extendBits = x.SimpleType.Bits - x[0].SimpleType.Bits;
			// Assume that we'll replace the any-extend with a zero-extend, and
			// narrow the search to the extended value.
			x = x[0];
			maskLZ = (extendBits > maskLZ) ? 0 : (maskLZ - extendBits);
			replacingAnyExtend = true;
		}
		let maskedHighBits = APInt.HighBitsSet(x.SimpleType.Bits, maskLZ);
		if (!dag.MaskedValueIsZero(x, maskedHighBits))
			return true;
		// We've identified a pattern that can be transformed into a single shift
		// and an addressing mode. Make it so.
		let type = n.SimpleType;
		if (replacingAnyExtend)
		{
			// We looked through an ANY_EXTEND node, insert a ZERO_EXTEND.
			let newX = dag.GetNode(ISD.ZERO_EXTEND, x, type, x);
			InsertDAGNode(dag, n, newX);
			x = newX;
		}
		let xvt = x.SimpleType;
		SDLoc loc = n;
		let newSRLAmt = dag.GetConstant((uint64)(shiftAmt + amShiftAmt), loc, MVT.i8);
		let newSRL = dag.GetNode(ISD.SRL, loc, xvt, x, newSRLAmt);
		let newExt = dag.GetZExtOrTrunc(newSRL, loc, type);
		let newSHLAmt = dag.GetConstant((uint64)amShiftAmt, loc, MVT.i8);
		let newSHL = dag.GetNode(ISD.SHL, loc, type, newExt, newSHLAmt);
		// Insert the new nodes into the topological ordering. We must do this in
		// a valid topological ordering as nothing is going to go back and re-sort
		// these nodes. We continually insert before 'N' in sequence as this is
		// essentially a pre-flattened and pre-sorted sequence of nodes. There is no
		// hierarchy left to express.
		InsertDAGNode(dag, n, newSRLAmt);
		InsertDAGNode(dag, n, newSRL);
		InsertDAGNode(dag, n, newExt);
		InsertDAGNode(dag, n, newSHLAmt);
		InsertDAGNode(dag, n, newSHL);
		dag.ReplaceAllUsesWith(n, newSHL);
		dag.RemoveDeadNode(n.mNode);
		am.mScale = 1 << amShiftAmt;
		am.mIndexReg = newExt;
		return false;
	}

	/// Transform "(X >> SHIFT) & (MASK << C1)" to
	/// "((X >> (SHIFT + C1)) & (MASK)) << C1". Everything before the SHL will be
	/// matched to a BEXTR later. Returns false if the simplification is performed.
	static bool FoldMaskedShiftToBEXTR(SelectionDAG dag, SDValue n, uint64 mask, SDValue shift, SDValue x, ref X86ISelAddressMode am, X86Subtarget subtarget)
	{
		if ((shift.Opcode != ISD.SRL) || !(shift[1].mNode is ConstantSDNode) || !shift.HasOneUse || !n.HasOneUse)
			return true;
		// Only do this if BEXTR will be matched by matchBEXTRFromAndImm.
		if (!subtarget.HasTBM && !(subtarget.HasBMI && subtarget.HasFastBEXTR))
			return true;
		// We need to ensure that mask is a continuous run of bits.
		int maskIdx = 0;
		int maskLen = 0;
		if (!MathExtras.IsShiftedMask(mask, ref maskIdx, ref maskLen))
			return true;
		int shiftAmt = (int)shift.GetConstantOperand(1);
		// The amount of shift we're trying to fit into the addressing mode is taken
		// from the shifted mask index (number of trailing zeros of the mask).
		let amShiftAmt = maskIdx;
		// There is nothing we can do here unless the mask is removing some bits.
		// Also, the addressing mode can only represent shifts of 1, 2, or 3 bits.
		if ((amShiftAmt == 0) || (amShiftAmt > 3))
			return true;
		let xvt = x.SimpleType;
		let type = n.SimpleType;
		SDLoc loc = n;
		let newSRLAmt = dag.GetConstant((uint64)(shiftAmt + amShiftAmt), loc, MVT.i8);
		let newSRL = dag.GetNode(ISD.SRL, loc, xvt, x, newSRLAmt);
		let newMask = dag.GetConstant(mask >> amShiftAmt, loc, xvt);
		let newAnd = dag.GetNode(ISD.AND, loc, xvt, newSRL, newMask);
		let newExt = dag.GetZExtOrTrunc(newAnd, loc, type);
		let newSHLAmt = dag.GetConstant((uint64)amShiftAmt, loc, MVT.i8);
		let newSHL = dag.GetNode(ISD.SHL, loc, type, newExt, newSHLAmt);
		// Insert the new nodes into the topological ordering. We must do this in
		// a valid topological ordering as nothing is going to go back and re-sort
		// these nodes. We continually insert before 'N' in sequence as this is
		// essentially a pre-flattened and pre-sorted sequence of nodes. There is no
		// hierarchy left to express.
		InsertDAGNode(dag, n, newSRLAmt);
		InsertDAGNode(dag, n, newSRL);
		InsertDAGNode(dag, n, newMask);
		InsertDAGNode(dag, n, newAnd);
		InsertDAGNode(dag, n, newExt);
		InsertDAGNode(dag, n, newSHLAmt);
		InsertDAGNode(dag, n, newSHL);
		dag.ReplaceAllUsesWith(n, newSHL);
		dag.RemoveDeadNode(n.mNode);
		am.mScale = 1 << amShiftAmt;
		am.mIndexReg = newExt;
		return false;
	}

	/// Attempt to peek further into a scaled index register, collecting additional
	/// extensions / offsets / etc. Returns /p N if we can't peek any further.
	SDValue MatchIndexRecursively(SDValue n, ref X86ISelAddressMode am, int depth)
	{
		// Limit recursion.
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return n;
		let type = n.Type;
		int32 opc = n.Opcode;
		// index: add(x,c) -> index: x, disp + c
		if (mDAG.IsBaseWithConstantOffset(n))
		{
			let addVal = (ConstantSDNode)n[1].mNode;
			uint64 offset = ((uint64)addVal.SExtValue) * (uint64)am.mScale;
			if (!FoldOffsetIntoAddress(offset, ref am))
				return MatchIndexRecursively(n[0], ref am, depth + 1);
		}
		// index: add(x,x) -> index: x, scale * 2
		if ((opc == ISD.ADD) && (n[0] == n[1]))
		{
			if (am.mScale <= 4)
			{
				am.mScale *= 2;
				return MatchIndexRecursively(n[0], ref am, depth + 1);
			}
		}
		// index: shl(x,i) -> index: x, scale * (1 << i)
		if (opc == X86ISD.VSHLI)
		{
			let shiftAmt = n.GetConstantOperand(1);
			uint64 scaleAmt = ((uint64)1) << shiftAmt;
			if (((uint64)am.mScale * scaleAmt) <= 8)
			{
				am.mScale *= (int)scaleAmt;
				return MatchIndexRecursively(n[0], ref am, depth + 1);
			}
		}
		// index: sext(add_nsw(x,c)) -> index: sext(x), disp + sext(c)
		// TODO: call matchIndexRecursively(AddSrc) if we won't corrupt sext?
		if ((opc == ISD.SIGN_EXTEND) && !type.IsVector && n.HasOneUse)
		{
			let src = n[0];
			if ((src.Opcode == ISD.ADD) && src.mNode.mFlags.Has(.NoSignedWrap) && src.HasOneUse)
			{
				if (mDAG.IsBaseWithConstantOffset(src))
				{
					let addSrc = src[0];
					let addVal = (ConstantSDNode)src[1].mNode;
					let offset = addVal.SExtValue;
					if (!FoldOffsetIntoAddress(((uint64)offset) * (uint64)am.mScale, ref am))
					{
						SDLoc loc = n;
						let extSrc = mDAG.GetNode(opc, loc, type, addSrc);
						let extVal = mDAG.GetSignedConstant(offset, loc, type);
						let extAdd = mDAG.GetNode(ISD.ADD, loc, type, extSrc, extVal);
						InsertDAGNode(mDAG, n, extSrc);
						InsertDAGNode(mDAG, n, extVal);
						InsertDAGNode(mDAG, n, extAdd);
						mDAG.ReplaceAllUsesWith(n, extAdd);
						mDAG.RemoveDeadNode(n.mNode);
						return extSrc;
					}
				}
			}
		}
		// index: zext(add_nuw(x,c)) -> index: zext(x), disp + zext(c)
		// index: zext(addlike(x,c)) -> index: zext(x), disp + zext(c)
		// TODO: call matchIndexRecursively(AddSrc) if we won't corrupt sext?
		if ((opc == ISD.ZERO_EXTEND) && !type.IsVector && n.HasOneUse)
		{
			let src = n[0];
			int32 srcOpc = src.Opcode;
			if ((((srcOpc == ISD.ADD) && src.mNode.mFlags.Has(.NoUnsignedWrap)) || mDAG.IsADDLike(src, true)) && src.HasOneUse)
			{
				if (mDAG.IsBaseWithConstantOffset(src))
				{
					var addSrc = src[0];
					let offset = src.GetConstantOperand(1);
					if (!FoldOffsetIntoAddress(offset * (uint64)am.mScale, ref am))
					{
						SDLoc loc = n;
						SDValue res = default;
						// If we're also scaling, see if we can use that as well.
						if ((addSrc.Opcode == ISD.SHL) && (addSrc[1].mNode is ConstantSDNode))
						{
							let shVal = addSrc[0];
							let shAmt = addSrc.GetConstantOperand(1);
							let hiBits = APInt.HighBitsSet(addSrc.ScalarBits, (int)shAmt);
							uint64 scaleAmt = ((uint64)1) << shAmt;
							if ((((uint64)am.mScale * scaleAmt) <= 8) && (addSrc.mNode.mFlags.Has(.NoUnsignedWrap) || mDAG.MaskedValueIsZero(shVal, hiBits)))
							{
								am.mScale *= (int)scaleAmt;
								let extShVal = mDAG.GetNode(opc, loc, type, shVal);
								let extShift = mDAG.GetNode(ISD.SHL, loc, type, extShVal, addSrc[1]);
								InsertDAGNode(mDAG, n, extShVal);
								InsertDAGNode(mDAG, n, extShift);
								addSrc = extShift;
								res = extShVal;
							}
						}
						let extSrc = mDAG.GetNode(opc, loc, type, addSrc);
						let extVal = mDAG.GetConstant(offset, loc, type);
						let extAdd = mDAG.GetNode(srcOpc, loc, type, extSrc, extVal);
						InsertDAGNode(mDAG, n, extSrc);
						InsertDAGNode(mDAG, n, extVal);
						InsertDAGNode(mDAG, n, extAdd);
						mDAG.ReplaceAllUsesWith(n, extAdd);
						mDAG.RemoveDeadNode(n.mNode);
						return res.IsValid ? res : extSrc;
					}
				}
			}
		}
		// TODO: Handle extensions, shifted masks etc.
		return n;
	}

	bool MatchAddressRecursively(SDValue n, ref X86ISelAddressMode am, int depth)
	{
		var n;
		// Limit recursion.
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return MatchAddressBase(n, ref am);
		// If this is already a %rip relative address, we can only merge immediates
		// into it.  Instead of handling this in every case, we handle it here.
		// RIP relative addressing: %rip + 32-bit displacement!
		if (am.IsRIPRelative)
		{
			// FIXME: JumpTable and ExternalSymbol address currently don't like
			// displacements.  It isn't very important, but this should be fixed for
			// consistency.
			if (!((am.mES.Ptr != null) || (am.mMCSym != null)) && (am.mJT != -1))
				return true;
			if (let cst = n.mNode as ConstantSDNode)
			{
				if (!FoldOffsetIntoAddress((uint64)cst.SExtValue, ref am))
					return false;
			}
			return true;
		}
		switch (n.Opcode)
		{
		case ISD.LOCAL_RECOVER:
			if (!am.HasSymbolicDisplacement && (am.mDisp == 0))
			{
				if (let esNode = n[0].mNode as MCSymbolSDNode)
				{
					// Use the symbol and don't prefix it.
					am.mMCSym = esNode.mSymbol;
					return false;
				}
			}
		case ISD.Constant:
			uint64 val = (uint64)((ConstantSDNode)n.mNode).SExtValue;
			if (!FoldOffsetIntoAddress(val, ref am))
				return false;
		case X86ISD.Wrapper, X86ISD.WrapperRIP:
			if (!MatchWrapper(n, ref am))
				return false;
		case ISD.LOAD:
			if (!MatchLoadInAddress((LoadSDNode)n.mNode, ref am))
				return false;
		case ISD.FrameIndex:
			if ((am.mBaseType == .RegBase) && (am.mBaseReg.mNode == null) && (!mSubtarget.Is64Bit || IsDispSafeForFrameIndexOrRegBase(am.mDisp)))
			{
				am.mBaseType = .FrameIndexBase;
				am.mBaseFrameIndex = ((FrameIndexSDNode)n.mNode).mIndex;
				return false;
			}
		case ISD.SHL:
			if ((am.mIndexReg.mNode != null) || (am.mScale != 1))
				break;
			if (let cn = n[1].mNode as ConstantSDNode)
			{
				int val = (int)cn.ZExtValue;
				// Note that we handle x<<1 as (,x,2) rather than (x,x) here so
				// that the base operand remains free for further matching. If
				// the base doesn't end up getting used, a post-processing step
				// in MatchAddress turns (,x,2) into (x,x), which is cheaper.
				if ((val == 1) || (val == 2) || (val == 3))
				{
					let shVal = n[0];
					am.mScale = 1 << val;
					am.mIndexReg = MatchIndexRecursively(shVal, ref am, depth + 1);
					return false;
				}
			}
		case ISD.SRL:
			// Scale must not be used already.
			if ((am.mIndexReg.mNode != null) || (am.mScale != 1))
				break;
			// We only handle up to 64-bit values here as those are what matter for
			// addressing mode optimizations.
			let and = n[0];
			if (and.Opcode != ISD.AND)
				break;
			let x = and[0];
			// The mask used for the transform is expected to be post-shift, but we
			// found the shift first so just apply the shift to the mask before passing
			// it down.
			if (!(n[1].mNode is ConstantSDNode) || !(and[1].mNode is ConstantSDNode))
				break;
			uint64 mask = and.GetConstantOperand(1) >> n.GetConstantOperand(1);
			// Try to fold the mask and shift into the scale, and return false if we
			// succeed.
			if (!FoldMaskAndShiftToScale(mDAG, n, mask, n, x, ref am))
				return false;
		case ISD.SMUL_LOHI, ISD.UMUL_LOHI:
			if (n.mResNo != 0)
				break;
			fallthrough;
		case ISD.MUL, X86ISD.MUL_IMM:
			if ((am.mBaseType == .RegBase) && (am.mBaseReg.mNode == null) && (am.mIndexReg.mNode == null))
			{
				if (let cn = n[1].mNode as ConstantSDNode)
				{
					if ((cn.ZExtValue == 3) || (cn.ZExtValue == 5) || (cn.ZExtValue == 9))
					{
						am.mScale = ((int)cn.ZExtValue) - 1;
						let mulVal = n[0];
						SDValue reg = default;
						// Okay, we know that we have a scale by now.  However, if the scaled
						// value is an add of something and a constant, we can fold the
						// constant into the disp field here.
						if ((mulVal.mNode.mOpcode == ISD.ADD) && mulVal.HasOneUse && (mulVal[1].mNode is ConstantSDNode))
						{
							reg = mulVal[0];
							let addVal = (ConstantSDNode)mulVal[1].mNode;
							uint64 disp = (uint64)addVal.SExtValue * cn.ZExtValue;
							if (FoldOffsetIntoAddress(disp, ref am))
								reg = n[0];
						}
						else
							reg = n[0];
						am.mIndexReg = am.mBaseReg = reg;
						return false;
					}
				}
			}
		case ISD.SUB:
			// Given A-B, if A can be completely folded into the address and
			// the index field with the index field unused, use -B as the index.
			// This is a win if a has multiple parts that can be folded into
			// the address. Also, this saves a mov if the base register has
			// other uses, since it avoids a two-address sub instruction, however
			// it costs an additional mov if the index register has other uses.
			// Add an artificial use to this node so that we can keep track of
			// it if it gets CSE'd with a different node.
			let handle = scope HandleSDNode(n);
			// Test if the LHS of the sub can be folded.
			let backup = am;
			if (MatchAddressRecursively(n[0], ref am, depth + 1))
			{
				n = handle.Value;
				am = backup;
				break;
			}
			n = handle.Value;
			// Test if the index field is free for use.
			if ((am.mIndexReg.mNode != null) || am.IsRIPRelative)
			{
				am = backup;
				break;
			}
			int cost = 0;
			let rhs = n[1];
			// If the RHS involves a register with multiple uses, this
			// transformation incurs an extra mov, due to the neg instruction
			// clobbering its operand.
			if (!rhs.mNode.HasOneUse || (rhs.mNode.mOpcode == ISD.CopyFromReg) || (rhs.mNode.mOpcode == ISD.TRUNCATE) || (rhs.mNode.mOpcode == ISD.ANY_EXTEND) ||
				((rhs.mNode.mOpcode == ISD.ZERO_EXTEND) && (rhs[0].Type == MVT.i32)))
				cost++;
			// If the base is a register with multiple uses, this
			// transformation may save a mov.
			if (((am.mBaseType == .RegBase) && (am.mBaseReg.mNode != null) &&
				!am.mBaseReg.mNode.HasOneUse) || (am.mBaseType == .FrameIndexBase))
				cost--;
			// If the folded LHS was interesting, this transformation saves
			// address arithmetic.
			int folded = 0;
			if (am.HasSymbolicDisplacement && !backup.HasSymbolicDisplacement)
				folded++;
			if ((am.mDisp != 0) && (backup.mDisp == 0))
				folded++;
			if ((am.mSegment.mNode != null) && (backup.mSegment.mNode == null))
				folded++;
			if (folded >= 2)
				cost--;
			// If it doesn't look like it may be an overall win, don't do it.
			if (cost >= 0)
			{
				am = backup;
				break;
			}
			// Ok, the transformation is legal and appears profitable. Go for it.
			// Negation will be emitted later to avoid creating dangling nodes if this
			// was an unprofitable LEA.
			am.mIndexReg = rhs;
			am.mNegateIndex = true;
			am.mScale = 1;
			return false;
		case ISD.OR, ISD.XOR:
			if (!mDAG.IsADDLike(n))
				break;
			fallthrough;
		case ISD.ADD:
			if (!MatchAdd(ref n, ref am, depth))
				return false;
		case ISD.AND:
			// Perform some heroic transforms on an and of a constant-count shift
			// with a constant to enable use of the scaled offset field.
			// Scale must not be used already.
			if ((am.mIndexReg.mNode != null) || (am.mScale != 1))
				break;
			// We only handle up to 64-bit values here as those are what matter for
			// addressing mode optimizations.
			if (!(n[1].mNode is ConstantSDNode))
				break;
			if (n[0].Opcode == ISD.SRL)
			{
				let shift = n[0];
				let x = shift[0];
				let mask = n.GetConstantOperand(1);
				// Try to fold the mask and shift into an extract and scale.
				if (!FoldMaskAndShiftToExtract(mDAG, n, mask, shift, x, ref am))
					return false;
				// Try to fold the mask and shift directly into the scale.
				if (!FoldMaskAndShiftToScale(mDAG, n, mask, shift, x, ref am))
					return false;
				// Try to fold the mask and shift into BEXTR and scale.
				if (!FoldMaskedShiftToBEXTR(mDAG, n, mask, shift, x, ref am, mSubtarget))
					return false;
			}
			// Try to swap the mask and shift to place shifts which can be done as
			// a scale on the outside of the mask.
			if (!FoldMaskedShiftToScaledMask(mDAG, n, ref am))
				return false;
		case ISD.ZERO_EXTEND:
			// Try to widen a zexted shift left to the same size as its use, so we can
			// match the shift as a scale factor.
			if ((am.mIndexReg.mNode != null) || (am.mScale != 1))
				break;
			var src = n[0];
			// See if we can match a zext(addlike(x,c)).
			// TODO: Move more ZERO_EXTEND patterns into matchIndexRecursively.
			if ((src.Opcode == ISD.ADD) || (src.Opcode == ISD.OR))
			{
				let index = MatchIndexRecursively(n, ref am, depth + 1);
				if (index.IsValid)
				{
					if (index != n)
					{
						am.mIndexReg = index;
						return false;
					}
				}
			}
			// Peek through mask: zext(and(shl(x,c1),c2))
			var mask = APInt.AllOnes(src.ScalarBits);
			if ((src.Opcode == ISD.AND) && src.HasOneUse)
			{
				if (let maskC = src[1].mNode as ConstantSDNode)
				{
					mask = maskC.APIntValue;
					src = src[0];
				}
			}
			if ((src.Opcode == ISD.SHL) && src.HasOneUse && n.mNode.HasOneUse)
			{
				// Give up if the shift is not a valid scale factor [1,2,3].
				let shlSrc = src[0];
				var shlAmt = src[1];
				let shAmtC = shlAmt.mNode as ConstantSDNode;
				if (shAmtC == null)
					break;
				int shAmtV = (int)shAmtC.ZExtValue;
				if (shAmtV > 3)
					break;
				// The narrow shift must only shift out zero bits (it must be 'nuw').
				// That makes it safe to widen to the destination type.
				let highZeros = APInt.HighBitsSet(shlSrc.Bits, shAmtV);
				if (!src.mNode.mFlags.Has(.NoUnsignedWrap) && !mDAG.MaskedValueIsZero(shlSrc, highZeros & mask))
					break;
				// zext (shl nuw i8 %x, C1) to i32
				// --> shl (zext i8 %x to i32), (zext C1)
				// zext (and (shl nuw i8 %x, C1), C2) to i32
				// --> shl (zext i8 (and %x, C2 >> C1) to i32), (zext C1)
				let srcVT = shlSrc.SimpleType;
				let type = n.SimpleType;
				SDLoc loc = n;
				var res = shlSrc;
				if (!mask.IsAllOnes)
				{
					res = mDAG.GetConstant(mask.LShr(shAmtV), loc, srcVT);
					InsertDAGNode(mDAG, n, res);
					res = mDAG.GetNode(ISD.AND, loc, srcVT, shlSrc, res);
					InsertDAGNode(mDAG, n, res);
				}
				let zext = mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, res);
				InsertDAGNode(mDAG, n, zext);
				let newShl = mDAG.GetNode(ISD.SHL, loc, type, zext, shlAmt);
				InsertDAGNode(mDAG, n, newShl);
				mDAG.ReplaceAllUsesWith(n, newShl);
				mDAG.RemoveDeadNode(n.mNode);
				// Convert the shift to scale factor.
				am.mScale = 1 << shAmtV;
				// If matchIndexRecursively is not called here,
				// Zext may be replaced by other nodes but later used to call a builder
				// method
				am.mIndexReg = MatchIndexRecursively(zext, ref am, depth + 1);
				return false;
			}
			if ((src.Opcode == ISD.SRL) && !mask.IsAllOnes)
			{
				// Try to fold the mask and shift into an extract and scale.
				if (!FoldMaskAndShiftToExtract(mDAG, n, mask.ZExtValue, src, src[0], ref am))
					return false;
				// Try to fold the mask and shift directly into the scale.
				if (!FoldMaskAndShiftToScale(mDAG, n, mask.ZExtValue, src, src[0], ref am))
					return false;
				// Try to fold the mask and shift into BEXTR and scale.
				if (!FoldMaskedShiftToBEXTR(mDAG, n, mask.ZExtValue, src, src[0], ref am, mSubtarget))
					return false;
			}
		default:
			break;
		}
		return MatchAddressBase(n, ref am);
	}

	/// Helper for MatchAddress. Add the specified node to the
	/// specified addressing mode without any further recursion.
	bool MatchAddressBase(SDValue n, ref X86ISelAddressMode am)
	{
		// Is the base register already occupied?
		if ((am.mBaseType != .RegBase) || (am.mBaseReg.mNode != null))
		{
			// If so, check to see if the scale index register is set.
			if (am.mIndexReg.mNode == null)
			{
				am.mIndexReg = n;
				am.mScale = 1;
				return false;
			}
			// Otherwise, we cannot select it.
			return true;
		}
		// Default, generate it as a register.
		am.mBaseType = .RegBase;
		am.mBaseReg = n;
		return false;
	}

	bool MatchVectorAddressRecursively(SDValue n, ref X86ISelAddressMode am, int depth)
	{
		var n;
		// Limit recursion.
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return MatchAddressBase(n, ref am);
		// TODO: Support other operations.
		switch (n.Opcode)
		{
		case ISD.Constant:
			uint64 val = (uint64)((ConstantSDNode)n.mNode).SExtValue;
			if (!FoldOffsetIntoAddress(val, ref am))
				return false;
		case X86ISD.Wrapper:
			if (!MatchWrapper(n, ref am))
				return false;
		case ISD.ADD:
			// Add an artificial use to this node so that we can keep track of
			// it if it gets CSE'd with a different node.
			let handle = scope HandleSDNode(n);
			let backup = am;
			if (!MatchVectorAddressRecursively(n[0], ref am, depth + 1) && !MatchVectorAddressRecursively(handle.Value[1], ref am, depth + 1))
				return false;
			am = backup;
			// Try again after commuting the operands.
			if (!MatchVectorAddressRecursively(handle.Value[1], ref am, depth + 1) && !MatchVectorAddressRecursively(handle.Value[0], ref am, depth + 1))
				return false;
			am = backup;
			n = handle.Value;
		}
		return MatchAddressBase(n, ref am);
	}

	/// Helper for selectVectorAddr. Handles things that can be folded into a
	/// gather/scatter address. The index register and scale should have already
	/// been handled.
	bool MatchVectorAddress(SDValue n, ref X86ISelAddressMode am) => MatchVectorAddressRecursively(n, ref am, 0);

	bool SelectVectorAddr(MemSDNode parent, SDValue basePtr, SDValue indexOp, SDValue scaleOp, ref SDValue baseValue, ref SDValue scale, ref SDValue index,
		ref SDValue disp, ref SDValue segment)
	{
		X86ISelAddressMode am = .();
		am.mScale = (int)scaleOp.mNode.AsZExtValue;
		// Attempt to match index patterns, as long as we're not relying on implicit
		// sign-extension, which is performed BEFORE scale.
		if (indexOp.ScalarBits == basePtr.ScalarBits)
			am.mIndexReg = MatchIndexRecursively(indexOp, ref am, 0);
		else
			am.mIndexReg = indexOp;
		let addrSpace = parent.PointerInfo.mAddressSpace;
		if (addrSpace == X86AS.GS)
			am.mSegment = mDAG.GetRegister(Register(X86.GS), MVT.i16);
		if (addrSpace == X86AS.FS)
			am.mSegment = mDAG.GetRegister(Register(X86.FS), MVT.i16);
		if (addrSpace == X86AS.SS)
			am.mSegment = mDAG.GetRegister(Register(X86.SS), MVT.i16);
		SDLoc loc = basePtr;
		let type = basePtr.SimpleType;
		// Try to match into the base and displacement fields.
		if (MatchVectorAddress(basePtr, ref am))
			return false;
		GetAddressOperands(ref am, loc, type, ref baseValue, ref scale, ref index, ref disp, ref segment);
		return true;
	}

	/// Returns true if it is able to pattern match an addressing mode.
	/// It returns the operands which make up the maximal addressing mode it can
	/// match by reference.
	/// Parent is the parent node of the addr operand that is being matched.  It
	/// is always a load, store, atomic node, or null.  It is only null when
	/// checking memory operands for inline asm nodes.
	bool SelectAddr(SDNode parent, SDValue n, ref SDValue baseValue, ref SDValue scale, ref SDValue index, ref SDValue disp, ref SDValue segment)
	{
		X86ISelAddressMode am = .();
		if ((parent != null) && (parent.mOpcode != ISD.INTRINSIC_W_CHAIN) && (parent.mOpcode != ISD.INTRINSIC_VOID) && (parent.mOpcode != X86ISD.TLSCALL) &&
			(parent.mOpcode != X86ISD.ENQCMD) && (parent.mOpcode != X86ISD.ENQCMDS) && (parent.mOpcode != X86ISD.EH_SJLJ_SETJMP) &&
			(parent.mOpcode != X86ISD.EH_SJLJ_LONGJMP))
		{
			// longjmp
			let addrSpace = ((MemSDNode)parent).PointerInfo.mAddressSpace;
			if (addrSpace == X86AS.GS)
				am.mSegment = mDAG.GetRegister(Register(X86.GS), MVT.i16);
			if (addrSpace == X86AS.FS)
				am.mSegment = mDAG.GetRegister(Register(X86.FS), MVT.i16);
			if (addrSpace == X86AS.SS)
				am.mSegment = mDAG.GetRegister(Register(X86.SS), MVT.i16);
		}
		// Save the DL and VT before calling matchAddress, it can invalidate N.
		SDLoc loc = n;
		let type = n.SimpleType;
		if (MatchAddress(n, ref am))
			return false;
		GetAddressOperands(ref am, loc, type, ref baseValue, ref scale, ref index, ref disp, ref segment);
		return true;
	}

	bool SelectMOV64Imm32(SDValue n, ref SDValue imm)
	{
		var n;
		// Cannot use 32 bit constants to reference objects in kernel/large code
		// model.
		if ((mTM.mCodeModel == CodeModel.Kernel) || (mTM.mCodeModel == CodeModel.Large))
			return false;
		// In static codegen with small code model, we can get the address of a label
		// into a register with 'movl'
		if (n.mNode.mOpcode != X86ISD.Wrapper)
			return false;
		n = n[0];
		// At least GNU as does not accept 'movl' for TPOFF relocations.
		// FIXME: We could use 'movl' when we know we are targeting MC.
		if (n.mNode.mOpcode == ISD.TargetGlobalTLSAddress)
			return false;
		imm = n;
		// Small/medium code model can reference non-TargetGlobalAddress objects with
		// 32 bit constants.
		if (n.mNode.mOpcode != ISD.TargetGlobalAddress)
			return (mTM.mCodeModel == CodeModel.Small) || (mTM.mCodeModel == CodeModel.Medium);
		let gv = ((GlobalAddressSDNode)n.mNode).mGlobal;
		let cr = gv.AbsoluteSymbolRange;
		if (cr.HasValue)
			return cr.Value.UnsignedMax.ULt(((uint64)1) << 32);
		return !mTM.IsLargeGlobalValue(gv);
	}

	bool SelectLEA64Addr(SDValue n, ref SDValue baseValue, ref SDValue scale, ref SDValue index, ref SDValue disp, ref SDValue segment)
	{
		// Save the debug loc before calling selectLEAAddr, in case it invalidates N.
		SDLoc loc = n;
		if (!SelectLEAAddr(n, ref baseValue, ref scale, ref index, ref disp, ref segment))
			return false;
		let baseType = baseValue.Type;
		int subReg = 0;
		if (baseType == MVT.i8)
			subReg = X86.sub_8bit;
		else if (baseType == MVT.i16)
			subReg = X86.sub_16bit;
		else
			subReg = X86.sub_32bit;
		var rn = baseValue.mNode as RegisterSDNode;
		if ((rn != null) && (rn.mRegister == 0))
			baseValue = mDAG.GetRegister(Register(0), MVT.i64);
		else if (((baseType == MVT.i8) || (baseType == MVT.i16) || (baseType == MVT.i32)) && !(baseValue.mNode is FrameIndexSDNode))
		{
			// Base could already be %rip, particularly in the x32 ABI.
			let implDef = SDValue(mDAG.GetMachineNode(X86.IMPLICIT_DEF, loc, MVT.i64), 0);
			baseValue = mDAG.GetTargetInsertSubreg(subReg, loc, MVT.i64, implDef, baseValue);
		}
		let indexType = index.Type;
		rn = index.mNode as RegisterSDNode;
		if ((rn != null) && (rn.mRegister == 0))
			index = mDAG.GetRegister(Register(0), MVT.i64);
		else
		{
			let implDef = SDValue(mDAG.GetMachineNode(X86.IMPLICIT_DEF, loc, MVT.i64), 0);
			index = mDAG.GetTargetInsertSubreg(subReg, loc, MVT.i64, implDef, index);
		}
		return true;
	}

	/// Calls SelectAddr and determines if the maximal addressing
	/// mode it matches can be cost effectively emitted as an LEA instruction.
	bool SelectLEAAddr(SDValue n, ref SDValue baseValue, ref SDValue scale, ref SDValue index, ref SDValue disp, ref SDValue segment)
	{
		X86ISelAddressMode am = .();
		// Save the DL and VT before calling matchAddress, it can invalidate N.
		SDLoc loc = n;
		let type = n.SimpleType;
		// Set AM.Segment to prevent MatchAddress from using one. LEA doesn't support
		// segments.
		let copy = am.mSegment;
		let t = mDAG.GetRegister(Register(0), MVT.i32);
		am.mSegment = t;
		if (MatchAddress(n, ref am))
			return false;
		am.mSegment = copy;
		int complexity = 0;
		if ((am.mBaseType == .RegBase) && (am.mBaseReg.mNode != null))
			complexity = 1;
		else if (am.mBaseType == .FrameIndexBase)
			complexity = 4;
		if (am.mIndexReg.mNode != null)
			complexity++;
		// Don't match just leal(,%reg,2). It's cheaper to do addl %reg, %reg, or with
		// a simple shift.
		if (am.mScale > 1)
			complexity++;
		// FIXME: We are artificially lowering the criteria to turn ADD %reg, $GA
		// to a LEA. This is determined with some experimentation but is by no means
		// optimal (especially for code size consideration). LEA is nice because of
		// its three-address nature. Tweak the cost function again when we can run
		// convertToThreeAddress() at register allocation time.
		if (am.HasSymbolicDisplacement)
		{
			// For X86-64, always use LEA to materialize RIP-relative addresses.
			if (mSubtarget.Is64Bit)
				complexity = 4;
			else
				complexity += 2;
		}
		// Heuristic: try harder to form an LEA from ADD if the operands set flags.
		// Unlike ADD, LEA does not affect flags, so we will be less likely to require
		// duplicating flag-producing instructions later in the pipeline.
		if (n.Opcode == ISD.ADD)
		{
			bool IsMathWithFlags(SDValue v)
			{
				switch (v.Opcode)
				{
				case X86ISD.ADD, X86ISD.SUB, X86ISD.ADC, X86ISD.SBB, X86ISD.SMUL, X86ISD.UMUL:
					return !(SDValue(v.mNode, 1).UseEmpty);
				default:
					return false;
				}
			}
			// TODO: We might want to factor in whether there's a load folding
			// opportunity for the math op that disappears with LEA.
			if (IsMathWithFlags(n[0]) || IsMathWithFlags(n[1]))
				complexity++;
		}
		if (am.mDisp != 0)
			complexity++;
		// If it isn't worth using an LEA, reject it.
		if (complexity <= 2)
			return false;
		GetAddressOperands(ref am, loc, type, ref baseValue, ref scale, ref index, ref disp, ref segment);
		return true;
	}

	/// This is only run on TargetGlobalTLSAddress nodes.
	bool SelectTLSADDRAddr(SDValue n, ref SDValue baseValue, ref SDValue scale, ref SDValue index, ref SDValue disp, ref SDValue segment)
	{
		var n;
		X86ISelAddressMode am = .();
		if (let ga = n.mNode as GlobalAddressSDNode)
		{
			am.mGV = ga.mGlobal;
			am.mDisp += (int32)ga.mOffset;
			am.mSymbolFlags = (uint16)ga.mTargetFlags;
		}
		else
		{
			let sa = (ExternalSymbolSDNode)n.mNode;
			am.mES = sa.mSymbol;
			am.mSymbolFlags = (uint16)sa.mTargetFlags;
		}
		if (mSubtarget.Is32Bit)
		{
			am.mScale = 1;
			am.mIndexReg = mDAG.GetRegister(Register(X86.EBX), MVT.i32);
		}
		let type = n.SimpleType;
		GetAddressOperands(ref am, n, type, ref baseValue, ref scale, ref index, ref disp, ref segment);
		return true;
	}

	bool SelectRelocImm(SDValue n, ref SDValue op)
	{
		var n;
		// Keep track of the original value type and whether this value was
		// truncated. If we see a truncation from pointer type to VT that truncates
		// bits that are known to be zero, we can use a narrow reference.
		let type = n.Type;
		var wasTruncated = false;
		if (n.Opcode == ISD.TRUNCATE)
		{
			wasTruncated = true;
			n = n[0];
		}
		if (n.Opcode != X86ISD.Wrapper)
			return false;
		// We can only use non-GlobalValues as immediates if they were not truncated,
		// as we do not have any range information. If we have a GlobalValue and the
		// address was not truncated, we can select it as an operand directly.
		int32 opc = n[0].mNode.mOpcode;
		if ((opc != ISD.TargetGlobalAddress) || !wasTruncated)
		{
			op = n[0];
			// We can only select the operand directly if we didn't have to look past a
			// truncate.
			return !wasTruncated;
		}
		// Check that the global's range fits into VT.
		let ga = (GlobalAddressSDNode)n[0].mNode;
		let cr = ga.mGlobal.AbsoluteSymbolRange;
		if (!cr.HasValue || cr.Value.UnsignedMax.UGe(((uint64)1) << type.Bits))
			return false;
		// Okay, we can use a narrow reference.
		op = mDAG.GetTargetGlobalAddress(ga.mGlobal, n, type, ga.mOffset, ga.mTargetFlags);
		return true;
	}

	bool TryFoldLoad(SDNode root, SDNode p, SDValue n, ref SDValue baseValue, ref SDValue scale, ref SDValue index, ref SDValue disp, ref SDValue segment)
	{
		if (!X86ISelHelpers.IsNonExtLoad(n.mNode) || !IsProfitableToFold(n, p, root) || !IsLegalToFold(n, p, root, mOptLevel))
			return false;
		return SelectAddr(n.mNode, n[1], ref baseValue, ref scale, ref index, ref disp, ref segment);
	}

	bool TryFoldBroadcast(SDNode root, SDNode p, SDValue n, ref SDValue baseValue, ref SDValue scale, ref SDValue index, ref SDValue disp, ref SDValue segment)
	{
		if ((n.mNode.mOpcode != X86ISD.VBROADCAST_LOAD) || !IsProfitableToFold(n, p, root) || !IsLegalToFold(n, p, root, mOptLevel))
			return false;
		return SelectAddr(n.mNode, n[1], ref baseValue, ref scale, ref index, ref disp, ref segment);
	}

	/// Return an SDNode that returns the value of the global base register.
	/// Output instructions required to initialize the global base register,
	/// if necessary.
	SDNode GetGlobalBaseReg()
	{
		let globalBaseReg = ((X86InstrInfo)mTII).GetGlobalBaseReg(mMF);
		let loc = mMF.DataLayout;
		return mDAG.GetRegister(globalBaseReg, mTLI.GetPointerTy(loc)).mNode;
	}

	bool IsSExtAbsoluteSymbolRef(int width, SDNode n)
	{
		var n;
		if (n.mOpcode == ISD.TRUNCATE)
			n = n[0].mNode;
		if (n.mOpcode != X86ISD.Wrapper)
			return false;
		let ga = n[0].mNode as GlobalAddressSDNode;
		if (ga == null)
			return false;
		let gv = ga.mGlobal;
		let cr = gv.AbsoluteSymbolRange;
		if (cr.HasValue)
			return cr.Value.SignedMin.SGe((int64)(-1 << width)) && cr.Value.SignedMax.SLt((int64)(((uint64)1) << width));
		// In the kernel code model, globals are in the negative 2GB of the address
		// space, so globals can be a sign extended 32-bit immediate.
		// In other code models, small globals are in the low 2GB of the address
		// space, so sign extending them is equivalent to zero extending them.
		return (mTM.mCodeModel != CodeModel.Large) && (width == 32) && !mTM.IsLargeGlobalValue(gv);
	}

	int GetCondFromNode(SDNode n)
	{
		int32 opc = (int32)n.MachineOpcode;
		let mcid = mTII.Get(opc);
		let condNo = X86ISelHelpers.GetCondSrcNoFromDesc(mcid);
		if (condNo < 0)
			return X86.COND_INVALID;
		return (int)n.GetConstantOperand(condNo);
	}

	/// Test whether the given X86ISD::CMP node has any users that use a flag
	/// other than ZF.
	bool OnlyUsesZeroFlag(SDValue flags)
	{
		// Examine each user of the node.
		for (let use in flags.mNode.Uses)
		{
			// Only check things that use the flags.
			if (use.ResNo != flags.mResNo)
				continue;
			let user = use.mUser;
			// Only examine CopyToReg uses that copy to EFLAGS.
			if ((user.mOpcode != ISD.CopyToReg) || (((RegisterSDNode)user[1].mNode).mRegister != X86.EFLAGS))
				return false;
			// Examine each user of the CopyToReg use.
			for (let flagUse in user.Uses)
			{
				// Only examine the Flag result.
				if (flagUse.ResNo != 1)
					continue;
				// Anything unusual: assume conservatively.
				if (!flagUse.mUser.IsMachineOpcode)
					return false;
				// Examine the condition code of the user.
				let cc = GetCondFromNode(flagUse.mUser);
				switch (cc)
				{
				// Comparisons which only use the zero flag.
				case X86.COND_E, X86.COND_NE:
					continue;
				// Anything else: assume conservatively.
				default:
					return false;
				}
			}
		}
		return true;
	}

	/// Test whether the given X86ISD::CMP node has any uses which require the SF
	/// flag to be accurate.
	bool HasNoSignFlagUses(SDValue flags)
	{
		// Examine each user of the node.
		for (let use in flags.mNode.Uses)
		{
			// Only check things that use the flags.
			if (use.ResNo != flags.mResNo)
				continue;
			let user = use.mUser;
			// Only examine CopyToReg uses that copy to EFLAGS.
			if ((user.mOpcode != ISD.CopyToReg) || (((RegisterSDNode)user[1].mNode).mRegister != X86.EFLAGS))
				return false;
			// Examine each user of the CopyToReg use.
			for (let flagUse in user.Uses)
			{
				// Only examine the Flag result.
				if (flagUse.ResNo != 1)
					continue;
				// Anything unusual: assume conservatively.
				if (!flagUse.mUser.IsMachineOpcode)
					return false;
				// Examine the condition code of the user.
				let cc = GetCondFromNode(flagUse.mUser);
				switch (cc)
				{
				// Comparisons which don't examine the SF flag.
				case X86.COND_A, X86.COND_AE, X86.COND_B, X86.COND_BE, X86.COND_E, X86.COND_NE, X86.COND_O, X86.COND_NO, X86.COND_P, X86.COND_NP:
					continue;
				// Anything else: assume conservatively.
				default:
					return false;
				}
			}
		}
		return true;
	}

	static bool MayUseCarryFlag(int cc)
	{
		switch (cc)
		{
		// Comparisons which don't examine the CF flag.
		case X86.COND_O, X86.COND_NO, X86.COND_E, X86.COND_NE, X86.COND_S, X86.COND_NS, X86.COND_P, X86.COND_NP, X86.COND_L, X86.COND_GE, X86.COND_G,
			X86.COND_LE:
			return false;
		// Anything else: assume conservatively.
		default:
			return true;
		}
	}

	/// Test whether the given node which sets flags has any uses which require the
	/// CF flag to be accurate.
	bool HasNoCarryFlagUses(SDValue flags)
	{
		// Examine each user of the node.
		for (let use in flags.mNode.Uses)
		{
			// Only check things that use the flags.
			if (use.ResNo != flags.mResNo)
				continue;
			let user = use.mUser;
			int32 userOpc = user.mOpcode;
			if (userOpc == ISD.CopyToReg)
			{
				// Only examine CopyToReg uses that copy to EFLAGS.
				if (((RegisterSDNode)user[1].mNode).mRegister != X86.EFLAGS)
					return false;
				// Examine each user of the CopyToReg use.
				for (let flagUse in user.Uses)
				{
					// Only examine the Flag result.
					if (flagUse.ResNo != 1)
						continue;
					// Anything unusual: assume conservatively.
					if (!flagUse.mUser.IsMachineOpcode)
						return false;
					// Examine the condition code of the user.
					let cc = GetCondFromNode(flagUse.mUser);
					if (MayUseCarryFlag(cc))
						return false;
				}
				// This CopyToReg is ok. Move on to the next user.
				continue;
			}
			// This might be an unselected node. So look for the pre-isel opcodes that
			// use flags.
			int ccOpNo = 0;
			switch (userOpc)
			{
			case X86ISD.SETCC:
				ccOpNo = 0;
			case X86ISD.SETCC_CARRY:
				ccOpNo = 0;
			case X86ISD.CMOV:
				ccOpNo = 2;
			case X86ISD.BRCOND:
				ccOpNo = 2;
			default:
				return false;
			}
			let cc = (int)user.GetConstantOperand(ccOpNo);
			if (MayUseCarryFlag(cc))
				return false;
		}
		return true;
	}

	/// Check whether or not the chain ending in StoreNode is suitable for doing
	/// the {load; op; store} to modify transformation.
	static bool IsFusableLoadOpStorePattern(StoreSDNode storeNode, SDValue storedVal, SelectionDAG dag, int loadOpNo, ref LoadSDNode loadNode,
		ref SDValue inputChain)
	{
		// Is the stored value result 0 of the operation?
		if (storedVal.mResNo != 0)
			return false;
		// Are there other uses of the operation other than the store?
		if (!storedVal.mNode.HasNUsesOfValue(1, 0))
			return false;
		// Is the store non-extending and non-indexed?
		if (!X86ISelHelpers.IsNormalStore(storeNode) || storeNode.IsNonTemporal)
			return false;
		var load = storedVal.mNode[loadOpNo];
		// Is the stored value a non-extending and non-indexed load?
		if (!X86ISelHelpers.IsNormalLoad(load.mNode))
			return false;
		// Return LoadNode by reference.
		loadNode = (LoadSDNode)load.mNode;
		// Is store the only read of the loaded value?
		if (!load.HasOneUse)
			return false;
		// Is the address of the store the same as the load?
		if ((loadNode.BasePtr != storeNode.BasePtr) || (loadNode.Offset != storeNode.Offset))
			return false;
		var foundLoad = false;
		let chainOps = scope List<SDValue>();
		let loopWorklist = scope List<SDNode>();
		let visited = scope HashSet<SDNode>();
		int max = 1024;
		//  Visualization of Load-Op-Store fusion:
		// Legend:
		//    *-lines = Chain operand dependencies.
		//    |-lines = Normal operand dependencies.
		//    Dependencies flow down and right. n-suffix references multiple nodes.
		//        C                        Xn  C
		//  Xn  A-LD    Yn                    TF         Yn
		//   *    * \   |                       *        |
		//    *   *  \  |                        *       |
		//     *  *   \ |             =>       A--LD_OP_ST
		//      * *    \|                                 \
		//       TF    OP                                  \
		//         *   | \                                  Zn
		//          *  |  \
		//         A-ST    Zn
		// This merge induced dependences from: #1: Xn -> LD, OP, Zn
		//                                      #2: Yn -> LD
		//                                      #3: ST -> Zn
		// Ensure the transform is safe by checking for the dual
		// dependencies to make sure we do not induce a loop.
		// As LD is a predecessor to both OP and ST we can do this by checking:
		//  a). if LD is a predecessor to a member of Xn or Yn.
		//  b). if a Zn is a predecessor to ST.
		// However, (b) can only occur through being a chain predecessor to
		// ST, which is the same as Zn being a member or predecessor of Xn,
		// which is a subset of LD being a predecessor of Xn. So it's
		// subsumed by check (a).
		let chain = storeNode.Chain;
		// Gather X elements in ChainOps.
		if (chain == load.GetValue(1))
		{
			foundLoad = true;
			chainOps.Add(load[0]);
		}
		else if (chain.Opcode == ISD.TokenFactor)
		{
			for (int i < chain.NumOperands)
			{
				let op = chain[i];
				if (op == load.GetValue(1))
				{
					foundLoad = true;
					// Drop Load, but keep its chain. No cycle check necessary.
					chainOps.Add(load[0]);
					continue;
				}
				loopWorklist.Add(op.mNode);
				chainOps.Add(op);
			}
		}
		if (!foundLoad)
			return false;
		// Worklist is currently Xn. Add Yn to worklist.
		for (let op in storedVal.mNode.Operands)
		{
			if (op.mNode != loadNode)
				loopWorklist.Add(op.mNode);
		}
		// Check (a) if Load is a predecessor to Xn + Yn
		if (SDNode.HasPredecessorHelper(load.mNode, visited, loopWorklist, max, true))
			return false;
		inputChain = dag.GetNode(ISD.TokenFactor, chain, MVT.Other, chainOps);
		return true;
	}

	/// Change a chain of {load; op; store} of the same value into a simple op
	/// through memory of that value, if the uses of the modified value and its
	/// address are suitable.
	/// The tablegen pattern memory operand pattern is currently not able to match
	/// the case where the EFLAGS on the original operation are used.
	/// To move this to tablegen, we'll need to improve tablegen to allow flags to
	/// be transferred from a node in the pattern to the result node, probably with
	/// a new keyword. For example, we have this
	/// def DEC64m : RI<0xFF, MRM1m, (outs), (ins i64mem:$dst), "dec{q}\t$dst",
	///  [(store (add (loadi64 addr:$dst), -1), addr:$dst)]>;
	/// but maybe need something like this
	/// def DEC64m : RI<0xFF, MRM1m, (outs), (ins i64mem:$dst), "dec{q}\t$dst",
	///  [(store (X86add_flag (loadi64 addr:$dst), -1), addr:$dst),
	///   (transferrable EFLAGS)]>;
	/// Until then, we manually fold these and instruction select the operation
	/// here.
	bool FoldLoadStoreIntoMemOperand(SDNode node)
	{
		let storeNode = (StoreSDNode)node;
		let storedVal = storeNode[1];
		int32 opc = storedVal.mNode.mOpcode;
		// Before we try to select anything, make sure this is memory operand size
		// and opcode we can handle. Note that this must match the code below that
		// actually lowers the opcodes.
		let memVT = storeNode.mMemoryVT;
		if ((memVT != MVT.i64) && (memVT != MVT.i32) && (memVT != MVT.i16) && (memVT != MVT.i8))
			return false;
		var isCommutable = false;
		var isNegate = false;
		switch (opc)
		{
		case X86ISD.SUB:
			isNegate = SDPattern.IsNullConstant(storedVal[0]);
		case X86ISD.SBB:
			break;
		case X86ISD.ADD, X86ISD.ADC, X86ISD.AND, X86ISD.OR, X86ISD.XOR:
			isCommutable = true;
		default:
			return false;
		}
		int loadOpNo = isNegate ? 1 : 0;
		LoadSDNode loadNode = null;
		SDValue inputChain = default;
		if (!IsFusableLoadOpStorePattern(storeNode, storedVal, mDAG, loadOpNo, ref loadNode, ref inputChain))
		{
			if (!isCommutable)
				return false;
			// This operation is commutable, try the other operand.
			loadOpNo = 1;
			if (!IsFusableLoadOpStorePattern(storeNode, storedVal, mDAG, loadOpNo, ref loadNode, ref inputChain))
				return false;
		}
		SDValue baseValue = default;
		SDValue scale = default;
		SDValue index = default;
		SDValue disp = default;
		SDValue segment = default;
		if (!SelectAddr(loadNode, loadNode.BasePtr, ref baseValue, ref scale, ref index, ref disp, ref segment))
			return false;
		int32 SelectOpcode(int32 opc64, int32 opc32, int32 opc16, int32 opc8)
		{
			switch (memVT.Simple)
			{
			case MVT.i64:
				return opc64;
			case MVT.i32:
				return opc32;
			case MVT.i16:
				return opc16;
			case MVT.i8:
				return opc8;
			default:
				Runtime.FatalError("Invalid size!");
			}
		}
		MachineSDNode result = null;
		switch (opc)
		{
		case X86ISD.SUB:
			if (isNegate)
			{
				int32 newOpc = (int32)SelectOpcode(X86.NEG64m, X86.NEG32m, X86.NEG16m, X86.NEG8m);
				SDValue[?] ops = .(baseValue, scale, index, disp, segment, inputChain);
				result = mDAG.GetMachineNode(newOpc, node, MVT.i32, MVT.Other, ops);
				break;
			}
			fallthrough;
		case X86ISD.ADD:
			if (!mSubtarget.SlowIncDec || mDAG.ShouldOptForSize)
			{
				let isOne = SDPattern.IsOneConstant(storedVal[1]);
				let isNegOne = SDPattern.IsAllOnesConstant(storedVal[1]);
				// ADD/SUB with 1/-1 and carry flag isn't used can use inc/dec.
				if ((isOne || isNegOne) && HasNoCarryFlagUses(storedVal.GetValue(1)))
				{
					int32 newOpc = ((opc == X86ISD.ADD) == isOne) ? (int32)SelectOpcode(X86.INC64m, X86.INC32m, X86.INC16m, X86.INC8m) : (int32)SelectOpcode(X86.DEC64m,
						X86.DEC32m, X86.DEC16m, X86.DEC8m);
					SDValue[?] ops = .(baseValue, scale, index, disp, segment, inputChain);
					result = mDAG.GetMachineNode(newOpc, node, MVT.i32, MVT.Other, ops);
					break;
				}
			}
			fallthrough;
		case X86ISD.ADC, X86ISD.SBB, X86ISD.AND, X86ISD.OR, X86ISD.XOR:
			int32 SelectRegOpcode(int32 opc)
			{
				switch (opc)
				{
				case X86ISD.ADD:
					return SelectOpcode(X86.ADD64mr, X86.ADD32mr, X86.ADD16mr, X86.ADD8mr);
				case X86ISD.ADC:
					return SelectOpcode(X86.ADC64mr, X86.ADC32mr, X86.ADC16mr, X86.ADC8mr);
				case X86ISD.SUB:
					return SelectOpcode(X86.SUB64mr, X86.SUB32mr, X86.SUB16mr, X86.SUB8mr);
				case X86ISD.SBB:
					return SelectOpcode(X86.SBB64mr, X86.SBB32mr, X86.SBB16mr, X86.SBB8mr);
				case X86ISD.AND:
					return SelectOpcode(X86.AND64mr, X86.AND32mr, X86.AND16mr, X86.AND8mr);
				case X86ISD.OR:
					return SelectOpcode(X86.OR64mr, X86.OR32mr, X86.OR16mr, X86.OR8mr);
				case X86ISD.XOR:
					return SelectOpcode(X86.XOR64mr, X86.XOR32mr, X86.XOR16mr, X86.XOR8mr);
				default:
					Runtime.FatalError("Invalid opcode!");
				}
			}
			int32 SelectImmOpcode(int32 opc)
			{
				switch (opc)
				{
				case X86ISD.ADD:
					return SelectOpcode(X86.ADD64mi32, X86.ADD32mi, X86.ADD16mi, X86.ADD8mi);
				case X86ISD.ADC:
					return SelectOpcode(X86.ADC64mi32, X86.ADC32mi, X86.ADC16mi, X86.ADC8mi);
				case X86ISD.SUB:
					return SelectOpcode(X86.SUB64mi32, X86.SUB32mi, X86.SUB16mi, X86.SUB8mi);
				case X86ISD.SBB:
					return SelectOpcode(X86.SBB64mi32, X86.SBB32mi, X86.SBB16mi, X86.SBB8mi);
				case X86ISD.AND:
					return SelectOpcode(X86.AND64mi32, X86.AND32mi, X86.AND16mi, X86.AND8mi);
				case X86ISD.OR:
					return SelectOpcode(X86.OR64mi32, X86.OR32mi, X86.OR16mi, X86.OR8mi);
				case X86ISD.XOR:
					return SelectOpcode(X86.XOR64mi32, X86.XOR32mi, X86.XOR16mi, X86.XOR8mi);
				default:
					Runtime.FatalError("Invalid opcode!");
				}
			}
			int32 newOpc = (int32)SelectRegOpcode(opc);
			var operand = storedVal.mNode[1 - loadOpNo];
			// See if the operand is a constant that we can fold into an immediate
			// operand.
			if (let operandC = operand.mNode as ConstantSDNode)
			{
				var operandV = operandC.SExtValue;
				// Check if we can shrink the operand enough to fit in an immediate (or
				// fit into a smaller immediate) by negating it and switching the
				// operation.
				if (((opc == X86ISD.ADD) || (opc == X86ISD.SUB)) && (((memVT != MVT.i8) && !MathExtras.IsIntN(8, operandV) &&
					MathExtras.IsIntN(8, -operandV)) || ((memVT == MVT.i64) && !MathExtras.IsIntN(32, operandV) && MathExtras.IsIntN(32, -operandV))) &&
					HasNoCarryFlagUses(storedVal.GetValue(1)))
				{
					operandV = -operandV;
					opc = (opc == X86ISD.ADD) ? X86ISD.SUB : X86ISD.ADD;
				}
				if ((memVT != MVT.i64) || MathExtras.IsIntN(32, operandV))
				{
					operand = mDAG.GetSignedTargetConstant(operandV, node, memVT);
					newOpc = SelectImmOpcode(opc);
				}
			}
			if ((opc == X86ISD.ADC) || (opc == X86ISD.SBB))
			{
				let copyTo = mDAG.GetCopyToReg(inputChain, node, Register(X86.EFLAGS), storedVal[2], SDValue());
				SDValue[?] ops = .(baseValue, scale, index, disp, segment, operand, copyTo, copyTo.GetValue(1));
				result = mDAG.GetMachineNode(newOpc, node, MVT.i32, MVT.Other, ops);
			}
			else
			{
				SDValue[?] ops = .(baseValue, scale, index, disp, segment, operand, inputChain);
				result = mDAG.GetMachineNode(newOpc, node, MVT.i32, MVT.Other, ops);
			}
		default:
			Runtime.FatalError("Invalid opcode!");
		}
		MachineMemOperand[?] memOps = .(storeNode.mMMO, loadNode.mMMO);
		mDAG.SetNodeMemRefs(result, memOps);
		// Update Load Chain uses as well.
		ReplaceUses(SDValue(loadNode, 1), SDValue(result, 1));
		ReplaceUses(SDValue(storeNode, 0), SDValue(result, 1));
		ReplaceUses(SDValue(storedVal.mNode, 1), SDValue(result, 0));
		mDAG.RemoveDeadNode(node);
		return true;
	}

	/// See if this is an  X & Mask  that we can match to BEXTR/BZHI.
	/// Where Mask is one of the following patterns:
	///   a) x &  (1 << nbits) - 1
	///   b) x & ~(-1 << nbits)
	///   c) x &  (-1 >> (32 - y))
	///   d) x << (32 - y) >> (32 - y)
	///   e) (1 << nbits) - 1
	bool MatchBitExtract(SDNode node)
	{
		// BEXTR is BMI instruction, BZHI is BMI2 instruction. We need at least one.
		if (!mSubtarget.HasBMI && !mSubtarget.HasBMI2)
			return false;
		let nvt = node.GetSimpleType(0);
		// Only supported for 32 and 64 bits.
		if ((nvt != MVT.i32) && (nvt != MVT.i64))
			return false;
		SDValue nBits = default;
		bool negateNBits = false;
		// If we have BMI2's BZHI, we are ok with muti-use patterns.
		// Else, if we only have BMI1's BEXTR, we require one-use.
		let allowExtraUsesByDefault = mSubtarget.HasBMI2;
		bool CheckUses(SDValue op, int nUses, bool? allowExtraUses) => (allowExtraUses ?? allowExtraUsesByDefault) ||
			op.mNode.HasNUsesOfValue(nUses, op.mResNo);
		bool CheckOneUse(SDValue op, bool? allowExtraUses = null) => CheckUses(op, 1, allowExtraUses);
		bool CheckTwoUse(SDValue op, bool? allowExtraUses = null) => CheckUses(op, 2, allowExtraUses);
		SDValue PeekThroughOneUseTruncation(SDValue v)
		{
			var v;
			if ((v.mNode.mOpcode == ISD.TRUNCATE) && CheckOneUse(v))
				v = v[0];
			return v;
		}
		// a) x & ((1 << nbits) + (-1))
		bool MatchPatternA(SDValue mask)
		{
			// Match `add`. Must only have one use!
			if ((mask.mNode.mOpcode != ISD.ADD) || !CheckOneUse(mask))
				return false;
			// We should be adding all-ones constant (i.e. subtracting one.)
			if (!SDPattern.IsAllOnesConstant(mask.mNode[1]))
				return false;
			// Match `1 << nbits`. Might be truncated. Must only have one use!
			let m0 = PeekThroughOneUseTruncation(mask.mNode[0]);
			if ((m0.mNode.mOpcode != ISD.SHL) || !CheckOneUse(m0))
				return false;
			if (!SDPattern.IsOneConstant(m0.mNode[0]))
				return false;
			nBits = m0.mNode[1];
			negateNBits = false;
			return true;
		}
		bool IsAllOnes(SDValue v)
		{
			var v;
			v = PeekThroughOneUseTruncation(v);
			return mDAG.MaskedValueIsAllOnes(v, APInt.LowBitsSet(v.SimpleType.Bits, nvt.Bits));
		}
		// b) x & ~(-1 << nbits)
		bool MatchPatternB(SDValue mask)
		{
			// Match `~()`. Must only have one use!
			if ((mask.Opcode != ISD.XOR) || !CheckOneUse(mask))
				return false;
			// The -1 only has to be all-ones for the final Node's NVT.
			if (!IsAllOnes(mask.mNode[1]))
				return false;
			// Match `-1 << nbits`. Might be truncated. Must only have one use!
			let m0 = PeekThroughOneUseTruncation(mask.mNode[0]);
			if ((m0.mNode.mOpcode != ISD.SHL) || !CheckOneUse(m0))
				return false;
			// The -1 only has to be all-ones for the final Node's NVT.
			if (!IsAllOnes(m0.mNode[0]))
				return false;
			nBits = m0.mNode[1];
			negateNBits = false;
			return true;
		}
		// Try to match potentially-truncated shift amount as `(bitwidth - y)`,
		// or leave the shift amount as-is, but then we'll have to negate it.
		void CanonicalizeShiftAmt(SDValue shiftAmt, int bitwidth)
		{
			nBits = shiftAmt;
			negateNBits = true;
			// Skip over a truncate of the shift amount, if any.
			if (nBits.Opcode == ISD.TRUNCATE)
				nBits = nBits[0];
			// Try to match the shift amount as (bitwidth - y). It should go away, too.
			// If it doesn't match, that's fine, we'll just negate it ourselves.
			if (nBits.Opcode != ISD.SUB)
				return;
			let v0 = nBits[0].mNode as ConstantSDNode;
			if ((v0 == null) || (v0.ZExtValue != (uint64)bitwidth))
				return;
			nBits = nBits[1];
			negateNBits = false;
		}
		// c) x &  (-1 >> z)  but then we'll have to subtract z from bitwidth
		//   or
		// c) x &  (-1 >> (32 - y))
		bool MatchPatternC(SDValue mask)
		{
			var mask;
			// The mask itself may be truncated.
			mask = PeekThroughOneUseTruncation(mask);
			int bitwidth = mask.SimpleType.Bits;
			// Match `l>>`. Must only have one use!
			if ((mask.Opcode != ISD.SRL) || !CheckOneUse(mask))
				return false;
			// We should be shifting truly all-ones constant.
			if (!SDPattern.IsAllOnesConstant(mask[0]))
				return false;
			let m1 = mask[1];
			// The shift amount should not be used externally.
			if (!CheckOneUse(m1))
				return false;
			CanonicalizeShiftAmt(m1, bitwidth);
			// Pattern c. is non-canonical, and is expanded into pattern d. iff there
			// is no extra use of the mask. Clearly, there was one since we are here.
			// But at the same time, if we need to negate the shift amount,
			// then we don't want the mask to stick around, else it's unprofitable.
			return !negateNBits;
		}
		SDValue x = default;
		// d) x << z >> z  but then we'll have to subtract z from bitwidth
		//   or
		// d) x << (32 - y) >> (32 - y)
		bool MatchPatternD(SDNode node)
		{
			if (node.mOpcode != ISD.SRL)
				return false;
			let n0 = node[0];
			if (n0.mNode.mOpcode != ISD.SHL)
				return false;
			int bitwidth = n0.SimpleType.Bits;
			let n1 = node[1];
			let n01 = n0.mNode[1];
			// Both of the shifts must be by the exact same value.
			if (n1 != n01)
				return false;
			CanonicalizeShiftAmt(n1, bitwidth);
			// There should not be any external uses of the inner shift / shift amount.
			// Note that while we are generally okay with external uses given BMI2,
			// iff we need to negate the shift amount, we are not okay with extra uses.
			let allowExtraUses = allowExtraUsesByDefault && !negateNBits;
			if (!CheckOneUse(n0, allowExtraUses) || !CheckTwoUse(n1, allowExtraUses))
				return false;
			x = n0.mNode[0];
			return true;
		}
		bool MatchLowBitMask(SDValue mask) => MatchPatternA(mask) || MatchPatternB(mask) || MatchPatternC(mask);
		if (node.mOpcode == ISD.AND)
		{
			x = node[0];
			var mask = node[1];
			if (MatchLowBitMask(mask))
			{
				// Great.
			}
			else
			{
				Swap!(ref x, ref mask);
				if (!MatchLowBitMask(mask))
					return false;
			}
		}
		else if (MatchLowBitMask(SDValue(node, 0)))
			x = mDAG.GetAllOnesConstant(node, nvt);
		else if (!MatchPatternD(node))
			return false;
		// If we need to negate the shift amount, require BMI2 BZHI support.
		// It's just too unprofitable for BMI1 BEXTR.
		if (negateNBits && !mSubtarget.HasBMI2)
			return false;
		SDLoc loc = node;
		// Truncate the shift amount.
		nBits = mDAG.GetNode(ISD.TRUNCATE, loc, MVT.i8, nBits);
		InsertDAGNode(mDAG, SDValue(node, 0), nBits);
		// Insert 8-bit NBits into lowest 8 bits of 32-bit register.
		// All the other bits are undefined, we do not care about them.
		let implDef = SDValue(mDAG.GetMachineNode(TargetOpcode.IMPLICIT_DEF, loc, MVT.i32), 0);
		InsertDAGNode(mDAG, SDValue(node, 0), implDef);
		let srIdxVal = mDAG.GetTargetConstant(X86.sub_8bit, loc, MVT.i32);
		InsertDAGNode(mDAG, SDValue(node, 0), srIdxVal);
		nBits = SDValue(mDAG.GetMachineNode(TargetOpcode.INSERT_SUBREG, loc, MVT.i32, implDef, nBits, srIdxVal), 0);
		InsertDAGNode(mDAG, SDValue(node, 0), nBits);
		// We might have matched the amount of high bits to be cleared,
		// but we want the amount of low bits to be kept, so negate it then.
		if (negateNBits)
		{
			let bitWidthC = mDAG.GetConstant((uint64)nvt.Bits, loc, MVT.i32);
			InsertDAGNode(mDAG, SDValue(node, 0), bitWidthC);
			nBits = mDAG.GetNode(ISD.SUB, loc, MVT.i32, bitWidthC, nBits);
			InsertDAGNode(mDAG, SDValue(node, 0), nBits);
		}
		if (mSubtarget.HasBMI2)
		{
			// Great, just emit the BZHI..
			if (nvt != MVT.i32)
			{
				// But have to place the bit count into the wide-enough register first.
				nBits = mDAG.GetNode(ISD.ANY_EXTEND, loc, nvt, nBits);
				InsertDAGNode(mDAG, SDValue(node, 0), nBits);
			}
			let extract = mDAG.GetNode(X86ISD.BZHI, loc, nvt, x, nBits);
			ReplaceNode(node, extract.mNode);
			SelectCode(extract.mNode);
			return true;
		}
		// Else, if we do *NOT* have BMI2, let's find out if the if the 'X' is
		// *logically* shifted (potentially with one-use trunc inbetween),
		// and the truncation was the only use of the shift,
		// and if so look past one-use truncation.
		{
			let realX = PeekThroughOneUseTruncation(x);
			// FIXME: only if the shift is one-use?
			if ((realX != x) && (realX.Opcode == ISD.SRL))
				x = realX;
		}
		let xvt = x.SimpleType;
		// Else, emitting BEXTR requires one more step.
		// The 'control' of BEXTR has the pattern of:
		// [15...8 bit][ 7...0 bit] location
		// [ bit count][     shift] name
		// I.e. 0b000000011'00000001 means  (x >> 0b1) & 0b11
		// Shift NBits left by 8 bits, thus producing 'control'.
		// This makes the low 8 bits to be zero.
		let c8 = mDAG.GetConstant(8, loc, MVT.i8);
		InsertDAGNode(mDAG, SDValue(node, 0), c8);
		var control = mDAG.GetNode(ISD.SHL, loc, MVT.i32, nBits, c8);
		InsertDAGNode(mDAG, SDValue(node, 0), control);
		// If the 'X' is *logically* shifted, we can fold that shift into 'control'.
		// FIXME: only if the shift is one-use?
		if (x.Opcode == ISD.SRL)
		{
			var shiftAmt = x[1];
			x = x[0];
			// Now, *zero*-extend the shift amount. The bits 8...15 *must* be zero!
			// We could zext to i16 in some form, but we intentionally don't do that.
			let origShiftAmt = shiftAmt;
			shiftAmt = mDAG.GetNode(ISD.ZERO_EXTEND, loc, MVT.i32, shiftAmt);
			InsertDAGNode(mDAG, origShiftAmt, shiftAmt);
			// And now 'or' these low 8 bits of shift amount into the 'control'.
			control = mDAG.GetNode(ISD.OR, loc, MVT.i32, control, shiftAmt);
			InsertDAGNode(mDAG, SDValue(node, 0), control);
		}
		// But have to place the 'control' into the wide-enough register first.
		if (xvt != MVT.i32)
		{
			control = mDAG.GetNode(ISD.ANY_EXTEND, loc, xvt, control);
			InsertDAGNode(mDAG, SDValue(node, 0), control);
		}
		// And finally, form the BEXTR itself.
		var extract = mDAG.GetNode(X86ISD.BEXTR, loc, xvt, x, control);
		// The 'X' was originally truncated. Do that now.
		if (xvt != nvt)
		{
			InsertDAGNode(mDAG, SDValue(node, 0), extract);
			extract = mDAG.GetNode(ISD.TRUNCATE, loc, nvt, extract);
		}
		ReplaceNode(node, extract.mNode);
		SelectCode(extract.mNode);
		return true;
	}

	/// See if this is an (X >> C1) & C2 that we can match to BEXTR/BEXTRI.
	MachineSDNode MatchBEXTRFromAndImm(SDNode node)
	{
		let nvt = node.GetSimpleType(0);
		SDLoc loc = node;
		let n0 = node[0];
		var n1 = node[1];
		// If we have TBM we can use an immediate for the control. If we have BMI
		// we should only do this if the BEXTR instruction is implemented well.
		// Otherwise moving the control into a register makes this more costly.
		// TODO: Maybe load folding, greater than 32-bit masks, or a guarantee of LICM
		// hoisting the move immediate would make it worthwhile with a less optimal
		// BEXTR?
		let preferBEXTR = mSubtarget.HasTBM || (mSubtarget.HasBMI && mSubtarget.HasFastBEXTR);
		if (!preferBEXTR && !mSubtarget.HasBMI2)
			return null;
		// Must have a shift right.
		if ((n0.mNode.mOpcode != ISD.SRL) && (n0.mNode.mOpcode != ISD.SRA))
			return null;
		// Shift can't have additional users.
		if (!n0.mNode.HasOneUse)
			return null;
		// Only supported for 32 and 64 bits.
		if ((nvt != MVT.i32) && (nvt != MVT.i64))
			return null;
		// Shift amount and RHS of and must be constant.
		let maskCst = n1.mNode as ConstantSDNode;
		let shiftCst = n0.mNode[1].mNode as ConstantSDNode;
		if ((maskCst == null) || (shiftCst == null))
			return null;
		// And RHS must be a mask.
		let mask = maskCst.ZExtValue;
		if (!MathExtras.IsMask(mask))
			return null;
		let shift = shiftCst.ZExtValue;
		uint64 maskSize = (uint64)MathExtras.PopCount(mask);
		// Don't interfere with something that can be handled by extracting AH.
		// TODO: If we are able to fold a load, BEXTR might still be better than AH.
		if ((shift == 8) && (maskSize == 8))
			return null;
		// Make sure we are only using bits that were in the original value, not
		// shifted in.
		if ((shift + maskSize) > (uint64)nvt.Bits)
			return null;
		// BZHI, if available, is always fast, unlike BEXTR. But even if we decide
		// that we can't use BEXTR, it is only worthwhile using BZHI if the mask
		// does not fit into 32 bits. Load folding is not a sufficient reason.
		if (!preferBEXTR && (maskSize <= 32))
			return null;
		SDValue control = default;
		int32 rOpc = 0;
		int32 mOpc = 0;
		if (!preferBEXTR)
		{
			// If we can't make use of BEXTR then we can't fuse shift+mask stages.
			// Let's perform the mask first, and apply shift later. Note that we need to
			// widen the mask to account for the fact that we'll apply shift afterwards!
			control = mDAG.GetTargetConstant(shift + maskSize, loc, nvt);
			rOpc = (nvt == MVT.i64) ? (mSubtarget.HasEGPR ? X86.BZHI64rr_EVEX : X86.BZHI64rr) : (mSubtarget.HasEGPR ? X86.BZHI32rr_EVEX : X86.BZHI32rr);
			mOpc = (nvt == MVT.i64) ? (mSubtarget.HasEGPR ? X86.BZHI64rm_EVEX : X86.BZHI64rm) : (mSubtarget.HasEGPR ? X86.BZHI32rm_EVEX : X86.BZHI32rm);
			int32 newOpc = (nvt == MVT.i64) ? X86.MOV32ri64 : X86.MOV32ri;
			control = SDValue(mDAG.GetMachineNode(newOpc, loc, nvt, control), 0);
		}
		else
		{
			// The 'control' of BEXTR has the pattern of:
			// [15...8 bit][ 7...0 bit] location
			// [ bit count][     shift] name
			// I.e. 0b000000011'00000001 means  (x >> 0b1) & 0b11
			control = mDAG.GetTargetConstant(shift | (maskSize << 8), loc, nvt);
			if (mSubtarget.HasTBM)
			{
				rOpc = (nvt == MVT.i64) ? X86.BEXTRI64ri : X86.BEXTRI32ri;
				mOpc = (nvt == MVT.i64) ? X86.BEXTRI64mi : X86.BEXTRI32mi;
			}
			else
			{
				// BMI requires the immediate to placed in a register.
				rOpc = (nvt == MVT.i64) ? (mSubtarget.HasEGPR ? X86.BEXTR64rr_EVEX : X86.BEXTR64rr) : (mSubtarget.HasEGPR ? X86.BEXTR32rr_EVEX : X86.BEXTR32rr);
				mOpc = (nvt == MVT.i64) ? (mSubtarget.HasEGPR ? X86.BEXTR64rm_EVEX : X86.BEXTR64rm) : (mSubtarget.HasEGPR ? X86.BEXTR32rm_EVEX : X86.BEXTR32rm);
				int32 newOpc = (nvt == MVT.i64) ? X86.MOV32ri64 : X86.MOV32ri;
				control = SDValue(mDAG.GetMachineNode(newOpc, loc, nvt, control), 0);
			}
		}
		MachineSDNode newNode = null;
		var input = n0.mNode[0];
		SDValue tmp0 = default;
		SDValue tmp1 = default;
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		SDValue tmp4 = default;
		if (TryFoldLoad(node, n0.mNode, input, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4))
		{
			SDValue[?] ops = .(tmp0, tmp1, tmp2, tmp3, tmp4, control, input[0]);
			let vts = mDAG.GetVTList(nvt, MVT.i32, MVT.Other);
			newNode = mDAG.GetMachineNode(mOpc, loc, vts, ops);
			// Update the chain.
			ReplaceUses(input.GetValue(1), SDValue(newNode, 2));
			// Record the mem-refs
			mDAG.SetNodeMemRefs(newNode, MachineMemOperand[?](((LoadSDNode)input.mNode).mMMO));
		}
		else
			newNode = mDAG.GetMachineNode(rOpc, loc, nvt, MVT.i32, input, control);
		if (!preferBEXTR)
		{
			// We still need to apply the shift.
			let shAmt = mDAG.GetTargetConstant(shift, loc, nvt);
			int32 newOpc = (nvt == MVT.i64) ? (mSubtarget.HasNDD ? X86.SHR64ri_ND : X86.SHR64ri) : (mSubtarget.HasNDD ? X86.SHR32ri_ND : X86.SHR32ri);
			newNode = mDAG.GetMachineNode(newOpc, loc, nvt, SDValue(newNode, 0), shAmt);
		}
		return newNode;
	}

	/// Emit a PCMISTR(I/M) instruction.
	MachineSDNode EmitPCMPISTR(int32 rOpc, int32 mOpc, bool mayFoldLoad, SDLoc loc, MVT type, SDNode node)
	{
		let n0 = node[0];
		var n1 = node[1];
		var imm = node[2];
		let val = ((ConstantSDNode)imm.mNode).mValue;
		imm = mDAG.GetTargetConstant(val.mValue, node, imm.Type);
		// Try to fold a load. No need to check alignment.
		SDValue tmp0 = default;
		SDValue tmp1 = default;
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		SDValue tmp4 = default;
		if (mayFoldLoad && TryFoldLoad(node, n1, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4))
		{
			SDValue[?] ops = .(n0, tmp0, tmp1, tmp2, tmp3, tmp4, imm, n1[0]);
			let vts = mDAG.GetVTList(type, MVT.i32, MVT.Other);
			let cNode = mDAG.GetMachineNode(mOpc, loc, vts, ops);
			// Update the chain.
			ReplaceUses(n1.GetValue(1), SDValue(cNode, 2));
			// Record the mem-refs
			mDAG.SetNodeMemRefs(cNode, MachineMemOperand[?](((LoadSDNode)n1.mNode).mMMO));
			return cNode;
		}
		SDValue[?] ops = .(n0, n1, imm);
		let vts = mDAG.GetVTList(type, MVT.i32);
		let cNode = mDAG.GetMachineNode(rOpc, loc, vts, ops);
		return cNode;
	}

	/// Emit a PCMESTR(I/M) instruction. Also return the Glue result in case we need
	/// to emit a second instruction after this one. This is needed since we have two
	/// copyToReg nodes glued before this and we need to continue that glue through.
	MachineSDNode EmitPCMPESTR(int32 rOpc, int32 mOpc, bool mayFoldLoad, SDLoc loc, MVT type, SDNode node, ref SDValue inGlue)
	{
		let n0 = node[0];
		var n2 = node[2];
		var imm = node[4];
		let val = ((ConstantSDNode)imm.mNode).mValue;
		imm = mDAG.GetTargetConstant(val.mValue, node, imm.Type);
		// Try to fold a load. No need to check alignment.
		SDValue tmp0 = default;
		SDValue tmp1 = default;
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		SDValue tmp4 = default;
		if (mayFoldLoad && TryFoldLoad(node, n2, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4))
		{
			SDValue[?] ops = .(n0, tmp0, tmp1, tmp2, tmp3, tmp4, imm, n2[0], inGlue);
			let vts = mDAG.GetVTList(type, MVT.i32, MVT.Other, MVT.Glue);
			let cNode = mDAG.GetMachineNode(mOpc, loc, vts, ops);
			inGlue = SDValue(cNode, 3);
			// Update the chain.
			ReplaceUses(n2.GetValue(1), SDValue(cNode, 2));
			// Record the mem-refs
			mDAG.SetNodeMemRefs(cNode, MachineMemOperand[?](((LoadSDNode)n2.mNode).mMMO));
			return cNode;
		}
		SDValue[?] ops = .(n0, n2, imm, inGlue);
		let vts = mDAG.GetVTList(type, MVT.i32, MVT.Glue);
		let cNode = mDAG.GetMachineNode(rOpc, loc, vts, ops);
		inGlue = SDValue(cNode, 2);
		return cNode;
	}

	bool TryShiftAmountMod(SDNode n)
	{
		let type = n.GetType(0);
		// Only handle scalar shifts.
		if (type.IsVector)
			return false;
		// Narrower shifts only mask to 5 bits in hardware.
		int size = (type == MVT.i64) ? 64 : 32;
		let origShiftAmt = n[1];
		var shiftAmt = origShiftAmt;
		SDLoc loc = n;
		// Skip over a truncate of the shift amount.
		if (shiftAmt.mNode.mOpcode == ISD.TRUNCATE)
			shiftAmt = shiftAmt.mNode[0];
		// This function is called after X86DAGToDAGISel::matchBitExtract(),
		// so we are not afraid that we might mess up BZHI/BEXTR pattern.
		SDValue newShiftAmt = default;
		if ((shiftAmt.mNode.mOpcode == ISD.ADD) || (shiftAmt.mNode.mOpcode == ISD.SUB) || (shiftAmt.mNode.mOpcode == ISD.XOR))
		{
			var add0 = shiftAmt.mNode[0];
			var add1 = shiftAmt.mNode[1];
			let add0C = add0.mNode as ConstantSDNode;
			let add1C = add1.mNode as ConstantSDNode;
			// If we are shifting by X+/-/^N where N == 0 mod Size, then just shift by X
			// to avoid the ADD/SUB/XOR.
			if ((add1C != null) && (add1C.APIntValue.URem((uint64)size) == 0))
				newShiftAmt = add0;
			else if ((shiftAmt.mNode.mOpcode != ISD.ADD) && shiftAmt.HasOneUse && (((add0C != null) &&
				(add0C.APIntValue.URem((uint64)size) == (uint64)(size - 1))) || ((add1C != null) && (add1C.APIntValue.URem((uint64)size) == (uint64)(size - 1)))))
			{
				// If we are doing a NOT on just the lower bits with (Size*N-1) -/^ X
				// we can replace it with a NOT. In the XOR case it may save some code
				// size, in the SUB case it also may save a move.
				// We can only do N-X, not X-N
				if ((shiftAmt.mNode.mOpcode == ISD.SUB) && (add0C == null))
					return false;
				let opVT = shiftAmt.Type;
				let allOnes = mDAG.GetAllOnesConstant(loc, opVT);
				newShiftAmt = mDAG.GetNode(ISD.XOR, loc, opVT, (add0C == null) ? add0 : add1, allOnes);
				InsertDAGNode(mDAG, origShiftAmt, allOnes);
				InsertDAGNode(mDAG, origShiftAmt, newShiftAmt);
				// If we are shifting by N-X where N == 0 mod Size, then just shift by
				// -X to generate a NEG instead of a SUB of a constant.
			}
			else if ((shiftAmt.mNode.mOpcode == ISD.SUB) && (add0C != null) && (add0C.ZExtValue != 0))
			{
				var subVT = shiftAmt.Type;
				SDValue x = default;
				if ((add0C.ZExtValue % (uint64)size) == 0)
					x = add1;
				else if (shiftAmt.HasOneUse && (size == 64) && ((add0C.ZExtValue % 32) == 0))
				{
					// We have a 64-bit shift by (n*32-x), turn it into -(x+n*32).
					// This is mainly beneficial if we already compute (x+n*32).
					if (add1.Opcode == ISD.TRUNCATE)
					{
						add1 = add1[0];
						subVT = add1.Type;
					}
					if (add0.Type != subVT)
					{
						add0 = mDAG.GetZExtOrTrunc(add0, loc, subVT);
						InsertDAGNode(mDAG, origShiftAmt, add0);
					}
					x = mDAG.GetNode(ISD.ADD, loc, subVT, add1, add0);
					InsertDAGNode(mDAG, origShiftAmt, x);
				}
				else
					return false;
				// Insert a negate op.
				// TODO: This isn't guaranteed to replace the sub if there is a logic cone
				// that uses it that's not a shift.
				let zero = mDAG.GetConstant(0, loc, subVT);
				let neg = mDAG.GetNode(ISD.SUB, loc, subVT, zero, x);
				newShiftAmt = neg;
				// Insert these operands into a valid topological order so they can
				// get selected independently.
				InsertDAGNode(mDAG, origShiftAmt, zero);
				InsertDAGNode(mDAG, origShiftAmt, neg);
			}
			else
				return false;
		}
		else
			return false;
		if (newShiftAmt.Type != MVT.i8)
		{
			// Need to truncate the shift amount.
			newShiftAmt = mDAG.GetNode(ISD.TRUNCATE, loc, MVT.i8, newShiftAmt);
			// Add to a correct topological ordering.
			InsertDAGNode(mDAG, origShiftAmt, newShiftAmt);
		}
		// Insert a new mask to keep the shift amount legal. This should be removed
		// by isel patterns.
		newShiftAmt = mDAG.GetNode(ISD.AND, loc, MVT.i8, newShiftAmt, mDAG.GetConstant((uint64)(size - 1), loc, MVT.i8));
		// Place in a correct topological ordering.
		InsertDAGNode(mDAG, origShiftAmt, newShiftAmt);
		let updatedNode = mDAG.UpdateNodeOperands(n, n[0], newShiftAmt);
		if (updatedNode != n)
		{
			// If we found an existing node, we should replace ourselves with that node
			// and wait for it to be selected after its other users.
			ReplaceNode(n, updatedNode);
			return true;
		}
		// If the original shift amount is now dead, delete it so that we don't run
		// it through isel.
		if (origShiftAmt.mNode.UseEmpty)
			mDAG.RemoveDeadNode(origShiftAmt.mNode);
		// Now that we've optimized the shift amount, defer to normal isel to get
		// load folding and legacy vs BMI2 selection without repeating it here.
		SelectCode(n);
		return true;
	}

	bool TryShrinkShlLogicImm(SDNode n)
	{
		let nvt = n.GetSimpleType(0);
		int32 opcode = n.mOpcode;
		SDLoc loc = n;
		// For operations of the form (x << C1) op C2, check if we can use a smaller
		// encoding for C2 by transforming it into (x op (C2>>C1)) << C1.
		var shift = n[0];
		var n1 = n[1];
		let cst = n1.mNode as ConstantSDNode;
		if (cst == null)
			return false;
		let val = cst.SExtValue;
		// If we have an any_extend feeding the AND, look through it to see if there
		// is a shift behind it. But only if the AND doesn't use the extended bits.
		// FIXME: Generalize this to other ANY_EXTEND than i32 to i64?
		var foundAnyExtend = false;
		if ((shift.Opcode == ISD.ANY_EXTEND) && shift.HasOneUse && (shift[0].SimpleType == MVT.i32) && MathExtras.IsUIntN(32, ((uint64)val)))
		{
			foundAnyExtend = true;
			shift = shift[0];
		}
		if ((shift.Opcode != ISD.SHL) || !shift.HasOneUse)
			return false;
		// i8 is unshrinkable, i16 should be promoted to i32.
		if ((nvt != MVT.i32) && (nvt != MVT.i64))
			return false;
		let shlCst = shift[1].mNode as ConstantSDNode;
		if (shlCst == null)
			return false;
		let shAmt = shlCst.ZExtValue;
		// Make sure that we don't change the operation by removing bits.
		// This only matters for OR and XOR, AND is unaffected.
		uint64 removedBitsMask = (((uint64)1) << shAmt) - 1;
		if ((opcode != ISD.AND) && (((uint64)val & removedBitsMask) != 0))
			return false;
		// Check the minimum bitwidth for the new constant.
		// TODO: Using 16 and 8 bit operations is also possible for or32 & xor32.
		bool CanShrinkImmediate(ref int64 shiftedVal)
		{
			if (opcode == ISD.AND)
			{
				// AND32ri is the same as AND64ri32 with zext imm.
				// Try this before sign extended immediates below.
				shiftedVal = (int64)(((uint64)val) >> shAmt);
				if ((nvt == MVT.i64) && !MathExtras.IsUIntN(32, ((uint64)val)) && MathExtras.IsUIntN(32, ((uint64)shiftedVal)))
					return true;
				// Also swap order when the AND can become MOVZX.
				if ((shiftedVal == 255) || (shiftedVal == 65535))
					return true;
			}
			shiftedVal = val >> shAmt;
			if ((!MathExtras.IsIntN(8, val) && MathExtras.IsIntN(8, shiftedVal)) || (!MathExtras.IsIntN(32, val) && MathExtras.IsIntN(32, shiftedVal)))
				return true;
			if (opcode != ISD.AND)
			{
				// MOV32ri+OR64r/XOR64r is cheaper than MOV64ri64+OR64rr/XOR64rr
				shiftedVal = (int64)(((uint64)val) >> shAmt);
				if ((nvt == MVT.i64) && !MathExtras.IsUIntN(32, ((uint64)val)) && MathExtras.IsUIntN(32, ((uint64)shiftedVal)))
					return true;
			}
			return false;
		}
		int64 shiftedVal = 0;
		if (!CanShrinkImmediate(ref shiftedVal))
			return false;
		// Ok, we can reorder to get a smaller immediate.
		// But, its possible the original immediate allowed an AND to become MOVZX.
		// Doing this late due to avoid the MakedValueIsZero call as late as
		// possible.
		if (opcode == ISD.AND)
		{
			// Find the smallest zext this could possibly be.
			var zExtWidth = cst.APIntValue.ActiveBits;
			zExtWidth = MathExtras.PowerOf2Ceil(Math.Max(zExtWidth, 8));
			// Figure out which bits need to be zero to achieve that mask.
			var neededMask = APInt.LowBitsSet(nvt.Bits, zExtWidth);
			neededMask &= ~cst.APIntValue;
			if (mDAG.MaskedValueIsZero(n[0], neededMask))
				return false;
		}
		var x = shift[0];
		if (foundAnyExtend)
		{
			let newX = mDAG.GetNode(ISD.ANY_EXTEND, loc, nvt, x);
			InsertDAGNode(mDAG, SDValue(n, 0), newX);
			x = newX;
		}
		let newCst = mDAG.GetSignedConstant(shiftedVal, loc, nvt);
		InsertDAGNode(mDAG, SDValue(n, 0), newCst);
		let newBinOp = mDAG.GetNode(opcode, loc, nvt, x, newCst);
		InsertDAGNode(mDAG, SDValue(n, 0), newBinOp);
		let newSHL = mDAG.GetNode(ISD.SHL, loc, nvt, newBinOp, shift[1]);
		ReplaceNode(n, newSHL.mNode);
		SelectCode(newSHL.mNode);
		return true;
	}

	bool MatchVPTERNLOG(SDNode root, SDNode parentA, SDNode parentB, SDNode parentC, SDValue a, SDValue b, SDValue c, uint8 imm)
	{
		var a;
		var b;
		var c;
		var imm;
		bool TryFoldLoadOrBCast(SDNode root, SDNode p, ref SDValue l, ref SDValue baseValue, ref SDValue scale, ref SDValue index, ref SDValue disp, ref SDValue segment)
		{
			var p;
			if (TryFoldLoad(root, p, l, ref baseValue, ref scale, ref index, ref disp, ref segment))
				return true;
			// Not a load, check for broadcast which may be behind a bitcast.
			if ((l.Opcode == ISD.BITCAST) && l.HasOneUse)
			{
				p = l.mNode;
				l = l[0];
			}
			if (l.Opcode != X86ISD.VBROADCAST_LOAD)
				return false;
			// Only 32 and 64 bit broadcasts are supported.
			let memIntr = (MemIntrinsicSDNode)l.mNode;
			int size = memIntr.mMemoryVT.Bits;
			if ((size != 32) && (size != 64))
				return false;
			return TryFoldBroadcast(root, p, l, ref baseValue, ref scale, ref index, ref disp, ref segment);
		}
		var foldedLoad = false;
		SDValue tmp0 = default;
		SDValue tmp1 = default;
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		SDValue tmp4 = default;
		if (TryFoldLoadOrBCast(root, parentC, ref c, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4))
			foldedLoad = true;
		else if (TryFoldLoadOrBCast(root, parentA, ref a, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4))
		{
			foldedLoad = true;
			Swap!(ref a, ref c);
			// Swap bits 1/4 and 3/6.
			let oldImm = imm;
			imm = oldImm & 0xa5;
			if ((oldImm & 0x02) != 0)
				imm |= 0x10;
			if ((oldImm & 0x10) != 0)
				imm |= 0x02;
			if ((oldImm & 0x08) != 0)
				imm |= 0x40;
			if ((oldImm & 0x40) != 0)
				imm |= 0x08;
		}
		else if (TryFoldLoadOrBCast(root, parentB, ref b, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4))
		{
			foldedLoad = true;
			Swap!(ref b, ref c);
			// Swap bits 1/2 and 5/6.
			let oldImm = imm;
			imm = oldImm & 0x99;
			if ((oldImm & 0x02) != 0)
				imm |= 0x04;
			if ((oldImm & 0x04) != 0)
				imm |= 0x02;
			if ((oldImm & 0x20) != 0)
				imm |= 0x40;
			if ((oldImm & 0x40) != 0)
				imm |= 0x20;
		}
		SDLoc loc = root;
		let tImm = mDAG.GetTargetConstant(imm, loc, MVT.i8);
		let nvt = root.GetSimpleType(0);
		MachineSDNode mNode = null;
		if (foldedLoad)
		{
			let vts = mDAG.GetVTList(nvt, MVT.Other);
			int32 opc = 0;
			if (c.Opcode == X86ISD.VBROADCAST_LOAD)
			{
				let memIntr = (MemIntrinsicSDNode)c.mNode;
				int eltSize = memIntr.mMemoryVT.Bits;
				let useD = eltSize == 32;
				if (nvt.Is128BitVector)
					opc = useD ? X86.VPTERNLOGDZ128rmbi : X86.VPTERNLOGQZ128rmbi;
				else if (nvt.Is256BitVector)
					opc = useD ? X86.VPTERNLOGDZ256rmbi : X86.VPTERNLOGQZ256rmbi;
				else if (nvt.Is512BitVector)
					opc = useD ? X86.VPTERNLOGDZrmbi : X86.VPTERNLOGQZrmbi;
				else
					Runtime.FatalError("Unexpected vector size!");
			}
			else
			{
				let useD = nvt.Scalar == MVT.i32;
				if (nvt.Is128BitVector)
					opc = useD ? X86.VPTERNLOGDZ128rmi : X86.VPTERNLOGQZ128rmi;
				else if (nvt.Is256BitVector)
					opc = useD ? X86.VPTERNLOGDZ256rmi : X86.VPTERNLOGQZ256rmi;
				else if (nvt.Is512BitVector)
					opc = useD ? X86.VPTERNLOGDZrmi : X86.VPTERNLOGQZrmi;
				else
					Runtime.FatalError("Unexpected vector size!");
			}
			SDValue[?] ops = .(a, b, tmp0, tmp1, tmp2, tmp3, tmp4, tImm, c[0]);
			mNode = mDAG.GetMachineNode(opc, loc, vts, ops);
			// Update the chain.
			ReplaceUses(c.GetValue(1), SDValue(mNode, 1));
			// Record the mem-refs
			mDAG.SetNodeMemRefs(mNode, MachineMemOperand[?](((MemSDNode)c.mNode).mMMO));
		}
		else
		{
			let useD = nvt.Scalar == MVT.i32;
			int32 opc = 0;
			if (nvt.Is128BitVector)
				opc = useD ? X86.VPTERNLOGDZ128rri : X86.VPTERNLOGQZ128rri;
			else if (nvt.Is256BitVector)
				opc = useD ? X86.VPTERNLOGDZ256rri : X86.VPTERNLOGQZ256rri;
			else if (nvt.Is512BitVector)
				opc = useD ? X86.VPTERNLOGDZrri : X86.VPTERNLOGQZrri;
			else
				Runtime.FatalError("Unexpected vector size!");
			mNode = mDAG.GetMachineNode(opc, loc, nvt, SDValue[?](a, b, c, tImm));
		}
		ReplaceUses(SDValue(root, 0), SDValue(mNode, 0));
		mDAG.RemoveDeadNode(root);
		return true;
	}

	/// Try to match two logic ops to a VPTERNLOG.
	/// FIXME: Handle more complex patterns that use an operand more than once?
	bool TryVPTERNLOG(SDNode n)
	{
		var n;
		let nvt = n.GetSimpleType(0);
		// Make sure we support VPTERNLOG.
		if (!nvt.IsVector || !mSubtarget.HasAVX512 || (nvt.Scalar == MVT.i1))
			return false;
		// We need VLX for 128/256-bit.
		if (!(mSubtarget.HasVLX || nvt.Is512BitVector))
			return false;
		SDValue GetFoldableLogicOp(SDValue op)
		{
			var op;
			// Peek through single use bitcast.
			if ((op.Opcode == ISD.BITCAST) && op.HasOneUse)
				op = op[0];
			if (!op.HasOneUse)
				return default;
			int32 opc = op.Opcode;
			if ((opc == ISD.AND) || (opc == ISD.OR) || (opc == ISD.XOR) || (opc == X86ISD.ANDNP))
				return op;
			return default;
		}
		SDValue n0 = default;
		SDValue n1 = default;
		SDValue a = default;
		SDValue foldableOp = default;
		// Identify and (optionally) peel an outer NOT that wraps a pure logic tree
		SDValue TryPeelOuterNotWrappingLogic(SDNode op)
		{
			if ((op.mOpcode == ISD.XOR) && op.HasOneUse && SDPattern.IsBuildVectorAllOnes(op[1].mNode))
			{
				let innerOp = GetFoldableLogicOp(op[0]);
				if (!innerOp.IsValid)
					return default;
				n0 = innerOp[0];
				n1 = innerOp[1];
				if ((foldableOp = GetFoldableLogicOp(n1)).IsValid)
				{
					a = n0;
					return innerOp;
				}
				if ((foldableOp = GetFoldableLogicOp(n0)).IsValid)
				{
					a = n1;
					return innerOp;
				}
			}
			return default;
		}
		var peeledOuterNot = false;
		let oriN = n;
		let innerOp = TryPeelOuterNotWrappingLogic(n);
		if (innerOp.IsValid)
		{
			peeledOuterNot = true;
			n = innerOp.mNode;
		}
		else
		{
			n0 = n[0];
			n1 = n[1];
			if ((foldableOp = GetFoldableLogicOp(n1)).IsValid)
				a = n0;
			else if ((foldableOp = GetFoldableLogicOp(n0)).IsValid)
				a = n1;
			else
				return false;
		}
		var b = foldableOp[0];
		var c = foldableOp[1];
		var parentA = n;
		var parentB = foldableOp.mNode;
		var parentC = foldableOp.mNode;
		// We can build the appropriate control immediate by performing the logic
		// operation we're matching using these constants for A, B, and C.
		uint8 ternlogMagicA = 0xf0;
		uint8 ternlogMagicB = 0xcc;
		uint8 ternlogMagicC = 0xaa;
		// Some of the inputs may be inverted, peek through them and invert the
		// magic values accordingly.
		// TODO: There may be a bitcast before the xor that we should peek through.
		void PeekThroughNot(ref SDValue op, ref SDNode parent, ref uint8 magic)
		{
			if ((op.Opcode == ISD.XOR) && op.HasOneUse && SDPattern.IsBuildVectorAllOnes(op[1].mNode))
			{
				magic = ~magic;
				parent = op.mNode;
				op = op[0];
			}
		}
		PeekThroughNot(ref a, ref parentA, ref ternlogMagicA);
		PeekThroughNot(ref b, ref parentB, ref ternlogMagicB);
		PeekThroughNot(ref c, ref parentC, ref ternlogMagicC);
		uint8 imm = 0;
		switch (foldableOp.Opcode)
		{
		case ISD.AND:
			imm = (uint8)(ternlogMagicB & ternlogMagicC);
		case ISD.OR:
			imm = (uint8)(ternlogMagicB | ternlogMagicC);
		case ISD.XOR:
			imm = (uint8)(ternlogMagicB ^ ternlogMagicC);
		case X86ISD.ANDNP:
			imm = (uint8)(~ternlogMagicB & ternlogMagicC);
		default:
			Runtime.FatalError("Unexpected opcode!");
		}
		switch (n.mOpcode)
		{
		case X86ISD.ANDNP:
			if (a == n0)
				imm &= ~ternlogMagicA;
			else
				imm = (uint8)(~imm & ternlogMagicA);
		case ISD.AND:
			imm &= ternlogMagicA;
		case ISD.OR:
			imm |= ternlogMagicA;
		case ISD.XOR:
			imm ^= ternlogMagicA;
		default:
			Runtime.FatalError("Unexpected opcode!");
		}
		if (peeledOuterNot)
			imm = ~imm;
		return MatchVPTERNLOG(oriN, parentA, parentB, parentC, a, b, c, imm);
	}

	/// If the high bits of an 'and' operand are known zero, try setting the
	/// high bits of an 'and' constant operand to produce a smaller encoding by
	/// creating a small, sign-extended negative immediate rather than a large
	/// positive one. This reverses a transform in SimplifyDemandedBits that
	/// shrinks mask constants by clearing bits. There is also a possibility that
	/// the 'and' mask can be made -1, so the 'and' itself is unnecessary. In that
	/// case, just replace the 'and'. Return 'true' if the node is replaced.
	bool ShrinkAndImmediate(SDNode and)
	{
		// i8 is unshrinkable, i16 should be promoted to i32, and vector ops don't
		// have immediate operands.
		let type = and.GetSimpleType(0);
		if ((type != MVT.i32) && (type != MVT.i64))
			return false;
		let and1C = and[1].mNode as ConstantSDNode;
		if (and1C == null)
			return false;
		// Bail out if the mask constant is already negative. It's can't shrink more.
		// If the upper 32 bits of a 64 bit mask are all zeros, we have special isel
		// patterns to use a 32-bit and instead of a 64-bit and by relying on the
		// implicit zeroing of 32 bit ops. So we should check if the lower 32 bits
		// are negative too.
		var maskVal = and1C.APIntValue;
		var maskLZ = maskVal.CountLeadingZeros();
		if ((maskLZ == 0) || ((type == MVT.i64) && (maskLZ == 32)))
			return false;
		// Don't extend into the upper 32 bits of a 64 bit mask.
		if ((type == MVT.i64) && (maskLZ >= 32))
		{
			maskLZ -= 32;
			maskVal = maskVal.Trunc(32);
		}
		let and0 = and[0];
		var highZeros = APInt.HighBitsSet(maskVal.Width, maskLZ);
		var negMaskVal = maskVal | highZeros;
		// If a negative constant would not allow a smaller encoding, there's no need
		// to continue. Only change the constant when we know it's a win.
		let minWidth = negMaskVal.SignificantBits;
		if ((minWidth > 32) || ((minWidth > 8) && (maskVal.SignificantBits <= 32)))
			return false;
		// Extend masks if we truncated above.
		if ((type == MVT.i64) && (maskVal.Width < 64))
		{
			negMaskVal = negMaskVal.ZExt(64);
			highZeros = highZeros.ZExt(64);
		}
		// The variable operand must be all zeros in the top bits to allow using the
		// new, negative constant as the mask.
		// TODO: Handle constant folding?
		let known0 = mDAG.ComputeKnownBits(and0);
		if (known0.IsConstant || !highZeros.IsSubsetOf(known0.mZero))
			return false;
		// Check if the mask is -1. In that case, this is an unnecessary instruction
		// that escaped earlier analysis.
		if (negMaskVal.IsAllOnes)
		{
			ReplaceNode(and, and0.mNode);
			return true;
		}
		// A negative mask allows a smaller encoding. Create a new 'and' node.
		let newMask = mDAG.GetConstant(negMaskVal, and, type);
		InsertDAGNode(mDAG, SDValue(and, 0), newMask);
		let newAnd = mDAG.GetNode(ISD.AND, and, type, and0, newMask);
		ReplaceNode(and, newAnd.mNode);
		SelectCode(newAnd.mNode);
		return true;
	}

	static int GetVPTESTMOpc(MVT testVT, bool isTestN, bool foldedLoad, bool foldedBCast, bool masked)
	{
		if (foldedBCast)
		{
			switch (testVT)
			{
			case MVT.v4i32:
				if (masked)
					return isTestN ? X86.VPTESTNMDZ128rmbk : X86.VPTESTMDZ128rmbk;
				return isTestN ? X86.VPTESTNMDZ128rmb : X86.VPTESTMDZ128rmb;
			case MVT.v2i64:
				if (masked)
					return isTestN ? X86.VPTESTNMQZ128rmbk : X86.VPTESTMQZ128rmbk;
				return isTestN ? X86.VPTESTNMQZ128rmb : X86.VPTESTMQZ128rmb;
			case MVT.v8i32:
				if (masked)
					return isTestN ? X86.VPTESTNMDZ256rmbk : X86.VPTESTMDZ256rmbk;
				return isTestN ? X86.VPTESTNMDZ256rmb : X86.VPTESTMDZ256rmb;
			case MVT.v4i64:
				if (masked)
					return isTestN ? X86.VPTESTNMQZ256rmbk : X86.VPTESTMQZ256rmbk;
				return isTestN ? X86.VPTESTNMQZ256rmb : X86.VPTESTMQZ256rmb;
			case MVT.v16i32:
				if (masked)
					return isTestN ? X86.VPTESTNMDZrmbk : X86.VPTESTMDZrmbk;
				return isTestN ? X86.VPTESTNMDZrmb : X86.VPTESTMDZrmb;
			case MVT.v8i64:
				if (masked)
					return isTestN ? X86.VPTESTNMQZrmbk : X86.VPTESTMQZrmbk;
				return isTestN ? X86.VPTESTNMQZrmb : X86.VPTESTMQZrmb;
			default:
				Runtime.FatalError("unreachable");
			}
		}
		if (foldedLoad)
		{
			switch (testVT)
			{
			case MVT.v4i32:
				if (masked)
					return isTestN ? X86.VPTESTNMDZ128rmk : X86.VPTESTMDZ128rmk;
				return isTestN ? X86.VPTESTNMDZ128rm : X86.VPTESTMDZ128rm;
			case MVT.v2i64:
				if (masked)
					return isTestN ? X86.VPTESTNMQZ128rmk : X86.VPTESTMQZ128rmk;
				return isTestN ? X86.VPTESTNMQZ128rm : X86.VPTESTMQZ128rm;
			case MVT.v8i32:
				if (masked)
					return isTestN ? X86.VPTESTNMDZ256rmk : X86.VPTESTMDZ256rmk;
				return isTestN ? X86.VPTESTNMDZ256rm : X86.VPTESTMDZ256rm;
			case MVT.v4i64:
				if (masked)
					return isTestN ? X86.VPTESTNMQZ256rmk : X86.VPTESTMQZ256rmk;
				return isTestN ? X86.VPTESTNMQZ256rm : X86.VPTESTMQZ256rm;
			case MVT.v16i32:
				if (masked)
					return isTestN ? X86.VPTESTNMDZrmk : X86.VPTESTMDZrmk;
				return isTestN ? X86.VPTESTNMDZrm : X86.VPTESTMDZrm;
			case MVT.v8i64:
				if (masked)
					return isTestN ? X86.VPTESTNMQZrmk : X86.VPTESTMQZrmk;
				return isTestN ? X86.VPTESTNMQZrm : X86.VPTESTMQZrm;
			case MVT.v16i8:
				if (masked)
					return isTestN ? X86.VPTESTNMBZ128rmk : X86.VPTESTMBZ128rmk;
				return isTestN ? X86.VPTESTNMBZ128rm : X86.VPTESTMBZ128rm;
			case MVT.v8i16:
				if (masked)
					return isTestN ? X86.VPTESTNMWZ128rmk : X86.VPTESTMWZ128rmk;
				return isTestN ? X86.VPTESTNMWZ128rm : X86.VPTESTMWZ128rm;
			case MVT.v32i8:
				if (masked)
					return isTestN ? X86.VPTESTNMBZ256rmk : X86.VPTESTMBZ256rmk;
				return isTestN ? X86.VPTESTNMBZ256rm : X86.VPTESTMBZ256rm;
			case MVT.v16i16:
				if (masked)
					return isTestN ? X86.VPTESTNMWZ256rmk : X86.VPTESTMWZ256rmk;
				return isTestN ? X86.VPTESTNMWZ256rm : X86.VPTESTMWZ256rm;
			case MVT.v64i8:
				if (masked)
					return isTestN ? X86.VPTESTNMBZrmk : X86.VPTESTMBZrmk;
				return isTestN ? X86.VPTESTNMBZrm : X86.VPTESTMBZrm;
			case MVT.v32i16:
				if (masked)
					return isTestN ? X86.VPTESTNMWZrmk : X86.VPTESTMWZrmk;
				return isTestN ? X86.VPTESTNMWZrm : X86.VPTESTMWZrm;
			default:
				Runtime.FatalError("unreachable");
			}
		}
		switch (testVT)
		{
		case MVT.v4i32:
			if (masked)
				return isTestN ? X86.VPTESTNMDZ128rrk : X86.VPTESTMDZ128rrk;
			return isTestN ? X86.VPTESTNMDZ128rr : X86.VPTESTMDZ128rr;
		case MVT.v2i64:
			if (masked)
				return isTestN ? X86.VPTESTNMQZ128rrk : X86.VPTESTMQZ128rrk;
			return isTestN ? X86.VPTESTNMQZ128rr : X86.VPTESTMQZ128rr;
		case MVT.v8i32:
			if (masked)
				return isTestN ? X86.VPTESTNMDZ256rrk : X86.VPTESTMDZ256rrk;
			return isTestN ? X86.VPTESTNMDZ256rr : X86.VPTESTMDZ256rr;
		case MVT.v4i64:
			if (masked)
				return isTestN ? X86.VPTESTNMQZ256rrk : X86.VPTESTMQZ256rrk;
			return isTestN ? X86.VPTESTNMQZ256rr : X86.VPTESTMQZ256rr;
		case MVT.v16i32:
			if (masked)
				return isTestN ? X86.VPTESTNMDZrrk : X86.VPTESTMDZrrk;
			return isTestN ? X86.VPTESTNMDZrr : X86.VPTESTMDZrr;
		case MVT.v8i64:
			if (masked)
				return isTestN ? X86.VPTESTNMQZrrk : X86.VPTESTMQZrrk;
			return isTestN ? X86.VPTESTNMQZrr : X86.VPTESTMQZrr;
		case MVT.v16i8:
			if (masked)
				return isTestN ? X86.VPTESTNMBZ128rrk : X86.VPTESTMBZ128rrk;
			return isTestN ? X86.VPTESTNMBZ128rr : X86.VPTESTMBZ128rr;
		case MVT.v8i16:
			if (masked)
				return isTestN ? X86.VPTESTNMWZ128rrk : X86.VPTESTMWZ128rrk;
			return isTestN ? X86.VPTESTNMWZ128rr : X86.VPTESTMWZ128rr;
		case MVT.v32i8:
			if (masked)
				return isTestN ? X86.VPTESTNMBZ256rrk : X86.VPTESTMBZ256rrk;
			return isTestN ? X86.VPTESTNMBZ256rr : X86.VPTESTMBZ256rr;
		case MVT.v16i16:
			if (masked)
				return isTestN ? X86.VPTESTNMWZ256rrk : X86.VPTESTMWZ256rrk;
			return isTestN ? X86.VPTESTNMWZ256rr : X86.VPTESTMWZ256rr;
		case MVT.v64i8:
			if (masked)
				return isTestN ? X86.VPTESTNMBZrrk : X86.VPTESTMBZrrk;
			return isTestN ? X86.VPTESTNMBZrr : X86.VPTESTMBZrr;
		case MVT.v32i16:
			if (masked)
				return isTestN ? X86.VPTESTNMWZrrk : X86.VPTESTMWZrrk;
			return isTestN ? X86.VPTESTNMWZrr : X86.VPTESTMWZrr;
		default:
			Runtime.FatalError("unreachable");
		}
	}

	/// Try to create VPTESTM instruction. If InMask is not null, it will be used
	/// to form a masked operation.
	bool TryVPTESTM(SDNode root, SDValue setcc, SDValue inMask)
	{
		var inMask;
		// Look for equal and not equal compares.
		let cc = ((CondCodeSDNode)setcc[2].mNode).mCondition;
		if ((cc != CondCode.SETEQ) && (cc != CondCode.SETNE))
			return false;
		var setccOp0 = setcc[0];
		var setccOp1 = setcc[1];
		// Canonicalize the all zero vector to the RHS.
		if (SDPattern.IsBuildVectorAllZeros(setccOp0.mNode))
			Swap!(ref setccOp0, ref setccOp1);
		// See if we're comparing against zero.
		if (!SDPattern.IsBuildVectorAllZeros(setccOp1.mNode))
			return false;
		let n0 = setccOp0;
		var cmpVT = n0.SimpleType;
		let cmpSVT = cmpVT.Scalar;
		// Start with both operands the same. We'll try to refine this.
		var src0 = n0;
		var src1 = n0;
		{
			// Look through single use bitcasts.
			var n0Temp = n0;
			if ((n0Temp.Opcode == ISD.BITCAST) && n0Temp.HasOneUse)
				n0Temp = n0[0];
			// Look for single use AND.
			if ((n0Temp.Opcode == ISD.AND) && n0Temp.HasOneUse)
			{
				src0 = n0Temp[0];
				src1 = n0Temp[1];
			}
		}
		// Without VLX we need to widen the operation.
		let widen = !mSubtarget.HasVLX && !cmpVT.Is512BitVector;
		bool TryFoldLoadOrBCast(SDNode root, SDNode p, ref SDValue l, ref SDValue baseValue, ref SDValue scale, ref SDValue index, ref SDValue disp, ref SDValue segment)
		{
			var p;
			// If we need to widen, we can't fold the load.
			if (!widen)
			{
				if (TryFoldLoad(root, p, l, ref baseValue, ref scale, ref index, ref disp, ref segment))
					return true;
			}
			// If we didn't fold a load, try to match broadcast. No widening limitation
			// for this. But only 32 and 64 bit types are supported.
			if ((cmpSVT != MVT.i32) && (cmpSVT != MVT.i64))
				return false;
			// Look through single use bitcasts.
			if ((l.Opcode == ISD.BITCAST) && l.HasOneUse)
			{
				p = l.mNode;
				l = l[0];
			}
			if (l.Opcode != X86ISD.VBROADCAST_LOAD)
				return false;
			let memIntr = (MemIntrinsicSDNode)l.mNode;
			if (memIntr.mMemoryVT.Bits != cmpSVT.Bits)
				return false;
			return TryFoldBroadcast(root, p, l, ref baseValue, ref scale, ref index, ref disp, ref segment);
		}
		// We can only fold loads if the sources are unique.
		let canFoldLoads = src0 != src1;
		var foldedLoad = false;
		SDValue tmp0 = default;
		SDValue tmp1 = default;
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		SDValue tmp4 = default;
		if (canFoldLoads)
		{
			foldedLoad = TryFoldLoadOrBCast(root, n0.mNode, ref src1, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4);
			if (!foldedLoad)
			{
				// And is commutative.
				foldedLoad = TryFoldLoadOrBCast(root, n0.mNode, ref src0, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4);
				if (foldedLoad)
					Swap!(ref src0, ref src1);
			}
		}
		let foldedBCast = foldedLoad && (src1.Opcode == X86ISD.VBROADCAST_LOAD);
		let isMasked = inMask.mNode != null;
		SDLoc loc = root;
		let resVT = setcc.SimpleType;
		var maskVT = resVT;
		if (widen)
		{
			// Widen the inputs using insert_subreg or copy_to_regclass.
			int scale = cmpVT.Is128BitVector ? 4 : 2;
			int subReg = cmpVT.Is128BitVector ? X86.sub_xmm : X86.sub_ymm;
			int numElts = cmpVT.Count * scale;
			cmpVT = MVT.Vector(cmpSVT, numElts);
			maskVT = MVT.Vector(MVT.i1, numElts);
			let implDef = SDValue(mDAG.GetMachineNode(X86.IMPLICIT_DEF, loc, cmpVT), 0);
			src0 = mDAG.GetTargetInsertSubreg(subReg, loc, cmpVT, implDef, src0);
			if (!foldedBCast)
				src1 = mDAG.GetTargetInsertSubreg(subReg, loc, cmpVT, implDef, src1);
			if (isMasked)
			{
				// Widen the mask.
				let regClass = mTLI.GetRegClassFor(maskVT).mID;
				let rc = mDAG.GetTargetConstant((uint64)regClass, loc, MVT.i32);
				inMask = SDValue(mDAG.GetMachineNode(TargetOpcode.COPY_TO_REGCLASS, loc, maskVT, inMask, rc), 0);
			}
		}
		let isTestN = cc == CondCode.SETEQ;
		int32 opc = (int32)GetVPTESTMOpc(cmpVT, isTestN, foldedLoad, foldedBCast, isMasked);
		MachineSDNode cNode = null;
		if (foldedLoad)
		{
			let vts = mDAG.GetVTList(maskVT, MVT.Other);
			if (isMasked)
			{
				SDValue[?] ops = .(inMask, src0, tmp0, tmp1, tmp2, tmp3, tmp4, src1[0]);
				cNode = mDAG.GetMachineNode(opc, loc, vts, ops);
			}
			else
			{
				SDValue[?] ops = .(src0, tmp0, tmp1, tmp2, tmp3, tmp4, src1[0]);
				cNode = mDAG.GetMachineNode(opc, loc, vts, ops);
			}
			// Update the chain.
			ReplaceUses(src1.GetValue(1), SDValue(cNode, 1));
			// Record the mem-refs
			mDAG.SetNodeMemRefs(cNode, MachineMemOperand[?](((MemSDNode)src1.mNode).mMMO));
		}
		else
		{
			if (isMasked)
				cNode = mDAG.GetMachineNode(opc, loc, maskVT, inMask, src0, src1);
			else
				cNode = mDAG.GetMachineNode(opc, loc, maskVT, src0, src1);
		}
		// If we widened, we need to shrink the mask VT.
		if (widen)
		{
			let regClass = mTLI.GetRegClassFor(resVT).mID;
			let rc = mDAG.GetTargetConstant((uint64)regClass, loc, MVT.i32);
			cNode = mDAG.GetMachineNode(TargetOpcode.COPY_TO_REGCLASS, loc, resVT, SDValue(cNode, 0), rc);
		}
		ReplaceUses(SDValue(root, 0), SDValue(cNode, 0));
		mDAG.RemoveDeadNode(root);
		return true;
	}

	/// Try to match the bitselect pattern (or (and A, B), (andn A, C)). Turn it
	/// into vpternlog.
	bool TryMatchBitSelect(SDNode n)
	{
		let nvt = n.GetSimpleType(0);
		// Make sure we support VPTERNLOG.
		if (!nvt.IsVector || !mSubtarget.HasAVX512)
			return false;
		// We need VLX for 128/256-bit.
		if (!(mSubtarget.HasVLX || nvt.Is512BitVector))
			return false;
		var n0 = n[0];
		var n1 = n[1];
		// Canonicalize AND to LHS.
		if (n1.Opcode == ISD.AND)
			Swap!(ref n0, ref n1);
		if ((n0.Opcode != ISD.AND) || (n1.Opcode != X86ISD.ANDNP) || !n0.HasOneUse || !n1.HasOneUse)
			return false;
		// ANDN is not commutable, use it to pick down A and C.
		let a = n1[0];
		let c = n1[1];
		// AND is commutable, if one operand matches A, the other operand is B.
		// Otherwise this isn't a match.
		SDValue b = default;
		if (n0[0] == a)
			b = n0[1];
		else if (n0[1] == a)
			b = n0[0];
		else
			return false;
		SDLoc loc = n;
		let imm = mDAG.GetTargetConstant(0xCA, loc, MVT.i8);
		let ternlog = mDAG.GetNode(X86ISD.VPTERNLOG, loc, nvt, a, b, c, imm);
		ReplaceNode(n, ternlog.mNode);
		return MatchVPTERNLOG(ternlog.mNode, ternlog.mNode, ternlog.mNode, ternlog.mNode, a, b, c, 0xCA);
	}

	protected override void Select(SDNode node)
	{
		let nvt = node.GetSimpleType(0);
		int32 opcode = node.mOpcode;
		SDLoc loc = node;
		if (node.IsMachineOpcode)
		{
			node.mNodeID = -1;
			return;
			// Already selected.
		}
		switch (opcode)
		{
		case ISD.INTRINSIC_W_CHAIN:
			let intNo = (IntrinsicID)node.GetConstantOperand(1);
			switch (intNo)
			{
			case IntrinsicID.X86Encodekey128, IntrinsicID.X86Encodekey256:
				if (!mSubtarget.HasKL)
					break;
				int32 opcode = 0;
				switch (intNo)
				{
				case IntrinsicID.X86Encodekey128:
					opcode = X86.ENCODEKEY128;
				case IntrinsicID.X86Encodekey256:
					opcode = X86.ENCODEKEY256;
				default:
					Runtime.FatalError("Impossible intrinsic");
				}
				var chain = node[0];
				chain = mDAG.GetCopyToReg(chain, loc, Register(X86.XMM0), node[3], SDValue());
				if (opcode == X86.ENCODEKEY256)
					chain = mDAG.GetCopyToReg(chain, loc, Register(X86.XMM1), node[4], chain.GetValue(1));
				let res = mDAG.GetMachineNode(opcode, loc, node.mTypes, SDValue[?](node[2], chain, chain.GetValue(1)));
				ReplaceNode(node, res);
				return;
			case IntrinsicID.X86Tileloaddrs64Internal, IntrinsicID.X86Tileloaddrst164Internal:
				if (!mSubtarget.HasAMXMOVRS)
					break;
				fallthrough;
			case IntrinsicID.X86Tileloadd64Internal, IntrinsicID.X86Tileloaddt164Internal:
				if (!mSubtarget.HasAMXTILE)
					break;
				let mfi = (X86MachineFunctionInfo)mDAG.mMF.mInfo;
				mfi.mAMXProgModel = .ManagedRA;
				int32 opc = 0;
				switch (intNo)
				{
				case IntrinsicID.X86Tileloaddrs64Internal:
					opc = X86.PTILELOADDRSV;
				case IntrinsicID.X86Tileloaddrst164Internal:
					opc = X86.PTILELOADDRST1V;
				case IntrinsicID.X86Tileloadd64Internal:
					opc = X86.PTILELOADDV;
				case IntrinsicID.X86Tileloaddt164Internal:
					opc = X86.PTILELOADDT1V;
				default:
					Runtime.FatalError("Unexpected intrinsic!");
				}
				// _tile_loadd_internal(row, col, buf, STRIDE)
				let baseValue = node[4];
				let scale = GetI8Imm(1, loc);
				let index = node[5];
				let disp = mDAG.GetTargetConstant(0, loc, MVT.i32);
				let segment = mDAG.GetRegister(Register(0), MVT.i16);
				let chain = node[0];
				MachineSDNode cNode = null;
				SDValue[?] ops = .(node[2], node[3], baseValue, scale, index, disp, segment, chain);
				cNode = mDAG.GetMachineNode(opc, loc, mDAG.GetVTList(MVT.x86amx, MVT.Other), ops);
				ReplaceNode(node, cNode);
				return;
			default:
				break;
			}
		case ISD.INTRINSIC_VOID:
			let intNo = (IntrinsicID)node.GetConstantOperand(1);
			switch (intNo)
			{
			case IntrinsicID.X86Sse3Monitor, IntrinsicID.X86Monitorx, IntrinsicID.X86Clzero:
				let use64BitPtr = node[2].Type == MVT.i64;
				int32 opc = 0;
				switch (intNo)
				{
				case IntrinsicID.X86Sse3Monitor:
					if (!mSubtarget.HasSSE3)
						break;
					opc = use64BitPtr ? X86.MONITOR64rrr : X86.MONITOR32rrr;
				case IntrinsicID.X86Monitorx:
					if (!mSubtarget.HasMWAITX)
						break;
					opc = use64BitPtr ? X86.MONITORX64rrr : X86.MONITORX32rrr;
				case IntrinsicID.X86Clzero:
					if (!mSubtarget.HasCLZERO)
						break;
					opc = use64BitPtr ? X86.CLZERO64r : X86.CLZERO32r;
				default:
					Runtime.FatalError("Unexpected intrinsic!");
				}
				if (opc != 0)
				{
					int ptrReg = use64BitPtr ? X86.RAX : X86.EAX;
					var chain = mDAG.GetCopyToReg(node[0], loc, Register((uint32)ptrReg), node[2], SDValue());
					var inGlue = chain.GetValue(1);
					if ((intNo == IntrinsicID.X86Sse3Monitor) || (intNo == IntrinsicID.X86Monitorx))
					{
						// Copy the other two operands to ECX and EDX.
						chain = mDAG.GetCopyToReg(chain, loc, Register(X86.ECX), node[3], inGlue);
						inGlue = chain.GetValue(1);
						chain = mDAG.GetCopyToReg(chain, loc, Register(X86.EDX), node[4], inGlue);
						inGlue = chain.GetValue(1);
					}
					let cNode = mDAG.GetMachineNode(opc, loc, MVT.Other, SDValue[?](chain, inGlue));
					ReplaceNode(node, cNode);
					return;
				}
			case IntrinsicID.X86Tilestored64Internal:
				let mfi = (X86MachineFunctionInfo)mDAG.mMF.mInfo;
				mfi.mAMXProgModel = .ManagedRA;
				int32 opc = X86.PTILESTOREDV;
				// _tile_stored_internal(row, col, buf, STRIDE, c)
				let baseValue = node[4];
				let scale = GetI8Imm(1, loc);
				let index = node[5];
				let disp = mDAG.GetTargetConstant(0, loc, MVT.i32);
				let segment = mDAG.GetRegister(Register(0), MVT.i16);
				let chain = node[0];
				MachineSDNode cNode = null;
				SDValue[?] ops = .(node[2], node[3], baseValue, scale, index, disp, segment, node[6], chain);
				cNode = mDAG.GetMachineNode(opc, loc, MVT.Other, ops);
				ReplaceNode(node, cNode);
				return;
			case IntrinsicID.X86Tileloaddrs64, IntrinsicID.X86Tileloaddrst164:
				if (!mSubtarget.HasAMXMOVRS)
					break;
				fallthrough;
			case IntrinsicID.X86Tileloadd64, IntrinsicID.X86Tileloaddt164, IntrinsicID.X86Tilestored64:
				if (!mSubtarget.HasAMXTILE)
					break;
				let mfi = (X86MachineFunctionInfo)mDAG.mMF.mInfo;
				mfi.mAMXProgModel = .DirectReg;
				int32 opc = 0;
				switch (intNo)
				{
				case IntrinsicID.X86Tileloadd64:
					opc = X86.PTILELOADD;
				case IntrinsicID.X86Tileloaddrs64:
					opc = X86.PTILELOADDRS;
				case IntrinsicID.X86Tileloaddt164:
					opc = X86.PTILELOADDT1;
				case IntrinsicID.X86Tileloaddrst164:
					opc = X86.PTILELOADDRST1;
				case IntrinsicID.X86Tilestored64:
					opc = X86.PTILESTORED;
				default:
					Runtime.FatalError("Unexpected intrinsic!");
				}
				// FIXME: Match displacement and scale.
				int tIndex = (int)node.GetConstantOperand(2);
				let tReg = GetI8Imm(tIndex, loc);
				let baseValue = node[3];
				let scale = GetI8Imm(1, loc);
				let index = node[4];
				let disp = mDAG.GetTargetConstant(0, loc, MVT.i32);
				let segment = mDAG.GetRegister(Register(0), MVT.i16);
				let chain = node[0];
				MachineSDNode cNode = null;
				if (opc == X86.PTILESTORED)
				{
					SDValue[?] ops = .(baseValue, scale, index, disp, segment, tReg, chain);
					cNode = mDAG.GetMachineNode(opc, loc, MVT.Other, ops);
				}
				else
				{
					SDValue[?] ops = .(tReg, baseValue, scale, index, disp, segment, chain);
					cNode = mDAG.GetMachineNode(opc, loc, MVT.Other, ops);
				}
				ReplaceNode(node, cNode);
				return;
			default:
				break;
			}
		case ISD.BRIND, X86ISD.NT_BRIND:
			if (mSubtarget.IsTarget64BitILP32)
			{
				// Converts a 32-bit register to a 64-bit, zero-extended version of
				// it. This is needed because x86-64 can do many things, but jmp %r32
				// ain't one of them.
				let target = node[1];
				let zextTarget = mDAG.GetZExtOrTrunc(target, loc, MVT.i64);
				let brind = mDAG.GetNode(opcode, loc, MVT.Other, node[0], zextTarget);
				ReplaceNode(node, brind.mNode);
				SelectCode(zextTarget.mNode);
				SelectCode(brind.mNode);
				return;
			}
		case X86ISD.GlobalBaseReg:
			ReplaceNode(node, GetGlobalBaseReg());
			return;
		case ISD.BITCAST:
			if (nvt.Is512BitVector || nvt.Is256BitVector || nvt.Is128BitVector || (nvt == MVT.f128))
			{
				ReplaceUses(SDValue(node, 0), node[0]);
				mDAG.RemoveDeadNode(node);
				return;
			}
		case ISD.SRL:
			if (MatchBitExtract(node))
				return;
			fallthrough;
		case ISD.SRA, ISD.SHL:
			if (TryShiftAmountMod(node))
				return;
		case X86ISD.VPTERNLOG:
			uint8 imm = (uint8)node.GetConstantOperand(3);
			if (MatchVPTERNLOG(node, node, node, node, node[0], node[1], node[2], imm))
				return;
		case X86ISD.ANDNP:
			if (TryVPTERNLOG(node))
				return;
		case ISD.AND:
			if (nvt.IsVector && (nvt.Scalar == MVT.i1))
			{
				// Try to form a masked VPTESTM. Operands can be in either order.
				let n0 = node[0];
				let n1 = node[1];
				if ((n0.Opcode == ISD.SETCC) && n0.HasOneUse && TryVPTESTM(node, n0, n1))
					return;
				if ((n1.Opcode == ISD.SETCC) && n1.HasOneUse && TryVPTESTM(node, n1, n0))
					return;
			}
			let newNode = MatchBEXTRFromAndImm(node);
			if (newNode != null)
			{
				ReplaceUses(SDValue(node, 0), SDValue(newNode, 0));
				mDAG.RemoveDeadNode(node);
				return;
			}
			if (MatchBitExtract(node))
				return;
			if (cAndImmShrink && ShrinkAndImmediate(node))
				return;
			fallthrough;
		case ISD.OR, ISD.XOR:
			if (TryShrinkShlLogicImm(node))
				return;
			if ((opcode == ISD.OR) && TryMatchBitSelect(node))
				return;
			if (TryVPTERNLOG(node))
				return;
			fallthrough;
		case ISD.ADD:
			if ((opcode == ISD.ADD) && MatchBitExtract(node))
				return;
			fallthrough;
		case ISD.SUB:
			// Try to avoid folding immediates with multiple uses for optsize.
			// This code tries to select to register form directly to avoid going
			// through the isel table which might fold the immediate. We can't change
			// the patterns on the add/sub/and/or/xor with immediate paterns in the
			// tablegen files to check immediate use count without making the patterns
			// unavailable to the fast-isel table.
			if (!mDAG.ShouldOptForSize)
				break;
			// Only handle i8/i16/i32/i64.
			if ((nvt != MVT.i8) && (nvt != MVT.i16) && (nvt != MVT.i32) && (nvt != MVT.i64))
				break;
			var n0 = node[0];
			var n1 = node[1];
			let cst = n1.mNode as ConstantSDNode;
			if (cst == null)
				break;
			let val = cst.SExtValue;
			// Make sure its an immediate that is considered foldable.
			// FIXME: Handle unsigned 32 bit immediates for 64-bit AND.
			if (!MathExtras.IsIntN(8, val) && !MathExtras.IsIntN(32, val))
				break;
			// If this can match to INC/DEC, let it go.
			if ((opcode == ISD.ADD) && ((val == 1) || (val == -1)))
				break;
			// Check if we should avoid folding this immediate.
			if (!ShouldAvoidImmediateInstFormsForSize(n1.mNode))
				break;
			// We should not fold the immediate. So we need a register form instead.
			int32 rOpc = 0;
			int32 mOpc = 0;
			switch (nvt)
			{
			case MVT.i8:
				switch (opcode)
				{
				case ISD.ADD:
					rOpc = mSubtarget.HasNDD ? X86.ADD8rr_ND : X86.ADD8rr;
					mOpc = mSubtarget.HasNDD ? X86.ADD8rm_ND : X86.ADD8rm;
				case ISD.SUB:
					rOpc = mSubtarget.HasNDD ? X86.SUB8rr_ND : X86.SUB8rr;
					mOpc = mSubtarget.HasNDD ? X86.SUB8rm_ND : X86.SUB8rm;
				case ISD.AND:
					rOpc = mSubtarget.HasNDD ? X86.AND8rr_ND : X86.AND8rr;
					mOpc = mSubtarget.HasNDD ? X86.AND8rm_ND : X86.AND8rm;
				case ISD.OR:
					rOpc = mSubtarget.HasNDD ? X86.OR8rr_ND : X86.OR8rr;
					mOpc = mSubtarget.HasNDD ? X86.OR8rm_ND : X86.OR8rm;
				case ISD.XOR:
					rOpc = mSubtarget.HasNDD ? X86.XOR8rr_ND : X86.XOR8rr;
					mOpc = mSubtarget.HasNDD ? X86.XOR8rm_ND : X86.XOR8rm;
				default:
					Runtime.FatalError("Unexpected opcode!");
				}
			case MVT.i16:
				switch (opcode)
				{
				case ISD.ADD:
					rOpc = mSubtarget.HasNDD ? X86.ADD16rr_ND : X86.ADD16rr;
					mOpc = mSubtarget.HasNDD ? X86.ADD16rm_ND : X86.ADD16rm;
				case ISD.SUB:
					rOpc = mSubtarget.HasNDD ? X86.SUB16rr_ND : X86.SUB16rr;
					mOpc = mSubtarget.HasNDD ? X86.SUB16rm_ND : X86.SUB16rm;
				case ISD.AND:
					rOpc = mSubtarget.HasNDD ? X86.AND16rr_ND : X86.AND16rr;
					mOpc = mSubtarget.HasNDD ? X86.AND16rm_ND : X86.AND16rm;
				case ISD.OR:
					rOpc = mSubtarget.HasNDD ? X86.OR16rr_ND : X86.OR16rr;
					mOpc = mSubtarget.HasNDD ? X86.OR16rm_ND : X86.OR16rm;
				case ISD.XOR:
					rOpc = mSubtarget.HasNDD ? X86.XOR16rr_ND : X86.XOR16rr;
					mOpc = mSubtarget.HasNDD ? X86.XOR16rm_ND : X86.XOR16rm;
				default:
					Runtime.FatalError("Unexpected opcode!");
				}
			case MVT.i32:
				switch (opcode)
				{
				case ISD.ADD:
					rOpc = mSubtarget.HasNDD ? X86.ADD32rr_ND : X86.ADD32rr;
					mOpc = mSubtarget.HasNDD ? X86.ADD32rm_ND : X86.ADD32rm;
				case ISD.SUB:
					rOpc = mSubtarget.HasNDD ? X86.SUB32rr_ND : X86.SUB32rr;
					mOpc = mSubtarget.HasNDD ? X86.SUB32rm_ND : X86.SUB32rm;
				case ISD.AND:
					rOpc = mSubtarget.HasNDD ? X86.AND32rr_ND : X86.AND32rr;
					mOpc = mSubtarget.HasNDD ? X86.AND32rm_ND : X86.AND32rm;
				case ISD.OR:
					rOpc = mSubtarget.HasNDD ? X86.OR32rr_ND : X86.OR32rr;
					mOpc = mSubtarget.HasNDD ? X86.OR32rm_ND : X86.OR32rm;
				case ISD.XOR:
					rOpc = mSubtarget.HasNDD ? X86.XOR32rr_ND : X86.XOR32rr;
					mOpc = mSubtarget.HasNDD ? X86.XOR32rm_ND : X86.XOR32rm;
				default:
					Runtime.FatalError("Unexpected opcode!");
				}
			case MVT.i64:
				switch (opcode)
				{
				case ISD.ADD:
					rOpc = mSubtarget.HasNDD ? X86.ADD64rr_ND : X86.ADD64rr;
					mOpc = mSubtarget.HasNDD ? X86.ADD64rm_ND : X86.ADD64rm;
				case ISD.SUB:
					rOpc = mSubtarget.HasNDD ? X86.SUB64rr_ND : X86.SUB64rr;
					mOpc = mSubtarget.HasNDD ? X86.SUB64rm_ND : X86.SUB64rm;
				case ISD.AND:
					rOpc = mSubtarget.HasNDD ? X86.AND64rr_ND : X86.AND64rr;
					mOpc = mSubtarget.HasNDD ? X86.AND64rm_ND : X86.AND64rm;
				case ISD.OR:
					rOpc = mSubtarget.HasNDD ? X86.OR64rr_ND : X86.OR64rr;
					mOpc = mSubtarget.HasNDD ? X86.OR64rm_ND : X86.OR64rm;
				case ISD.XOR:
					rOpc = mSubtarget.HasNDD ? X86.XOR64rr_ND : X86.XOR64rr;
					mOpc = mSubtarget.HasNDD ? X86.XOR64rm_ND : X86.XOR64rm;
				default:
					Runtime.FatalError("Unexpected opcode!");
				}
			default:
				Runtime.FatalError("Unexpected VT!");
			}
			// Ok this is a AND/OR/XOR/ADD/SUB with constant.
			// If this is a not a subtract, we can still try to fold a load.
			if (opcode != ISD.SUB)
			{
				SDValue tmp0 = default;
				SDValue tmp1 = default;
				SDValue tmp2 = default;
				SDValue tmp3 = default;
				SDValue tmp4 = default;
				if (TryFoldLoad(node, n0, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4))
				{
					SDValue[?] ops = .(n1, tmp0, tmp1, tmp2, tmp3, tmp4, n0[0]);
					let vts = mDAG.GetVTList(nvt, MVT.i32, MVT.Other);
					let cNode = mDAG.GetMachineNode(mOpc, loc, vts, ops);
					// Update the chain.
					ReplaceUses(n0.GetValue(1), SDValue(cNode, 2));
					// Record the mem-refs
					mDAG.SetNodeMemRefs(cNode, MachineMemOperand[?](((LoadSDNode)n0.mNode).mMMO));
					ReplaceUses(SDValue(node, 0), SDValue(cNode, 0));
					mDAG.RemoveDeadNode(node);
					return;
				}
			}
			mDAG.SelectNodeTo(node, rOpc, nvt, MVT.i32, scope SDValue[] (n0, n1));
			return;
		case X86ISD.SMUL:
			if (nvt != MVT.i8)
				break;
			fallthrough;
		case X86ISD.UMUL:
			var n0 = node[0];
			var n1 = node[1];
			int loReg = 0;
			int32 rOpc = 0;
			int32 mOpc = 0;
			switch (nvt)
			{
			case MVT.i8:
				loReg = X86.AL;
				rOpc = (opcode == X86ISD.SMUL) ? X86.IMUL8r : X86.MUL8r;
				mOpc = (opcode == X86ISD.SMUL) ? X86.IMUL8m : X86.MUL8m;
			case MVT.i16:
				loReg = X86.AX;
				rOpc = X86.MUL16r;
				mOpc = X86.MUL16m;
			case MVT.i32:
				loReg = X86.EAX;
				rOpc = X86.MUL32r;
				mOpc = X86.MUL32m;
			case MVT.i64:
				loReg = X86.RAX;
				rOpc = X86.MUL64r;
				mOpc = X86.MUL64m;
			default:
				Runtime.FatalError("Unsupported VT!");
			}
			SDValue tmp0 = default;
			SDValue tmp1 = default;
			SDValue tmp2 = default;
			SDValue tmp3 = default;
			SDValue tmp4 = default;
			var foldedLoad = TryFoldLoad(node, n1, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4);
			// Multiply is commutative.
			if (!foldedLoad)
			{
				foldedLoad = TryFoldLoad(node, n0, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4);
				if (foldedLoad)
					Swap!(ref n0, ref n1);
			}
			let inGlue = mDAG.GetCopyToReg(mDAG.EntryNode, loc, Register((uint32)loReg), n0, SDValue()).GetValue(1);
			MachineSDNode cNode = null;
			if (foldedLoad)
			{
				// i16/i32/i64 use an instruction that produces a low and high result even
				// though only the low result is used.
				SDVTList vts = default;
				if (nvt == MVT.i8)
					vts = mDAG.GetVTList(nvt, MVT.i32, MVT.Other);
				else
					vts = mDAG.GetVTList(nvt, nvt, MVT.i32, MVT.Other);
				SDValue[?] ops = .(tmp0, tmp1, tmp2, tmp3, tmp4, n1[0], inGlue);
				cNode = mDAG.GetMachineNode(mOpc, loc, vts, ops);
				// Update the chain.
				ReplaceUses(n1.GetValue(1), SDValue(cNode, (nvt == MVT.i8) ? 2 : 3));
				// Record the mem-refs
				mDAG.SetNodeMemRefs(cNode, MachineMemOperand[?](((LoadSDNode)n1.mNode).mMMO));
			}
			else
			{
				// i16/i32/i64 use an instruction that produces a low and high result even
				// though only the low result is used.
				SDVTList vts = default;
				if (nvt == MVT.i8)
					vts = mDAG.GetVTList(nvt, MVT.i32);
				else
					vts = mDAG.GetVTList(nvt, nvt, MVT.i32);
				cNode = mDAG.GetMachineNode(rOpc, loc, vts, SDValue[?](n1, inGlue));
			}
			ReplaceUses(SDValue(node, 0), SDValue(cNode, 0));
			ReplaceUses(SDValue(node, 1), SDValue(cNode, (nvt == MVT.i8) ? 1 : 2));
			mDAG.RemoveDeadNode(node);
			return;
		case ISD.SMUL_LOHI, ISD.UMUL_LOHI:
			var n0 = node[0];
			var n1 = node[1];
			int32 opc = 0;
			int32 mOpc = 0;
			int loReg = 0;
			int hiReg = 0;
			let isSigned = opcode == ISD.SMUL_LOHI;
			let useMULX = !isSigned && mSubtarget.HasBMI2;
			let useMULXHi = useMULX && SDValue(node, 0).UseEmpty;
			switch (nvt)
			{
			case MVT.i32:
				opc = useMULXHi ? X86.MULX32Hrr : (useMULX ? (mSubtarget.HasEGPR ? X86.MULX32rr_EVEX : X86.MULX32rr) : (isSigned ? X86.IMUL32r : X86.MUL32r));
				mOpc = useMULXHi ? X86.MULX32Hrm : (useMULX ? (mSubtarget.HasEGPR ? X86.MULX32rm_EVEX : X86.MULX32rm) : (isSigned ? X86.IMUL32m : X86.MUL32m));
				loReg = useMULX ? X86.EDX : X86.EAX;
				hiReg = X86.EDX;
			case MVT.i64:
				opc = useMULXHi ? X86.MULX64Hrr : (useMULX ? (mSubtarget.HasEGPR ? X86.MULX64rr_EVEX : X86.MULX64rr) : (isSigned ? X86.IMUL64r : X86.MUL64r));
				mOpc = useMULXHi ? X86.MULX64Hrm : (useMULX ? (mSubtarget.HasEGPR ? X86.MULX64rm_EVEX : X86.MULX64rm) : (isSigned ? X86.IMUL64m : X86.MUL64m));
				loReg = useMULX ? X86.RDX : X86.RAX;
				hiReg = X86.RDX;
			default:
				Runtime.FatalError("Unsupported VT!");
			}
			SDValue tmp0 = default;
			SDValue tmp1 = default;
			SDValue tmp2 = default;
			SDValue tmp3 = default;
			SDValue tmp4 = default;
			var foldedLoad = TryFoldLoad(node, n1, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4);
			// Multiply is commutative.
			if (!foldedLoad)
			{
				foldedLoad = TryFoldLoad(node, n0, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4);
				if (foldedLoad)
					Swap!(ref n0, ref n1);
			}
			var inGlue = mDAG.GetCopyToReg(mDAG.EntryNode, loc, Register((uint32)loReg), n0, SDValue()).GetValue(1);
			SDValue resHi = default;
			SDValue resLo = default;
			if (foldedLoad)
			{
				SDValue chain = default;
				MachineSDNode cNode = null;
				SDValue[?] ops = .(tmp0, tmp1, tmp2, tmp3, tmp4, n1[0], inGlue);
				if (useMULXHi)
				{
					let vts = mDAG.GetVTList(nvt, MVT.Other);
					cNode = mDAG.GetMachineNode(mOpc, loc, vts, ops);
					resHi = SDValue(cNode, 0);
					chain = SDValue(cNode, 1);
				}
				else if (useMULX)
				{
					let vts = mDAG.GetVTList(nvt, nvt, MVT.Other);
					cNode = mDAG.GetMachineNode(mOpc, loc, vts, ops);
					resHi = SDValue(cNode, 0);
					resLo = SDValue(cNode, 1);
					chain = SDValue(cNode, 2);
				}
				else
				{
					let vts = mDAG.GetVTList(MVT.Other, MVT.Glue);
					cNode = mDAG.GetMachineNode(mOpc, loc, vts, ops);
					chain = SDValue(cNode, 0);
					inGlue = SDValue(cNode, 1);
				}
				// Update the chain.
				ReplaceUses(n1.GetValue(1), chain);
				// Record the mem-refs
				mDAG.SetNodeMemRefs(cNode, MachineMemOperand[?](((LoadSDNode)n1.mNode).mMMO));
			}
			else
			{
				SDValue[?] ops = .(n1, inGlue);
				if (useMULXHi)
				{
					let vts = mDAG.GetVTList(nvt);
					let cNode = mDAG.GetMachineNode(opc, loc, vts, ops);
					resHi = SDValue(cNode, 0);
				}
				else if (useMULX)
				{
					let vts = mDAG.GetVTList(nvt, nvt);
					let cNode = mDAG.GetMachineNode(opc, loc, vts, ops);
					resHi = SDValue(cNode, 0);
					resLo = SDValue(cNode, 1);
				}
				else
				{
					let vts = mDAG.GetVTList(MVT.Glue);
					let cNode = mDAG.GetMachineNode(opc, loc, vts, ops);
					inGlue = SDValue(cNode, 0);
				}
			}
			// Copy the low half of the result, if it is needed.
			if (!(SDValue(node, 0).UseEmpty))
			{
				if (!resLo.IsValid)
				{
					resLo = mDAG.GetCopyFromReg(mDAG.EntryNode, loc, Register((uint32)loReg), nvt, inGlue);
					inGlue = resLo.GetValue(2);
				}
				ReplaceUses(SDValue(node, 0), resLo);
			}
			// Copy the high half of the result, if it is needed.
			if (!(SDValue(node, 1).UseEmpty))
			{
				if (!resHi.IsValid)
				{
					resHi = mDAG.GetCopyFromReg(mDAG.EntryNode, loc, Register((uint32)hiReg), nvt, inGlue);
					inGlue = resHi.GetValue(2);
				}
				ReplaceUses(SDValue(node, 1), resHi);
			}
			mDAG.RemoveDeadNode(node);
			return;
		case ISD.SDIVREM, ISD.UDIVREM:
			var n0 = node[0];
			var n1 = node[1];
			int32 rOpc = 0;
			int32 mOpc = 0;
			let isSigned = opcode == ISD.SDIVREM;
			if (!isSigned)
			{
				switch (nvt)
				{
				case MVT.i8:
					rOpc = X86.DIV8r;
					mOpc = X86.DIV8m;
				case MVT.i16:
					rOpc = X86.DIV16r;
					mOpc = X86.DIV16m;
				case MVT.i32:
					rOpc = X86.DIV32r;
					mOpc = X86.DIV32m;
				case MVT.i64:
					rOpc = X86.DIV64r;
					mOpc = X86.DIV64m;
				default:
					Runtime.FatalError("Unsupported VT!");
				}
			}
			else
			{
				switch (nvt)
				{
				case MVT.i8:
					rOpc = X86.IDIV8r;
					mOpc = X86.IDIV8m;
				case MVT.i16:
					rOpc = X86.IDIV16r;
					mOpc = X86.IDIV16m;
				case MVT.i32:
					rOpc = X86.IDIV32r;
					mOpc = X86.IDIV32m;
				case MVT.i64:
					rOpc = X86.IDIV64r;
					mOpc = X86.IDIV64m;
				default:
					Runtime.FatalError("Unsupported VT!");
				}
			}
			int loReg = 0;
			int hiReg = 0;
			int clrReg = 0;
			int32 sExtOpcode = 0;
			switch (nvt)
			{
			case MVT.i8:
				loReg = X86.AL;
				clrReg = hiReg = X86.AH;
				sExtOpcode = 0;
				// Not used.
			case MVT.i16:
				loReg = X86.AX;
				hiReg = X86.DX;
				clrReg = X86.DX;
				sExtOpcode = X86.CWD;
			case MVT.i32:
				loReg = X86.EAX;
				clrReg = hiReg = X86.EDX;
				sExtOpcode = X86.CDQ;
			case MVT.i64:
				loReg = X86.RAX;
				clrReg = hiReg = X86.RDX;
				sExtOpcode = X86.CQO;
			default:
				Runtime.FatalError("Unsupported VT!");
			}
			SDValue tmp0 = default;
			SDValue tmp1 = default;
			SDValue tmp2 = default;
			SDValue tmp3 = default;
			SDValue tmp4 = default;
			let foldedLoad = TryFoldLoad(node, n1, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4);
			let signBitIsZero = mDAG.SignBitIsZero(n0);
			SDValue inGlue = default;
			if (nvt == MVT.i8)
			{
				// Special case for div8, just use a move with zero extension to AX to
				// clear the upper 8 bits (AH).
				SDValue tmp0 = default;
				SDValue tmp1 = default;
				SDValue tmp2 = default;
				SDValue tmp3 = default;
				SDValue tmp4 = default;
				SDValue chain = default;
				MachineSDNode move = null;
				if (TryFoldLoad(node, n0, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4))
				{
					SDValue[?] ops = .(tmp0, tmp1, tmp2, tmp3, tmp4, n0[0]);
					int32 opc = (isSigned && !signBitIsZero) ? X86.MOVSX16rm8 : X86.MOVZX16rm8;
					move = mDAG.GetMachineNode(opc, loc, MVT.i16, MVT.Other, ops);
					chain = SDValue(move, 1);
					ReplaceUses(n0.GetValue(1), chain);
					// Record the mem-refs
					mDAG.SetNodeMemRefs(move, MachineMemOperand[?](((LoadSDNode)n0.mNode).mMMO));
				}
				else
				{
					int32 opc = (isSigned && !signBitIsZero) ? X86.MOVSX16rr8 : X86.MOVZX16rr8;
					move = mDAG.GetMachineNode(opc, loc, MVT.i16, n0);
					chain = mDAG.EntryNode;
				}
				chain = mDAG.GetCopyToReg(chain, loc, Register(X86.AX), SDValue(move, 0), SDValue());
				inGlue = chain.GetValue(1);
			}
			else
			{
				inGlue = mDAG.GetCopyToReg(mDAG.EntryNode, loc, Register((uint32)loReg), n0, SDValue()).GetValue(1);
				if (isSigned && !signBitIsZero)
				{
					// Sign extend the low part into the high part.
					inGlue = SDValue(mDAG.GetMachineNode(sExtOpcode, loc, MVT.Glue, inGlue), 0);
				}
				else
				{
					// Zero out the high part, effectively zero extending the input.
					let vts = mDAG.GetVTList(MVT.i32, MVT.i32);
					var clrNode = SDValue(mDAG.GetMachineNode(X86.MOV32r0, loc, vts, Span<SDValue>()), 0);
					switch (nvt)
					{
					case MVT.i16:
						clrNode = SDValue(mDAG.GetMachineNode(TargetOpcode.EXTRACT_SUBREG, loc, MVT.i16, clrNode, mDAG.GetTargetConstant(X86.sub_16bit, loc, MVT.i32)), 0);
					case MVT.i32:
						break;
					case MVT.i64:
						clrNode = SDValue(mDAG.GetMachineNode(TargetOpcode.SUBREG_TO_REG, loc, MVT.i64, mDAG.GetTargetConstant(0, loc, MVT.i64), clrNode,
							mDAG.GetTargetConstant(X86.sub_32bit, loc, MVT.i32)), 0);
					default:
						Runtime.FatalError("Unexpected division source");
					}
					inGlue = mDAG.GetCopyToReg(mDAG.EntryNode, loc, Register((uint32)clrReg), clrNode, inGlue).GetValue(1);
				}
			}
			if (foldedLoad)
			{
				SDValue[?] ops = .(tmp0, tmp1, tmp2, tmp3, tmp4, n1[0], inGlue);
				let cNode = mDAG.GetMachineNode(mOpc, loc, MVT.Other, MVT.Glue, ops);
				inGlue = SDValue(cNode, 1);
				// Update the chain.
				ReplaceUses(n1.GetValue(1), SDValue(cNode, 0));
				// Record the mem-refs
				mDAG.SetNodeMemRefs(cNode, MachineMemOperand[?](((LoadSDNode)n1.mNode).mMMO));
			}
			else
				inGlue = SDValue(mDAG.GetMachineNode(rOpc, loc, MVT.Glue, n1, inGlue), 0);
			// Prevent use of AH in a REX instruction by explicitly copying it to
			// an ABCD_L register.
			// The current assumption of the register allocator is that isel
			// won't generate explicit references to the GR8_ABCD_H registers. If
			// the allocator and/or the backend get enhanced to be more robust in
			// that regard, this can be, and should be, removed.
			if ((hiReg == X86.AH) && !(SDValue(node, 1).UseEmpty))
			{
				let ahCopy = mDAG.GetRegister(Register(X86.AH), MVT.i8);
				int32 ahExtOpcode = isSigned ? X86.MOVSX32rr8_NOREX : X86.MOVZX32rr8_NOREX;
				let rNode = mDAG.GetMachineNode(ahExtOpcode, loc, MVT.i32, MVT.Glue, ahCopy, inGlue);
				var result = SDValue(rNode, 0);
				inGlue = SDValue(rNode, 1);
				result = mDAG.GetTargetExtractSubreg(X86.sub_8bit, loc, MVT.i8, result);
				ReplaceUses(SDValue(node, 1), result);
			}
			// Copy the division (low) result, if it is needed.
			if (!(SDValue(node, 0).UseEmpty))
			{
				let result = mDAG.GetCopyFromReg(mDAG.EntryNode, loc, Register((uint32)loReg), nvt, inGlue);
				inGlue = result.GetValue(2);
				ReplaceUses(SDValue(node, 0), result);
			}
			// Copy the remainder (high) result, if it is needed.
			if (!(SDValue(node, 1).UseEmpty))
			{
				let result = mDAG.GetCopyFromReg(mDAG.EntryNode, loc, Register((uint32)hiReg), nvt, inGlue);
				inGlue = result.GetValue(2);
				ReplaceUses(SDValue(node, 1), result);
			}
			mDAG.RemoveDeadNode(node);
			return;
		case X86ISD.FCMP, X86ISD.STRICT_FCMP, X86ISD.STRICT_FCMPS:
			let isStrictCmp = (node.mOpcode == X86ISD.STRICT_FCMP) || (node.mOpcode == X86ISD.STRICT_FCMPS);
			let n0 = node[isStrictCmp ? 1 : 0];
			let n1 = node[isStrictCmp ? 2 : 1];
			// Save the original VT of the compare.
			let cmpVT = n0.SimpleType;
			// Floating point needs special handling if we don't have FCOMI.
			if (mSubtarget.CanUseCMOV)
				break;
			let isSignaling = node.mOpcode == X86ISD.STRICT_FCMPS;
			int32 opc = 0;
			switch (cmpVT)
			{
			case MVT.f32:
				opc = isSignaling ? X86.COM_Fpr32 : X86.UCOM_Fpr32;
			case MVT.f64:
				opc = isSignaling ? X86.COM_Fpr64 : X86.UCOM_Fpr64;
			case MVT.f80:
				opc = isSignaling ? X86.COM_Fpr80 : X86.UCOM_Fpr80;
			default:
				Runtime.FatalError("Unexpected type!");
			}
			var chain = isStrictCmp ? node[0] : mDAG.EntryNode;
			SDValue glue = default;
			if (isStrictCmp)
			{
				let vts = mDAG.GetVTList(MVT.Other, MVT.Glue);
				chain = SDValue(mDAG.GetMachineNode(opc, loc, vts, SDValue[?](n0, n1, chain)), 0);
				glue = chain.GetValue(1);
			}
			else
				glue = SDValue(mDAG.GetMachineNode(opc, loc, MVT.Glue, n0, n1), 0);
			// Move FPSW to AX.
			let fnstsw = SDValue(mDAG.GetMachineNode(X86.FNSTSW16r, loc, MVT.i16, glue), 0);
			// Extract upper 8-bits of AX.
			let extract = mDAG.GetTargetExtractSubreg(X86.sub_8bit_hi, loc, MVT.i8, fnstsw);
			// Move AH into flags.
			// Some 64-bit targets lack SAHF support, but they do support FCOMI.
			let ah = mDAG.GetCopyToReg(chain, loc, Register(X86.AH), extract, SDValue());
			chain = ah;
			let sahf = SDValue(mDAG.GetMachineNode(X86.SAHF, loc, MVT.i32, ah.GetValue(1)), 0);
			if (isStrictCmp)
				ReplaceUses(SDValue(node, 1), chain);
			ReplaceUses(SDValue(node, 0), sahf);
			mDAG.RemoveDeadNode(node);
			return;
		case X86ISD.CMP:
			var n0 = node[0];
			let n1 = node[1];
			// Optimizations for TEST compares.
			if (!SDPattern.IsNullConstant(n1))
				break;
			// Save the original VT of the compare.
			let cmpVT = n0.SimpleType;
			// If we are comparing (and (shr X, C, Mask) with 0, emit a BEXTR followed
			// by a test instruction. The test should be removed later by
			// analyzeCompare if we are using only the zero flag.
			// TODO: Should we check the users and use the BEXTR flags directly?
			if ((n0.Opcode == ISD.AND) && n0.HasOneUse)
			{
				var newNode = MatchBEXTRFromAndImm(n0.mNode);
				if (newNode != null)
				{
					int32 testOpc = (cmpVT == MVT.i64) ? X86.TEST64rr : X86.TEST32rr;
					let bextr = SDValue(newNode, 0);
					newNode = mDAG.GetMachineNode(testOpc, loc, MVT.i32, bextr, bextr);
					ReplaceUses(SDValue(node, 0), SDValue(newNode, 0));
					mDAG.RemoveDeadNode(node);
					return;
				}
			}
			// We can peek through truncates, but we need to be careful below.
			if ((n0.Opcode == ISD.TRUNCATE) && n0.HasOneUse)
				n0 = n0[0];
			// Look for (X86cmp (and $op, $imm), 0) and see if we can convert it to
			// use a smaller encoding.
			// Look past the truncate if CMP is the only use of it.
			if ((n0.Opcode == ISD.AND) && n0.mNode.HasOneUse && (n0.Type != MVT.i8))
			{
				let maskC = n0[1].mNode as ConstantSDNode;
				if (maskC == null)
					break;
				// We may have looked through a truncate so mask off any bits that
				// shouldn't be part of the compare.
				var mask = maskC.ZExtValue;
				mask &= MathExtras.MaskTrailingOnes(cmpVT.ScalarBits);
				int maskStart = 0;
				int maskLength = 0;
				// Check if we can replace AND+IMM{32,64} with a shift. This is possible
				// for masks like 0xFF000000 or 0x00FFFFFF and if we care only about the
				// zero flag.
				if ((cmpVT == MVT.i64) && !MathExtras.IsIntN(8, ((int64)mask)) && MathExtras.IsShiftedMask(mask, ref maskStart, ref maskLength) && OnlyUsesZeroFlag(SDValue(node, 0)))
				{
					int32 shiftOpcode = ISD.DELETED_NODE;
					int shiftAmt = 0;
					int subRegIdx = 0;
					MVT subRegVT = default;
					int32 testOpcode = 0;
					let leadingZeros = MathExtras.CountLeadingZeros(mask);
					let trailingZeros = MathExtras.CountTrailingZeros(mask);
					// With leading/trailing zeros, the transform is profitable if we can
					// eliminate a movabsq or shrink a 32-bit immediate to 8-bit without
					// incurring any extra register moves.
					let savesBytes = !MathExtras.IsIntN(32, ((int64)mask)) || n0[0].HasOneUse;
					if ((leadingZeros == 0) && savesBytes)
					{
						// If the mask covers the most significant bit, then we can replace
						// TEST+AND with a SHR and check eflags.
						// This emits a redundant TEST which is subsequently eliminated.
						shiftOpcode = mSubtarget.HasNDD ? X86.SHR64ri_ND : X86.SHR64ri;
						shiftAmt = trailingZeros;
						subRegIdx = 0;
						testOpcode = X86.TEST64rr;
					}
					else if ((trailingZeros == 0) && savesBytes)
					{
						// If the mask covers the least significant bit, then we can replace
						// TEST+AND with a SHL and check eflags.
						// This emits a redundant TEST which is subsequently eliminated.
						shiftOpcode = mSubtarget.HasNDD ? X86.SHL64ri_ND : X86.SHL64ri;
						shiftAmt = leadingZeros;
						subRegIdx = 0;
						testOpcode = X86.TEST64rr;
					}
					else if (maskC.HasOneUse && !MathExtras.IsIntN(32, ((int64)mask)))
					{
						// If the shifted mask extends into the high half and is 8/16/32 bits
						// wide, then replace it with a SHR and a TEST8rr/TEST16rr/TEST32rr.
						int popCount = (64 - leadingZeros) - trailingZeros;
						if (popCount == 8)
						{
							shiftOpcode = mSubtarget.HasNDD ? X86.SHR64ri_ND : X86.SHR64ri;
							shiftAmt = trailingZeros;
							subRegIdx = X86.sub_8bit;
							subRegVT = MVT.i8;
							testOpcode = X86.TEST8rr;
						}
						else if (popCount == 16)
						{
							shiftOpcode = mSubtarget.HasNDD ? X86.SHR64ri_ND : X86.SHR64ri;
							shiftAmt = trailingZeros;
							subRegIdx = X86.sub_16bit;
							subRegVT = MVT.i16;
							testOpcode = X86.TEST16rr;
						}
						else if (popCount == 32)
						{
							shiftOpcode = mSubtarget.HasNDD ? X86.SHR64ri_ND : X86.SHR64ri;
							shiftAmt = trailingZeros;
							subRegIdx = X86.sub_32bit;
							subRegVT = MVT.i32;
							testOpcode = X86.TEST32rr;
						}
					}
					if (shiftOpcode != ISD.DELETED_NODE)
					{
						let shiftC = mDAG.GetTargetConstant((uint64)shiftAmt, loc, MVT.i64);
						var shift = SDValue(mDAG.GetMachineNode(shiftOpcode, loc, MVT.i64, MVT.i32, n0[0], shiftC), 0);
						if (subRegIdx != 0)
							shift = mDAG.GetTargetExtractSubreg(subRegIdx, loc, subRegVT, shift);
						let test = mDAG.GetMachineNode(testOpcode, loc, MVT.i32, shift, shift);
						ReplaceNode(node, test);
						return;
					}
				}
				MVT type = default;
				int subRegOp = 0;
				int32 rOpc = 0;
				int32 mOpc = 0;
				// For each of these checks we need to be careful if the sign flag is
				// being used. It is only safe to use the sign flag in two conditions,
				// either the sign bit in the shrunken mask is zero or the final test
				// size is equal to the original compare size.
				if (MathExtras.IsUIntN(8, mask) && (((mask & 0x80) == 0) || (cmpVT == MVT.i8) || HasNoSignFlagUses(SDValue(node, 0))))
				{
					// For example, convert "testl %eax, $8" to "testb %al, $8"
					type = MVT.i8;
					subRegOp = X86.sub_8bit;
					rOpc = X86.TEST8ri;
					mOpc = X86.TEST8mi;
				}
				else if (mOptForMinSize && MathExtras.IsUIntN(16, mask) && (((mask & 0x8000) == 0) || (cmpVT == MVT.i16) || HasNoSignFlagUses(SDValue(node, 0))))
				{
					// For example, "testl %eax, $32776" to "testw %ax, $32776".
					// NOTE: We only want to form TESTW instructions if optimizing for
					// min size. Otherwise we only save one byte and possibly get a length
					// changing prefix penalty in the decoders.
					type = MVT.i16;
					subRegOp = X86.sub_16bit;
					rOpc = X86.TEST16ri;
					mOpc = X86.TEST16mi;
				}
				else if (MathExtras.IsUIntN(32, mask) && (n0.Type != MVT.i16) && ((((mask & 0x80000000) == 0) &&
					((cmpVT != MVT.i16) || ((mask & 0x8000) == 0))) || (cmpVT == MVT.i32) || HasNoSignFlagUses(SDValue(node, 0))))
				{
					// For example, "testq %rax, $268468232" to "testl %eax, $268468232".
					// NOTE: We only want to run that transform if N0 is 32 or 64 bits.
					// Otherwize, we find ourselves in a position where we have to do
					// promotion. If previous passes did not promote the and, we assume
					// they had a good reason not to and do not promote here.
					type = MVT.i32;
					subRegOp = X86.sub_32bit;
					rOpc = X86.TEST32ri;
					mOpc = X86.TEST32mi;
				}
				else
				{
					// No eligible transformation was found.
					break;
				}
				let imm = mDAG.GetTargetConstant(mask, loc, type);
				var reg = n0[0];
				// Emit a testl or testw.
				MachineSDNode newNode = null;
				SDValue tmp0 = default;
				SDValue tmp1 = default;
				SDValue tmp2 = default;
				SDValue tmp3 = default;
				SDValue tmp4 = default;
				if (TryFoldLoad(node, n0.mNode, reg, ref tmp0, ref tmp1, ref tmp2, ref tmp3, ref tmp4))
				{
					if (let loadN = n0[0].mNode as LoadSDNode)
					{
						if (!loadN.IsSimple)
						{
							int numVolBits = loadN.GetType(0).Bits;
							if (((mOpc == X86.TEST8mi) && (numVolBits != 8)) || ((mOpc == X86.TEST16mi) && (numVolBits != 16)) || ((mOpc == X86.TEST32mi) && (numVolBits != 32)))
								break;
						}
					}
					SDValue[?] ops = .(tmp0, tmp1, tmp2, tmp3, tmp4, imm, reg[0]);
					newNode = mDAG.GetMachineNode(mOpc, loc, MVT.i32, MVT.Other, ops);
					// Update the chain.
					ReplaceUses(reg.GetValue(1), SDValue(newNode, 1));
					// Record the mem-refs
					mDAG.SetNodeMemRefs(newNode, MachineMemOperand[?](((LoadSDNode)reg.mNode).mMMO));
				}
				else
				{
					// Extract the subregister if necessary.
					if (n0.Type != type)
						reg = mDAG.GetTargetExtractSubreg(subRegOp, loc, type, reg);
					newNode = mDAG.GetMachineNode(rOpc, loc, MVT.i32, reg, imm);
				}
				// Replace CMP with TEST.
				ReplaceNode(node, newNode);
				return;
			}
		case X86ISD.PCMPISTR:
			if (!mSubtarget.HasSSE42)
				break;
			let needIndex = !(SDValue(node, 0).UseEmpty);
			let needMask = !(SDValue(node, 1).UseEmpty);
			// We can't fold a load if we are going to make two instructions.
			let mayFoldLoad = !needIndex || !needMask;
			MachineSDNode cNode = null;
			if (needMask)
			{
				int32 rOpc = mSubtarget.HasAVX ? X86.VPCMPISTRMrri : X86.PCMPISTRMrri;
				int32 mOpc = mSubtarget.HasAVX ? X86.VPCMPISTRMrmi : X86.PCMPISTRMrmi;
				cNode = EmitPCMPISTR(rOpc, mOpc, mayFoldLoad, loc, MVT.v16i8, node);
				ReplaceUses(SDValue(node, 1), SDValue(cNode, 0));
			}
			if (needIndex || !needMask)
			{
				int32 rOpc = mSubtarget.HasAVX ? X86.VPCMPISTRIrri : X86.PCMPISTRIrri;
				int32 mOpc = mSubtarget.HasAVX ? X86.VPCMPISTRIrmi : X86.PCMPISTRIrmi;
				cNode = EmitPCMPISTR(rOpc, mOpc, mayFoldLoad, loc, MVT.i32, node);
				ReplaceUses(SDValue(node, 0), SDValue(cNode, 0));
			}
			// Connect the flag usage to the last instruction created.
			ReplaceUses(SDValue(node, 2), SDValue(cNode, 1));
			mDAG.RemoveDeadNode(node);
			return;
		case X86ISD.PCMPESTR:
			if (!mSubtarget.HasSSE42)
				break;
			// Copy the two implicit register inputs.
			var inGlue = mDAG.GetCopyToReg(mDAG.EntryNode, loc, Register(X86.EAX), node[1], SDValue()).GetValue(1);
			inGlue = mDAG.GetCopyToReg(mDAG.EntryNode, loc, Register(X86.EDX), node[3], inGlue).GetValue(1);
			let needIndex = !(SDValue(node, 0).UseEmpty);
			let needMask = !(SDValue(node, 1).UseEmpty);
			// We can't fold a load if we are going to make two instructions.
			let mayFoldLoad = !needIndex || !needMask;
			MachineSDNode cNode = null;
			if (needMask)
			{
				int32 rOpc = mSubtarget.HasAVX ? X86.VPCMPESTRMrri : X86.PCMPESTRMrri;
				int32 mOpc = mSubtarget.HasAVX ? X86.VPCMPESTRMrmi : X86.PCMPESTRMrmi;
				cNode = EmitPCMPESTR(rOpc, mOpc, mayFoldLoad, loc, MVT.v16i8, node, ref inGlue);
				ReplaceUses(SDValue(node, 1), SDValue(cNode, 0));
			}
			if (needIndex || !needMask)
			{
				int32 rOpc = mSubtarget.HasAVX ? X86.VPCMPESTRIrri : X86.PCMPESTRIrri;
				int32 mOpc = mSubtarget.HasAVX ? X86.VPCMPESTRIrmi : X86.PCMPESTRIrmi;
				cNode = EmitPCMPESTR(rOpc, mOpc, mayFoldLoad, loc, MVT.i32, node, ref inGlue);
				ReplaceUses(SDValue(node, 0), SDValue(cNode, 0));
			}
			// Connect the flag usage to the last instruction created.
			ReplaceUses(SDValue(node, 2), SDValue(cNode, 1));
			mDAG.RemoveDeadNode(node);
			return;
		case ISD.SETCC:
			if (nvt.IsVector && TryVPTESTM(node, SDValue(node, 0), SDValue()))
				return;
		case ISD.STORE:
			if (FoldLoadStoreIntoMemOperand(node))
				return;
		case X86ISD.SETCC_CARRY:
			let type = node.GetSimpleType(0);
			SDValue result = default;
			if (mSubtarget.HasSBBDepBreaking)
			{
				// We have to do this manually because tblgen will put the eflags copy in
				// the wrong place if we use an extract_subreg in the pattern.
				// Copy flags to the EFLAGS register and glue it to next node.
				let eflags = mDAG.GetCopyToReg(mDAG.EntryNode, loc, Register(X86.EFLAGS), node[1], SDValue());
				// Create a 64-bit instruction if the result is 64-bits otherwise use the
				// 32-bit version.
				int32 opc = (type == MVT.i64) ? X86.SETB_C64r : X86.SETB_C32r;
				let setVT = (type == MVT.i64) ? MVT.i64 : MVT.i32;
				result = SDValue(mDAG.GetMachineNode(opc, loc, setVT, eflags, eflags.GetValue(1)), 0);
			}
			else
			{
				// The target does not recognize sbb with the same reg operand as a
				// no-source idiom, so we explicitly zero the input values.
				result = GetSBBZero(node);
			}
			// For less than 32-bits we need to extract from the 32-bit node.
			if ((type == MVT.i8) || (type == MVT.i16))
			{
				int subIndex = (type == MVT.i16) ? X86.sub_16bit : X86.sub_8bit;
				result = mDAG.GetTargetExtractSubreg(subIndex, loc, type, result);
			}
			ReplaceUses(SDValue(node, 0), result);
			mDAG.RemoveDeadNode(node);
			return;
		case X86ISD.SBB:
			if (SDPattern.IsNullConstant(node[0]) && SDPattern.IsNullConstant(node[1]))
			{
				var result = GetSBBZero(node);
				// Replace the flag use.
				ReplaceUses(SDValue(node, 1), result.GetValue(1));
				// Replace the result use.
				if (!(SDValue(node, 0).UseEmpty))
				{
					// For less than 32-bits we need to extract from the 32-bit node.
					let type = node.GetSimpleType(0);
					if ((type == MVT.i8) || (type == MVT.i16))
					{
						int subIndex = (type == MVT.i16) ? X86.sub_16bit : X86.sub_8bit;
						result = mDAG.GetTargetExtractSubreg(subIndex, loc, type, result);
					}
					ReplaceUses(SDValue(node, 0), result);
				}
				mDAG.RemoveDeadNode(node);
				return;
			}
		case X86ISD.MGATHER:
			let mgt = (MemIntrinsicSDNode)node;
			let indexOp = mgt[4];
			let mask = mgt[2];
			let indexVT = indexOp.SimpleType;
			let valueVT = node.GetSimpleType(0);
			let maskVT = mask.SimpleType;
			// This is just to prevent crashes if the nodes are malformed somehow. We're
			// otherwise only doing loose type checking in here based on type what
			// a type constraint would say just like table based isel.
			if (!valueVT.IsVector || !maskVT.IsVector)
				break;
			let numElts = valueVT.Count;
			let valueSVT = valueVT.Scalar;
			let isFP = valueSVT.IsFloatingPoint;
			int eltSize = valueSVT.Bits;
			int32 opc = 0;
			let avx512Gather = maskVT.Scalar == MVT.i1;
			if (avx512Gather)
			{
				if ((indexVT == MVT.v4i32) && (numElts == 4) && (eltSize == 32))
					opc = isFP ? X86.VGATHERDPSZ128rm : X86.VPGATHERDDZ128rm;
				else if ((indexVT == MVT.v8i32) && (numElts == 8) && (eltSize == 32))
					opc = isFP ? X86.VGATHERDPSZ256rm : X86.VPGATHERDDZ256rm;
				else if ((indexVT == MVT.v16i32) && (numElts == 16) && (eltSize == 32))
					opc = isFP ? X86.VGATHERDPSZrm : X86.VPGATHERDDZrm;
				else if ((indexVT == MVT.v4i32) && (numElts == 2) && (eltSize == 64))
					opc = isFP ? X86.VGATHERDPDZ128rm : X86.VPGATHERDQZ128rm;
				else if ((indexVT == MVT.v4i32) && (numElts == 4) && (eltSize == 64))
					opc = isFP ? X86.VGATHERDPDZ256rm : X86.VPGATHERDQZ256rm;
				else if ((indexVT == MVT.v8i32) && (numElts == 8) && (eltSize == 64))
					opc = isFP ? X86.VGATHERDPDZrm : X86.VPGATHERDQZrm;
				else if ((indexVT == MVT.v2i64) && (numElts == 4) && (eltSize == 32))
					opc = isFP ? X86.VGATHERQPSZ128rm : X86.VPGATHERQDZ128rm;
				else if ((indexVT == MVT.v4i64) && (numElts == 4) && (eltSize == 32))
					opc = isFP ? X86.VGATHERQPSZ256rm : X86.VPGATHERQDZ256rm;
				else if ((indexVT == MVT.v8i64) && (numElts == 8) && (eltSize == 32))
					opc = isFP ? X86.VGATHERQPSZrm : X86.VPGATHERQDZrm;
				else if ((indexVT == MVT.v2i64) && (numElts == 2) && (eltSize == 64))
					opc = isFP ? X86.VGATHERQPDZ128rm : X86.VPGATHERQQZ128rm;
				else if ((indexVT == MVT.v4i64) && (numElts == 4) && (eltSize == 64))
					opc = isFP ? X86.VGATHERQPDZ256rm : X86.VPGATHERQQZ256rm;
				else if ((indexVT == MVT.v8i64) && (numElts == 8) && (eltSize == 64))
					opc = isFP ? X86.VGATHERQPDZrm : X86.VPGATHERQQZrm;
			}
			else
			{
				if ((indexVT == MVT.v4i32) && (numElts == 4) && (eltSize == 32))
					opc = isFP ? X86.VGATHERDPSrm : X86.VPGATHERDDrm;
				else if ((indexVT == MVT.v8i32) && (numElts == 8) && (eltSize == 32))
					opc = isFP ? X86.VGATHERDPSYrm : X86.VPGATHERDDYrm;
				else if ((indexVT == MVT.v4i32) && (numElts == 2) && (eltSize == 64))
					opc = isFP ? X86.VGATHERDPDrm : X86.VPGATHERDQrm;
				else if ((indexVT == MVT.v4i32) && (numElts == 4) && (eltSize == 64))
					opc = isFP ? X86.VGATHERDPDYrm : X86.VPGATHERDQYrm;
				else if ((indexVT == MVT.v2i64) && (numElts == 4) && (eltSize == 32))
					opc = isFP ? X86.VGATHERQPSrm : X86.VPGATHERQDrm;
				else if ((indexVT == MVT.v4i64) && (numElts == 4) && (eltSize == 32))
					opc = isFP ? X86.VGATHERQPSYrm : X86.VPGATHERQDYrm;
				else if ((indexVT == MVT.v2i64) && (numElts == 2) && (eltSize == 64))
					opc = isFP ? X86.VGATHERQPDrm : X86.VPGATHERQQrm;
				else if ((indexVT == MVT.v4i64) && (numElts == 4) && (eltSize == 64))
					opc = isFP ? X86.VGATHERQPDYrm : X86.VPGATHERQQYrm;
			}
			if (opc == 0)
				break;
			SDValue baseValue = default;
			SDValue scale = default;
			SDValue index = default;
			SDValue disp = default;
			SDValue segment = default;
			if (!SelectVectorAddr(mgt, mgt[3], indexOp, mgt[5], ref baseValue, ref scale, ref index, ref disp, ref segment))
				break;
			let passThru = mgt[1];
			let chain = mgt.Chain;
			// Gather instructions have a mask output not in the ISD node.
			let vts = mDAG.GetVTList(valueVT, maskVT, MVT.Other);
			MachineSDNode newNode = null;
			if (avx512Gather)
			{
				SDValue[?] ops = .(passThru, mask, baseValue, scale, index, disp, segment, chain);
				newNode = mDAG.GetMachineNode(opc, loc, vts, ops);
			}
			else
			{
				SDValue[?] ops = .(passThru, baseValue, scale, index, disp, segment, mask, chain);
				newNode = mDAG.GetMachineNode(opc, loc, vts, ops);
			}
			mDAG.SetNodeMemRefs(newNode, MachineMemOperand[?](mgt.mMMO));
			ReplaceUses(SDValue(node, 0), SDValue(newNode, 0));
			ReplaceUses(SDValue(node, 1), SDValue(newNode, 2));
			mDAG.RemoveDeadNode(node);
			return;
		case X86ISD.MSCATTER:
			let sc = (MemIntrinsicSDNode)node;
			let value = sc[1];
			let indexOp = sc[4];
			let indexVT = indexOp.SimpleType;
			let valueVT = value.SimpleType;
			// This is just to prevent crashes if the nodes are malformed somehow. We're
			// otherwise only doing loose type checking in here based on type what
			// a type constraint would say just like table based isel.
			if (!valueVT.IsVector)
				break;
			let numElts = valueVT.Count;
			let valueSVT = valueVT.Scalar;
			let isFP = valueSVT.IsFloatingPoint;
			int eltSize = valueSVT.Bits;
			int32 opc = 0;
			if ((indexVT == MVT.v4i32) && (numElts == 4) && (eltSize == 32))
				opc = isFP ? X86.VSCATTERDPSZ128mr : X86.VPSCATTERDDZ128mr;
			else if ((indexVT == MVT.v8i32) && (numElts == 8) && (eltSize == 32))
				opc = isFP ? X86.VSCATTERDPSZ256mr : X86.VPSCATTERDDZ256mr;
			else if ((indexVT == MVT.v16i32) && (numElts == 16) && (eltSize == 32))
				opc = isFP ? X86.VSCATTERDPSZmr : X86.VPSCATTERDDZmr;
			else if ((indexVT == MVT.v4i32) && (numElts == 2) && (eltSize == 64))
				opc = isFP ? X86.VSCATTERDPDZ128mr : X86.VPSCATTERDQZ128mr;
			else if ((indexVT == MVT.v4i32) && (numElts == 4) && (eltSize == 64))
				opc = isFP ? X86.VSCATTERDPDZ256mr : X86.VPSCATTERDQZ256mr;
			else if ((indexVT == MVT.v8i32) && (numElts == 8) && (eltSize == 64))
				opc = isFP ? X86.VSCATTERDPDZmr : X86.VPSCATTERDQZmr;
			else if ((indexVT == MVT.v2i64) && (numElts == 4) && (eltSize == 32))
				opc = isFP ? X86.VSCATTERQPSZ128mr : X86.VPSCATTERQDZ128mr;
			else if ((indexVT == MVT.v4i64) && (numElts == 4) && (eltSize == 32))
				opc = isFP ? X86.VSCATTERQPSZ256mr : X86.VPSCATTERQDZ256mr;
			else if ((indexVT == MVT.v8i64) && (numElts == 8) && (eltSize == 32))
				opc = isFP ? X86.VSCATTERQPSZmr : X86.VPSCATTERQDZmr;
			else if ((indexVT == MVT.v2i64) && (numElts == 2) && (eltSize == 64))
				opc = isFP ? X86.VSCATTERQPDZ128mr : X86.VPSCATTERQQZ128mr;
			else if ((indexVT == MVT.v4i64) && (numElts == 4) && (eltSize == 64))
				opc = isFP ? X86.VSCATTERQPDZ256mr : X86.VPSCATTERQQZ256mr;
			else if ((indexVT == MVT.v8i64) && (numElts == 8) && (eltSize == 64))
				opc = isFP ? X86.VSCATTERQPDZmr : X86.VPSCATTERQQZmr;
			else
				break;
			SDValue baseValue = default;
			SDValue scale = default;
			SDValue index = default;
			SDValue disp = default;
			SDValue segment = default;
			if (!SelectVectorAddr(sc, sc[3], indexOp, sc[5], ref baseValue, ref scale, ref index, ref disp, ref segment))
				break;
			let mask = sc[2];
			let chain = sc.Chain;
			// Scatter instructions have a mask output not in the ISD node.
			let vts = mDAG.GetVTList(mask.Type, MVT.Other);
			SDValue[?] ops = .(baseValue, scale, index, disp, segment, mask, value, chain);
			let newNode = mDAG.GetMachineNode(opc, loc, vts, ops);
			mDAG.SetNodeMemRefs(newNode, MachineMemOperand[?](sc.mMMO));
			ReplaceUses(SDValue(node, 0), SDValue(newNode, 1));
			mDAG.RemoveDeadNode(node);
			return;
		case ISD.PREALLOCATED_SETUP:
			let mfi = (X86MachineFunctionInfo)mDAG.mMF.mInfo;
			let callId = mfi.GetPreallocatedID(((SrcValueSDNode)node[1].mNode).mValue);
			let chain = node[0];
			let callIdValue = mDAG.GetTargetConstant((uint64)callId, loc, MVT.i32);
			let newValue = mDAG.GetMachineNode(TargetOpcode.PREALLOCATED_SETUP, loc, MVT.Other, callIdValue, chain);
			ReplaceUses(SDValue(node, 0), SDValue(newValue, 0));
			// Chain
			mDAG.RemoveDeadNode(node);
			return;
		case ISD.PREALLOCATED_ARG:
			let mfi = (X86MachineFunctionInfo)mDAG.mMF.mInfo;
			let callId = mfi.GetPreallocatedID(((SrcValueSDNode)node[1].mNode).mValue);
			let chain = node[0];
			let callIdValue = mDAG.GetTargetConstant((uint64)callId, loc, MVT.i32);
			let argIndex = node[2];
			SDValue[3] ops = ?;
			ops[0] = callIdValue;
			ops[1] = argIndex;
			ops[2] = chain;
			let newValue = mDAG.GetMachineNode(TargetOpcode.PREALLOCATED_ARG, loc, mDAG.GetVTList(mTLI.GetPointerTy(mDAG.mDataLayout), MVT.Other), ops);
			ReplaceUses(SDValue(node, 0), SDValue(newValue, 0));
			// Arg pointer
			ReplaceUses(SDValue(node, 1), SDValue(newValue, 1));
			// Chain
			mDAG.RemoveDeadNode(node);
			return;
		case X86ISD.AESENCWIDE128KL, X86ISD.AESDECWIDE128KL, X86ISD.AESENCWIDE256KL, X86ISD.AESDECWIDE256KL:
			if (!mSubtarget.HasWIDEKL)
				break;
			int32 opcode = 0;
			switch (node.mOpcode)
			{
			case X86ISD.AESENCWIDE128KL:
				opcode = X86.AESENCWIDE128KL;
			case X86ISD.AESDECWIDE128KL:
				opcode = X86.AESDECWIDE128KL;
			case X86ISD.AESENCWIDE256KL:
				opcode = X86.AESENCWIDE256KL;
			case X86ISD.AESDECWIDE256KL:
				opcode = X86.AESDECWIDE256KL;
			default:
				Runtime.FatalError("Unexpected opcode!");
			}
			var chain = node[0];
			let addr = node[1];
			SDValue baseValue = default;
			SDValue scale = default;
			SDValue index = default;
			SDValue disp = default;
			SDValue segment = default;
			if (!SelectAddr(node, addr, ref baseValue, ref scale, ref index, ref disp, ref segment))
				break;
			chain = mDAG.GetCopyToReg(chain, loc, Register(X86.XMM0), node[2], SDValue());
			chain = mDAG.GetCopyToReg(chain, loc, Register(X86.XMM1), node[3], chain.GetValue(1));
			chain = mDAG.GetCopyToReg(chain, loc, Register(X86.XMM2), node[4], chain.GetValue(1));
			chain = mDAG.GetCopyToReg(chain, loc, Register(X86.XMM3), node[5], chain.GetValue(1));
			chain = mDAG.GetCopyToReg(chain, loc, Register(X86.XMM4), node[6], chain.GetValue(1));
			chain = mDAG.GetCopyToReg(chain, loc, Register(X86.XMM5), node[7], chain.GetValue(1));
			chain = mDAG.GetCopyToReg(chain, loc, Register(X86.XMM6), node[8], chain.GetValue(1));
			chain = mDAG.GetCopyToReg(chain, loc, Register(X86.XMM7), node[9], chain.GetValue(1));
			let res = mDAG.GetMachineNode(opcode, loc, node.mTypes, SDValue[?](baseValue, scale, index, disp, segment, chain, chain.GetValue(1)));
			mDAG.SetNodeMemRefs(res, MachineMemOperand[?](((MemSDNode)node).mMMO));
			ReplaceNode(node, res);
			return;
		case X86ISD.POP_FROM_X87_REG:
			let chain = node[0];
			let reg = ((RegisterSDNode)node[1].mNode).mRegister;
			SDValue glue = default;
			if (node.NumValues == 3)
				glue = node[2];
			let copy = mDAG.GetCopyFromReg(chain, loc, reg, node.GetType(0), glue);
			ReplaceNode(node, copy.mNode);
			return;
		default:
			break;
		}
		SelectCode(node);
	}

	protected override bool SelectInlineAsmMemoryOperand(SDValue op, int constraintID, List<SDValue> outOps)
	{
		SDValue op0 = default;
		SDValue op1 = default;
		SDValue op2 = default;
		SDValue op3 = default;
		SDValue op4 = default;
		var flags = InlineAsmFlag(.Mem, 1);
		flags.MemConstraint = constraintID;
		switch (flags.MemConstraintName)
		{
		case "o", "v", "m", "X", "p":
			if (!SelectAddr(null, op, ref op0, ref op1, ref op2, ref op3, ref op4))
				return true;
		default:
			Runtime.FatalError("Unexpected asm memory constraint");
		}
		outOps.Add(op0);
		outOps.Add(op1);
		outOps.Add(op2);
		outOps.Add(op3);
		outOps.Add(op4);
		return false;
	}

}
