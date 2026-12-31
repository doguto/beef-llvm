// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp and X86ISelLowering.h (what is legal, cheap or worth doing on x86)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	public override LegalizeTypeAction GetPreferredVectorAction(MVT type)
	{
		if (((type == MVT.v32i1) || (type == MVT.v64i1)) && mSubtarget.HasAVX512 && !mSubtarget.HasBWI)
			return LegalizeTypeAction.SplitVector;
		// Since v8f16 is legal, widen anything over v4f16.
		if (!type.IsScalableVector && (type.Count != 1) && (type.Count <= 4) && !mSubtarget.HasF16C && (type.Scalar == MVT.f16))
			return LegalizeTypeAction.SplitVector;
		if (!type.IsScalableVector && (type.Count != 1) && (type.Scalar != MVT.i1))
			return LegalizeTypeAction.WidenVector;
		return base.GetPreferredVectorAction(type);
	}

	public override bool ShouldReduceLoadWidth(SDNode load, LoadExtType extTy, EVT newVT, int? byteOffset)
	{
		SDNode PeekThroughOneUserBitcasts(SDNode n)
		{
			var n;
			while ((n.mOpcode == ISD.BITCAST) && n.HasOneUse)
				n = n.FirstUser;
			return n;
		}
		// "ELF Handling for Thread-Local Storage" specifies that R_X86_64_GOTTPOFF
		// relocation target a movq or addq instruction: don't let the load shrink.
		let basePtr = ((LoadSDNode)load).BasePtr;
		if (basePtr.Opcode == X86ISD.WrapperRIP)
		{
			if (let ga = basePtr[0].mNode as GlobalAddressSDNode)
				return ga.mTargetFlags != X86II.MO_GOTTPOFF;
		}
		// If this is an (1) AVX vector load with (2) multiple uses and (3) all of
		// those uses are extracted directly into a store, then the extract + store
		// can be store-folded, or (4) any use will be used by legal full width
		// instruction. Then, it's probably not worth splitting the load.
		let type = load.GetType(0);
		if ((type.Is256BitVector || type.Is512BitVector) && !(SDValue(load, 0).HasOneUse))
		{
			var fullWidthUse = false;
			var allExtractStores = true;
			for (let use in load.Uses)
			{
				// Skip uses of the chain value. Result 0 of the node is the load value.
				if (use.ResNo != 0)
					continue;
				let user = PeekThroughOneUserBitcasts(use.mUser);
				// If this use is an extract + store, it's probably not worth splitting.
				if ((user.mOpcode == ISD.EXTRACT_SUBVECTOR) && Algorithms.AllOf(user.Users, scope (u) => PeekThroughOneUserBitcasts(u).mOpcode == ISD.STORE))
					continue;
				allExtractStores = false;
				// If any use is a full width legal/target bin op, then assume its legal
				// and won't split.
				if (IsBinOp(user.mOpcode) && (IsOperationLegal(user.mOpcode, user.GetType(0)) || (user.mOpcode > ISD.BUILTIN_OP_END)))
					fullWidthUse = true;
			}
			if (allExtractStores)
				return false;
			// If we have an user that uses the full vector width, then this use is
			// only worth splitting if the offset isn't 0 (to avoid an
			// EXTRACT_SUBVECTOR) or we're loading a scalar integer.
			if (fullWidthUse)
				return ((byteOffset ?? 0) > 0) || newVT.IsScalarInteger;
		}
		return true;
	}

	/// Returns true if it is beneficial to convert a load of a constant
	/// to just the constant itself.
	public override bool ShouldConvertConstantLoadToIntImm(APInt imm, IRType ty)
	{
		int bitSize = ty.PrimitiveSizeInBits;
		if ((bitSize == 0) || (bitSize > 64))
			return false;
		return true;
	}

	public override bool ReduceSelectOfFPConstantLoads(EVT cmpOpVT)
	{
		// If we are using XMM registers in the ABI and the condition of the select is
		// a floating-point compare and we have blendv or conditional move, then it is
		// cheaper to select instead of doing a cross-register move and creating a
		// load that depends on the compare result.
		let isFPSetCC = cmpOpVT.IsFloatingPoint && (cmpOpVT != MVT.f128);
		return !isFPSetCC || !mSubtarget.IsTarget64BitLP64 || !mSubtarget.HasAVX;
	}

	public override bool ConvertSelectOfConstantsToMath(EVT type)
	{
		// TODO: It might be a win to ease or lift this restriction, but the generic
		// folds in DAGCombiner conflict with vector folds for an AVX512 target.
		if (type.IsVector && mSubtarget.HasAVX512)
			return false;
		return true;
	}

	public override bool DecomposeMulByConstant(Context context, EVT type, SDValue c)
	{
		var type;
		// TODO: We handle scalars using custom code, but generic combining could make
		// that unnecessary.
		APInt mulC = default;
		if (!SDPattern.IsConstantSplatVector(c.mNode, out mulC))
			return false;
		// Find the type this will be legalized too. Otherwise we might prematurely
		// convert this to shl+add/sub and then still have to type legalize those ops.
		// Another choice would be to defer the decision for illegal types until
		// after type legalization. But constant splat vectors of i64 can't make it
		// through type legalization on 32-bit targets so we would need to special
		// case vXi64.
		while (GetTypeAction(type) != LegalizeTypeAction.Legal)
			type = GetTypeToTransformTo(type);
		// If vector multiply is legal, assume that's faster than shl + add/sub.
		// Multiply is a complex op with higher latency and lower throughput in
		// most implementations, sub-vXi32 vector multiplies are always fast,
		// vXi32 mustn't have a SlowMULLD implementation, and anything larger (vXi64)
		// is always going to be slow.
		int eltSizeInBits = type.ScalarBits;
		if (IsOperationLegal(ISD.MUL, type) && (eltSizeInBits <= 32) && ((eltSizeInBits != 32) || !mSubtarget.IsPMULLDSlow))
			return false;
		// shl+add, shl+sub, shl+add+neg
		return (mulC + 1).IsPowerOf2 || (mulC - 1).IsPowerOf2 || (1 - mulC).IsPowerOf2 || (-(mulC + 1)).IsPowerOf2;
	}

	public override bool IsExtractSubvectorCheap(EVT resVT, EVT srcVT, int index)
	{
		if (!IsOperationLegalOrCustom(ISD.EXTRACT_SUBVECTOR, resVT))
			return false;
		// Mask vectors support all subregister combinations and operations that
		// extract half of vector.
		if (resVT.Scalar == MVT.i1)
			return (index == 0) || ((resVT.Bits == srcVT.Bits * 2) && (index == resVT.Count));
		return (index % resVT.Count) == 0;
	}

	public override bool ShouldScalarizeBinop(SDValue vecOp)
	{
		int32 opc = vecOp.Opcode;
		// Assume target opcodes can't be scalarized.
		// TODO - do we have any exceptions?
		if ((opc >= ISD.BUILTIN_OP_END) || !IsBinOp(opc))
			return false;
		// If the vector op is not supported, try to convert to scalar.
		let vecVT = vecOp.Type;
		if (!IsOperationLegalOrCustomOrPromote(opc, vecVT))
			return true;
		// If the vector op is supported, but the scalar op is not, the transform may
		// not be worthwhile.
		let scalarVT = vecVT.Scalar;
		return IsOperationLegalOrCustomOrPromote(opc, scalarVT);
	}

	public override bool ShouldFormOverflowOp(int32 opcode, EVT type, bool _)
	{
		// TODO: Allow vectors?
		if (type.IsVector)
			return false;
		return type.IsSimple || !IsOperationExpand(opcode, type);
	}

	/// TODO: Allow vectors?
	public override bool IsCheapToSpeculateCttz(IRType ty) => mSubtarget.HasBMI || mSubtarget.CanUseCMOV || mSubtarget.HasBitScanPassThrough ||
		(!ty.IsVector && (ty.ScalarSizeInBits < (mSubtarget.Is64Bit ? 64 : 32)));

	public override bool IsCheapToSpeculateCtlz(IRType ty) => mSubtarget.HasLZCNT || mSubtarget.CanUseCMOV || mSubtarget.HasBitScanPassThrough;

	public override bool ShouldShrinkFPConstant(EVT type) => !mSubtarget.HasSSE2 || (type == MVT.f80);

	public override bool IsLoadBitCastBeneficial(EVT loadVT, EVT bitcastVT, SelectionDAG dag, MachineMemOperand mmo)
	{
		if (!mSubtarget.HasAVX512 && !loadVT.IsVector && bitcastVT.IsVector && (bitcastVT.Scalar == MVT.i1))
			return false;
		if (!mSubtarget.HasDQI && (bitcastVT == MVT.v8i1) && (loadVT == MVT.i8))
			return false;
		if (loadVT.IsVector && bitcastVT.IsVector)
		{
			// If both types are legal vectors, it's always ok to convert them.
			// Don't convert to an illegal type.
			if (IsTypeLegal(loadVT))
				return IsTypeLegal(bitcastVT);
		}
		// If we have a large vector type (even if illegal), don't bitcast to large
		// (illegal) scalar types. Better to load fewer vectors and extract.
		if (loadVT.IsVector && !bitcastVT.IsVector && loadVT.IsInteger && bitcastVT.IsInteger && ((loadVT.Bits % 128) == 0))
			return false;
		return base.IsLoadBitCastBeneficial(loadVT, bitcastVT, dag, mmo);
	}

	public override bool CanMergeStoresTo(int addressSpace, EVT memVT, MachineFunction mf)
	{
		// Do not merge to float value size (128 bytes) if no implicit
		// float attribute is set.
		let noFloat = mf.mSource.HasFnAttribute(.NoImplicitFloat);
		if (noFloat)
		{
			int maxIntSize = mSubtarget.Is64Bit ? 64 : 32;
			return memVT.Bits <= maxIntSize;
		}
		// Make sure we don't merge greater than our preferred vector
		// width.
		if (memVT.Bits > mSubtarget.PreferVectorWidth)
			return false;
		return true;
	}

	public override bool IsCtlzFast() => mSubtarget.HasFastLZCNT;

	public override bool IsMaskAndCmp0FoldingBeneficial(Instruction andI) => true;

	public override bool HasAndNotCompare(SDValue y)
	{
		var y;
		let type = y.Type;
		if (type.IsVector)
			return false;
		if (!mSubtarget.HasBMI)
			return false;
		// There are only 32-bit and 64-bit forms for 'andn'.
		if ((type != MVT.i32) && (type != MVT.i64))
			return false;
		return !(y.mNode is ConstantSDNode) || ((ConstantSDNode)y.mNode).IsOpaque;
	}

	public override bool HasAndNot(SDValue y)
	{
		let type = y.Type;
		if (!type.IsVector)
			return HasAndNotCompare(y);
		// Vector.
		if (!mSubtarget.HasSSE1 || (type.Bits < 128))
			return false;
		if (type == MVT.v4i32)
			return true;
		return mSubtarget.HasSSE2;
	}

	public override bool HasBitTest(SDValue x, SDValue y) => x.Type.IsScalarInteger;

	public override bool ShouldProduceAndByConstByHoistingConstFromShiftsLHSOfAnd(SDValue x, ConstantSDNode xc, ConstantSDNode cc, SDValue y,
		int32 oldShiftOpcode, int32 newShiftOpcode, SelectionDAG dag)
	{
		// Does baseline recommend not to perform the fold by default?
		if (!base.ShouldProduceAndByConstByHoistingConstFromShiftsLHSOfAnd(x, xc, cc, y, oldShiftOpcode, newShiftOpcode, dag))
			return false;
		// For scalars this transform is always beneficial.
		if (x.Type.IsScalarInteger)
			return true;
		// If all the shift amounts are identical, then transform is beneficial even
		// with rudimentary SSE2 shifts.
		if (dag.IsSplatValue(y, true))
			return true;
		// If we have AVX2 with it's powerful shift operations, then it's also good.
		if (mSubtarget.HasAVX2)
			return true;
		// Pre-AVX2 vector codegen for this pattern is best for variant with 'shl'.
		return newShiftOpcode == ISD.SHL;
	}

	public override int32 PreferedOpcodeForCmpEqPiecesOfOperand(EVT type, int32 shiftOpc, bool mayTransformRotate, APInt shiftOrRotateAmt, APInt? andMask)
	{
		if (!type.IsInteger)
			return shiftOpc;
		var preferRotate = false;
		if (type.IsVector)
		{
			// For vectors, if we have rotate instruction support, then its definetly
			// best. Otherwise its not clear what the best so just don't make changed.
			preferRotate = mSubtarget.HasAVX512 && ((type.Scalar == MVT.i32) || (type.Scalar == MVT.i64));
		}
		else
		{
			// For scalar, if we have bmi prefer rotate for rorx. Otherwise prefer
			// rotate unless we have a zext mask+shr.
			preferRotate = mSubtarget.HasBMI2;
			if (!preferRotate)
			{
				int maskBits = (int)((uint64)type.ScalarBits - shiftOrRotateAmt.ZExtValue);
				preferRotate = (maskBits != 8) && (maskBits != 16) && (maskBits != 32);
			}
		}
		if ((shiftOpc == ISD.SHL) || (shiftOpc == ISD.SRL))
		{
			if (preferRotate && mayTransformRotate)
				return ISD.ROTL;
			// If vector we don't really get much benefit swapping around constants.
			// Maybe we could check if the DAG has the flipped node already in the
			// future.
			if (type.IsVector)
				return shiftOpc;
			// See if the beneficial to swap shift type.
			if (shiftOpc == ISD.SHL)
			{
				// If the current setup has imm64 mask, then inverse will have
				// at least imm32 mask (or be zext i32 -> i64).
				if (type == MVT.i64)
					return (andMask.Value.SignificantBits > 32) ? ISD.SRL : shiftOpc;
				// We can only benefit if req at least 7-bit for the mask. We
				// don't want to replace shl of 1,2,3 as they can be implemented
				// with lea/add.
				return shiftOrRotateAmt.UGe(7) ? ISD.SRL : shiftOpc;
			}
			if (type == MVT.i64)
				return (andMask.Value.SignificantBits > 33) ? ISD.SHL : shiftOpc;
			// Keep small shifts as shl so we can generate add/lea.
			return shiftOrRotateAmt.ULt(7) ? ISD.SHL : shiftOpc;
		}
		// We prefer rotate for vectors of if we won't get a zext mask with SRL
		// (PreferRotate will be set in the latter case).
		if (preferRotate || !mayTransformRotate || type.IsVector)
			return shiftOpc;
		// Non-vector type and we have a zext mask with SRL.
		return ISD.SRL;
	}

	public override bool PreferScalarizeSplat(SDNode n) => n.mOpcode != ISD.FP_EXTEND;

	public override bool ShouldFoldConstantShiftPairToMask(SDNode n)
	{
		// TODO: Should we always create i64 masks? Or only folded immediates?
		let type = n.GetType(0);
		if ((mSubtarget.HasFastVectorShiftMasks && type.IsVector) || (mSubtarget.HasFastScalarShiftMasks && !type.IsVector))
		{
			// Only fold if the shift values are equal - so it folds to AND.
			// TODO - we should fold if either is a non-uniform vector but we don't do
			// the fold for non-splats yet.
			return n[1] == n[0][1];
		}
		return base.ShouldFoldConstantShiftPairToMask(n);
	}

	public override bool ShouldFoldMaskToVariableShiftPair(SDValue y)
	{
		let type = y.Type;
		// For vectors, we don't have a preference, but we probably want a mask.
		if (type.IsVector)
			return false;
		int maxWidth = mSubtarget.Is64Bit ? 64 : 32;
		return type.ScalarBits <= maxWidth;
	}

	public override ShiftLegalizationStrategy PreferredShiftLegalizationStrategy(SelectionDAG dag, SDNode n, int expansionFactor)
	{
		if (dag.mMF.mSource.HasMinSize && !mSubtarget.IsOSWindows)
			return .LowerToLibcall;
		return base.PreferredShiftLegalizationStrategy(dag, n, expansionFactor);
	}

	public override bool ShouldSplatInsEltVarIndex(EVT type) => IsTypeLegal(type);

	public override bool IsXAndYEqZeroPreferableToXAndYEqY(CondCode cond, EVT type) => !type.IsVector || (cond != CondCode.SETEQ);

	public override bool OptimizeFMulOrFDivAsShiftAddBitcast(SDNode n, SDValue _, SDValue intPow2)
	{
		if (n.mOpcode == ISD.FDIV)
			return true;
		let fpvt = n.GetType(0);
		let intVT = intPow2.Type;
		// This indicates a non-free bitcast.
		// TODO: This is probably overly conservative as we will need to scale the
		// integer vector anyways for the int->fp cast.
		if (fpvt.IsVector && (fpvt.ScalarBits != intVT.ScalarBits))
			return false;
		return true;
	}

	/// Check if replacement of SQRT with RSQRT should be disabled.
	public override bool IsFsqrtCheap(SDValue op, SelectionDAG dag)
	{
		let type = op.Type;
		// We don't need to replace SQRT with RSQRT for half type.
		if (type.Scalar == MVT.f16)
			return true;
		// We never want to use both SQRT and RSQRT instructions for the same input.
		if (dag.DoesNodeExist(X86ISD.FRSQRT, dag.GetVTList(type), scope SDValue[](op)))
			return false;
		if (type.IsVector)
			return mSubtarget.HasFastVectorFSQRT;
		return mSubtarget.HasFastScalarFSQRT;
	}

	/// The minimum architected relative accuracy is 2^-12. We need one
	/// Newton-Raphson step to have a good float result (24 bits of precision).
	public override SDValue GetSqrtEstimate(SDValue op, SelectionDAG dag, int enabled, ref int refinementSteps, ref bool useOneConstNR, bool reciprocal)
	{
		var op;
		SDLoc loc = op;
		let type = op.Type;
		// SSE1 has rsqrtss and rsqrtps. AVX adds a 256-bit variant for rsqrtps.
		// It is likely not profitable to do this for f64 because a double-precision
		// rsqrt estimate with refinement on x86 prior to FMA requires at least 16
		// instructions: convert to single, rsqrtss, convert back to double, refine
		// (3 steps = at least 13 insts). If an 'rsqrtsd' variant was added to the ISA
		// along with FMA, this could be a throughput win.
		// TODO: SQRT requires SSE2 to prevent the introduction of an illegal v4i32
		// after legalize types.
		if (((type == MVT.f32) && mSubtarget.HasSSE1) || ((type == MVT.v4f32) && mSubtarget.HasSSE1 && reciprocal) || ((type == MVT.v4f32) &&
			mSubtarget.HasSSE2 && !reciprocal) || ((type == MVT.v8f32) && mSubtarget.HasAVX) || ((type == MVT.v16f32) && mSubtarget.UseAVX512Regs))
		{
			if (refinementSteps == (int)ReciprocalEstimate.Unspecified)
				refinementSteps = 1;
			useOneConstNR = false;
			// There is no FSQRT for 512-bits, but there is RSQRT14.
			int32 opcode = (type == MVT.v16f32) ? X86ISD.RSQRT14 : X86ISD.FRSQRT;
			var estimate = dag.GetNode(opcode, loc, type, op);
			if ((refinementSteps == 0) && !reciprocal)
				estimate = dag.GetNode(ISD.FMUL, loc, type, op, estimate);
			return estimate;
		}
		if ((type.Scalar == MVT.f16) && IsTypeLegal(type) && mSubtarget.HasFP16)
		{
			if (refinementSteps == (int)ReciprocalEstimate.Unspecified)
				refinementSteps = 0;
			if (type == MVT.f16)
			{
				let zero = dag.GetVectorIdxConstant(0, loc);
				let undef = dag.GetUndef(MVT.v8f16);
				op = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v8f16, op);
				op = dag.GetNode(X86ISD.RSQRT14S, loc, MVT.v8f16, undef, op);
				return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.f16, op, zero);
			}
			return dag.GetNode(X86ISD.RSQRT14, loc, type, op);
		}
		return default;
	}

	/// The minimum architected relative accuracy is 2^-12. We need one
	/// Newton-Raphson step to have a good float result (24 bits of precision).
	public override SDValue GetRecipEstimate(SDValue op, SelectionDAG dag, int enabled, ref int refinementSteps)
	{
		var op;
		SDLoc loc = op;
		let type = op.Type;
		// SSE1 has rcpss and rcpps. AVX adds a 256-bit variant for rcpps.
		// It is likely not profitable to do this for f64 because a double-precision
		// reciprocal estimate with refinement on x86 prior to FMA requires
		// 15 instructions: convert to single, rcpss, convert back to double, refine
		// (3 steps = 12 insts). If an 'rcpsd' variant was added to the ISA
		// along with FMA, this could be a throughput win.
		if (((type == MVT.f32) && mSubtarget.HasSSE1) || ((type == MVT.v4f32) && mSubtarget.HasSSE1) || ((type == MVT.v8f32) &&
			mSubtarget.HasAVX) || ((type == MVT.v16f32) && mSubtarget.UseAVX512Regs))
		{
			// Enable estimate codegen with 1 refinement step for vector division.
			// Scalar division estimates are disabled because they break too much
			// real-world code. These defaults are intended to match GCC behavior.
			if ((type == MVT.f32) && (enabled == (int)ReciprocalEstimate.Unspecified))
				return default;
			if (refinementSteps == (int)ReciprocalEstimate.Unspecified)
				refinementSteps = 1;
			// There is no FSQRT for 512-bits, but there is RCP14.
			int32 opcode = (type == MVT.v16f32) ? X86ISD.RCP14 : X86ISD.FRCP;
			return dag.GetNode(opcode, loc, type, op);
		}
		if ((type.Scalar == MVT.f16) && IsTypeLegal(type) && mSubtarget.HasFP16)
		{
			if (refinementSteps == (int)ReciprocalEstimate.Unspecified)
				refinementSteps = 0;
			if (type == MVT.f16)
			{
				let zero = dag.GetVectorIdxConstant(0, loc);
				let undef = dag.GetUndef(MVT.v8f16);
				op = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v8f16, op);
				op = dag.GetNode(X86ISD.RCP14S, loc, MVT.v8f16, undef, op);
				return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.f16, op, zero);
			}
			return dag.GetNode(X86ISD.RCP14, loc, type, op);
		}
		return default;
	}

	/// If we have at least two divisions that use the same divisor, convert to
	/// multiplication by a reciprocal. This may need to be adjusted for a given
	/// CPU if a division's cost is not at least twice the cost of a multiplication.
	/// This is because we still need one division to calculate the reciprocal and
	/// then we need two multiplies by that reciprocal as replacements for the
	/// original divisions.
	public override int CombineRepeatedFPDivisors() => 2;

	public override SDValue BuildSDIVPow2(SDNode n, APInt divisor, SelectionDAG dag, List<SDNode> created)
	{
		let attr = dag.mMF.mSource.mAttributes;
		if (IsIntDivCheap(n.GetType(0), attr))
			return SDValue(n, 0);
		// Lower SDIV as SDIV
		// Only perform this transform if CMOV is supported otherwise the select
		// below will become a branch.
		if (!mSubtarget.CanUseCMOV)
			return default;
		// fold (sdiv X, pow2)
		let type = n.GetType(0);
		// FIXME: Support i8.
		if ((type != MVT.i16) && (type != MVT.i32) && !(mSubtarget.Is64Bit && (type == MVT.i64)))
			return default;
		// If the divisor is 2 or -2, the default expansion is better.
		if ((divisor == 2) || (divisor == APInt(divisor.Width, (uint64)-2, true)))
			return default;
		return BuildSDIVPow2WithCMov(n, divisor, dag, created);
	}

	public override bool IsBinOp(int32 opcode)
	{
		switch (opcode)
		{
		// These are non-commutative binops.
		// TODO: Add more X86ISD opcodes once we have test coverage.
		case X86ISD.ANDNP, X86ISD.PCMPGT, X86ISD.FMAX, X86ISD.FMIN, X86ISD.FANDN, X86ISD.VPSHA, X86ISD.VPSHL, X86ISD.VSHLV, X86ISD.VSRLV, X86ISD.VSRAV:
			return true;
		}
		return base.IsBinOp(opcode);
	}

	public override bool IsCommutativeBinOp(int32 opcode)
	{
		switch (opcode)
		{
		// TODO: Add more X86ISD opcodes once we have test coverage.
		case X86ISD.PCMPEQ, X86ISD.PMULDQ, X86ISD.PMULUDQ, X86ISD.FMAXC, X86ISD.FMINC, X86ISD.FAND, X86ISD.FOR, X86ISD.FXOR:
			return true;
		}
		return base.IsCommutativeBinOp(opcode);
	}

	public override bool IsTruncateFree(IRType ty1, IRType ty2)
	{
		if (!ty1.IsInteger || !ty2.IsInteger)
			return false;
		int numBits1 = ty1.PrimitiveSizeInBits;
		int numBits2 = ty2.PrimitiveSizeInBits;
		return numBits1 > numBits2;
	}

	public override bool AllowTruncateForTailCall(IRType ty1, IRType ty2)
	{
		if (!ty1.IsInteger || !ty2.IsInteger)
			return false;
		if (!IsTypeLegal(EVT.Of(ty1)))
			return false;
		// Assuming the caller doesn't have a zeroext or signext return parameter,
		// truncation all the way down to i1 is valid.
		return true;
	}

	public override bool IsLegalICmpImmediate(int64 imm) => MathExtras.IsIntN(32, imm);

	public override bool IsLegalAddImmediate(int64 imm) => MathExtras.IsIntN(32, imm);

	public override bool IsLegalStoreImmediate(int64 imm) => MathExtras.IsIntN(32, imm);

	public override bool IsTruncateFree(EVT vt1, EVT vt2)
	{
		if (!vt1.IsScalarInteger || !vt2.IsScalarInteger)
			return false;
		int numBits1 = vt1.Bits;
		int numBits2 = vt2.Bits;
		return numBits1 > numBits2;
	}

	public override bool IsZExtFree(IRType ty1, IRType ty2) => ty1.IsIntegerOf(32) && ty2.IsIntegerOf(64) && mSubtarget.Is64Bit;

	public override bool IsZExtFree(EVT vt1, EVT vt2) => (vt1 == MVT.i32) && (vt2 == MVT.i64) && mSubtarget.Is64Bit;

	public override bool IsZExtFree(SDValue val, EVT vt2)
	{
		let vt1 = val.Type;
		if (IsZExtFree(vt1, vt2))
			return true;
		if (val.Opcode != ISD.LOAD)
			return false;
		if (!vt1.IsSimple || !vt1.IsInteger || !vt2.IsSimple || !vt2.IsInteger)
			return false;
		return (vt1 == MVT.i8) || (vt1 == MVT.i16) || (vt1 == MVT.i32);
	}

	public override bool ShouldConvertPhiType(IRType from, IRType to)
	{
		if (!mSubtarget.Is64Bit)
			return false;
		return base.ShouldConvertPhiType(from, to);
	}

	public override bool IsVectorLoadExtDesirable(SDValue extVal)
	{
		if (extVal[0].mNode is MaskedLoadSDNode)
			return false;
		let srcVT = extVal[0].Type;
		// There is no extending load for vXi1.
		if (srcVT.Scalar == MVT.i1)
			return false;
		return true;
	}

	public override bool IsNarrowingProfitable(SDNode n, EVT srcVT, EVT destVT) => !((srcVT == MVT.i32) && (destVT == MVT.i16));

	public override bool ShouldFoldSelectWithIdentityConstant(int32 binOpcode, EVT type, int32 selectOpcode, SDValue x, SDValue y)
	{
		if (selectOpcode == ISD.SELECT)
		{
			if (type.IsVector)
				return false;
			if (!mSubtarget.HasBMI || ((type != MVT.i32) && (type != MVT.i64)))
				return false;
			// BLSI
			if ((binOpcode == ISD.AND) && (SDMatch(y, m_Neg(m_Specific(x))) || SDMatch(x, m_Neg(m_Specific(y)))))
				return true;
			// BLSR
			if ((binOpcode == ISD.AND) && (SDMatch(y, m_Add(m_Specific(x), m_AllOnes())) || SDMatch(x, m_Add(m_Specific(y), m_AllOnes()))))
				return true;
			// BLSMSK
			if ((binOpcode == ISD.XOR) && (SDMatch(y, m_Add(m_Specific(x), m_AllOnes())) || SDMatch(x, m_Add(m_Specific(y), m_AllOnes()))))
				return true;
			return false;
		}
		// TODO: This is too general. There are cases where pre-AVX512 codegen would
		//       benefit. The transform may also be profitable for scalar code.
		if (!mSubtarget.HasAVX512)
			return false;
		if (!mSubtarget.HasVLX && !type.Is512BitVector)
			return false;
		if (!type.IsVector || (type.Scalar == MVT.i1))
			return false;
		return true;
	}

	/// Targets can use this to indicate that they only support *some*
	/// VECTOR_SHUFFLE operations, those with specific masks.
	/// By default, if a target supports the VECTOR_SHUFFLE node, all mask values
	/// are assumed to be legal.
	public override bool IsShuffleMaskLegal(Span<int32> mask, EVT type)
	{
		if (!type.IsSimple)
			return false;
		// Not for i1 vectors
		if (type.Simple.Scalar == MVT.i1)
			return false;
		// Very little shuffling can be done for 64-bit vectors right now.
		if (type.Simple.Bits == 64)
			return false;
		// We only care that the types being shuffled are legal. The lowering can
		// handle any possible shuffle mask that results.
		return IsTypeLegal(type.Simple);
	}

	public override bool IsVectorClearMaskLegal(Span<int32> mask, EVT type)
	{
		// Don't convert an 'and' into a shuffle that we don't directly support.
		// vpblendw and vpshufb for 256-bit vectors are not available on AVX1.
		if (!mSubtarget.HasAVX2)
		{
			if ((type == MVT.v32i8) || (type == MVT.v16i16))
				return false;
		}
		// Just delegate to the generic legality, clear masks aren't special.
		return IsShuffleMaskLegal(mask, type);
	}

	public override bool AreJTsAllowed(IRFunction fn)
	{
		// If the subtarget is using thunks, we need to not generate jump tables.
		if (mSubtarget.UseIndirectThunkBranches)
			return false;
		// Otherwise, fallback on the generic logic.
		return base.AreJTsAllowed(fn);
	}

	public override MVT GetPreferredSwitchConditionType(EVT conditionVT)
	{
		// Avoid 8 and 16 bit types because they increase the chance for unnecessary
		// zero-extensions.
		if (conditionVT.Bits < 32)
			return MVT.i32;
		return base.GetPreferredSwitchConditionType(conditionVT);
	}

	public override bool PreferABDSToABSWithNSW(EVT type) => mSubtarget.CanUseCMOV && ((type == MVT.i32) || (type == MVT.i64));

	/// Prefer (non-AVX512) vector TRUNCATE(SIGN_EXTEND_INREG(X)) to use of PACKSS.
	public override bool PreferSextInRegOfTruncate(EVT truncVT, EVT type, EVT extVT) => mSubtarget.HasAVX512 || !type.IsVector;

	public override bool IsTypeDesirableForOp(int opc, EVT type)
	{
		if (!IsTypeLegal(type))
			return false;
		// There are no vXi8 shifts.
		if ((opc == ISD.SHL) && type.IsVector && (type.Scalar == MVT.i8))
			return false;
		// TODO: Almost no 8-bit ops are desirable because they have no actual
		//       size/speed advantages vs. 32-bit ops, but they do have a major
		//       potential disadvantage by causing partial register stalls.
		// 8-bit multiply/shl is probably not cheaper than 32-bit multiply/shl, and
		// we have specializations to turn 32-bit multiply/shl into LEA or other ops.
		// Also, see the comment in "IsDesirableToPromoteOp" - where we additionally
		// check for a constant operand to the multiply.
		if (((opc == ISD.MUL) || (opc == ISD.SHL)) && (type == MVT.i8))
			return false;
		// i16 instruction encodings are longer and some i16 instructions are slow,
		// so those are not desirable.
		if (type == MVT.i16)
		{
			switch (opc)
			{
			case ISD.LOAD, ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.ANY_EXTEND, ISD.MUL:
				return false;
			case ISD.SHL, ISD.SRA, ISD.SRL, ISD.SUB, ISD.ADD, ISD.AND, ISD.OR, ISD.XOR:
				return mSubtarget.HasNDD;
			default:
				break;
			}
		}
		// Any legal type not explicitly accounted for above here is desirable.
		return true;
	}

	public override SDValue ExpandIndirectJTBranch(SDLoc loc, SDValue value, SDValue addr, int jti, SelectionDAG dag)
	{
		let m = dag.mMF.mSource.mModule;
		let isCFProtectionSupported = m.GetModuleFlag("cf-protection-branch");
		if (isCFProtectionSupported != null)
		{
			// In case control-flow branch protection is enabled, we need to add
			// notrack prefix to the indirect branch.
			// In order to do that we create NT_BRIND SDNode.
			// Upon ISEL, the pattern will convert it to jmp with NoTrack prefix.
			var chain = value;
			// Jump table debug info is only needed if CodeView is enabled.
			if (mSubtarget.IsTargetCOFF)
				chain = dag.GetJumpTableDebugInfo(jti, chain, loc);
			return dag.GetNode(X86ISD.NT_BRIND, loc, MVT.Other, chain, addr);
		}
		return base.ExpandIndirectJTBranch(loc, value, addr, jti, dag);
	}

	public override AndOrSETCCFoldKind IsDesirableToCombineLogicOpOfSETCC(SDNode logicOp, SDNode setcc0, SDNode setcc1)
	{
		let type = logicOp.GetType(0);
		let opVT = setcc0[0].Type;
		if (!type.IsInteger)
			return .None;
		if (type.IsVector)
			return IsOperationLegal(ISD.ABS, opVT) ? (AndOrSETCCFoldKind.NotAnd | AndOrSETCCFoldKind.ABS) : AndOrSETCCFoldKind.NotAnd;
		// Don't use `NotAnd` as even though `not` is generally shorter code size than
		// `add`, `add` can lower to LEA which can save moves / spills. Any case where
		// `NotAnd` applies, `AddAnd` does as well.
		// TODO: Currently we lower (icmp eq/ne (and ~X, Y), 0) -> `test (not X), Y`,
		// if we change that to `andn Y, X` it may be worth prefering `NotAnd` here.
		return .AddAnd;
	}

	public override bool IsDesirableToPromoteOp(SDValue op, ref EVT pvt)
	{
		let type = op.Type;
		let is8BitMulByConstant = (type == MVT.i8) && (op.Opcode == ISD.MUL) && (op[1].mNode is ConstantSDNode);
		// i16 is legal, but undesirable since i16 instruction encodings are longer
		// and some i16 instructions are slow.
		// 8-bit multiply-by-constant can usually be expanded to something cheaper
		// using LEA and/or other ALU ops.
		if ((type != MVT.i16) && !is8BitMulByConstant)
			return false;
		bool IsFoldableRMW(SDValue load, SDValue op)
		{
			var load;
			if (!op.HasOneUse)
				return false;
			let user = op.mNode.FirstUser;
			if (!SDPattern.IsNormalStore(user))
				return false;
			let ld = (LoadSDNode)load.mNode;
			let st = (StoreSDNode)user;
			return ld.BasePtr == st.BasePtr;
		}
		bool IsFoldableAtomicRMW(SDValue load, SDValue op)
		{
			var load;
			if (!load.HasOneUse || (load.Opcode != ISD.ATOMIC_LOAD))
				return false;
			if (!op.HasOneUse)
				return false;
			let user = op.mNode.FirstUser;
			if (user.mOpcode != ISD.ATOMIC_STORE)
				return false;
			let ld = (AtomicSDNode)load.mNode;
			let st = (AtomicSDNode)user;
			return ld.BasePtr == st.BasePtr;
		}
		bool IsFoldableZext(SDValue op)
		{
			if (!op.HasOneUse)
				return false;
			let user = op.mNode.FirstUser;
			let type = user.GetType(0);
			return (user.mOpcode == ISD.ZERO_EXTEND) && ((type == MVT.i32) || (type == MVT.i64));
		}
		var commute = false;
		switch (op.Opcode)
		{
		case ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.ANY_EXTEND:
			break;
		case ISD.SHL, ISD.SRA, ISD.SRL:
			let n0 = op[0];
			// Look out for (store (shl (load), x)).
			if (X86ISelHelpers.MayFoldLoad(n0, mSubtarget) && IsFoldableRMW(n0, op))
				return false;
		case ISD.MUL:
			if (mSubtarget.HasZU && IsFoldableZext(op) && ((op[0].mNode is ConstantSDNode) || (op[1].mNode is ConstantSDNode)))
				return false;
			fallthrough;
		case ISD.ADD, ISD.AND, ISD.OR, ISD.XOR:
			commute = true;
			fallthrough;
		case ISD.SUB:
			let n0 = op[0];
			let n1 = op[1];
			// Avoid disabling potential load folding opportunities.
			if (X86ISelHelpers.MayFoldLoad(n1, mSubtarget) && (!commute || !(n0.mNode is ConstantSDNode) || ((op.Opcode != ISD.MUL) && IsFoldableRMW(n1, op))))
				return false;
			if (X86ISelHelpers.MayFoldLoad(n0, mSubtarget) && ((commute && !(n1.mNode is ConstantSDNode)) || ((op.Opcode != ISD.MUL) && IsFoldableRMW(n0, op))))
				return false;
			if (IsFoldableAtomicRMW(n0, op) || (commute && IsFoldableAtomicRMW(n1, op)))
				return false;
		default:
			return false;
		}
		pvt = MVT.i32;
		return true;
	}

	public override bool IsIntDivCheap(EVT type, AttributeList attr)
	{
		// Integer division on x86 is expensive. However, when aggressively optimizing
		// for code size, we prefer to use a div instruction, as it is usually smaller
		// than the alternative sequence.
		// The exception to this is vector division. Since x86 doesn't have vector
		// integer division, leaving the division as-is is a loss even in terms of
		// size, because it will have to be scalarized, while the alternative code
		// sequence can be performed in vector form.
		let optSize = attr.HasFn(.MinSize);
		return optSize && !type.IsVector;
	}

	public override MVT GetScalarShiftAmountTy(DataLayout layout, EVT type) => MVT.i8;

	public override bool MergeStoresAfterLegalization(EVT memVT) => !memVT.IsVector;

	/// If the pair to store is a mixture of float and int values, this saves two bitwise instructions and one float-to-int instruction
	/// for one more store, and avoids the switch between domains. If it only has int values, the benefit is less clear.
	public override bool IsMultiStoresCheaperThanBitsMerge(EVT lowVT, EVT highVT) =>
		(lowVT.IsFloatingPoint && highVT.IsInteger) || (lowVT.IsInteger && highVT.IsFloatingPoint);

	/// Without a saturating instruction, the value would have to be saturated with floating-point arithmetic.
	public override bool ShouldConvertFpToSat(int32 opcode, EVT fpVT, EVT type) =>
		(opcode != ISD.FP_TO_UINT_SAT) && IsOperationLegalOrCustom(opcode, type);

	public override bool ConvertSetCCLogicToBitwiseLogic(EVT type) => type.IsScalarInteger;

	public override bool IsTargetCanonicalConstantNode(SDValue givenOp)
	{
		// Peek through bitcasts/extracts/inserts to see if we have a vector load/broadcast from memory.
		var op = givenOp;
		while ((op.Opcode == ISD.BITCAST) || (op.Opcode == ISD.EXTRACT_SUBVECTOR) || ((op.Opcode == ISD.INSERT_SUBVECTOR) && op[0].IsUndef))
			op = op[(op.Opcode == ISD.INSERT_SUBVECTOR) ? 1 : 0];
		return (op.Opcode == X86ISD.VBROADCAST_LOAD) || (op.Opcode == X86ISD.SUBV_BROADCAST_LOAD) ||
			((op.Opcode == ISD.LOAD) && (GetTargetConstantFromLoad((LoadSDNode)op.mNode) != null)) || base.IsTargetCanonicalConstantNode(op);
	}

	public override bool IsExtractVecEltCheap(EVT type, int index) =>
		((type.Scalar == MVT.f32) || (type.Scalar == MVT.f64)) && (index == 0);

	/// Replacing more than 2 scalar stores saves instructions even with the load of a vector constant.
	public override bool StoreOfVectorConstantIsCheap(bool isZero, EVT memVT, int numElem, int addressSpace) => isZero || (numElem > 2);

	public override EVT GetTypeToTransformTo(EVT type) => (type == MVT.f80) ? EVT.Integer(96) : base.GetTypeToTransformTo(type);

	public override bool EnableExtLdPromotion => true;
	public override bool HasVectorBlend => true;

	public override bool ShouldTransformSignedTruncationCheck(EVT xvt, int keptBits)
	{
		// We are ok with the kept type being byte/word/dword, what MOVS supports. The full type will be larger than it.
		return !xvt.IsVector && ((xvt == MVT.i8) || (xvt == MVT.i16) || (xvt == MVT.i32) || (xvt == MVT.i64)) &&
			((keptBits == 8) || (keptBits == 16) || (keptBits == 32) || (keptBits == 64));
	}

	/// X86 supports extremely general addressing modes.
	public override bool IsLegalAddressingMode(DataLayout layout, AddrMode mode, IRType type, int addressSpace, Instruction inst = null)
	{
		let model = mTM.mCodeModel;
		// X86 allows a sign-extended 32-bit immediate field as a displacement.
		if (!X86ISelHelpers.IsOffsetSuitableForCodeModel(mode.mBaseOffset, model, mode.mBaseGlobal != null))
			return false;
		if (mode.mBaseGlobal != null)
		{
			let flags = mSubtarget.ClassifyGlobalReference(mode.mBaseGlobal);
			// If a reference to this global requires an extra load, we can't fold it.
			if (X86II.IsGlobalStubReference(flags))
				return false;
			// If BaseGV requires a register for the PIC base, we cannot also have a
			// BaseReg specified.
			if (mode.mHasBaseReg && X86II.IsGlobalRelativeToPICBase(flags))
				return false;
			// If lower 4G is not available, then we must use rip-relative addressing.
			if (((model != .Small) || mTM.IsPositionIndependent) && mSubtarget.Is64Bit && ((mode.mBaseOffset != 0) || (mode.mScale > 1)))
				return false;
		}
		switch (mode.mScale)
		{
		// These scales always work.
		case 0, 1, 2, 4, 8: return true;
		// These scales are formed with basereg+scalereg.  Only accept if there is
		// no basereg yet.
		case 3, 5, 9: return !mode.mHasBaseReg;
		default: return false;
		}
	}
	public override bool MayBeEmittedAsTailCall(CallBase call) => call.IsTailCall && MayTailCallThisCC(call.mCallingConv);
}
