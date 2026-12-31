// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/ExpandVectorPredication.cpp, of getReductionIdentity in llvm/lib/Transforms/Utils/LoopUtils.cpp
// and of VPIntrinsic in llvm/lib/IR/IntrinsicInst.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.CodeGen;

/// Represents the details the expansion of a VP intrinsic.
enum VPExpansionDetails
{
	/// No change happened during expansion.
	case IntrinsicUnchanged;
	/// At least one operand was updated.
	case IntrinsicUpdated;
	/// The whole intrinsic was replaced.
	case IntrinsicReplaced;
}

/// Replaces vector-predicated intrinsics by instructions without a length, and without a mask where it is not needed.
/// This is for targets without such instructions: the length is dropped or goes into the mask, and the operation is
/// expanded. (VPLegalization::Discard and Convert)
class VectorPredicationExpander
{
	CallBase mCall;
	VPIntrinsicInfo mInfo;

	this(CallBase call, VPIntrinsicInfo info)
	{
		mCall = call;
		mInfo = info;
	}

	Value Mask => mInfo.mMask.HasValue ? mCall.GetOperand(mInfo.mMask.Value) : null;
	ElementCount VectorLength => (mInfo.mMask.HasValue ? Mask.mType : mCall.mType).ElementCount;

	bool IsReduction
	{
		get
		{
			switch (mInfo.mIntrinsic)
			{
			case .VectorReduceAdd, .VectorReduceMul, .VectorReduceAnd, .VectorReduceOr, .VectorReduceXor, .VectorReduceSmax, .VectorReduceSmin,
				.VectorReduceUmax, .VectorReduceUmin, .VectorReduceFmax, .VectorReduceFmin, .VectorReduceFmaximum, .VectorReduceFminimum,
				.VectorReduceFadd, .VectorReduceFmul:
				return true;
			default: return false;
			}
		}
	}

	/// Whether the vector mask has all lane bits set.
	static bool IsAllTrueMask(Value mask)
	{
		let constant = VectorUtils.GetSplatValue(mask) as Constant;
		return (constant != null) && constant.IsAllOnesValue;
	}

	static void TransferDecorations(Value newValue, CallBase call)
	{
		let inst = newValue as Instruction;
		if ((inst == null) || (AsFPMathOperator(inst) == null) || (AsFPMathOperator(call) == null))
			return;
		inst.mFlags = (inst.mFlags & ~.FastMath) | (call.mFlags & .FastMath);
	}

	/// Transfers all properties and replaces all uses. The intrinsic gets erased.
	void Replace(Value newValue)
	{
		TransferDecorations(newValue, mCall);
		if ((newValue is Instruction) && !newValue.HasName && mCall.HasName)
			newValue.TakeName(mCall);
		mCall.ReplaceAllUsesWith(newValue);
		mCall.EraseFromParent();
	}

	bool MaySpeculateLanes()
	{
		// The result of VP reductions depends on the mask and evl.
		if (IsReduction)
			return false;
		// Fallback to whether the intrinsic is speculatable.
		if (mInfo.mIntrinsic != .None)
			return Intrinsic.Get(mInfo.mIntrinsic).IsSpeculatable;
		if (mInfo.mOpcode.HasValue)
			return ValueTracking.IsSafeToSpeculativelyExecuteWithOpcode(mInfo.mOpcode.Value, mCall);
		return false;
	}

	/// Whether the length masks no lane off.
	bool CanIgnoreVectorLength
	{
		get
		{
			// Note that the VP intrinsic causes undefined behavior if the Explicit Vector
			// Length parameter is strictly greater-than the number of vector elements of
			// the operation. This function returns true when this is detected statically
			// in the IR.
			let length = mCall.GetOperand(mInfo.mLength), count = VectorLength;
			// Check whether "W == vscale * EC.getKnownMinValue()"
			if (count.IsScalable)
			{
				uint64 factor = 0;
				if (Match(length, m_Mul(m_VScale(), m_ConstantInt(ref factor))))
					return factor >= count.KnownMinValue;
				return (count.KnownMinValue == 1) && Match(length, m_VScale());
			}
			// standard SIMD operation
			let constant = length as ConstantInt;
			return (constant != null) && constant.UGe(count.KnownMinValue);
		}
	}

	bool DiscardVectorLength()
	{
		if (CanIgnoreVectorLength)
			return false;
		let type = mCall.Context.Int32Type;
		let count = VectorLength;
		Value length = mCall.Context.GetInt(type, count.KnownMinValue);
		if (count.IsScalable)
		{
			let builder = scope FoldingBuilder(mCall);
			length = builder.CreateMul(builder.CreateVScale(type, "vscale"), length, "scalable_size", true);
		}
		mCall.SetOperand(mInfo.mLength, length);
		return true;
	}

	bool FoldVectorLengthIntoMask()
	{
		// Ineffective %evl parameter and so nothing to do here.
		if (CanIgnoreVectorLength)
			return false;
		let builder = scope FoldingBuilder(mCall);
		// Select and merge have the condition in place of a mask.
		int maskIndex = mInfo.mMask.HasValue ? mInfo.mMask.Value : 0;
		let oldMask = mCall.GetOperand(maskIndex), oldLength = mCall.GetOperand(mInfo.mLength);
		// Convert the %evl predication into vector mask predication.
		let count = VectorLength;
		Value mask;
		if (count.IsScalable)
		{
			// `get_active_lane_mask` performs an implicit less-than comparison.
			let maskType = mCall.Context.GetVector(mCall.Context.Int1Type, count.KnownMinValue, true);
			mask = builder.CreateIntrinsic(.GetActiveLaneMask, scope IRType[](maskType, oldLength.mType), scope Value[](builder.GetInt32(0), oldLength));
		}
		else
		{
			let lengths = builder.CreateVectorSplat(count, oldLength);
			let steps = scope List<Constant>();
			for (uint64 i < count.KnownMinValue)
				steps.Add(ConstantInt.Get(oldLength.mType, i));
			mask = builder.CreateICmpULT(mCall.Context.GetAggregate(mCall.Context.GetVector(oldLength.mType, count.KnownMinValue), steps), lengths);
		}
		mCall.SetOperand(maskIndex, builder.CreateAnd(mask, oldMask));
		// Drop the %evl parameter.
		DiscardVectorLength();
		return true;
	}

	bool ExpandBinaryOperator(FoldingBuilder builder, Opcode opcode)
	{
		var second = mCall.GetOperand(1);
		// Blend in safe operands.
		if (!IsAllTrueMask(Mask))
		{
			switch (opcode)
			{
			// Division operators need a safe divisor on masked-off lanes (1).
			case .UDiv, .SDiv, .URem, .SRem:
				second = builder.CreateSelect(Mask, second, ConstantInt.Get(mCall.mType, 1));
			default:
			}
		}
		Replace(builder.CreateBinOp(opcode, mCall.GetOperand(0), second));
		return true;
	}

	/// A call of the same intrinsic without mask and length.
	bool ExpandToCall(FoldingBuilder builder)
	{
		let args = scope List<Value>();
		for (int i < mInfo.mMask.Value)
			args.Add(mCall.GetOperand(i));
		Replace(builder.CreateIntrinsic(mInfo.mIntrinsic, scope IRType[](mCall.mType), args));
		return true;
	}

	static IntrinsicID GetMinMaxReductionIntrinsicOp(IntrinsicID id)
	{
		switch (id)
		{
		case .VectorReduceUmin: return .Umin;
		case .VectorReduceUmax: return .Umax;
		case .VectorReduceSmin: return .Smin;
		case .VectorReduceSmax: return .Smax;
		case .VectorReduceFmin: return .Minnum;
		case .VectorReduceFmax: return .Maxnum;
		case .VectorReduceFminimum: return .Minimum;
		case .VectorReduceFmaximum: return .Maximum;
		default: Runtime.FatalError("Unknown min/max recurrence kind");
		}
	}

	/// The element that leaves the result of a reduction as it is.
	static Constant GetReductionIdentity(IntrinsicID id, IRType type, InstFlags flags)
	{
		bool negative = false;
		switch (id)
		{
		case .VectorReduceAdd, .VectorReduceMul, .VectorReduceOr, .VectorReduceXor, .VectorReduceAnd, .VectorReduceFadd, .VectorReduceFmul:
			return ConstantExpr.BinOpIdentity(ExpandReductionsPass.GetArithmeticReductionInstruction(id), type, false, flags.HasFlag(.NoSignedZeros));
		case .VectorReduceUmax, .VectorReduceUmin, .VectorReduceSmin, .VectorReduceSmax:
			return ConstantExpr.IntrinsicIdentity(GetMinMaxReductionIntrinsicOp(id), type);
		case .VectorReduceFmax, .VectorReduceFmaximum: negative = true;
		default:
		}
		let propagatesNaN = (id == .VectorReduceFminimum) || (id == .VectorReduceFmaximum);
		if (!flags.HasFlag(.NoNaNs) && !propagatesNaN)
			return ConstantFP.NaN(type, negative);
		if (!flags.HasFlag(.NoInfs))
			return ConstantFP.Infinity(type, negative);
		return ConstantFP.Get(type, APFloat.Largest(type.ScalarType.FloatKind, negative));
	}

	bool ExpandReduction(FoldingBuilder builder)
	{
		let start = mCall.GetOperand(0);
		var vector = mCall.GetOperand(1);
		let id = mInfo.mIntrinsic;
		// Insert neutral element in masked-out positions
		if (!IsAllTrueMask(Mask))
		{
			let neutral = GetReductionIdentity(id, mCall.mType, mCall.mFlags);
			vector = builder.CreateSelect(Mask, vector, builder.CreateVectorSplat(vector.mType.ElementCount, neutral));
		}
		Value reduction;
		switch (id)
		{
		case .VectorReduceAdd, .VectorReduceMul, .VectorReduceAnd, .VectorReduceOr, .VectorReduceXor:
			reduction = builder.CreateBinOp(ExpandReductionsPass.GetArithmeticReductionInstruction(id), builder.CreateUnaryIntrinsic(id, vector), start);
		case .VectorReduceFadd, .VectorReduceFmul:
			reduction = builder.CreateIntrinsic(id, scope IRType[](vector.mType), scope Value[](start, vector));
		default:
			let elements = builder.CreateUnaryIntrinsic(id, vector);
			TransferDecorations(elements, mCall);
			reduction = builder.CreateBinaryIntrinsic(GetMinMaxReductionIntrinsicOp(id), elements, start);
		}
		Replace(reduction);
		return true;
	}

	bool ExpandMemory(FoldingBuilder builder)
	{
		let layout = mCall.DataLayout;
		let id = mCall.IntrinsicID;
		let isStore = (id == .VpStore) || (id == .VpScatter);
		int pointerIndex = isStore ? 1 : 0;
		let pointer = mCall.GetOperand(pointerIndex);
		let type = isStore ? mCall.GetOperand(0).mType : mCall.mType;
		let isUnmasked = IsAllTrueMask(Mask);
		// 0 if there is none.
		let align = mCall.GetGivenParamAlign(pointerIndex);
		Value access;
		switch (id)
		{
		case .VpStore:
			access = isUnmasked ? (Value)((align != 0) ? builder.CreateAlignedStore(mCall.GetOperand(0), pointer, align) : builder.CreateStore(mCall.GetOperand(0), pointer)) :
				builder.CreateMaskedStore(mCall.GetOperand(0), pointer, Math.Max(align, 1), Mask);
		case .VpLoad:
			access = isUnmasked ? (Value)((align != 0) ? builder.CreateAlignedLoad(type, pointer, align) : builder.CreateLoad(type, pointer)) :
				builder.CreateMaskedLoad(type, pointer, Math.Max(align, 1), Mask);
		case .VpScatter:
			let call = builder.CreateIntrinsic(.MaskedScatter, scope IRType[](type, pointer.mType), scope Value[](mCall.GetOperand(0), pointer, Mask));
			call.SetParamAlign(1, (align != 0) ? align : layout.PreferredAlign(type.ElementType));
			access = call;
		default:
			let call = builder.CreateIntrinsic(.MaskedGather, scope IRType[](type, pointer.mType), scope Value[](pointer, Mask, builder.mContext.GetPoison(type)));
			call.SetParamAlign(0, (align != 0) ? align : layout.PreferredAlign(type.ElementType));
			access = call;
		}
		Replace(access);
		return true;
	}

	CmpPredicate ComparePredicate
	{
		get
		{
			let name = ((mCall.GetOperand(2) as MetadataAsValue)?.mMetadata as MDString)?.mString;
			// Integer predicates come behind the others.
			for (int i = (mCall.IntrinsicID == .VpFcmp) ? 0 : 16; i < 64; i++)
			{
				if ((name != null) && (((CmpPredicate)i).Name == name))
					return (.)i;
			}
			Runtime.FatalError("invalid predicate of a predicated comparison");
		}
	}

	bool ExpandOperation()
	{
		let builder = scope FoldingBuilder(mCall);
		// Try lowering to a LLVM instruction first.
		if (mInfo.mOpcode.HasValue && mInfo.mOpcode.Value.IsBinaryOp)
			return ExpandBinaryOperator(builder, mInfo.mOpcode.Value);
		if (IsReduction)
			return ExpandReduction(builder);
		if (mInfo.mOpcode.HasValue && mInfo.mOpcode.Value.IsCast)
		{
			Replace(builder.CreateCast(mInfo.mOpcode.Value, mCall.GetOperand(0), mCall.mType));
			return true;
		}
		switch (mCall.IntrinsicID)
		{
		case .VpIcmp, .VpFcmp:
			Replace(builder.CreateCmp(ComparePredicate, mCall.GetOperand(0), mCall.GetOperand(1)));
			return true;
		case .VpFneg:
			Replace(builder.CreateFNeg(mCall.GetOperand(0)));
			return true;
		case .VpSelect, .VpMerge:
			Replace(builder.CreateSelect(mCall.GetOperand(0), mCall.GetOperand(1), mCall.GetOperand(2)));
			return true;
		case .VpAbs, .VpSmax, .VpSmin, .VpUmax, .VpUmin, .VpBswap, .VpBitreverse, .VpCtpop, .VpCtlz, .VpCttz, .VpSaddSat, .VpUaddSat, .VpSsubSat,
			.VpUsubSat, .VpFshl, .VpFshr:
			return ExpandToCall(builder);
		case .VpFabs, .VpSqrt, .VpMaxnum, .VpMinnum, .VpFma, .VpFmuladd:
			return ExpandToCall(builder);
		case .VpLoad, .VpStore, .VpGather, .VpScatter:
			return ExpandMemory(builder);
		default:
			// The rest is left to instruction selection.
			return false;
		}
	}

	public static VPExpansionDetails Expand(CallBase call, VPIntrinsicInfo info)
	{
		let expander = scope Self(call, info);
		// Operations with speculatable lanes do not strictly need predication.
		// Converting a speculatable VP intrinsic means dropping %mask and %evl.
		// No need to expand %evl into the %mask only to ignore that code.
		// We have to preserve the predicating effect of %evl for other intrinsics:
		// %evl gets folded into %mask.
		let changed = expander.MaySpeculateLanes() ? expander.DiscardVectorLength() : expander.FoldVectorLengthIntoMask();
		if (expander.ExpandOperation())
			return .IntrinsicReplaced;
		return changed ? VPExpansionDetails.IntrinsicUpdated : VPExpansionDetails.IntrinsicUnchanged;
	}
}
