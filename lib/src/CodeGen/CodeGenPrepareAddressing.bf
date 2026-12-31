// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the matching of addressing modes in llvm/lib/CodeGen/CodeGenPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.CodeGen;

/// How a promoted instruction was extended.
enum ExtType
{
	/// Zero extension has been seen
	case ZeroExtension;
	/// Sign extension has been seen
	case SignExtension;
	/// This extension type is used if we saw sext after ZeroExtension had been set, or if we saw zext after
	/// SignExtension had been set. It makes the type information of a promoted instruction invalid.
	case BothExtension;
}

/// The type of an instruction before its promotion.
struct PromotedType : this(IRType mType, ExtType mExtension)
{
}

/// This is an extended version of AddrMode which holds actual values for registers.
struct SinkAddrMode
{
	public enum Field
	{
		case None = 0;
		case BaseReg = 1;
		case BaseGV = 2;
		case BaseOffs = 4;
		case ScaledReg = 8;
		case Scale = 16;
		case Multiple = 0xff;
	}

	public GlobalValue mBaseGV;
	public int64 mBaseOffs;
	public bool mHasBaseReg;
	public int64 mScale;
	public Value mBaseReg;
	public Value mScaledReg;
	public Value mOriginalValue;
	public bool mInBounds;

	public this()
	{
		this = default;
		mInBounds = true;
	}

	public AddrMode Mode
	{
		get
		{
			AddrMode mode = default;
			mode.mBaseGlobal = mBaseGV;
			mode.mBaseOffset = mBaseOffs;
			mode.mHasBaseReg = mHasBaseReg;
			mode.mScale = mScale;
			return mode;
		}
	}

	/// Replace From in SinkAddrMode with To.
	/// E.g., SExt insts may be promoted and deleted. We should replace them with
	/// the promoted values.
	public void ReplaceWith(Value from, Value to) mut
	{
		if (mScaledReg == from)
			mScaledReg = to;
	}

	public Field Compare(SinkAddrMode other)
	{
		// First check that the types are the same on each field, as differing types
		// is something we can't cope with later on.
		if ((mBaseReg != null) && (other.mBaseReg != null) && (mBaseReg.mType != other.mBaseReg.mType))
			return .Multiple;
		if ((mBaseGV != null) && (other.mBaseGV != null) && (mBaseGV.mType != other.mBaseGV.mType))
			return .Multiple;
		if ((mScaledReg != null) && (other.mScaledReg != null) && (mScaledReg.mType != other.mScaledReg.mType))
			return .Multiple;
		// Conservatively reject 'inbounds' mismatches.
		if (mInBounds != other.mInBounds)
			return .Multiple;
		// Check each field to see if it differs.
		uint32 result = 0;
		if (mBaseReg != other.mBaseReg)
			result |= (.)Field.BaseReg;
		if (mBaseGV != other.mBaseGV)
			result |= (.)Field.BaseGV;
		if (mBaseOffs != other.mBaseOffs)
			result |= (.)Field.BaseOffs;
		if (mScaledReg != other.mScaledReg)
			result |= (.)Field.ScaledReg;
		// Don't count 0 as being a different scale, because that actually means
		// unscaled (which will already be counted by having no ScaledReg).
		if ((mScale != 0) && (other.mScale != 0) && (mScale != other.mScale))
			result |= (.)Field.Scale;
		if (MathExtras.PopCount(result) > 1)
			return .Multiple;
		else
			return (Field)result;
	}

	/// An AddrMode is trivial if it involves no calculation i.e. it is just a base
	/// with no offset.
	public bool IsTrivial => (mBaseOffs == 0) && (mScale == 0) && !((mBaseGV != null) && (mBaseReg != null));

	public Value GetFieldAsValue(Field field, IRType intPtrTy)
	{
		switch (field)
		{
		case .BaseReg:
			return mBaseReg;
		case .BaseGV:
			return mBaseGV;
		case .ScaledReg:
			return mScaledReg;
		case .BaseOffs:
			return ConstantInt.GetSigned(intPtrTy, mBaseOffs);
		default:
			return null;
		}
	}

	public void SetCombinedField(Field field, Value v, List<SinkAddrMode> addrModes) mut
	{
		switch (field)
		{
		case .BaseReg:
			mBaseReg = v;
		case .BaseGV:
			mBaseReg = v;
			mBaseGV = null;
		case .ScaledReg:
			mScaledReg = v;
			// If we have a mix of scaled and unscaled addrmodes then we want scale
			// to be the scale and not zero.
			if (mScale == 0)
			{
				for (let am in addrModes)
				{
					if (am.mScale != 0)
					{
						mScale = am.mScale;
						break;
					}
				}
			}
		case .BaseOffs:
			mScaledReg = v;
			mScale = 1;
			mBaseOffs = 0;
		default:
			Runtime.FatalError("Unhandled fields are expected to be rejected earlier");
		}
	}
}

/// A helper class for matching addressing modes.
/// This encapsulates the logic for matching the target-legal addressing modes.
class AddressingModeMatcher
{
	const int cMaxAddressUsersToScan = 100;

	List<Instruction> mAddrModeInsts;
	CodeGenPrepare mPass;
	TargetLowering mTLI;
	DataLayout mDL;
	/// This is the type for the access (e.g. double) and
	/// the memory instruction that we're computing this address for.
	IRType mAccessTy;
	int mAddrSpace;
	Instruction mMemoryInst;
	/// This is the addressing mode that we're building up. This is
	/// part of the return value of this addressing mode matching stuff.
	SinkAddrMode mAddrMode = .();
	/// The ongoing transaction where every action should be registered.
	TypePromotionTransaction mTPT;
	/// A GEP which has too large offset to be folded into the addressing mode.
	public GetElementPtrInst mLargeOffsetGEP;
	public int64 mLargeOffset;
	/// This is set to true when we should not do profitability checks.
	/// When true, IsProfitableToFoldIntoAddressingMode always returns true.
	bool mIgnoreProfitability;

	public this(CodeGenPrepare pass, List<Instruction> addrModeInsts, IRType accessTy, int addrSpace, Instruction memoryInst, TypePromotionTransaction tpt)
	{
		mPass = pass;
		mAddrModeInsts = addrModeInsts;
		mTLI = pass.mTLI;
		mDL = pass.mDL;
		mAccessTy = accessTy;
		mAddrSpace = addrSpace;
		mMemoryInst = memoryInst;
		mTPT = tpt;
	}

	/// Find the maximal addressing mode that a load/store of a value can fold,
	/// given an access type. The list gets the involved instructions.
	public SinkAddrMode Match(Value value)
	{
		MatchAddr(value, 0);
		return mAddrMode;
	}

	bool IsLegal(SinkAddrMode mode) => mTLI.IsLegalAddressingMode(mDL, mode.Mode, mAccessTy, mAddrSpace);

	/// If this is an add recurrence with a constant step, return the increment
	/// instruction and the canonicalized step.
	private (Instruction inst, APInt step)? GetConstantStep(Value v)
	{
		let pn = v as PHINode;
		if (pn == null)
			return null;
		let ivInc = CodeGenPrepare.GetIVIncrement(pn, mPass.mLI);
		if (!ivInc.HasValue)
			return null;
		// TODO: The result of the intrinsics above is two-complement. However when
		// IV inc is expressed as add or sub, iv.next is potentially a poison value.
		// If it has nuw or nsw flags, we need to make sure that these flags are
		// inferrable at the point of memory instruction. Otherwise we are replacing
		// well-defined two-complement computation with poison. Currently, to avoid
		// potentially complex analysis needed to prove this, we reject such cases.
		let oivInc = AsOverflowingBinaryOperator(ivInc.Value.0);
		if (oivInc != null)
		{
			if (oivInc.HasNoSignedWrap || oivInc.HasNoUnsignedWrap)
				return null;
		}
		if (let constantStep = ivInc.Value.1 as ConstantInt)
			return (ivInc.Value.0, constantStep.mValue);
		return null;
	}

	/// Try adding ScaleReg*Scale to the current addressing mode.
	/// Return true and update AddrMode if this addr mode is legal for the target,
	/// false if not.
	bool MatchScaledValue(Value scaleReg, int64 scale, int depth)
	{
		// If Scale is 1, then this is the same as adding ScaleReg to the addressing
		// mode.  Just process that directly.
		if (scale == 1)
			return MatchAddr(scaleReg, depth);
		// If the scale is 0, it takes nothing to add this.
		if (scale == 0)
			return true;
		// If we already have a scale of this value, we can add to it, otherwise, we
		// need an available scale field.
		if ((mAddrMode.mScale != 0) && (mAddrMode.mScaledReg != scaleReg))
			return false;
		var testAddrMode = mAddrMode;
		// Add scale to turn X*4+X*3 -> X*7.  This could also do things like
		// [A+B + A*7] -> [B+A*8].
		testAddrMode.mScale += scale;
		testAddrMode.mScaledReg = scaleReg;
		// If the new address isn't legal, bail out.
		if (!IsLegal(testAddrMode))
			return false;
		// It was legal, so commit it.
		mAddrMode = testAddrMode;
		// Okay, we decided that we can add ScaleReg+Scale to AddrMode.  Check now
		// to see if ScaleReg is actually X+C.  If so, we can turn this into adding
		// X*Scale + C*Scale to addr mode. If we found available IV increment, do not
		// go any further: we can reuse it and cannot eliminate it.
		ConstantInt ci = null;
		Value addLHS = null;
		if ((scaleReg is Instruction) && PatternMatch.Match(scaleReg, m_Add(m_Value(ref addLHS), m_ConstantInt(ref ci))) && !CodeGenPrepare.IsIVIncrement(scaleReg, mPass.mLI) &&
			ci.mValue.IsSignedIntN(64))
		{
			testAddrMode.mInBounds = false;
			testAddrMode.mScaledReg = addLHS;
			testAddrMode.mBaseOffs += ci.SExtValue * testAddrMode.mScale;
			// If this addressing mode is legal, commit it and remember that we folded
			// this instruction.
			if (IsLegal(testAddrMode))
			{
				mAddrModeInsts.Add((Instruction)scaleReg);
				mAddrMode = testAddrMode;
				return true;
			}
			// Restore status quo.
			testAddrMode = mAddrMode;
		}
		// Try to account for the following special case:
		// 1. ScaleReg is an inductive variable;
		// 2. We use it with non-zero offset;
		// 3. IV's increment is available at the point of memory instruction.
		// In this case, we may reuse the IV increment instead of the IV Phi to
		// achieve the following advantages:
		// 1. If IV step matches the offset, we will have no need in the offset;
		// 2. Even if they don't match, we will reduce the overlap of living IV
		//    and IV increment, that will potentially lead to better register
		//    assignment.
		if (mAddrMode.mBaseOffs != 0)
		{
			let ivStep = GetConstantStep(scaleReg);
			if (ivStep.HasValue)
			{
				let ivInc = ivStep.Value.inst;
				// The following assert is important to ensure a lack of infinite loops.
				// This transforms is (intentionally) the inverse of the one just above.
				// If they don't agree on the definition of an increment, we'd alternate
				// back and forth indefinitely.
				let step = ivStep.Value.step;
				let offset = step * APInt(step.Width, (uint64)mAddrMode.mScale);
				if (offset.IsSignedIntN(64))
				{
					testAddrMode.mInBounds = false;
					testAddrMode.mScaledReg = ivInc;
					testAddrMode.mBaseOffs -= (int64)offset.LimitedValue();
					// If this addressing mode is legal, commit it..
					// (Note that we defer the (expensive) domtree base legality check
					// to the very last possible point.)
					if (IsLegal(testAddrMode) && mPass.GetDT(mMemoryInst.Func).Dominates(ivInc, mMemoryInst))
					{
						mAddrModeInsts.Add(ivInc);
						mAddrMode = testAddrMode;
						return true;
					}
					// Restore status quo.
					testAddrMode = mAddrMode;
				}
			}
		}
		// Otherwise, just return what we have.
		return true;
	}

	/// This is a little filter, which returns true if an addressing computation
	/// involving I might be folded into a load/store accessing it.
	/// This doesn't need to be perfect, but needs to accept at least
	/// the set of instructions that MatchOperationAddr can.
	static bool MightBeFoldableInst(Instruction i)
	{
		switch (i.mOpcode)
		{
		case .BitCast, .AddrSpaceCast:
			if (i.mType == i.GetOperand(0).mType)
				return false;
			return (i.mType.IsInteger || i.mType.IsPointer);
		case .PtrToInt:
			return true;
		case .IntToPtr:
			return true;
		case .Add:
			return true;
		case .Mul, .Shl:
			return i.GetOperand(1) is ConstantInt;
		case .GetElementPtr:
			return true;
		default:
			return false;
		}
	}

	/// Check whether or not \p Val is a legal instruction for \p TLI.
	/// \note \p Val is assumed to be the product of some type promotion.
	/// Therefore if \p Val has an undefined state in \p TLI, this is assumed
	/// to be legal, as the non-promoted value would have had the same state.
	public static bool IsPromotedInstructionLegal(TargetLowering tli, DataLayout layout, Value val)
	{
		let promotedInst = val as Instruction;
		if (promotedInst == null)
			return false;
		let isdOpcode = TargetLowering.InstructionOpcodeToISD(promotedInst.mOpcode);
		// If the ISDOpcode is undefined, it was undefined before the promotion.
		if (isdOpcode == 0)
			return true;
		// Otherwise, check if the promoted instruction is legal or not.
		return tli.IsOperationLegalOrCustom(isdOpcode, tli.GetValueType(layout, promotedInst.mType));
	}

	/// Utility function to add a promoted instruction \p ExtOpnd to
	/// \p PromotedInsts and record the type of extension we have seen.
	static void AddPromotedInst(Dictionary<Instruction, PromotedType> promotedInsts, Instruction extOpnd, bool isSExt)
	{
		var extTy = isSExt ? ExtType.SignExtension : ExtType.ZeroExtension;
		if (promotedInsts.TryGetValue(extOpnd, let known))
		{
			// If the new extension is same as original, the information in
			// PromotedInsts[ExtOpnd] is still correct.
			if (known.mExtension == extTy)
				return;
			// Now the new extension is different from old extension, we make
			// the type information invalid by setting extension type to
			// BothExtension.
			extTy = .BothExtension;
		}
		promotedInsts[extOpnd] = .(extOpnd.mType, extTy);
	}

	/// Utility function to query the original type of instruction \p Opnd
	/// with a matched extension type. If the extension doesn't match, we
	/// cannot use the information we had on the original type.
	/// BothExtension doesn't match any extension type.
	static IRType GetOrigType(Dictionary<Instruction, PromotedType> promotedInsts, Instruction opnd, bool isSExt)
	{
		let extTy = isSExt ? ExtType.SignExtension : ExtType.ZeroExtension;
		if (promotedInsts.TryGetValue(opnd, let known) && (known.mExtension == extTy))
			return known.mType;
		return null;
	}

	/// Utility function to determine if \p OpIdx should be promoted when
	/// promoting \p Inst.
	static bool ShouldExtOperand(Instruction inst, int opIdx) => !(IsSelectInst(inst) && (opIdx == 0));

	static bool CanGetThrough(Instruction inst, IRType consideredExtType, Dictionary<Instruction, PromotedType> promotedInsts, bool isSExt)
	{
		// The promotion helper does not know how to deal with vector types yet.
		// To be able to fix that, we would need to fix the places where we
		// statically extend, e.g., constants and such.
		if (inst.mType.IsVector)
			return false;
		// We can always get through zext.
		if (IsZExtInst(inst))
			return true;
		// sext(sext) is ok too.
		if (isSExt && IsSExtInst(inst))
			return true;
		// We can get through binary operator, if it is legal. In other words, the
		// binary operator must have a nuw or nsw flag.
		let binOp = AsBinaryOperator(inst);
		if (binOp != null)
		{
			if (IsOverflowingBinaryOperator(binOp) && ((!isSExt && binOp.HasNoUnsignedWrap) || (isSExt && binOp.HasNoSignedWrap)))
				return true;
		}
		// ext(and(opnd, cst)) --> and(ext(opnd), ext(cst))
		if ((inst.mOpcode == .And) || (inst.mOpcode == .Or))
			return true;
		// ext(xor(opnd, cst)) --> xor(ext(opnd), ext(cst))
		if (inst.mOpcode == .Xor)
		{
			// Make sure it is not a NOT.
			if (let cst = inst.GetOperand(1) as ConstantInt)
			{
				if (!cst.mValue.IsAllOnes)
					return true;
			}
		}
		// zext(shrl(opnd, cst)) --> shrl(zext(opnd), zext(cst))
		// It may change a poisoned value into a regular value, like
		//     zext i32 (shrl i8 %val, 12)  -->  shrl i32 (zext i8 %val), 12
		//          poisoned value                    regular value
		// It should be OK since undef covers valid value.
		if ((inst.mOpcode == .LShr) && !isSExt)
			return true;
		// and(ext(shl(opnd, cst)), cst) --> and(shl(ext(opnd), ext(cst)), cst)
		// It may change a poisoned value into a regular value, like
		//     zext i32 (shl i8 %val, 12)  -->  shl i32 (zext i8 %val), 12
		//          poisoned value                    regular value
		// It should be OK since undef covers valid value.
		if ((inst.mOpcode == .Shl) && inst.HasOneUse)
		{
			let extInst = (Instruction)inst.UserBack;
			if (extInst.HasOneUse)
			{
				let andInst = extInst.UserBack as Instruction;
				if ((andInst != null) && (andInst.mOpcode == .And))
				{
					let cst = andInst.GetOperand(1) as ConstantInt;
					if ((cst != null) && cst.mValue.IsIntN(inst.mType.BitWidth))
						return true;
				}
			}
		}
		// Check if we can do the following simplification.
		// ext(trunc(opnd)) --> ext(opnd)
		if (!IsTruncInst(inst))
			return false;
		let opndVal = inst.GetOperand(0);
		// Check if we can use this operand in the extension.
		// If the type is larger than the result type of the extension, we cannot.
		if (!(opndVal.mType.IsInteger) || (opndVal.mType.BitWidth > consideredExtType.BitWidth))
			return false;
		// If the operand of the truncate is not an instruction, we will not have
		// any information on the dropped bits.
		// (Actually we could for constant but it is not worth the extra logic).
		let opnd = opndVal as Instruction;
		if (opnd == null)
			return false;
		// Check if the source of the type is narrow enough.
		// I.e., check that trunc just drops extended bits of the same kind of
		// the extension.
		// #1 get the type of the operand and check the kind of the extended bits.
		var opndType = GetOrigType(promotedInsts, opnd, isSExt);
		if (opndType != null)
		{
		}
		else if ((isSExt && IsSExtInst(opnd)) || (!isSExt && IsZExtInst(opnd)))
			opndType = opnd.GetOperand(0).mType;
		else
			return false;
		// #2 check that the truncate just drops extended bits.
		return inst.mType.BitWidth >= opndType.BitWidth;
	}

	/// The way to get rid of an extension by an extension of the operands of its operand.
	enum Promotion
	{
		case None;
		case TruncOrExt;
		case Other;
	}

	/// Finds out whether a promotion through the operand of an extension makes sense.
	static Promotion GetPromotion(Instruction ext, HashSet<Instruction> insertedInsts, TargetLowering tli, Dictionary<Instruction, PromotedType> promotedInsts)
	{
		let extOpnd = ext.GetOperand(0) as Instruction;
		let extTy = ext.mType;
		let isSExt = IsSExtInst(ext);
		// If the operand of the extension is not an instruction, we cannot
		// get through.
		// If it, check we can get through.
		if ((extOpnd == null) || !CanGetThrough(extOpnd, extTy, promotedInsts, isSExt))
			return .None;
		// Do not promote if the operand has been added by codegenprepare.
		// Otherwise, it means we are undoing an optimization that is likely to be
		// redone, thus causing potential infinite loop.
		if (IsTruncInst(extOpnd) && (insertedInsts.Contains(extOpnd)))
			return .None;
		// SExt or Trunc instructions.
		// Return the related handler.
		if (IsSExtInst(extOpnd) || IsTruncInst(extOpnd) || IsZExtInst(extOpnd))
			return .TruncOrExt;
		// Regular instruction.
		// Abort early if we will have to insert non-free instructions.
		if (!extOpnd.HasOneUse && !tli.IsTruncateFree(extTy, extOpnd.mType))
			return .None;
		return .Other;
	}

	/// Given a sign/zero extend instruction, performs the promotion that can move it away from the address: the extension goes to
	/// the operands of its operand. Null if nothing can be done and nothing has changed.
	/// createdInstsCost is the number of extensions that are not free and were not there before. The lists, if not null, get the
	/// new extensions and truncations.
	public static Value Promote(Instruction ext, HashSet<Instruction> insertedInsts, TypePromotionTransaction tpt,
		Dictionary<Instruction, PromotedType> promotedInsts, out int createdInstsCost, List<Instruction> exts, List<Instruction> truncs, TargetLowering tli)
	{
		createdInstsCost = 0;
		switch (GetPromotion(ext, insertedInsts, tli, promotedInsts))
		{
		case .None: return null;
		case .TruncOrExt: return PromoteOperandForTruncAndAnyExt(ext, tpt, out createdInstsCost, exts, tli);
		case .Other: return PromoteOperandForOther(ext, tpt, promotedInsts, out createdInstsCost, exts, truncs, tli, IsSExtInst(ext));
		}
	}

	static Value PromoteOperandForTruncAndAnyExt(Instruction sExt, TypePromotionTransaction tpt, out int createdInstsCost, List<Instruction> exts, TargetLowering tli)
	{
		// By construction, the operand of SExt is an instruction. Otherwise we cannot
		// get through it and this method should not be called.
		let sExtOpnd = (Instruction)sExt.GetOperand(0);
		Value extVal = sExt;
		var hasMergedNonFreeExt = false;
		if (IsZExtInst(sExtOpnd))
		{
			// Replace s|zext(zext(opnd))
			// => zext(opnd).
			hasMergedNonFreeExt = !tli.IsExtFree(sExtOpnd);
			let zExt = tpt.CreateZExt(sExt, sExtOpnd.GetOperand(0), sExt.mType);
			tpt.ReplaceAllUsesWith(sExt, zExt);
			tpt.EraseInstruction(sExt);
			extVal = zExt;
		}
		else
		{
			// Replace z|sext(trunc(opnd)) or sext(sext(opnd))
			// => z|sext(opnd).
			tpt.SetOperand(sExt, 0, sExtOpnd.GetOperand(0));
		}
		createdInstsCost = 0;
		// Remove dead code.
		if (!sExtOpnd.HasUses)
			tpt.EraseInstruction(sExtOpnd);
		// Check if the extension is still needed.
		let extInst = extVal as Instruction;
		if ((extInst == null) || (extInst.mType != extInst.GetOperand(0).mType))
		{
			if (extInst != null)
			{
				if (exts != null)
					exts.Add(extInst);
				createdInstsCost = (!tli.IsExtFree(extInst) && !hasMergedNonFreeExt) ? 1 : 0;
			}
			return extVal;
		}
		// At this point we have: ext ty opnd to ty.
		// Reassign the uses of ExtInst to the opnd and remove ExtInst.
		let nextVal = extInst.GetOperand(0);
		tpt.EraseInstruction(extInst, nextVal);
		return nextVal;
	}

	static Value PromoteOperandForOther(Instruction ext, TypePromotionTransaction tpt, Dictionary<Instruction, PromotedType> promotedInsts,
		out int createdInstsCost, List<Instruction> exts, List<Instruction> truncs, TargetLowering tli, bool isSExt)
	{
		// By construction, the operand of Ext is an instruction. Otherwise we cannot
		// get through it and this method should not be called.
		let extOpnd = (Instruction)ext.GetOperand(0);
		createdInstsCost = 0;
		if (!extOpnd.HasOneUse)
		{
			// ExtOpnd will be promoted.
			// All its uses, but Ext, will need to use a truncated value of the
			// promoted version.
			// Create the truncate now.
			let trunc = tpt.CreateTrunc(ext, extOpnd.mType);
			if (let iTrunc = trunc as Instruction)
			{
				// Insert it just after the definition.
				iTrunc.MoveAfter(extOpnd);
				if (truncs != null)
					truncs.Add(iTrunc);
			}
			tpt.ReplaceAllUsesWith(extOpnd, trunc);
			// Restore the operand of Ext (which has been replaced by the previous call
			// to replaceAllUsesWith) to avoid creating a cycle trunc <-> sext.
			tpt.SetOperand(ext, 0, extOpnd);
		}
		// Get through the Instruction:
		// 1. Update its type.
		// 2. Replace the uses of Ext by Inst.
		// 3. Extend each operand that needs to be extended.
		// Remember the original type of the instruction before promotion.
		// This is useful to know that the high bits are sign extended bits.
		AddPromotedInst(promotedInsts, extOpnd, isSExt);
		// Step #1.
		tpt.MutateType(extOpnd, ext.mType);
		// Step #2.
		tpt.ReplaceAllUsesWith(ext, extOpnd);
		// Step #3.
		for (int opIdx < extOpnd.NumOperands)
		{
			if ((extOpnd.GetOperand(opIdx).mType == ext.mType) || !ShouldExtOperand(extOpnd, opIdx))
				continue;
			// Check if we can statically extend the operand.
			let opnd = extOpnd.GetOperand(opIdx);
			if (let cst = opnd as ConstantInt)
			{
				let bitWidth = ext.mType.BitWidth;
				let cstVal = isSExt ? cst.mValue.SExt(bitWidth) : cst.mValue.ZExt(bitWidth);
				tpt.SetOperand(extOpnd, opIdx, ConstantInt.Get(ext.mType, cstVal));
				continue;
			}
			// UndefValue are typed, so we have to statically sign extend them.
			if (opnd is UndefValue)
			{
				tpt.SetOperand(extOpnd, opIdx, UndefValue.Get(ext.mType));
				continue;
			}
			// Otherwise we have to explicitly sign extend the operand.
			let valForExtOpnd = isSExt ? tpt.CreateSExt(extOpnd, opnd, ext.mType) : tpt.CreateZExt(extOpnd, opnd, ext.mType);
			tpt.SetOperand(extOpnd, opIdx, valForExtOpnd);
			let instForExtOpnd = valForExtOpnd as Instruction;
			if (instForExtOpnd == null)
				continue;
			if (exts != null)
				exts.Add(instForExtOpnd);
			createdInstsCost += !tli.IsExtFree(instForExtOpnd) ? 1 : 0;
		}
		tpt.EraseInstruction(ext);
		return extOpnd;
	}

	/// Check whether or not promoting an instruction to a wider type is profitable.
	/// \p NewCost gives the cost of extension instructions created by the
	/// promotion.
	/// \p OldCost gives the cost of extension instructions before the promotion
	/// plus the number of instructions that have been
	/// matched in the addressing mode the promotion.
	/// \p PromotedOperand is the value that has been promoted.
	/// \return True if the promotion is profitable, false otherwise.
	bool IsPromotionProfitable(int newCost, int oldCost, Value promotedOperand)
	{
		// The cost of the new extensions is greater than the cost of the
		// old extension plus what we folded.
		// This is not profitable.
		if (newCost > oldCost)
			return false;
		if (newCost < oldCost)
			return true;
		// The promotion is neutral but it may help folding the sign extension in
		// loads for instance.
		// Check that we did not create an illegal instruction.
		return IsPromotedInstructionLegal(mTLI, mDL, promotedOperand);
	}

	/// Given an instruction or constant expr, see if we can fold the operation
	/// into the addressing mode. If so, update the addressing mode and return
	/// true, otherwise return false without modifying AddrMode.
	/// If \p MovedAway is not NULL, it contains the information of whether or
	/// not AddrInst has to be folded into the addressing mode on success.
	/// If \p MovedAway == true, \p AddrInst will not be part of the addressing
	/// because it has been moved away.
	/// Thus AddrInst must not be added in the matched instructions.
	/// This state can happen when AddrInst is a sext, since it may be moved away.
	/// Therefore, AddrInst may not be valid when MovedAway is true and it must
	/// not be referenced anymore.
	bool MatchOperationAddr(User addrInst, Opcode opcode, int depth, bool* movedAway = null)
	{
		// Avoid exponential behavior on extremely deep expression trees.
		if (depth >= 5)
			return false;
		// By default, all matched instructions stay in place.
		if (movedAway != null)
			*movedAway = false;
		switch (opcode)
		{
		case .PtrToInt:
			return MatchAddr(addrInst.GetOperand(0), depth);
		case .IntToPtr:
			let asValue = addrInst.mType.AddressSpace;
			let ptrTy = MVT.Integer(mDL.PointerBits(asValue));
			// This inttoptr is a no-op if the integer type is pointer sized.
			if (mTLI.GetValueType(mDL, addrInst.GetOperand(0).mType) == ptrTy)
				return MatchAddr(addrInst.GetOperand(0), depth);
			return false;
		case .BitCast:
			if ((addrInst.GetOperand(0).mType.IsInteger || addrInst.GetOperand(0).mType.IsPointer) && (addrInst.GetOperand(0).mType != addrInst.mType))
				return MatchAddr(addrInst.GetOperand(0), depth);
			return false;
		case .AddrSpaceCast:
			let srcAS = addrInst.GetOperand(0).mType.AddressSpace;
			let destAS = addrInst.mType.AddressSpace;
			if (mTLI.mTM.IsNoopAddrSpaceCast(srcAS, destAS))
				return MatchAddr(addrInst.GetOperand(0), depth);
			return false;
		case .Add:
			// Check to see if we can merge in one operand, then the other.  If so, we
			// win.
			let backupAddrMode = mAddrMode;
			let oldSize = mAddrModeInsts.Count;
			// Start a transaction at this point.
			// The LHS may match but not the RHS.
			// Therefore, we need a higher level restoration point to undo partially
			// matched operation.
			let lastKnownGood = mTPT.GetRestorationPoint();
			// Try to match an integer constant second to increase its chance of ending
			// up in `BaseOffs`, resp. decrease its chance of ending up in `BaseReg`.
			int first = 0;
			int second = 1;
			if ((addrInst.GetOperand(first) is ConstantInt) && !(addrInst.GetOperand(second) is ConstantInt))
				Swap!(first, second);
			mAddrMode.mInBounds = false;
			if (MatchAddr(addrInst.GetOperand(first), depth + 1) && MatchAddr(addrInst.GetOperand(second), depth + 1))
				return true;
			// Restore the old addr mode info.
			mAddrMode = backupAddrMode;
			mAddrModeInsts.Resize(oldSize);
			mTPT.Rollback(lastKnownGood);
			// Otherwise this was over-aggressive.  Try merging operands in the opposite
			// order.
			if (MatchAddr(addrInst.GetOperand(second), depth + 1) && MatchAddr(addrInst.GetOperand(first), depth + 1))
				return true;
			// Otherwise we definitely can't merge the ADD in.
			mAddrMode = backupAddrMode;
			mAddrModeInsts.Resize(oldSize);
			mTPT.Rollback(lastKnownGood);
		// case Instruction::Or:
		//  TODO: We can handle "Or Val, Imm" iff this OR is equivalent to an ADD.
		// break;
		case .Mul, .Shl:
			// Can only handle XC and X << C.
			mAddrMode.mInBounds = false;
			let rhs = addrInst.GetOperand(1) as ConstantInt;
			if ((rhs == null) || (rhs.mType.BitWidth > 64))
				return false;
			int64 scale = (opcode == .Shl) ? ((int64)1 << (int)rhs.mValue.LimitedValue((uint64)(rhs.mType.BitWidth - 1))) : rhs.SExtValue;
			return MatchScaledValue(addrInst.GetOperand(0), scale, depth);
		case .GetElementPtr:
			// Scan the GEP.  We check it if it contains constant offsets and at most
			// one variable offset.
			int variableOperand = -1;
			int64 variableScale = 0;
			int64 constantOffset = 0;
			var gti = GepTypes.GepTypeBegin(addrInst);
			let e = addrInst.NumOperands;
			for (int i = 1; i != e; ++i, ++gti)
			{
				let sTy = gti.StructTypeOrNull;
				if (sTy != null)
				{
					let sl = mDL.GetStructLayout(sTy);
					int idx = (int)((ConstantInt)addrInst.GetOperand(i)).ZExtValue;
					constantOffset += (int64)sl.mOffsets[idx];
				}
				else
				{
					let ts = (int64)(int)gti.GetSequentialElementStride(mDL);
					if ((ts != 0))
					{
						int64 typeSize = ts;
						if (let ci = addrInst.GetOperand(i) as ConstantInt)
						{
							let cVal = ci.mValue;
							if (cVal.SignificantBits <= 64)
							{
								constantOffset += cVal.SExtValue * typeSize;
								continue;
							}
						}
						// We only allow one variable index at the moment.
						if (variableOperand != -1)
							return false;
						// Remember the variable index.
						variableOperand = i;
						variableScale = typeSize;
					}
				}
			}
			// A common case is for the GEP to only do a constant offset.  In this case,
			// just add it to the disp field and check validity.
			if (variableOperand == -1)
			{
				mAddrMode.mBaseOffs += constantOffset;
				if (MatchAddr(addrInst.GetOperand(0), depth + 1))
				{
					if (!(((User)addrInst).IsInBounds))
						mAddrMode.mInBounds = false;
					return true;
				}
				mAddrMode.mBaseOffs -= constantOffset;
				if ((addrInst is GetElementPtrInst) && mTLI.ShouldConsiderGEPOffsetSplit && (depth == 0) && (constantOffset > 0))
				{
					// Record GEPs with non-zero offsets as candidates for splitting in
					// the event that the offset cannot fit into the r+i addressing mode.
					// Simple and common case that only one GEP is used in calculating the
					// address for the memory access.
					let baseValue = addrInst.GetOperand(0);
					let baseI = baseValue as Instruction;
					let gep = (GetElementPtrInst)addrInst;
					if ((baseValue is Argument) || (baseValue is GlobalValue) || ((baseI != null) && !IsCastInst(baseI) && !(baseI is GetElementPtrInst)))
					{
						// Make sure the parent block allows inserting non-PHI instructions
						// before the terminator.
						let parent = (baseI != null) ? baseI.mParent : gep.Func.mFirst;
						if (!parent.Terminator.IsEHPad)
							{
							mLargeOffsetGEP = gep;
							mLargeOffset = constantOffset;
						}
					}
				}
				return false;
			}
			// Save the valid addressing mode in case we can't match.
			let backupAddrMode = mAddrMode;
			let oldSize = mAddrModeInsts.Count;
			// See if the scale and offset amount is valid for this target.
			mAddrMode.mBaseOffs += constantOffset;
			if (!(((User)addrInst).IsInBounds))
				mAddrMode.mInBounds = false;
			// Match the base operand of the GEP.
			if (!MatchAddr(addrInst.GetOperand(0), depth + 1))
			{
				// If it couldn't be matched, just stuff the value in a register.
				if (mAddrMode.mHasBaseReg)
				{
					mAddrMode = backupAddrMode;
					mAddrModeInsts.Resize(oldSize);
					return false;
				}
				mAddrMode.mHasBaseReg = true;
				mAddrMode.mBaseReg = addrInst.GetOperand(0);
			}
			// Match the remaining variable portion of the GEP.
			if (!MatchScaledValue(addrInst.GetOperand(variableOperand), variableScale, depth))
			{
				// If it couldn't be matched, try stuffing the base into a register
				// instead of matching it, and retrying the match of the scale.
				mAddrMode = backupAddrMode;
				mAddrModeInsts.Resize(oldSize);
				if (mAddrMode.mHasBaseReg)
					return false;
				mAddrMode.mHasBaseReg = true;
				mAddrMode.mBaseReg = addrInst.GetOperand(0);
				mAddrMode.mBaseOffs += constantOffset;
				if (!MatchScaledValue(addrInst.GetOperand(variableOperand), variableScale, depth))
				{
					// If even that didn't work, bail.
					mAddrMode = backupAddrMode;
					mAddrModeInsts.Resize(oldSize);
					return false;
				}
			}
			return true;
		case .SExt, .ZExt:
			let ext = addrInst as Instruction;
			if (ext == null)
				return false;
			// Try to move this ext out of the way of the addressing mode.
			let lastKnownGood = mTPT.GetRestorationPoint();
			int extCost = !mTLI.IsExtFree(ext) ? 1 : 0;
			let promotedOperand = Promote(ext, mPass.mInsertedInsts, mTPT, mPass.mPromotedInsts, let createdInstsCost, null, null, mTLI);
			if (promotedOperand == null)
				return false;
			// SExt has been moved away.
			// Thus either it will be rematched later in the recursive calls or it is
			// gone. Anyway, we must not fold it into the addressing mode at this point.
			// E.g.,
			// op = add opnd, 1
			// idx = ext op
			// addr = gep base, idx
			// is now:
			// promotedOpnd = ext opnd            <- no match here
			// op = promoted_add promotedOpnd, 1  <- match (later in recursive calls)
			// addr = gep base, op                <- match
			if (movedAway != null)
				*movedAway = true;
			let backupAddrMode = mAddrMode;
			let oldSize = mAddrModeInsts.Count;
			if (!MatchAddr(promotedOperand, depth) || !IsPromotionProfitable(createdInstsCost, extCost + (mAddrModeInsts.Count - oldSize), promotedOperand))
			{
				mAddrMode = backupAddrMode;
				mAddrModeInsts.Resize(oldSize);
				mTPT.Rollback(lastKnownGood);
				return false;
			}
			// SExt has been deleted. Make sure it is not referenced by the AddrMode.
			mAddrMode.ReplaceWith(ext, promotedOperand);
			return true;
		case .Call:
			let ii = AsIntrinsicInst(addrInst);
			if (ii != null)
			{
				if (ii.IntrinsicID == .ThreadlocalAddress)
				{
					let gv = (GlobalValue)ii.GetOperand(0);
					if (mTLI.AddressingModeSupportsTLS(gv))
						return MatchAddr(addrInst.GetOperand(0), depth);
				}
			}
		default:
		}
		return false;
	}

	/// If we can, try to add the value of 'Addr' into the current addressing mode.
	/// If Addr can't be added to AddrMode this returns false and leaves AddrMode
	/// unmodified. This assumes that Addr is either a pointer type or intptr_t
	/// for the target.
	bool MatchAddr(Value addr, int depth)
	{
		// Start a transaction at this point that we will rollback if the matching
		// fails.
		let lastKnownGood = mTPT.GetRestorationPoint();
		if (let ci = addr as ConstantInt)
		{
			if (ci.mValue.IsSignedIntN(64))
			{
				// Check if the addition would result in a signed overflow.
				let result = mAddrMode.mBaseOffs &+ ci.SExtValue;
				if (((result < mAddrMode.mBaseOffs) == (ci.SExtValue < 0)))
				{
					// Fold in immediates if legal for the target.
					mAddrMode.mBaseOffs = result;
					if (IsLegal(mAddrMode))
						return true;
					mAddrMode.mBaseOffs -= ci.SExtValue;
				}
			}
		}
		else if (let gv = addr as GlobalValue)
		{
			// If this is a global variable, try to fold it into the addressing mode.
			if (mAddrMode.mBaseGV == null)
			{
				mAddrMode.mBaseGV = gv;
				if (IsLegal(mAddrMode))
					return true;
				mAddrMode.mBaseGV = null;
			}
		}
		else if (let i = addr as Instruction)
		{
			let backupAddrMode = mAddrMode;
			let oldSize = mAddrModeInsts.Count;
			// Check to see if it is possible to fold this operation.
			var movedAway = false;
			if (MatchOperationAddr(i, i.mOpcode, depth, &movedAway))
			{
				// This instruction may have been moved away. If so, there is nothing
				// to check here.
				if (movedAway)
					return true;
				// Okay, it's possible to fold this.  Check to see if it is actually
				// *profitable* to do so.  We use a simple cost model to avoid increasing
				// register pressure too much.
				if (i.HasOneUse || IsProfitableToFoldIntoAddressingMode(i, backupAddrMode, mAddrMode))
				{
					mAddrModeInsts.Add(i);
					return true;
				}
				// It isn't profitable to do this, roll back.
				mAddrMode = backupAddrMode;
				mAddrModeInsts.Resize(oldSize);
				mTPT.Rollback(lastKnownGood);
			}
		}
		else if (let ce = addr as ConstantExpr)
		{
			if (MatchOperationAddr(ce, ce.mOpcode, depth))
				return true;
			mTPT.Rollback(lastKnownGood);
		}
		else if (addr is ConstantPointerNull)
		{
			// Null pointer gets folded without affecting the addressing mode.
			return true;
		}
		// Worse case, the target should support [reg] addressing modes. :)
		if (!mAddrMode.mHasBaseReg)
		{
			mAddrMode.mHasBaseReg = true;
			mAddrMode.mBaseReg = addr;
			// Still check for legality in case the target supports [imm] but not [i+r].
			if (IsLegal(mAddrMode))
				return true;
			mAddrMode.mHasBaseReg = false;
			mAddrMode.mBaseReg = null;
		}
		// If the base register is already taken, see if we can do [r+r].
		if (mAddrMode.mScale == 0)
		{
			mAddrMode.mScale = 1;
			mAddrMode.mScaledReg = addr;
			if (IsLegal(mAddrMode))
				return true;
			mAddrMode.mScale = 0;
			mAddrMode.mScaledReg = null;
		}
		// Couldn't match.
		mTPT.Rollback(lastKnownGood);
		return false;
	}

	/// Check to see if all uses of OpVal by the specified inline asm call are due
	/// to memory operands. If so, return true, otherwise return false.
	public static bool IsOperandAMemoryOperand(CallBase call, Value operand, TargetLowering tli)
	{
		let infos = scope List<AsmLoweringInfo>();
		defer { ClearAndDeleteItems!(infos); }
		tli.ParseConstraints(call, infos);
		for (let info in infos)
		{
			// Compute the constraint code and ConstraintType to use.
			tli.ComputeConstraintToUse(info, .());
			// If this asm operand is our Value*, and if it isn't an indirect memory
			// operand, we can't fold it!  TODO: Also handle C_Address?
			if ((info.mValue == operand) && ((info.mConstraintType != .Memory) || !info.IsIndirect))
				return false;
		}
		return true;
	}

	/// A use of an address in an access of a type.
	struct MemoryUse
	{
		public Use* mUse;
		public IRType mAccessType;

		public this(Use* use, IRType accessType)
		{
			mUse = use;
			mAccessType = accessType;
		}
	}

	/// Recursively walk all the uses of I until we find a memory use.
	/// If we find an obviously non-foldable instruction, return true.
	/// Add accessed addresses and types to MemoryUses.
	bool FindAllMemoryUses(Instruction i, List<MemoryUse> memoryUses, HashSet<Instruction> consideredInsts, ref int seenInsts)
	{
		// If we already considered this instruction, we're done.
		if (!consideredInsts.Add(i))
			return false;
		// If this is an obviously unfoldable instruction, bail out.
		if (!MightBeFoldableInst(i))
			return true;
		// Loop over all the uses, recursively processing them.
		for (let use in i.Uses)
		{
			// Conservatively return true if we're seeing a large number or a deep chain
			// of users. This avoids excessive compilation times in pathological cases.
			if (seenInsts++ >= cMaxAddressUsersToScan)
				return true;
			let user = (Instruction)use.mUser;
			if (let memory = user as MemoryInst)
			{
				if (user.mOpcode != .Load)
				{
					// Storing addr, not into addr.
					if (use.OperandIndex != ((user.mOpcode == .Store) ? 1 : 0))
						return true;
				}
				memoryUses.Add(.(use, memory.AccessType));
				continue;
			}
			if (user.IntrinsicID != .None)
			{
				let ptrOps = scope List<Value>();
				if (!mTLI.GetAddrModeArguments((CallBase)user, ptrOps, let accessTy))
					return true;
				if (!ptrOps.Contains(use.mValue))
					return true;
				memoryUses.Add(.(use, accessTy));
				continue;
			}
			if (let call = AsCallInst(user))
			{
				if (call.HasFnAttr(.Cold))
				{
					// If this is a cold call, we can sink the addressing calculation into
					// the cold path.  See optimizeCallInst
					if (!mPass.mPSI.ShouldOptimizeForSize(call.mParent, mPass.mBFI))
						continue;
				}
				if (!(call.Callee is InlineAsm))
					return true;
				// If this is a memory operand, we're cool, otherwise bail out.
				if (!IsOperandAMemoryOperand(call, i, mTLI))
					return true;
				continue;
			}
			if (FindAllMemoryUses(user, memoryUses, consideredInsts, ref seenInsts))
				return true;
		}
		return false;
	}

	/// Return true if Val is already known to be live at the use site that we're
	/// folding it into. If so, there is no cost to include it in the addressing
	/// mode. KnownLive1 and KnownLive2 are two values that we know are live at the
	/// instruction already.
	bool ValueAlreadyLiveAtInst(Value val, Value knownLive1, Value knownLive2)
	{
		// If Val is either of the known-live values, we know it is live!
		if ((val == null) || (val == knownLive1) || (val == knownLive2))
			return true;
		// All values other than instructions and arguments (e.g. constants) are live.
		if (!(val is Instruction) && !(val is Argument))
			return true;
		// If Val is a constant sized alloca in the entry block, it is live, this is
		// true because it is just a reference to the stack/frame pointer, which is
		// live for the whole function.
		if (let ai = val as AllocaInst)
		{
			if (ai.IsStatic)
				return true;
		}
		// Check to see if this value is already used in the memory instruction's
		// block.  If so, it's already live into the block at the very least, so we
		// can reasonably fold it.
		return val.IsUsedInBasicBlock(mMemoryInst.mParent);
	}

	/// It is possible for the addressing mode of the machine to fold the specified
	/// instruction into a load or store that ultimately uses it.
	/// However, the specified instruction has multiple uses.
	/// Given this, it may actually increase register pressure to fold it
	/// into the load. For example, consider this code:
	///     X = ...
	///     Y = X+1
	///     use(Y)   -> nonload/store
	///     Z = Y+1
	///     load Z
	/// In this case, Y has multiple uses, and can be folded into the load of Z
	/// (yielding load [X+2]).  However, doing this will cause both "X" and "X+1" to
	/// be live at the use(Y) line.  If we don't fold Y into load Z, we use one
	/// fewer register.  Since Y can't be folded into "use(Y)" we don't increase the
	/// number of computations either.
	/// Note that this (like most of CodeGenPrepare) is just a rough heuristic.  If
	/// X was live across 'load Z' for other reasons, we actually *would* want to
	/// fold the addressing mode in the Z case.  This would make Y die earlier.
	bool IsProfitableToFoldIntoAddressingMode(Instruction i, SinkAddrMode amBefore, SinkAddrMode amAfter)
	{
		if (mIgnoreProfitability)
			return true;
		// AMBefore is the addressing mode before this instruction was folded into it,
		// and AMAfter is the addressing mode after the instruction was folded.  Get
		// the set of registers referenced by AMAfter and subtract out those
		// referenced by AMBefore: this is the set of values which folding in this
		// address extends the lifetime of.
		// Note that there are only two potential values being referenced here,
		// BaseReg and ScaleReg (global addresses are always available, as are any
		// folded immediates).
		var baseReg = amAfter.mBaseReg;
		var scaledReg = amAfter.mScaledReg;
		// If the BaseReg or ScaledReg was referenced by the previous addrmode, their
		// lifetime wasn't extended by adding this instruction.
		if (ValueAlreadyLiveAtInst(baseReg, amBefore.mBaseReg, amBefore.mScaledReg))
			baseReg = null;
		if (ValueAlreadyLiveAtInst(scaledReg, amBefore.mBaseReg, amBefore.mScaledReg))
			scaledReg = null;
		// If folding this instruction (and it's subexprs) didn't extend any live
		// ranges, we're ok with it.
		if ((baseReg == null) && (scaledReg == null))
			return true;
		// If all uses of this instruction can have the address mode sunk into them,
		// we can remove the addressing mode and effectively trade one live register
		// for another (at worst.)  In this context, folding an addressing mode into
		// the use is just a particularly nice way of sinking it.
		let memoryUses = scope List<MemoryUse>();
		int seenInsts = 0;
		if (FindAllMemoryUses(i, memoryUses, scope .(), ref seenInsts))
			return false;
		// Has a non-memory, non-foldable use!
		// Now that we know that all uses of this instruction are part of a chain of
		// computation involving only operations that could theoretically be folded
		// into a memory use, loop over each of these memory operation uses and see
		// if they could  *actually* fold the instruction.  The assumption is that
		// addressing modes are cheap and that duplicating the computation involved
		// many times is worthwhile, even on a fastpath. For sinking candidates
		// (i.e. cold call sites), this serves as a way to prevent excessive code
		// growth since most architectures have some reasonable small and fast way to
		// compute an effective address.  (i.e LEA on x86)
		let matchedAddrModeInsts = scope List<Instruction>();
		for (let pair in memoryUses)
		{
			let address = pair.mUse.mValue;
			let userI = (Instruction)pair.mUse.mUser;
			let addressAccessTy = pair.mAccessType;
			let asValue = address.mType.AddressSpace;
			// Do a match against the root of this address, ignoring profitability. This
			// will tell us if the addressing mode for the memory operation will
			// *actually* cover the shared instruction.
			let lastKnownGood = mTPT.GetRestorationPoint();
			let matcher = scope AddressingModeMatcher(mPass, matchedAddrModeInsts, addressAccessTy, asValue, userI, mTPT);
			matcher.mIgnoreProfitability = true;
			matcher.MatchAddr(address, 0);
			// The match was to check the profitability, the changes made are not
			// part of the original matcher. Therefore, they should be dropped
			// otherwise the original matcher will not present the right state.
			mTPT.Rollback(lastKnownGood);
			// If the match didn't cover I, then it won't be shared by it.
			if (!matchedAddrModeInsts.Contains(i))
				return false;
			matchedAddrModeInsts.Clear();
		}
		return true;
	}
}
