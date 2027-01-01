// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombineCalls.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.Analysis.ValueTracking;
using static BeefLLVM.Analysis.VectorUtils;
using static BeefLLVM.IR.Algorithms;
using static BeefLLVM.IR.GepTypes;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.InstCombine;

extension InstCombiner
{

	/// Return the specified type promoted as it would be to pass though a va_arg
	/// area.
	static IRType GetPromotedType(IRType ty)
	{
		if (let iTy = ty.AsInteger)
		{
			if (iTy.BitWidth < 32)
				return ty.mContext.Int32Type;
		}
		return ty;
	}

	/// Recognize a memcpy/memmove from a trivially otherwise unused alloca.
	/// TODO: This should probably be integrated with visitAllocSites, but that
	/// requires a deeper change to allow either unread or unwritten objects.
	static bool HasUndefSource(CallBase mi)
	{
		var src = mi.GetOperand(1);
		while (src is GetElementPtrInst)
		{
			if (!src.HasOneUse)
				return false;
			src = ((Instruction)src).GetOperand(0);
		}
		return (src is AllocaInst) && src.HasOneUse;
	}

	/// This function transforms launder.invariant.group and strip.invariant.group
	/// like:
	/// launder(launder(%x)) -> launder(%x)       (the result is not the argument)
	/// launder(strip(%x)) -> launder(%x)
	/// strip(strip(%x)) -> strip(%x)             (the result is not the argument)
	/// strip(launder(%x)) -> strip(%x)
	/// This is legal because it preserves the most recent information about
	/// the presence or absence of invariant.group.
	static Instruction SimplifyInvariantGroupIntrinsic(CallBase ii, InstCombiner ic)
	{
		let arg = ii.GetOperand(0);
		let strippedArg = arg.StripPointerCasts();
		var strippedInvariantGroupsArg = strippedArg;
		while (true)
		{
			let intr = AsIntrinsicInst(strippedInvariantGroupsArg);
			if (intr == null)
				break;
			if ((intr.IntrinsicID != .LaunderInvariantGroup) && (intr.IntrinsicID != .StripInvariantGroup))
				break;
			strippedInvariantGroupsArg = intr.GetOperand(0).StripPointerCasts();
		}
		if (strippedArg == strippedInvariantGroupsArg)
			return null;

		// No launders/strips to remove.
		Value result = null;

		if (ii.IntrinsicID == .LaunderInvariantGroup)
			result = ic.mBuilder.CreateIntrinsic(.LaunderInvariantGroup, scope IRType[](strippedInvariantGroupsArg.mType), scope Value[](strippedInvariantGroupsArg));
		else if (ii.IntrinsicID == .StripInvariantGroup)
			result = ic.mBuilder.CreateIntrinsic(.StripInvariantGroup, scope IRType[](strippedInvariantGroupsArg.mType), scope Value[](strippedInvariantGroupsArg));
		else
			Runtime.FatalError("simplifyInvariantGroupIntrinsic only handles launder and strip");
		if (result.mType.AddressSpace != ii.mType.AddressSpace)
			result = ic.mBuilder.CreateAddrSpaceCast(result, ii.mType);

		return (Instruction)result;
	}

	static Instruction FoldCttzCtlz(CallBase ii, InstCombiner ic)
	{
		bool isTZ = ii.IntrinsicID == .Cttz;
		let op0 = ii.GetOperand(0);
		let op1 = ii.GetOperand(1);
		Value x = null;
		// ctlz(bitreverse(x)) -> cttz(x)
		// cttz(bitreverse(x)) -> ctlz(x)
		if (Match(op0, m_BitReverse(m_Value(ref x))))
		{
			IntrinsicID id = (isTZ ? IntrinsicID.Ctlz : IntrinsicID.Cttz);
			let f = Intrinsic.Get(id).Declare(ii.Module, params scope IRType[](ii.mType));
			return CallBase.Create(f, scope Value[](x, ii.GetOperand(1)));
		}

		if (ii.mType.IsIntOrIntVectorOf(1))
		{
			// ctlz/cttz i1 Op0 --> not Op0
			if (Match(op1, m_Zero()))
				return Instruction.CreateNot(op0);
			// If zero is poison, then the input can be assumed to be "true", so the
			// instruction simplifies to "false".
			return ic.ReplaceInstUsesWith(ii, Constant.NullValue(ii.mType));
		}

		// If ctlz/cttz is only used as a shift amount, set is_zero_poison to true.
		if (ii.HasOneUse && Match(op1, m_Zero()) && Match(ii.UserBack, m_Shift(m_Value(), m_Specific(ii))))
		{
			ii.DropUBImplyingMetadata();
			return ic.ReplaceOperand(ii, 1, ic.mBuilder.mContext.GetBool(true));
		}

		Constant c = null;

		if (isTZ)
		{
			// cttz(-x) -> cttz(x)
			if (Match(op0, m_Neg(m_Value(ref x))))
				return ic.ReplaceOperand(ii, 0, x);

			// cttz(-x & x) -> cttz(x)
			if (Match(op0, m_c_And(m_Neg(m_Value(ref x)), m_Deferred(ref x))))
				return ic.ReplaceOperand(ii, 0, x);

			// cttz(sext(x)) -> cttz(zext(x))
			if (Match(op0, m_OneUse(m_SExt(m_Value(ref x)))))
			{
				let zext = ic.mBuilder.CreateZExt(x, ii.mType);
				let cttzZext = ic.mBuilder.CreateBinaryIntrinsic(IntrinsicID.Cttz, zext, op1);
				return ic.ReplaceInstUsesWith(ii, cttzZext);
			}

			// Zext doesn't change the number of trailing zeros, so narrow:
			// cttz(zext(x)) -> zext(cttz(x)) if the 'ZeroIsPoison' parameter is 'true'.
			if (Match(op0, m_OneUse(m_ZExt(m_Value(ref x)))) && Match(op1, m_One()))
			{
				let cttz = ic.mBuilder.CreateBinaryIntrinsic(IntrinsicID.Cttz, x, ic.mBuilder.mContext.GetBool(true));
				let zextCttz = ic.mBuilder.CreateZExt(cttz, ii.mType);
				return ic.ReplaceInstUsesWith(ii, zextCttz);
			}

			// cttz(abs(x)) -> cttz(x)
			// cttz(nabs(x)) -> cttz(x)
			Value y = null;
			SelectPatternFlavor spf = ValueTracking.MatchSelectPattern(op0, ref x, ref y).mFlavor;
			if ((spf == .Abs) || (spf == .NAbs))
				return ic.ReplaceOperand(ii, 0, x);

			if (Match(op0, m_Intrinsic(.Abs, m_Value(ref x))))
				return ic.ReplaceOperand(ii, 0, x);

			// cttz(shl(%const, %val), 1) --> add(cttz(%const, 1), %val)
			if (Match(op0, m_Shl(m_ImmConstant(ref c), m_Value(ref x))) && Match(op1, m_One()))
			{
				let constCttz = ic.mBuilder.CreateBinaryIntrinsic(IntrinsicID.Cttz, c, op1);
				return Instruction.CreateAdd(constCttz, x);
			}

			// cttz(lshr exact (%const, %val), 1) --> sub(cttz(%const, 1), %val)
			if (Match(op0, m_Exact(m_LShr(m_ImmConstant(ref c), m_Value(ref x)))) && Match(op1, m_One()))
			{
				let constCttz = ic.mBuilder.CreateBinaryIntrinsic(IntrinsicID.Cttz, c, op1);
				return Instruction.CreateSub(constCttz, x);
			}

			// cttz(add(lshr(UINT_MAX, %val), 1)) --> sub(width, %val)
			if (Match(op0, m_Add(m_LShr(m_AllOnes(), m_Value(ref x)), m_One())))
			{
				let width = ConstantInt.Get(ii.mType, (uint64)ii.mType.ScalarSizeInBits);
				return Instruction.CreateSub(width, x);
			}
		}
		else
		{
			// ctlz(lshr(%const, %val), 1) --> add(ctlz(%const, 1), %val)
			if (Match(op0, m_LShr(m_ImmConstant(ref c), m_Value(ref x))) && Match(op1, m_One()))
			{
				let constCtlz = ic.mBuilder.CreateBinaryIntrinsic(IntrinsicID.Ctlz, c, op1);
				return Instruction.CreateAdd(constCtlz, x);
			}

			// ctlz(shl nuw (%const, %val), 1) --> sub(ctlz(%const, 1), %val)
			if (Match(op0, m_NUWShl(m_ImmConstant(ref c), m_Value(ref x))) && Match(op1, m_One()))
			{
				let constCtlz = ic.mBuilder.CreateBinaryIntrinsic(IntrinsicID.Ctlz, c, op1);
				return Instruction.CreateSub(constCtlz, x);
			}

			// ctlz(~x & (x - 1)) -> bitwidth - cttz(x, false)
			if (op0.HasOneUse && Match(op0, m_c_And(m_Not(m_Value(ref x)), m_Add(m_Deferred(ref x), m_AllOnes()))))
			{
				let ty = ii.mType;
				int bitWidth = ty.ScalarSizeInBits;
				let cttz = ic.mBuilder.CreateIntrinsic(IntrinsicID.Cttz, scope IRType[](ty),
					scope Value[](x, ic.mBuilder.mContext.GetBool(false)));
				let bw = ConstantInt.Get(ty, APInt(bitWidth, (uint64)bitWidth));
				return ic.ReplaceInstUsesWith(ii, ic.mBuilder.CreateSub(bw, cttz));
			}
		}

		// cttz(Pow2) -> Log2(Pow2)
		// ctlz(Pow2) -> BitWidth - 1 - Log2(Pow2)
		if (let r = ic.TryGetLog2(op0, Match(op1, m_One())))
		{
			if (isTZ)
				return ic.ReplaceInstUsesWith(ii, r);
			let bo = Instruction.CreateSub(ConstantInt.Get(r.mType, (uint64)(r.mType.ScalarSizeInBits - 1)), r);
			bo.SetHasNoSignedWrap();
			bo.SetHasNoUnsignedWrap();
			return bo;
		}

		let known = ic.ComputeKnownBits(op0, ii);

		// Create a mask for bits above (ctlz) or below (cttz) the first known one.
		int possibleZeros = isTZ ? known.CountMaxTrailingZeros : known.CountMaxLeadingZeros;
		int definiteZeros = isTZ ? known.CountMinTrailingZeros : known.CountMinLeadingZeros;

		// If all bits above (ctlz) or below (cttz) the first known one are known
		// zero, this value is constant.
		// FIXME: This should be in InstSimplify because we're replacing an
		// instruction with a constant.
		if (possibleZeros == definiteZeros)
		{
			let c = ConstantInt.Get(op0.mType, (uint64)definiteZeros);
			return ic.ReplaceInstUsesWith(ii, c);
		}

		// If the input to cttz/ctlz is known to be non-zero,
		// then change the 'ZeroIsPoison' parameter to 'true'
		// because we know the zero behavior can't affect the result.
		if (!known.mOne.IsZero || ValueTracking.IsKnownNonZero(op0, ic.SimplifyQuery.GetWithInstruction(ii)))
		{
			if (!Match(ii.GetOperand(1), m_One()))
				return ic.ReplaceOperand(ii, 1, ic.mBuilder.mContext.GetBool(true));
		}

		// Add range attribute since known bits can't completely reflect what we know.
		int bitWidth = op0.mType.ScalarSizeInBits;
		if ((bitWidth != 1) && !ii.HasRetAttr(.Range) && (ii.GetMetadata((int)MDKind.Range) == null))
		{
			let range = ConstantRange(APInt(bitWidth, (uint64)definiteZeros), APInt(bitWidth, (uint64)(possibleZeros + 1)));
			ii.AddRangeRetAttr(range);
			return ii;
		}

		return null;
	}

	static Instruction FoldCtpop(CallBase ii, InstCombiner ic)
	{
		let ty = ii.mType;
		int bitWidth = ty.ScalarSizeInBits;
		let op0 = ii.GetOperand(0);
		Value x = null;
		Value y = null;

		// ctpop(bitreverse(x)) -> ctpop(x)
		// ctpop(bswap(x)) -> ctpop(x)
		if (Match(op0, m_BitReverse(m_Value(ref x))) || Match(op0, m_BSwap(m_Value(ref x))))
			return ic.ReplaceOperand(ii, 0, x);

		// ctpop(rot(x)) -> ctpop(x)
		if ((Match(op0, m_FShl(m_Value(ref x), m_Value(ref y), m_Value())) || Match(op0, m_FShr(m_Value(ref x), m_Value(ref y), m_Value()))) &&
			(x == y))
			return ic.ReplaceOperand(ii, 0, x);

		// ctpop(x | -x) -> bitwidth - cttz(x, false)
		if (op0.HasOneUse && Match(op0, m_c_Or(m_Value(ref x), m_Neg(m_Deferred(ref x)))))
		{
			let cttz = ic.mBuilder.CreateIntrinsic(IntrinsicID.Cttz, scope IRType[](ty), scope Value[](x, ic.mBuilder.mContext.GetBool(false)));
			let bw = ConstantInt.Get(ty, APInt(bitWidth, (uint64)bitWidth));
			return ic.ReplaceInstUsesWith(ii, ic.mBuilder.CreateSub(bw, cttz));
		}

		// ctpop(~x & (x - 1)) -> cttz(x, false)
		if (Match(op0, m_c_And(m_Not(m_Value(ref x)), m_Add(m_Deferred(ref x), m_AllOnes()))))
		{
			let f = Intrinsic.Get(IntrinsicID.Cttz).Declare(ii.Module, params scope IRType[](ty));
			return CallBase.Create(f, scope Value[](x, ic.mBuilder.mContext.GetBool(false)));
		}

		// Zext doesn't change the number of set bits, so narrow:
		// ctpop (zext X) --> zext (ctpop X)
		if (Match(op0, m_OneUse(m_ZExt(m_Value(ref x)))))
		{
			let narrowPop = ic.mBuilder.CreateUnaryIntrinsic(IntrinsicID.Ctpop, x);
			return Instruction.CreateCast(.ZExt, narrowPop, ty);
		}

		var known = KnownBits(bitWidth);
		ic.ComputeKnownBits(op0, ref known, ii);

		// If all bits are zero except for exactly one fixed bit, then the result
		// must be 0 or 1, and we can get that answer by shifting to LSB:
		// ctpop (X & 32) --> (X & 32) >> 5
		// TODO: Investigate removing this as its likely unnecessary given the below
		// `isKnownToBeAPowerOfTwo` check.
		if ((~known.mZero).IsPowerOf2)
			return Instruction.CreateLShr(op0, ConstantInt.Get(ty, (uint64)(~known.mZero).ExactLogBase2()));

		// More generally we can also handle non-constant power of 2 patterns such as
		// shl/shr(Pow2, X), (X & -X), etc... by transforming:
		// ctpop(Pow2OrZero) --> icmp ne X, 0
		if (ic.IsKnownToBeAPowerOfTwo(op0, true))
			return Instruction.CreateCast(.ZExt, ic.mBuilder.CreateICmp(.INE, op0, Constant.NullValue(ty)), ty);

		// Add range attribute since known bits can't completely reflect what we know.
		if (bitWidth != 1)
		{
			let oldRange = ii.Range.GetValueOrDefault(ConstantRange.GetFull(bitWidth));

			int lower = known.CountMinPopulation;
			int upper = known.CountMaxPopulation + 1;

			if ((lower == 0) && oldRange.Contains(APInt.Zero(bitWidth)) && ValueTracking.IsKnownNonZero(op0, ic.SimplifyQuery.GetWithInstruction(ii)))
				lower = 1;

			var range = ConstantRange(APInt(bitWidth, (uint64)lower), APInt(bitWidth, (uint64)upper));
			range = range.IntersectWith(oldRange, .Unsigned);

			if (range != oldRange)
			{
				ii.AddRangeRetAttr(range);
				return ii;
			}
		}

		return null;
	}

	/// Convert `tbl`/`tbx` intrinsics to shufflevector if the mask is constant, and
	/// at most two source operands are actually referenced.
	static Instruction SimplifyNeonTbl(CallBase ii, InstCombiner ic, bool isExtension)
	{
		// Bail out if the mask is not a constant.
		let c = ii.GetOperand(ii.mNumArgs - 1) as Constant;
		if (c == null)
			return null;

		let retTy = ii.mType;
		int numIndexes = (int)retTy.NumElements;

		// Only perform this transformation for <8 x i8> and <16 x i8> vector types.
		if (!retTy.ElementType.IsIntegerOf(8) || ((numIndexes != 8) && (numIndexes != 16)))
			return null;

		// For tbx instructions, the first argument is the "fallback" vector, which
		// has the same length as the mask and return type.
		int startIndex = (isExtension ? 1 : 0);
		let sourceTy = ii.GetOperand(startIndex).mType;
		// Note that the element count of each source vector does *not* need to be the
		// same as the element count of the return type and mask! All source vectors
		// must have the same element count as each other, though.
		int numElementsPerSource = (int)sourceTy.NumElements;

		// There are no tbl/tbx intrinsics for which the destination size exceeds the
		// source size. However, our definitions of the intrinsics, at least in
		// IntrinsicsAArch64.td, allow for arbitrary destination vector sizes, so it
		// *could* technically happen.
		if (numIndexes > numElementsPerSource)
			return null;

		// The tbl/tbx intrinsics take several source operands followed by a mask
		// operand.
		int numSourceOperands = (ii.mNumArgs - 1) - (isExtension ? 1 : 0);

		// Map input operands to shuffle indices. This also helpfully deduplicates the
		// input arguments, in case the same value is passed as an argument multiple
		// times.
		let valueToShuffleSlot = scope Dictionary<Value, int>();
		Value[2] shuffleOperands = .(PoisonValue.Get(sourceTy), PoisonValue.Get(sourceTy));

		let indexes = scope int32[numIndexes];
		for (int i = 0; i < numIndexes; i++)
		{
			let cOp = c.GetAggregateElement(i);

			if ((cOp == null) || ((!(cOp is UndefValue)) && (!(cOp is ConstantInt))))
				return null;

			if (cOp is UndefValue)
			{
				indexes[i] = -1;
				continue;
			}

			uint64 index = ((ConstantInt)cOp).ZExtValue;
			// The index of the input argument that this index references (0 = first
			// source argument, etc).
			int sourceOperandIndex = (int)(index / ((uint64)numElementsPerSource));
			// The index of the element at that source operand.
			int sourceOperandElementIndex = (int)(index % ((uint64)numElementsPerSource));

			Value sourceOperand = null;
			if (sourceOperandIndex >= numSourceOperands)
			{
				// This index is out of bounds. Map it to index into either the fallback
				// vector (tbx) or vector of zeroes (tbl).
				sourceOperandIndex = numSourceOperands;
				if (isExtension)
				{
					// For out-of-bounds indices in tbx, choose the `I`th element of the
					// fallback.
					sourceOperand = ii.GetOperand(0);
					sourceOperandElementIndex = i;
				}
				else
				{
					// Otherwise, choose some element from the dummy vector of zeroes (we'll
					// always choose the first).
					sourceOperand = Constant.NullValue(sourceTy);
					sourceOperandElementIndex = 0;
				}
			}
			else
				sourceOperand = ii.GetOperand(sourceOperandIndex + startIndex);

			// The source operand may be the fallback vector, which may not have the
			// same number of elements as the source vector. In that case, we *could*
			// choose to extend its length with another shufflevector, but it's simpler
			// to just bail instead.
			if (((int)sourceOperand.mType.NumElements) != numElementsPerSource)
				return null;

			// We now know the source operand referenced by this index. Make it a
			// shufflevector operand, if it isn't already.
			int numSlots = valueToShuffleSlot.Count;
			// This shuffle references more than two sources, and hence cannot be
			// represented as a shufflevector.
			if (!valueToShuffleSlot.TryGetValue(sourceOperand, var slot))
			{
				if (numSlots == 2)
					return null;
				slot = numSlots;
				valueToShuffleSlot[sourceOperand] = slot;
				shuffleOperands[slot] = sourceOperand;
			}

			indexes[i] = (.)((slot * numElementsPerSource) + sourceOperandElementIndex);
		}

		let shuf = ic.mBuilder.CreateShuffleVector(shuffleOperands[0], shuffleOperands[1], indexes);
		return ic.ReplaceInstUsesWith(ii, shuf);
	}

	// Returns true iff the 2 intrinsics have the same operands, limiting the
	// comparison to the first NumOperands.
	static bool HaveSameOperands(CallBase inst, CallBase e, int numOperands)
	{
		for (int i = 0; i < numOperands; i++)
		{
			if (inst.GetOperand(i) != e.GetOperand(i))
				return false;
		}
		return true;
	}

	// Remove trivially empty start/end intrinsic ranges, i.e. a start
	// immediately followed by an end (ignoring debuginfo or other
	// start/end intrinsics in between). As this handles only the most trivial
	// cases, tracking the nesting level is not needed:
	//
	//   call @llvm.foo.start(i1 0)
	//   call @llvm.foo.start(i1 0) ; This one won't be skipped: it will be removed
	//   call @llvm.foo.end(i1 0)
	//   call @llvm.foo.end(i1 0) ; &I
	static bool RemoveTriviallyEmptyRange(CallBase endI, InstCombiner ic, delegate bool(CallBase) isStart)
	{
		// We start from the end intrinsic and scan backwards, so that InstCombine
		// has already processed (and potentially removed) all the instructions
		// before the end intrinsic.
		for (var bi = endI.mPrev; bi != null; bi = bi.mPrev)
		{
			if (let inst = AsIntrinsicInst(bi))
			{
				if (inst.IsDebugOrPseudoInst || (inst.IntrinsicID == endI.IntrinsicID))
					continue;
				if (isStart(inst))
				{
					if (HaveSameOperands(endI, inst, endI.mNumArgs))
					{
						ic.EraseInstFromFunction(inst);
						ic.EraseInstFromFunction(endI);
						return true;
					}
					// Skip start intrinsics that don't pair with this end intrinsic.
					continue;
				}
			}
			break;
		}

		return false;
	}

	static CallBase CanonicalizeConstantArg0ToArg1(CallBase call)
	{
		var call;
		let arg0 = call.GetOperand(0);
		let arg1 = call.GetOperand(1);
		if ((arg0 is Constant) && (!(arg1 is Constant)))
		{
			call.SetOperand(0, arg1);
			call.SetOperand(1, arg0);
			return call;
		}
		return null;
	}

	/// Creates a result tuple for an overflow intrinsic II with a given
	/// Result and a constant Overflow value.
	static Instruction CreateOverflowTuple(CallBase ii, Value result, Constant overflow)
	{
		let fields = ConstantAggregate.Get(ii.mType, PoisonValue.Get(result.mType), overflow);
		return ValueIndexInst.CreateInsert(fields, result, 0);
	}

	static bool InputDenormalIsIEEE(IRFunction f, IRType ty)
	{
		var ty;
		ty = ty.ScalarType;
		return f.GetDenormalMode(ty.FloatKind).mInput == .IEEE;
	}

	static bool InputDenormalIsDAZ(IRFunction f, IRType ty)
	{
		var ty;
		ty = ty.ScalarType;
		return f.GetDenormalMode(ty.FloatKind).InputsAreZero;
	}

	/// the compare predicate type if the test performed by
	/// llvm.is.fpclass(x, Mask) is equivalent to fcmp o__ x, 0.0 with the
	/// floating-point environment assumed for F for type Ty
	static CmpPredicate? FpclassTestIsFCmp0(FPClassTest mask, IRFunction f, IRType ty)
	{
		let isIEEE = InputDenormalIsIEEE(f, ty), isDAZ = InputDenormalIsDAZ(f, ty);
		if (isIEEE)
		{
			switch (mask)
			{
			case .Zero: return .OEQ;
			case .Positive | .NegZero: return .OGE;
			case .PosSubnormal | .PosNormal | .PosInf: return .OGT;
			case .Negative | .PosZero: return .OLE;
			case .NegSubnormal | .NegNormal | .NegInf: return .OLT;
			case ~.Zero & ~.NaN & .All: return .ONE;
			default:
			}
		}
		if (isDAZ)
		{
			switch (mask)
			{
			case .Zero | .Subnormal: return .OEQ;
			case .Positive | .NegZero | .NegSubnormal: return .OGE;
			case .PosNormal | .PosInf: return .OGT;
			case .Negative | .PosZero | .PosSubnormal: return .OLE;
			case .NegNormal | .NegInf: return .OLT;
			case ~(.Zero | .Subnormal) & ~.NaN & .All: return .ONE;
			default:
			}
		}
		return null;
	}

	static bool? GetKnownSign(Value op, SimplifyQuery sq)
	{
		let known = ValueTracking.ComputeKnownBits(op, sq);
		if (known.IsNonNegative)
			return false;
		if (known.IsNegative)
			return true;

		Value x = null;
		Value y = null;
		if (Match(op, m_NSWSub(m_Value(ref x), m_Value(ref y))))
			return IsImpliedByDomCondition(SameSignPredicate(.ISLT), x, y, sq.mContext, sq.mLayout);

		return null;
	}

	static bool? GetKnownSignOrZero(Value op, SimplifyQuery sq)
	{
		if (let sign = GetKnownSign(op, sq))
			return sign;

		Value x = null;
		Value y = null;
		if (Match(op, m_NSWSub(m_Value(ref x), m_Value(ref y))))
			return IsImpliedByDomCondition(SameSignPredicate(.ISLE), x, y, sq.mContext, sq.mLayout);

		return null;
	}

	/// Return true if two values Op0 and Op1 are known to have the same sign.
	static bool SignBitMustBeTheSame(Value op0, Value op1, SimplifyQuery sq)
	{
		bool? known1 = GetKnownSign(op1, sq);
		if (!known1.HasValue)
			return false;
		bool? known0 = GetKnownSign(op0, sq);
		if (!known0.HasValue)
			return false;
		return known0.Value == known1.Value;
	}

	/// Try to canonicalize min/max(X + C0, C1) as min/max(X, C1 - C0) + C0. This
	/// can trigger other combines.
	static Instruction MoveAddAfterMinMax(CallBase ii, FoldingBuilder builder)
	{
		IntrinsicID minMaxID = ii.IntrinsicID;

		// TODO: Match vectors with undef elements, but undef may not propagate.
		let op0 = ii.GetOperand(0);
		let op1 = ii.GetOperand(1);
		Value x = null;
		APInt c0 = default;
		APInt c1 = default;
		if ((!Match(op0, m_OneUse(m_Add(m_Value(ref x), m_APInt(ref c0))))) || !Match(op1, m_APInt(ref c1)))
			return null;

		// Check for necessary no-wrap and overflow constraints.
		bool isSigned = (minMaxID == .Smax) || (minMaxID == .Smin);
		let add = (Instruction)op0;
		if ((isSigned && !add.HasNoSignedWrap) || (!isSigned && !add.HasNoUnsignedWrap))
			return null;

		// If the constant difference overflows, then instsimplify should reduce the
		// min/max to the add or C1.
		bool overflow = false;
		let cDiff = isSigned ? c1.SSubOv(c0, out overflow) : c1.USubOv(c0, out overflow);

		// min/max (add X, C0), C1 --> add (min/max X, C1 - C0), C0
		// Note: the "mismatched" no-overflow setting does not propagate.
		let newMinMaxC = ConstantInt.Get(ii.mType, cDiff);
		let newMinMax = builder.CreateBinaryIntrinsic(minMaxID, x, newMinMaxC);
		return isSigned ? Instruction.CreateNSWAdd(newMinMax, add.GetOperand(1)) : Instruction.CreateNUWAdd(newMinMax, add.GetOperand(1));
	}

	/// If we have a clamp pattern like max (min X, 42), 41 -- where the output
	/// can only be one of two possible constant values -- turn that into a select
	/// of constants.
	static Instruction FoldClampRangeOfTwo(CallBase ii, FoldingBuilder builder)
	{
		let i0 = ii.GetOperand(0);
		let i1 = ii.GetOperand(1);
		Value x = null;
		APInt c0 = default;
		APInt c1 = default;
		if (!Match(i1, m_APInt(ref c1)) || !i0.HasOneUse)
			return null;

		CmpPredicate pred = .FFalse;
		switch (ii.IntrinsicID)
		{
		case .Smax:
			if (Match(i0, m_SMin(m_Value(ref x), m_APInt(ref c0))) && (c0 == (c1 + APInt(c1.Width, 1))))
				pred = .ISGT;
		case .Smin:
			if (Match(i0, m_SMax(m_Value(ref x), m_APInt(ref c0))) && (c1 == (c0 + APInt(c0.Width, 1))))
				pred = .ISLT;
		case .Umax:
			if (Match(i0, m_UMin(m_Value(ref x), m_APInt(ref c0))) && (c0 == (c1 + APInt(c1.Width, 1))))
				pred = .IUGT;
		case .Umin:
			if (Match(i0, m_UMax(m_Value(ref x), m_APInt(ref c0))) && (c1 == (c0 + APInt(c0.Width, 1))))
				pred = .IULT;
		default:
			Runtime.FatalError("Expected min/max intrinsic");
		}
		if (pred == .FFalse)
			return null;

		// max (min X, 42), 41 --> X > 41 ? 42 : 41
		// min (max X, 42), 43 --> X < 43 ? 42 : 43
		let cmp = builder.CreateICmp(pred, x, i1);
		return Instruction.CreateSelect(cmp, ConstantInt.Get(ii.mType, c0), i1);
	}

	/// If this min/max has a constant operand and an operand that is a matching
	/// min/max with a constant operand, constant-fold the 2 constant operands.
	static Value ReassociateMinMaxWithConstants(CallBase ii, FoldingBuilder builder, SimplifyQuery sq)
	{
		IntrinsicID minMaxID = ii.IntrinsicID;
		let lhs = AsMinMaxIntrinsic(ii.GetOperand(0));
		if (lhs == null)
			return null;

		Constant c0 = null;
		Constant c1 = null;
		if (!Match(lhs.GetOperand(1), m_ImmConstant(ref c0)) || !Match(ii.GetOperand(1), m_ImmConstant(ref c1)))
			return null;

		// max (max X, C0), C1 --> max X, (max C0, C1)
		// min (min X, C0), C1 --> min X, (min C0, C1)
		// umax (smax X, nneg C0), nneg C1 --> smax X, (umax C0, C1)
		// smin (umin X, nneg C0), nneg C1 --> umin X, (smin C0, C1)
		IntrinsicID innerMinMaxID = lhs.IntrinsicID;
		if ((innerMinMaxID != minMaxID) &&
			(!((((minMaxID == .Umax) && (innerMinMaxID == .Smax)) || ((minMaxID == .Smin) && (innerMinMaxID == .Umin))) &&
			IsKnownNonNegative(c0, sq) && IsKnownNonNegative(c1, sq))))
			return null;

		CmpPredicate pred = minMaxID.MinMaxPredicate;
		let condC = builder.CreateICmp(pred, c0, c1);
		let newC = builder.CreateSelect(condC, c0, c1);
		return builder.CreateIntrinsic(innerMinMaxID, scope IRType[](ii.mType), scope Value[](lhs.GetOperand(0), newC));
	}

	/// If this min/max has a matching min/max operand with a constant, try to push
	/// the constant operand into this instruction. This can enable more folds.
	static Instruction ReassociateMinMaxWithConstantInOperand(CallBase ii, FoldingBuilder builder)
	{
		// Match and capture a min/max operand candidate.
		Value x = null;
		Value y = null;
		Constant c = null;
		Instruction inner = null;
		if (!Match(ii, m_c_MaxOrMin(m_OneUse(m_CombineAnd(m_Instruction(ref inner), m_MaxOrMin(m_Value(ref x), m_ImmConstant(ref c)))),
			m_Value(ref y))))
			return null;

		// The inner op must match. Check for constants to avoid infinite loops.
		IntrinsicID minMaxID = ii.IntrinsicID;
		let innerMM = AsIntrinsicInst(inner);
		if ((innerMM == null) || (innerMM.IntrinsicID != minMaxID) || Match(x, m_ImmConstant()) || Match(y, m_ImmConstant()))
			return null;

		// max (max X, C), Y --> max (max X, Y), C
		let minMax = Intrinsic.Get(minMaxID).Declare(ii.Module, params scope IRType[](ii.mType));
		let newInner = builder.CreateBinaryIntrinsic(minMaxID, x, y);
		newInner.TakeName(inner);
		return CallBase.Create(minMax, scope Value[](newInner, c));
	}

	/// Reduce a sequence of min/max intrinsics with a common operand.
	static Instruction FactorizeMinMaxTree(CallBase ii)
	{
		// Match 3 of the same min/max ops. Example: umin(umin(), umin()).
		let lhs = AsIntrinsicInst(ii.GetOperand(0));
		let rhs = AsIntrinsicInst(ii.GetOperand(1));
		IntrinsicID minMaxID = ii.IntrinsicID;
		if ((lhs == null) || (rhs == null) || (lhs.IntrinsicID != minMaxID) || (rhs.IntrinsicID != minMaxID) ||
			(!lhs.HasOneUse && !rhs.HasOneUse))
			return null;

		let a = lhs.GetOperand(0);
		let b = lhs.GetOperand(1);
		let c = rhs.GetOperand(0);
		let d = rhs.GetOperand(1);

		// Look for a common operand.
		Value minMaxOp = null;
		Value thirdOp = null;
		if (lhs.HasOneUse)
		{
			// If the LHS is only used in this chain and the RHS is used outside of it,
			// reuse the RHS min/max because that will eliminate the LHS.
			if ((d == a) || (c == a))
			{
				// min(min(a, b), min(c, a)) --> min(min(c, a), b)
				// min(min(a, b), min(a, d)) --> min(min(a, d), b)
				minMaxOp = rhs;
				thirdOp = b;
			}
			else if ((d == b) || (c == b))
			{
				// min(min(a, b), min(c, b)) --> min(min(c, b), a)
				// min(min(a, b), min(b, d)) --> min(min(b, d), a)
				minMaxOp = rhs;
				thirdOp = a;
			}
		}
		else
		{
			// Reuse the LHS. This will eliminate the RHS.
			if ((d == a) || (d == b))
			{
				// min(min(a, b), min(c, a)) --> min(min(a, b), c)
				// min(min(a, b), min(c, b)) --> min(min(a, b), c)
				minMaxOp = lhs;
				thirdOp = c;
			}
			else if ((c == a) || (c == b))
			{
				// min(min(a, b), min(b, d)) --> min(min(a, b), d)
				// min(min(a, b), min(c, b)) --> min(min(a, b), d)
				minMaxOp = lhs;
				thirdOp = d;
			}
		}

		if ((minMaxOp == null) || (thirdOp == null))
			return null;

		let mod = ii.Module;
		let minMax = Intrinsic.Get(minMaxID).Declare(mod, params scope IRType[](ii.mType));
		return CallBase.Create(minMax, scope Value[](minMaxOp, thirdOp));
	}

	/// Fold the following cases and accepts bswap and bitreverse intrinsics:
	///   bswap(logic_op(bswap(x), y)) --> logic_op(x, bswap(y))
	///   bswap(logic_op(bswap(x), bswap(y))) --> logic_op(x, y) (ignores multiuse)
	static Instruction FoldBitOrderCrossLogicOp(IntrinsicID id, Value v, FoldingBuilder builder)
	{
		Value x = null, y = null;
		// Find bitwise logic op. Check that it is a BinaryOperator explicitly so we
		// don't match ConstantExpr that aren't meaningful for this transform.
		let logic = AsBinaryOperator(v);
		if ((logic == null) || !Match(v, m_OneUse(m_BitwiseLogic(m_Value(ref x), m_Value(ref y)))))
			return null;

		// If both X and Y are bswap/bitreverse, the transform reduces the number
		// of instructions even if there's multiuse.
		// If only one operand is bswap/bitreverse, we need to ensure the operand
		// have only one use.
		Value oldReorderX = null, oldReorderY = null;
		if (Match(x, m_Intrinsic(id, m_Value(ref oldReorderX))) && Match(y, m_Intrinsic(id, m_Value(ref oldReorderY))))
			return Instruction.CreateBinary(logic.mOpcode, oldReorderX, oldReorderY);
		if (Match(x, m_OneUse(m_Intrinsic(id, m_Value(ref oldReorderX)))))
			return Instruction.CreateBinary(logic.mOpcode, oldReorderX, builder.CreateUnaryIntrinsic(id, y));
		if (Match(y, m_OneUse(m_Intrinsic(id, m_Value(ref oldReorderY)))))
			return Instruction.CreateBinary(logic.mOpcode, builder.CreateUnaryIntrinsic(id, x), oldReorderY);
		return null;
	}

	/// Helper to match idempotent binary intrinsics, namely, intrinsics where
	/// `f(f(x, y), y) == f(x, y)` holds.
	static bool IsIdempotentBinaryIntrinsic(IntrinsicID iid)
	{
		switch (iid)
		{
		case .Smax, .Smin, .Umax, .Umin, .Maximum, .Minimum, .Maximumnum, .Minimumnum, .Maxnum, .Minnum:
			return true;
		default:
			return false;
		}
	}

	/// Attempt to simplify value-accumulating recurrences of kind:
	///   %umax.acc = phi i8 [ %umax, %backedge ], [ %a, %entry ]
	///   %umax = call i8 @llvm.umax.i8(i8 %umax.acc, i8 %b)
	/// And let the idempotent binary intrinsic be hoisted, when the operands are
	/// known to be loop-invariant.
	static Value FoldIdempotentBinaryIntrinsicRecurrence(InstCombiner ic, CallBase ii)
	{
		PHINode pn = null;
		Value init = null;
		Value otherOp = null;

		// A binary intrinsic recurrence with loop-invariant operands is equivalent to
		// `call @llvm.binary.intrinsic(Init, OtherOp)`.
		IntrinsicID iid = ii.IntrinsicID;
		if (!IsIdempotentBinaryIntrinsic(iid) || !MatchSimpleBinaryIntrinsicRecurrence(ii, ref pn, ref init, ref otherOp) ||
			!ic.DominatorTree.Dominates(otherOp, pn))
			return null;

		let invariantBinaryInst = ic.mBuilder.CreateBinaryIntrinsic(iid, init, otherOp);
		if (IsFPMathOperator(invariantBinaryInst))
			((Instruction)invariantBinaryInst).CopyFastMathFlags(ii);
		return invariantBinaryInst;
	}

	static Value SimplifyReductionOperand(Value arg, bool canReorderLanes)
	{
		if (!canReorderLanes)
			return null;

		Value v = null;
		if (Match(arg, m_VecReverse(m_Value(ref v))))
			return v;

		Span<int32> mask = default;
		if (!arg.mType.IsFixedVector || (!Match(arg, m_Shuffle(m_Value(ref v), m_Undef(), m_Mask(ref mask)))) ||
			(!((ShuffleVectorInst)arg).IsSingleSource))
			return null;

		int sz = mask.Length;
		let usedIndices = scope BitVector(sz);
		for (let idx in mask)
		{
			if ((idx == ShuffleVectorInst.cPoison) || usedIndices[idx])
				return null;
			usedIndices.Add(idx);
		}

		// Can remove shuffle iff just shuffled elements, no repeats, undefs, or
		// other changes.
		return usedIndices.IsFull ? v : null;
	}

	/// Fold an unsigned minimum of trailing or leading zero bits counts:
	///   umin(cttz(CtOp1, ZeroUndef), ConstOp) --> cttz(CtOp1 | (1 << ConstOp))
	///   umin(ctlz(CtOp1, ZeroUndef), ConstOp) --> ctlz(CtOp1 | (SignedMin
	///                                              >> ConstOp))
	///   umin(cttz(CtOp1), cttz(CtOp2))        --> cttz(CtOp1 | CtOp2)
	///   umin(ctlz(CtOp1), ctlz(CtOp2))        --> ctlz(CtOp1 | CtOp2)
	static Value FoldMinimumOverTrailingOrLeadingZeroCount(IntrinsicID id, Value i0, Value i1, DataLayout dl, FoldingBuilder builder)
	{
		Value ctOp1 = null, ctOp2 = null, zeroUndef1 = null, zeroUndef2 = null;
		if (!Match(i0, m_OneUse(m_Intrinsic(id, m_Value(ref ctOp1), m_Value(ref zeroUndef1)))))
			return null;

		if (Match(i1, m_OneUse(m_Intrinsic(id, m_Value(ref ctOp2), m_Value(ref zeroUndef2)))))
		{
			let bits = builder.CreateOr(ctOp1, ctOp2);
			return builder.CreateBinaryIntrinsic(id, bits, builder.CreateOr(zeroUndef1, zeroUndef2));
		}

		let ty = i1.mType;
		int bitWidth = ty.ScalarSizeInBits;
		if (!Match(i1, m_CheckedInt(scope [&] (c) => c.ULt((uint64)bitWidth))))
		{
			// We have a constant >= BitWidth (which can be handled by CVP)
			// or a non-splat vector with elements < and >= BitWidth
			return null;
		}

		let newConst = ConstantFolding.ConstantFoldBinaryOpOperands((id == .Cttz) ? .Shl : .LShr,
			(id == .Cttz) ? ConstantInt.Get(ty, 1) : ConstantInt.Get(ty, APInt.SignedMin(bitWidth)), (Constant)i1, dl);
		return builder.CreateBinaryIntrinsic(id, builder.CreateOr(ctOp1, newConst), ConstantInt.True(zeroUndef1.mType));
	}

	/// Return whether "X LOp (Y ROp Z)" is always equal to
	/// "(X LOp Y) ROp (X LOp Z)".
	static bool LeftDistributesOverRight(Opcode lOp, bool hasNUW, bool hasNSW, IntrinsicID rOp)
	{
		switch (rOp)
		{
		case .Umax, .Umin:
			if (hasNUW && (lOp == .Add))
				return true;
			if (hasNUW && (lOp == .Shl))
				return true;
			return false;
		case .Smax, .Smin:
			return hasNSW && (lOp == .Add);
		default:
			return false;
		}
	}

	// Attempts to factorise a common term
	// in an instruction that has the form "(A op' B) op (C op' D)
	// where op is an intrinsic and op' is a binop
	static Value FoldIntrinsicUsingDistributiveLaws(CallBase ii, FoldingBuilder builder)
	{
		let lhs = ii.GetOperand(0);
		let rhs = ii.GetOperand(1);
		IntrinsicID topLevelOpcode = ii.IntrinsicID;

		let op0 = AsOverflowingBinaryOperator(lhs);
		let op1 = AsOverflowingBinaryOperator(rhs);

		if ((op0 == null) || (op1 == null))
			return null;

		if (op0.AnyOpcode != op1.AnyOpcode)
			return null;

		if (!op0.HasOneUse || !op1.HasOneUse)
			return null;

		Opcode innerOpcode = (Opcode)op0.AnyOpcode;
		bool hasNUW = op0.HasNoUnsignedWrap && op1.HasNoUnsignedWrap;
		bool hasNSW = op0.HasNoSignedWrap && op1.HasNoSignedWrap;

		if (!LeftDistributesOverRight(innerOpcode, hasNUW, hasNSW, topLevelOpcode))
			return null;

		let a = op0.GetOperand(0);
		let b = op0.GetOperand(1);
		var c = op1.GetOperand(0);
		var d = op1.GetOperand(1);

		// Attempts to swap variables such that A equals C or B equals D,
		// if the inner operation is commutative.
		if (op0.OperatorOpcode.Value.IsCommutative && (a != c) && (b != d))
		{
			if ((a == d) || (b == c))
				Swap!(c, d);
			else
				return null;
		}

		Instruction newBinop = null;
		if (a == c)
		{
			let newIntrinsic = builder.CreateBinaryIntrinsic(topLevelOpcode, b, d);
			newBinop = (Instruction)builder.CreateBinOp(innerOpcode, a, newIntrinsic);
		}
		else if (b == d)
		{
			let newIntrinsic = builder.CreateBinaryIntrinsic(topLevelOpcode, a, c);
			newBinop = (Instruction)builder.CreateBinOp(innerOpcode, newIntrinsic, b);
		}
		else
			return null;

		newBinop.SetHasNoUnsignedWrap(hasNUW);
		newBinop.SetHasNoSignedWrap(hasNSW);

		return newBinop;
	}

	static Instruction FoldNeonShift(CallBase ii, InstCombiner ic)
	{
		let arg0 = ii.GetOperand(0);
		let shiftConst = ii.GetOperand(1) as Constant;
		if (shiftConst == null)
			return null;

		int elemBits = arg0.mType.ScalarSizeInBits;
		bool allPositive = true;
		bool allNegative = true;

		bool Check(Constant c)
		{
			if (let ci = c as ConstantInt)
			{
				let v = ci.mValue;
				if (!v.IsNegative)
				{
					allNegative = false;
					return allPositive && v.ULt((uint64)elemBits);
				}
				allPositive = false;
				return allNegative && v.SGt(-elemBits);
			}
			return false;
		}

		if (let vTy = arg0.mType.AsFixedVector)
		{
			for (int i = 0, int end = (int)vTy.NumElements; i < end; i++)
			{
				if (!Check(shiftConst.GetAggregateElement(i)))
					return null;
			}
		}
		else if (!Check(shiftConst))
			return null;

		let b = ic.mBuilder;
		if (allPositive)
			return ic.ReplaceInstUsesWith(ii, b.CreateShl(arg0, shiftConst));

		let negAmt = b.CreateNeg(shiftConst);
		IntrinsicID iid = ii.IntrinsicID;
		bool isSigned = (iid == .ArmNeonVshifts) || (iid == .Aarch64NeonSshl);
		let result = isSigned ? b.CreateAShr(arg0, negAmt) : b.CreateLShr(arg0, negAmt);
		return ic.ReplaceInstUsesWith(ii, result);
	}

	static AttributeSet WithoutKey(AttributeSet set, StringView key, Context context)
	{
		if (set == null)
			return null;
		let builder = scope AttrBuilder();
		builder.AddAll(set);
		builder.Remove(key);
		return builder.IsEmpty ? null : builder.Build(context);
	}

	static Value OptimizeModularFormat(CallBase ci, FoldingBuilder b)
	{
		if (!ci.HasFnAttr("modular-format"))
			return null;

		let args = scope List<StringView>();
		for (let part in ci.GetFnAttr("modular-format").mString.Split(','))
			args.Add(part);
		// TODO: Make use of the first two arguments
		int firstArgIdx = int.Parse(args[2]).GetValueOrDefault() - 1;
		let fnName = args[3];
		let implName = args[4];
		let allAspects = ((Span<StringView>)args).Slice(5);

		if (allAspects.IsEmpty)
			return null;

		let neededAspects = scope List<StringView>();
		for (let aspect in allAspects)
		{
			if (aspect == "float")
			{
				for (int i = firstArgIdx; i < ci.mNumArgs; i++)
				{
					if (ci.GetOperand(i).mType.IsFloatingPoint)
					{
						neededAspects.Add("float");
						break;
					}
				}
			}
			else
			{
				// Unknown aspects are always considered to be needed.
				neededAspects.Add(aspect);
			}
		}

		if (neededAspects.Count == allAspects.Length)
			return null;

		let m = ci.Module;
		let callee = ci.CalledFunction;
		var modularFn = m.GetNamed(fnName) as IRFunction;
		if (modularFn == null)
		{
			modularFn = m.AddFunction(fnName, callee.mValueType);
			modularFn.mAttributes.CopyFrom(callee.mAttributes);
			modularFn.mAttributes.mFn = WithoutKey(callee.mAttributes.mFn, "modular-format", ci.Context);
		}
		let new_ = (CallBase)ci.Clone();
		new_.SetCallee(modularFn);
		new_.mAttributes.mFn = WithoutKey(new_.mAttributes.mFn, "modular-format", ci.Context);
		b.Insert(new_);

		neededAspects.Sort();
		for (let request in neededAspects)
		{
			let name = ci.Context.GetMDString(scope $"{implName}_{request}");
			b.CreateIntrinsic(.RelocNone, default, scope Value[](ci.Context.GetMetadataValue(name)));
		}

		return new_;
	}

	enum ClassifyResult
	{
		None,
		Alloca,
		StackRestore,
		CallWithSideEffects
	}

	const int cMaxAlignmentExponent = 32;
	/// Number of instructions between two guards that are looked at to merge them.
	const int cGuardWideningWindow = 3;

	static bool IsKnownLess(ElementCount a, ElementCount b) => (!a.mScalable || b.mScalable) && (a.mCount < b.mCount);

	static OperandBundle BundleOfOperand(CallBase call, int operand)
	{
		for (let bundle in call.mBundles)
		{
			if ((operand >= bundle.mBegin) && (operand < bundle.mBegin + bundle.mCount))
				return bundle;
		}
		Runtime.FatalError("operand is not in a bundle");
	}

	static CallBase FindInitTrampolineFromAlloca(Value trampMem)
	{
		// Strip off at most one level of pointer casts, looking for an alloca.  This
		// is good enough in practice and simpler than handling any number of casts.
		let underlying = trampMem.StripPointerCasts();
		if ((underlying != trampMem) && (!underlying.HasOneUse || (underlying.UserBack != trampMem)))
			return null;
		if (!(underlying is AllocaInst))
			return null;

		CallBase initTrampoline = null;
		for (let u in trampMem.Users)
		{
			let ii = AsIntrinsicInst(u);
			if (ii == null)
				return null;
			if (ii.IntrinsicID == .InitTrampoline)
			{
				if (initTrampoline != null)
				{
					// More than one init_trampoline writes to this value.  Give up.
					return null;
				}
				initTrampoline = ii;
				continue;
			}
			if (ii.IntrinsicID == .AdjustTrampoline)
			{
				// Allow any number of calls to adjust.trampoline.
				continue;
			}
			return null;
		}

		// No call to init.trampoline found.
		if (initTrampoline == null)
			return null;

		// Check that the alloca is being used in the expected way.
		if (initTrampoline.GetOperand(0) != trampMem)
			return null;

		return initTrampoline;
	}

	static CallBase FindInitTrampolineFromBB(CallBase adjustTramp, Value trampMem)
	{
		// Visit all the previous instructions in the basic block, and try to find a
		// init.trampoline which has a direct path to the adjust.trampoline.
		for (Instruction inst2 = adjustTramp; inst2.mPrev != null; inst2 = inst2.mPrev)
		{
			if (let ii = AsIntrinsicInst(inst2.mPrev))
			{
				if ((ii.IntrinsicID == .InitTrampoline) && (ii.GetOperand(0) == trampMem))
					return ii;
			}
			if (inst2.mPrev.MayWriteMemory)
				return null;
		}
		return null;
	}

	// Given a call to llvm.adjust.trampoline, find and return the corresponding
	// call to llvm.init.trampoline if the call to the trampoline can be optimized
	// to a direct call to a function.  Otherwise return NULL.
	static CallBase FindInitTrampoline(Value callee)
	{
		var callee;
		callee = callee.StripPointerCasts();
		let adjustTramp = AsIntrinsicInst(callee);
		if ((adjustTramp == null) || (adjustTramp.IntrinsicID != .AdjustTrampoline))
			return null;

		let trampMem = adjustTramp.GetOperand(0);

		if (let it = FindInitTrampolineFromAlloca(trampMem))
			return it;
		if (let it = FindInitTrampolineFromBB(adjustTramp, trampMem))
			return it;
		return null;
	}

	public Instruction SimplifyAnyMemTransfer(CallBase mi)
	{
		let dstAlign = Local.GetKnownAlignment(mi.GetOperand(0), mLayout, mi, mAssumptions, mTree);
		var copyDstAlign = mi.DestAlign;
		if ((copyDstAlign == 0) || (copyDstAlign < dstAlign))
		{
			mi.SetParamAlign(0, dstAlign);
			return mi;
		}

		let srcAlign = Local.GetKnownAlignment(mi.GetOperand(1), mLayout, mi, mAssumptions, mTree);
		var copySrcAlign = mi.SourceAlign;
		if ((copySrcAlign == 0) || (copySrcAlign < srcAlign))
		{
			mi.SetParamAlign(1, srcAlign);
			return mi;
		}

		// If we have a store to a location which is known constant, we can conclude
		// that the store must be storing the constant value (else the memory
		// wouldn't be constant), and this must be a noop.
		if (!mAA.GetModRefInfoMask(.GetBeforeOrAfter(mi.GetOperand(0).StripPointerCasts())).IsMod)
		{
			// Set the size of the copy to 0, it will be deleted on the next iteration.
			mi.SetOperand(2, Constant.NullValue(mi.GetOperand(2).mType));
			return mi;
		}

		// If the source is provably undef, the memcpy/memmove doesn't do anything
		// (unless the transfer is volatile).
		if (HasUndefSource(mi) && !mi.IsVolatileMemIntrinsic)
		{
			// Set the size of the copy to 0, it will be deleted on the next iteration.
			mi.SetOperand(2, Constant.NullValue(mi.GetOperand(2).mType));
			return mi;
		}

		// If MemCpyInst length is 1/2/4/8 bytes then replace memcpy with
		// load/store.
		let memOpLength = mi.GetOperand(2) as ConstantInt;
		if (memOpLength == null)
			return null;

		// Source and destination pointer types are always "i8*" for intrinsic.  See
		// if the size is something we can handle with a single primitive load/store.
		// A single load+store correctly handles overlapping memory in the memmove
		// case.
		uint64 size = memOpLength.mValue.LimitedValue();

		if ((size > 8) || ((size & (size - 1)) != 0))
			return null;

		// If not 1/2/4/8 bytes, exit.
		// If it is an atomic and alignment is less than the size then we will
		// introduce the unaligned memory access which will be later transformed
		// into libcall in CodeGen. This is not evident performance gain so disable
		// it now.
		if (IsAtomicMemIntrinsic(mi))
		{
			if ((copyDstAlign < size) || (copySrcAlign < size))
				return null;
		}

		// Use an integer load+store unless we can find something better.
		let intType = mi.Context.GetInt((int)(size << 3));

		// If the memcpy has metadata describing the members, see if we can get the
		// TBAA, scope and noalias tags describing our copy.
		let aaCopyMD = AAMDNodes(mi).AdjustForAccess(0, size);

		let src = mi.GetOperand(1);
		let dest = mi.GetOperand(0);
		let l = mBuilder.CreateLoad(intType, src);
		// Alignment from the mem intrinsic will be better, so use it.
		l.mAlign = copySrcAlign;
		aaCopyMD.ApplyTo(l);
		let loopMemParallelMD = mi.GetMetadata((int)MDKind.MemParallelLoopAccess);
		if (loopMemParallelMD != null)
			l.SetMetadata((int)MDKind.MemParallelLoopAccess, loopMemParallelMD);
		let accessGroupMD = mi.GetMetadata((int)MDKind.AccessGroup);
		if (accessGroupMD != null)
			l.SetMetadata((int)MDKind.AccessGroup, accessGroupMD);

		let s = mBuilder.CreateStore(l, dest);
		// Alignment from the mem intrinsic will be better, so use it.
		s.mAlign = copyDstAlign;
		aaCopyMD.ApplyTo(s);
		if (loopMemParallelMD != null)
			s.SetMetadata((int)MDKind.MemParallelLoopAccess, loopMemParallelMD);
		if (accessGroupMD != null)
			s.SetMetadata((int)MDKind.AccessGroup, accessGroupMD);
		s.CopyMetadata(mi, .DIAssignID);

		if (let mt = AsMemTransferInst(mi))
		{
			// non-atomics can be volatile
			l.SetVolatile(mt.IsVolatileMemIntrinsic);
			s.SetVolatile(mt.IsVolatileMemIntrinsic);
		}
		if (IsAtomicMemIntrinsic(mi))
		{
			// atomics have to be unordered
			l.mOrdering = .Unordered;
			s.mOrdering = .Unordered;
		}

		// Set the size of the copy to 0, it will be deleted on the next iteration.
		mi.SetOperand(2, Constant.NullValue(mi.GetOperand(2).mType));
		return mi;
	}

	public Instruction SimplifyAnyMemSet(CallBase mi)
	{
		let knownAlignment = Local.GetKnownAlignment(mi.GetOperand(0).StripPointerCasts(), mLayout, mi, mAssumptions, mTree);
		var memSetAlign = mi.DestAlign;
		if ((memSetAlign == 0) || (memSetAlign < knownAlignment))
		{
			mi.SetParamAlign(0, knownAlignment);
			return mi;
		}

		// If we have a store to a location which is known constant, we can conclude
		// that the store must be storing the constant value (else the memory
		// wouldn't be constant), and this must be a noop.
		if (!mAA.GetModRefInfoMask(.GetBeforeOrAfter(mi.GetOperand(0).StripPointerCasts())).IsMod)
		{
			// Set the size of the copy to 0, it will be deleted on the next iteration.
			mi.SetOperand(2, Constant.NullValue(mi.GetOperand(2).mType));
			return mi;
		}

		// Remove memset with an undef value.
		// FIXME: This is technically incorrect because it might overwrite a poison
		// value. Change to PoisonValue once #52930 is resolved.
		if (mi.GetOperand(1) is UndefValue)
		{
			// Set the size of the copy to 0, it will be deleted on the next iteration.
			mi.SetOperand(2, Constant.NullValue(mi.GetOperand(2).mType));
			return mi;
		}

		// Extract the length and alignment and fill if they are constant.
		let lenC = mi.GetOperand(2) as ConstantInt;
		let fillC = mi.GetOperand(1) as ConstantInt;
		if ((lenC == null) || (fillC == null) || !fillC.mType.IsIntegerOf(8))
			return null;
		uint64 len = lenC.mValue.LimitedValue();
		let alignment = Math.Max(mi.DestAlign, 1);

		// If it is an atomic and alignment is less than the size then we will
		// introduce the unaligned memory access which will be later transformed
		// into libcall in CodeGen. This is not evident performance gain so disable
		// it now.
		if (IsAtomicMemIntrinsic(mi) && (alignment < len))
			return null;

		// memset(s,c,n) -> store s, c (for n=1,2,4,8)
		if ((len <= 8) && MathExtras.IsPowerOf2((uint64)(int)len))
		{
			let dest = mi.GetOperand(0).StripPointerCasts();

			// Extract the fill value and store.
			let fillVal = ConstantInt.Get(mi.Context, APInt.Splat((int)(len * 8), fillC.mValue));
			let s = mBuilder.CreateStore(fillVal, dest, mi.IsVolatileMemIntrinsic);
			s.CopyMetadata(mi, .DIAssignID);
			for (let dbgAssign in DebugInfo.GetAssignMarkers(s, .. scope .()))
			{
				if (dbgAssign.GetLocationValues(.. scope .()).Contains(fillC))
					dbgAssign.ReplaceLocationValue(fillC, fillVal);
			}

			s.mAlign = alignment;
			if (IsAtomicMemIntrinsic(mi))
				s.mOrdering = .Unordered;

			// Set the size of the copy to 0, it will be deleted on the next iteration.
			mi.SetOperand(2, Constant.NullValue(mi.GetOperand(2).mType));
			return mi;
		}

		return null;
	}

	// TODO, Obvious Missing Transforms:
	// * Narrow width by halfs excluding zero/undef lanes
	public Value SimplifyMaskedLoad(CallBase ii)
	{
		let loadPtr = ii.GetOperand(0);
		let alignment = Math.Max(ii.GetParamAlign(0), 1);

		// If the mask is all ones or undefs, this is a plain vector load of the 1st
		// argument.
		if (MaskIsAllOneOrUndef(ii.GetOperand(1)))
		{
			let l = mBuilder.CreateAlignedLoad(ii.mType, loadPtr, alignment, "unmaskedload");
			l.CopyMetadata(ii);
			return l;
		}

		// If we can unconditionally load from this address, replace with a
		// load/select idiom. TODO: use DT for context sensitive query
		if (Loads.IsDereferenceableAndAligned(loadPtr, ii.mType, 1, ii.DataLayout, ii, mAssumptions))
		{
			let li = mBuilder.CreateAlignedLoad(ii.mType, loadPtr, alignment, "unmaskedload");
			li.CopyMetadata(ii);
			return mBuilder.CreateSelect(ii.GetOperand(1), li, ii.GetOperand(2));
		}

		return null;
	}

	// TODO, Obvious Missing Transforms:
	// * Single constant active lane -> store
	// * Narrow width by halfs excluding zero/undef lanes
	public Instruction SimplifyMaskedStore(CallBase ii)
	{
		let storePtr = ii.GetOperand(1);
		let alignment = Math.Max(ii.GetParamAlign(1), 1);
		let constMask = ii.GetOperand(2) as Constant;
		if (constMask == null)
			return null;

		// If the mask is all zeros, this instruction does nothing.
		if (MaskIsAllZeroOrUndef(constMask))
			return EraseInstFromFunction(ii);

		// If the mask is all ones, this is a plain vector store of the 1st argument.
		if (MaskIsAllOneOrUndef(constMask))
		{
			let s = MemoryInst.CreateStore(ii.GetOperand(0), storePtr, false, alignment);
			s.CopyMetadata(ii);
			return s;
		}

		if (constMask.mType.IsScalableVector)
			return null;

		// Use masked off lanes to simplify operands via SimplifyDemandedVectorElts
		let demandedElts = PossiblyDemandedEltsInMask(constMask);
		var poisonElts = APInt(demandedElts.Width, 0);
		if (let v = SimplifyDemandedVectorElts(ii.GetOperand(0), demandedElts, ref poisonElts))
			return ReplaceOperand(ii, 0, v);

		return null;
	}

	// TODO, Obvious Missing Transforms:
	// * Single constant active lane load -> load
	// * Dereferenceable address & few lanes -> scalarize speculative load/selects
	// * Adjacent vector addresses -> masked.load
	// * Narrow width by halfs excluding zero/undef lanes
	// * Vector incrementing address -> vector masked load
	public Instruction SimplifyMaskedGather(CallBase ii)
	{
		let constMask = ii.GetOperand(1) as Constant;
		if (constMask == null)
			return null;

		// Vector splat address w/known mask -> scalar load
		// Fold the gather to load the source vector first lane
		// because it is reloading the same value each time
		if (constMask.IsAllOnesValue)
		{
			if (let splatPtr = GetSplatValue(ii.GetOperand(0)))
			{
				let vecTy = ii.mType;
				let alignment = Math.Max(ii.GetParamAlign(0), 1);
				let l = mBuilder.CreateAlignedLoad(vecTy.ElementType, splatPtr, alignment, "load.scalar");
				let shuf = mBuilder.CreateVectorSplat(vecTy.ElementCount, l, "broadcast");
				return ReplaceInstUsesWith(ii, (Instruction)shuf);
			}
		}

		return null;
	}

	// TODO, Obvious Missing Transforms:
	// * Single constant active lane -> store
	// * Adjacent vector addresses -> masked.store
	// * Narrow store width by halfs excluding zero/undef lanes
	// * Vector incrementing address -> vector masked store
	public Instruction SimplifyMaskedScatter(CallBase ii)
	{
		let constMask = ii.GetOperand(2) as Constant;
		if (constMask == null)
			return null;

		// If the mask is all zeros, a scatter does nothing.
		if (MaskIsAllZeroOrUndef(constMask))
			return EraseInstFromFunction(ii);

		// Vector splat address -> scalar store
		if (let splatPtr = GetSplatValue(ii.GetOperand(1)))
		{
			// scatter(splat(value), splat(ptr), non-zero-mask) -> store value, ptr
			if (let splatValue = GetSplatValue(ii.GetOperand(0)))
			{
				if (MaskContainsAllOneOrUndef(constMask))
				{
					let alignment = Math.Max(ii.GetParamAlign(1), 1);
					let s = MemoryInst.CreateStore(splatValue, splatPtr, false, alignment);
					s.CopyMetadata(ii);
					return s;
				}
			}
			// scatter(vector, splat(ptr), splat(true)) -> store extract(vector,
			// lastlane), ptr
			if (constMask.IsAllOnesValue)
			{
				let alignment = Math.Max(ii.GetParamAlign(1), 1);
				let wideLoadTy = ii.GetOperand(1).mType;
				let vf = wideLoadTy.ElementCount;
				let runTimeVF = mBuilder.CreateElementCount(mBuilder.mContext.Int32Type, vf);
				let lastLane = mBuilder.CreateSub(runTimeVF, mBuilder.GetInt32(1));
				let extract = mBuilder.CreateExtractElement(ii.GetOperand(0), lastLane);
				let s = MemoryInst.CreateStore(extract, splatPtr, false, alignment);
				s.CopyMetadata(ii);
				return s;
			}
		}
		if (constMask.mType.IsScalableVector)
			return null;

		// Use masked off lanes to simplify operands via SimplifyDemandedVectorElts
		let demandedElts = PossiblyDemandedEltsInMask(constMask);
		var poisonElts = APInt(demandedElts.Width, 0);
		if (let v = SimplifyDemandedVectorElts(ii.GetOperand(0), demandedElts, ref poisonElts))
			return ReplaceOperand(ii, 0, v);
		if (let v = SimplifyDemandedVectorElts(ii.GetOperand(1), demandedElts, ref poisonElts))
			return ReplaceOperand(ii, 1, v);

		return null;
	}

	public Instruction VisitVAEndInst(CallBase inst)
	{
		RemoveTriviallyEmptyRange(inst, this, scope [&] (ii) =>
			{
				// Bail out on the case where the source va_list of a va_copy is destroyed
				// immediately by a follow-up va_end.
				return (ii.IntrinsicID == .VaStart) || ((ii.IntrinsicID == .VaCopy) && (inst.GetOperand(0) != ii.GetOperand(1)));
			});
		return null;
	}

	public Instruction FoldIntrinsicWithOverflowCommon(CallBase ii)
	{
		let wo = (CallBase)ii;
		Value operationResult = null;
		Constant overflowResult = null;
		if (OptimizeOverflowCheck(wo.IntrinsicBinaryOp, wo.IsSignedIntrinsic, wo.GetOperand(0), wo.GetOperand(1), wo, ref operationResult,
			ref overflowResult))
			return CreateOverflowTuple(wo, operationResult, overflowResult);

		// See whether we can optimize the overflow check with assumption information.
		for (var u in wo.Users)
		{
			if (!Match(u, m_ExtractValue(m_Value())))
				continue;

			for (let assumeVH in mAssumptions.AssumptionsFor(u))
			{
				let inst = assumeVH.mAssume;
				if (inst == null)
					continue;
				if (!Match(inst.GetOperand(0), m_Not(m_Specific(u))))
					continue;
				if (!IsValidAssumeForContext(inst, ii, null, true))
					continue;
				let result = mBuilder.CreateBinOp(wo.IntrinsicBinaryOp, wo.GetOperand(0), wo.GetOperand(1));
				result.TakeName(wo);
				if (let inst2 = result as Instruction)
				{
					if (wo.IsSignedIntrinsic)
						inst2.SetHasNoSignedWrap();
					else
						inst2.SetHasNoUnsignedWrap();
				}
				return CreateOverflowTuple(wo, result, ConstantInt.False(u.mType));
			}
		}

		return null;
	}

	public Instruction FoldIntrinsicIsFPClass(CallBase ii)
	{
		var ii;
		let src0 = ii.GetOperand(0);
		let src1 = ii.GetOperand(1);
		let cMask = (ConstantInt)src1;
		FPClassTest mask = (FPClassTest)cMask.ZExtValue;
		bool isUnordered = (mask & FPClassTest.NaN) == .NaN;
		bool isOrdered = (mask & FPClassTest.NaN) == .None;
		FPClassTest orderedMask = mask & (~FPClassTest.NaN);
		FPClassTest orderedInvertedMask = (~orderedMask) & (FPClassTest.All & (~FPClassTest.NaN));

		bool isStrict = ii.Func.HasFnAttribute(.StrictFP);

		Value fNegSrc = null;
		if (Match(src0, m_FNeg(m_Value(ref fNegSrc))))
		{
			// is.fpclass (fneg x), mask -> is.fpclass x, (fneg mask)
			ii.SetOperand(1, ConstantInt.Get(src1.mType, (uint64)FPClasses.Fneg(mask)));
			return ReplaceOperand(ii, 0, fNegSrc);
		}

		Value fAbsSrc = null;
		if (Match(src0, m_FAbs(m_Value(ref fAbsSrc))))
		{
			ii.SetOperand(1, ConstantInt.Get(src1.mType, (uint64)FPClasses.InverseFabs(mask)));
			return ReplaceOperand(ii, 0, fAbsSrc);
		}

		if (((orderedMask == .Inf) || (orderedInvertedMask == .Inf)) && (isOrdered || isUnordered) && !isStrict)
		{
			// is.fpclass(x, fcInf) -> fcmp oeq fabs(x), +inf
			// is.fpclass(x, ~fcInf) -> fcmp one fabs(x), +inf
			// is.fpclass(x, fcInf|fcNan) -> fcmp ueq fabs(x), +inf
			// is.fpclass(x, ~(fcInf|fcNan)) -> fcmp une fabs(x), +inf
			let inf = ConstantFP.Infinity(src0.mType);
			CmpPredicate pred = isUnordered ? CmpPredicate.UEQ : CmpPredicate.OEQ;
			if (orderedInvertedMask == .Inf)
				pred = isUnordered ? CmpPredicate.UNE : CmpPredicate.ONE;

			let fabs = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, src0);
			let cmpInf = mBuilder.CreateFCmp(pred, fabs, inf);
			cmpInf.TakeName(ii);
			return ReplaceInstUsesWith(ii, cmpInf);
		}

		if (((orderedMask == .PosInf) || (orderedMask == .NegInf)) && (isOrdered || isUnordered) && !isStrict)
		{
			// is.fpclass(x, fcPosInf) -> fcmp oeq x, +inf
			// is.fpclass(x, fcNegInf) -> fcmp oeq x, -inf
			// is.fpclass(x, fcPosInf|fcNan) -> fcmp ueq x, +inf
			// is.fpclass(x, fcNegInf|fcNan) -> fcmp ueq x, -inf
			let inf = ConstantFP.Infinity(src0.mType, orderedMask == .NegInf);
			let eqInf = isUnordered ? mBuilder.CreateFCmpUEQ(src0, inf) : mBuilder.CreateFCmpOEQ(src0, inf);

			eqInf.TakeName(ii);
			return ReplaceInstUsesWith(ii, eqInf);
		}

		if (((orderedInvertedMask == .PosInf) || (orderedInvertedMask == .NegInf)) && (isOrdered || isUnordered) && !isStrict)
		{
			// is.fpclass(x, ~fcPosInf) -> fcmp one x, +inf
			// is.fpclass(x, ~fcNegInf) -> fcmp one x, -inf
			// is.fpclass(x, ~fcPosInf|fcNan) -> fcmp une x, +inf
			// is.fpclass(x, ~fcNegInf|fcNan) -> fcmp une x, -inf
			let inf = ConstantFP.Infinity(src0.mType, orderedInvertedMask == .NegInf);
			let neInf = isUnordered ? mBuilder.CreateFCmpUNE(src0, inf) : mBuilder.CreateFCmpONE(src0, inf);
			neInf.TakeName(ii);
			return ReplaceInstUsesWith(ii, neInf);
		}

		if ((mask == .NaN) && !isStrict)
		{
			// Equivalent of isnan. Replace with standard fcmp if we don't care about FP
			// exceptions.
			let isNan = mBuilder.CreateFCmpUNO(src0, ConstantFP.Zero(src0.mType));
			isNan.TakeName(ii);
			return ReplaceInstUsesWith(ii, isNan);
		}

		if ((mask == ((~FPClassTest.NaN) & FPClassTest.All)) && !isStrict)
		{
			// Equivalent of !isnan. Replace with standard fcmp.
			let fCmp = mBuilder.CreateFCmpORD(src0, ConstantFP.Zero(src0.mType));
			fCmp.TakeName(ii);
			return ReplaceInstUsesWith(ii, fCmp);
		}


		// Try to replace with an fcmp with 0
		//
		// is.fpclass(x, fcZero) -> fcmp oeq x, 0.0
		// is.fpclass(x, fcZero | fcNan) -> fcmp ueq x, 0.0
		// is.fpclass(x, ~fcZero & ~fcNan) -> fcmp one x, 0.0
		// is.fpclass(x, ~fcZero) -> fcmp une x, 0.0
		//
		// is.fpclass(x, fcPosSubnormal | fcPosNormal | fcPosInf) -> fcmp ogt x, 0.0
		// is.fpclass(x, fcPositive | fcNegZero) -> fcmp oge x, 0.0
		//
		// is.fpclass(x, fcNegSubnormal | fcNegNormal | fcNegInf) -> fcmp olt x, 0.0
		// is.fpclass(x, fcNegative | fcPosZero) -> fcmp ole x, 0.0
		//
		let predType = FpclassTestIsFCmp0(orderedMask, ii.Func, src0.mType);
		if (!isStrict && (isOrdered || isUnordered) && predType.HasValue)
		{
			let zero = ConstantFP.Zero(src0.mType);
			// Equivalent of == 0.
			let fCmp = mBuilder.CreateFCmp(isUnordered ? predType.Value.Unordered : predType.Value, src0, zero);

			fCmp.TakeName(ii);
			return ReplaceInstUsesWith(ii, fCmp);
		}

		let known = ComputeKnownFPClass(src0, mask, ii);

		// Clear test bits we know must be false from the source value.
		// fp_class (nnan x), qnan|snan|other -> fp_class (nnan x), other
		// fp_class (ninf x), ninf|pinf|other -> fp_class (ninf x), other
		if ((mask & known.mKnownFPClasses) != mask)
		{
			ii.SetOperand(1, ConstantInt.Get(src1.mType, (uint64)(mask & known.mKnownFPClasses)));
			return ii;
		}

		// If none of the tests which can return false are possible, fold to true.
		// fp_class (nnan x), ~(qnan|snan) -> true
		// fp_class (ninf x), ~(ninf|pinf) -> true
		if (mask == known.mKnownFPClasses)
			return ReplaceInstUsesWith(ii, ConstantInt.Get(ii.mType, true ? 1 : 0));

		return null;
	}

	/// Match a sadd_sat or ssub_sat which is using min/max to clamp the value.
	public Instruction MatchSAddSubSat(CallBase minMax1)
	{
		let ty = minMax1.mType;

		// We are looking for a tree of:
		// max(INT_MIN, min(INT_MAX, add(sext(A), sext(B))))
		// Where the min and max could be reversed
		Instruction minMax2 = null;
		Instruction addSub = null;
		APInt minValue = default;
		APInt maxValue = default;
		if (Match(minMax1, m_SMin(m_Instruction(ref minMax2), m_APInt(ref maxValue))))
		{
			if (!Match(minMax2, m_SMax(m_BinOp(ref addSub), m_APInt(ref minValue))))
				return null;
		}
		else if (Match(minMax1, m_SMax(m_Instruction(ref minMax2), m_APInt(ref minValue))))
		{
			if (!Match(minMax2, m_SMin(m_BinOp(ref addSub), m_APInt(ref maxValue))))
				return null;
		}
		else
			return null;

		// Check that the constants clamp a saturate, and that the new type would be
		// sensible to convert to.
		if ((!(maxValue + APInt(maxValue.Width, 1)).IsPowerOf2) || ((-minValue) != (maxValue + APInt(maxValue.Width, 1))))
			return null;
		// In what bitwidth can this be treated as saturating arithmetics?
		int newBitWidth = (maxValue + APInt(maxValue.Width, 1)).LogBase2 + 1;
		// FIXME: This isn't quite right for vectors, but using the scalar type is a
		// good first approximation for what should be done there.
		if (!ShouldChangeType(ty.ScalarType.BitWidth, newBitWidth))
			return null;

		// Also make sure that the inner min/max and the add/sub have one use.
		if (!minMax2.HasOneUse || !addSub.HasOneUse)
			return null;

		// Create the new type (which can be a vector type)
		let newTy = ty.WithNewBitWidth(newBitWidth);

		IntrinsicID intrinsicID = 0;
		if (addSub.mOpcode == .Add)
			intrinsicID = IntrinsicID.SaddSat;
		else if (addSub.mOpcode == .Sub)
			intrinsicID = IntrinsicID.SsubSat;
		else
			return null;

		// The two operands of the add/sub must be nsw-truncatable to the NewTy. This
		// is usually achieved via a sext from a smaller type.
		if ((ComputeMaxSignificantBits(addSub.GetOperand(0), addSub) > newBitWidth) ||
			(ComputeMaxSignificantBits(addSub.GetOperand(1), addSub) > newBitWidth))
			return null;

		// Finally create and return the sat intrinsic, truncated to the new type
		let at = mBuilder.CreateTrunc(addSub.GetOperand(0), newTy);
		let bt = mBuilder.CreateTrunc(addSub.GetOperand(1), newTy);
		let sat = mBuilder.CreateIntrinsic(intrinsicID, scope IRType[](newTy), scope Value[](at, bt));
		return Instruction.CreateCast(.SExt, sat, ty);
	}

	/// If all arguments of the intrinsic are unary shuffles with the same mask,
	/// try to shuffle after the intrinsic.
	public Instruction FoldShuffledIntrinsicOperands(CallBase ii)
	{
		if (!IsTriviallyVectorizable(ii.IntrinsicID) || !ii.CalledFunction.IsSpeculatable)
			return null;

		Value x = null;
		Constant c = null;
		Span<int32> mask = default;
		Value nonConstArg = null;
		for (int i = 0; (i < ii.mNumArgs) && (nonConstArg == null); i++)
		{
			if (!(ii.GetOperand(i) is Constant) && !IsVectorIntrinsicWithScalarOpAtArg(ii.IntrinsicID, i))
				nonConstArg = ii.GetOperand(i);
		}
		if ((nonConstArg == null) || (!Match(nonConstArg, m_Shuffle(m_Value(ref x), m_Poison(), m_Mask(ref mask)))))
			return null;

		// At least 1 operand must be a shuffle with 1 use because we are creating 2
		// instructions.
		if (NoneOf(ii.Args, scope (value) => Match(value, m_OneUse(m_Shuffle(m_Value(), m_Value())))))
			return null;

		// See if all arguments are shuffled with the same mask.
		let newArgs = scope List<Value>();
		let srcTy = x.mType;
		for (int i < ii.mNumArgs)
		{
			let arg = ii.GetOperand(i);
			if (IsVectorIntrinsicWithScalarOpAtArg(ii.IntrinsicID, i))
				newArgs.Add(arg);
			else if (Match(arg, m_Shuffle(m_Value(ref x), m_Poison(), m_SpecificMask(mask))) && (x.mType == srcTy))
				newArgs.Add(x);
			else if (Match(arg, m_ImmConstant(ref c)))
			{
				// If it's a constant, try find the constant that would be shuffled to C.
				if (let shuffledC = UnshuffleConstant(mask, c, srcTy))
					newArgs.Add(shuffledC);
				else
					return null;
			}
			else
				return null;
		}

		// intrinsic (shuf X, M), (shuf Y, M), ... --> shuf (intrinsic X, Y, ...), M
		let fpi = IsFPMathOperator(ii) ? ii : null;
		// Result type might be a different vector width.
		// TODO: Check that the result type isn't widened?
		let resTy = IRType.Vector(ii.mType.ScalarType, srcTy);
		let newIntrinsic = mBuilder.CreateIntrinsic(resTy, ii.IntrinsicID, newArgs, fpi);
		return ShuffleVectorInst.Create(newIntrinsic, mask);
	}

	/// If all arguments of the intrinsic are reverses, try to pull the reverse
	/// after the intrinsic.
	public Value FoldReversedIntrinsicOperands(CallBase ii)
	{
		if (!IsTriviallyVectorizable(ii.IntrinsicID))
			return null;

		// At least 1 operand must be a reverse with 1 use because we are creating 2
		// instructions.
		if (NoneOf(ii.Args, scope (v) => Match(v, m_OneUse(m_VecReverse(m_Value())))))
			return null;

		Value x = null;
		Constant c = null;
		let newArgs = scope List<Value>();
		for (int i < ii.mNumArgs)
		{
			let arg = ii.GetOperand(i);
			if (IsVectorIntrinsicWithScalarOpAtArg(ii.IntrinsicID, i))
				newArgs.Add(arg);
			else if (Match(arg, m_VecReverse(m_Value(ref x))))
				newArgs.Add(x);
			else if (IsSplatValue(arg))
				newArgs.Add(arg);
			else if (Match(arg, m_ImmConstant(ref c)))
				newArgs.Add(mBuilder.CreateVectorReverse(c));
			else
				return null;
		}

		// intrinsic (reverse X), (reverse Y), ... --> reverse (intrinsic X, Y, ...)
		let fpi = IsFPMathOperator(ii) ? ii : null;
		let newIntrinsic = mBuilder.CreateIntrinsic(ii.mType, ii.IntrinsicID, newArgs, fpi);
		return mBuilder.CreateVectorReverse(newIntrinsic);
	}

	/// CallInst simplification. This mostly only handles folding of intrinsic
	/// instructions. For normal calls, it allows visitCallBase to do the heavy
	/// lifting.
	public Instruction VisitCallInst(CallBase ci)
	{
		var ci;
		// Don't try to simplify calls without uses. It will not do anything useful,
		// but will result in the following folds being skipped.
		if (ci.HasUses)
		{
			let args = scope List<Value>()..AddRange(ci.Args);
			if (let v = InstructionSimplify.SimplifyCall(ci, ci.Callee, args, mSQ.GetWithInstruction(ci)))
				return ReplaceInstUsesWith(ci, v);
		}

		if (let freedOp = MemoryBuiltins.GetFreedOperand(ci, mLibrary))
			return VisitFree(ci, freedOp);

		// If the caller function (i.e. us, the function that contains this CallInst)
		// is nounwind, mark the call as nounwind, even if the callee isn't.
		if (ci.Func.HasFnAttribute(.NoUnwind) && !ci.DoesNotThrow)
		{
			ci.AddFnAttr(.NoUnwind);
			return ci;
		}

		let ii = AsIntrinsicInst(ci);
		if (ii == null)
			return VisitCallBase(ci);

		// Intrinsics cannot occur in an invoke or a callbr, so handle them here
		// instead of in visitCallBase.
		if (let mi = AsAnyMemIntrinsic(ii))
		{
			if (let length = mi.GetOperand(2) as ConstantInt)
			{
				let numBytes = length.mValue;
				// memmove/cpy/set of zero bytes is a noop.
				if (numBytes.IsZero)
					return EraseInstFromFunction(ci);

				// For atomic unordered mem intrinsics if len is not a positive or
				// not a multiple of element size then behavior is undefined.
				if (IsAtomicMemIntrinsic(mi) && (numBytes.IsNegative || ((numBytes.ZExtValue % ((ConstantInt)mi.GetOperand(3)).ZExtValue) != 0)))
				{
					CreateNonTerminatorUnreachable(mi);
					return EraseInstFromFunction(mi);
				}
			}

			// No other transformations apply to volatile transfers.
			if (mi.IsVolatileMemIntrinsic)
				return null;

			if (let mti = AsAnyMemTransferInst(mi))
			{
				// memmove(x,x,size) -> noop.
				if (mti.GetOperand(1).StripPointerCasts() == mti.GetOperand(0).StripPointerCasts())
					return EraseInstFromFunction(ci);
			}

			bool IsPointerUndefined(Value ptr)
			{
				return (ptr is ConstantPointerNull) && !IRFunction.IsNullPointerDefined(mi.Func, ptr.mType.AddressSpace);
			}
			bool srcIsUndefined = false;
			// If we can determine a pointer alignment that is bigger than currently
			// set, update the alignment.
			if (let mti = AsAnyMemTransferInst(mi))
			{
				if (let inst = SimplifyAnyMemTransfer(mti))
					return inst;
				srcIsUndefined = IsPointerUndefined(mti.GetOperand(1));
			}
			else if (let msi = AsAnyMemSetInst(mi))
			{
				if (let inst = SimplifyAnyMemSet(msi))
					return inst;
			}

			// If src/dest is null, this memory intrinsic must be a noop.
			if (srcIsUndefined || IsPointerUndefined(mi.GetOperand(0)))
			{
				mBuilder.CreateAssumption(mBuilder.CreateIsNull(mi.GetOperand(2)));
				return EraseInstFromFunction(ci);
			}

			// If we have a memmove and the source operation is a constant global,
			// then the source and dest pointers can't alias, so we can change this
			// into a call to memcpy.
			if (let mmi = AsAnyMemMoveInst(mi))
			{
				if (let gvSrc = mmi.GetOperand(1).StripPointerCasts() as GlobalVariable)
				{
					if (gvSrc.mIsConstant)
					{
						let m = ci.Module;
						IntrinsicID memCpyID = (IsAtomicMemIntrinsic(mmi) ? IntrinsicID.MemcpyElementUnorderedAtomic : IntrinsicID.Memcpy);
						ci.SetCallee(Intrinsic.Get(memCpyID).Declare(m, ci.GetOperand(0).mType, ci.GetOperand(1).mType, ci.GetOperand(2).mType));
						return ii;
					}
				}
			}
		}

		// For fixed width vector result intrinsics, use the generic demanded vector
		// support.
		if (let iifvTy = ii.mType.AsFixedVector)
		{
			int vWidth = (int)iifvTy.NumElements;
			var poisonElts = APInt(vWidth, 0);
			let allOnesEltMask = APInt.AllOnes(vWidth);
			if (let v = SimplifyDemandedVectorElts(ii, allOnesEltMask, ref poisonElts))
			{
				if (v != ii)
					return ReplaceInstUsesWith(ii, v);
				return ii;
			}
		}

		if (ii.IsCommutative)
		{
			if (let pair = MatchSymmetricPair(ii.GetOperand(0), ii.GetOperand(1)))
			{
				ReplaceOperand(ii, 0, pair.0);
				ReplaceOperand(ii, 1, pair.1);
				return ii;
			}

			if (let newCall = CanonicalizeConstantArg0ToArg1(ci))
				return newCall;
		}

		// Unused constrained FP intrinsic calls may have declared side effect, which
		// prevents it from being removed. In some cases however the side effect is
		// actually absent. To detect this case, call SimplifyConstrainedFPCall. If it
		// returns a replacement, the call may be removed.
		if (!ci.HasUses && IsConstrainedFPIntrinsic(ci))
		{
			if (InstructionSimplify.SimplifyConstrainedFPCall(ci, mSQ.GetWithInstruction(ci)) != null)
				return EraseInstFromFunction(ci);
		}

		IntrinsicID iid = ii.IntrinsicID;
		switch (iid)
		{
		case .Objectsize:
			let insertedInstructions = scope List<Instruction>();
			if (let v = MemoryBuiltins.LowerObjectSizeCall(ii, mLayout, mLibrary, mAA, false, insertedInstructions))
			{
				for (let inserted in insertedInstructions)
					mWorklist.Add(inserted);
				return ReplaceInstUsesWith(ci, v);
			}
			return null;
		case .Abs:
			let iiOperand = ii.GetOperand(0);
			bool intMinIsPoison = ((Constant)ii.GetOperand(1)).IsOneValue;

			// abs(-x) -> abs(x)
			Value x = null;
			if (Match(iiOperand, m_Neg(m_Value(ref x))))
			{
				if (((Instruction)iiOperand).HasNoSignedWrap || intMinIsPoison)
					ReplaceOperand(ii, 1, mBuilder.mContext.GetBool(true));
				return ReplaceOperand(ii, 0, x);
			}
			if (Match(iiOperand, m_c_Select(m_Neg(m_Value(ref x)), m_Deferred(ref x))))
				return ReplaceOperand(ii, 0, x);

			Value y = null;
			// abs(a * abs(b)) -> abs(a * b)
			if (Match(iiOperand, m_OneUse(m_c_Mul(m_Value(ref x), m_Intrinsic(.Abs, m_Value(ref y))))))
			{
				bool nsw = ((Instruction)iiOperand).HasNoSignedWrap && intMinIsPoison;
				let xy = nsw ? mBuilder.CreateNSWMul(x, y) : mBuilder.CreateMul(x, y);
				return ReplaceOperand(ii, 0, xy);
			}

			if (let known = GetKnownSignOrZero(iiOperand, mSQ.GetWithInstruction(ii)))
			{
				// abs(x) -> x if x >= 0 (include abs(x-y) --> x - y where x >= y)
				// abs(x) -> x if x > 0 (include abs(x-y) --> x - y where x > y)
				if (!known)
					return ReplaceInstUsesWith(ii, iiOperand);

				// abs(x) -> -x if x < 0
				// abs(x) -> -x if x < = 0 (include abs(x-y) --> y - x where x <= y)
				if (intMinIsPoison)
					return Instruction.CreateNSWNeg(iiOperand);
				return Instruction.CreateNeg(iiOperand);
			}

			// abs (sext X) --> zext (abs X*)
			// Clear the IsIntMin (nsw) bit on the abs to allow narrowing.
			if (Match(iiOperand, m_OneUse(m_SExt(m_Value(ref x)))))
			{
				let narrowAbs = mBuilder.CreateBinaryIntrinsic(IntrinsicID.Abs, x, mBuilder.mContext.GetBool(false));
				return Instruction.CreateCast(.ZExt, narrowAbs, ii.mType);
			}

			// Match a complicated way to check if a number is odd/even:
			// abs (srem X, 2) --> and X, 1
			APInt c = default;
			if (Match(iiOperand, m_SRem(m_Value(ref x), m_APInt(ref c))) && c.IsValue(2))
				return Instruction.CreateAnd(x, ConstantInt.Get(ii.mType, 1));
		case .Umin:
			let i0 = ii.GetOperand(0);
			let i1 = ii.GetOperand(1);
			// umin(x, 1) == zext(x != 0)
			if (Match(i1, m_One()))
			{
				let zero = Constant.NullValue(i0.mType);
				let cmp = mBuilder.CreateICmpNE(i0, zero);
				return Instruction.CreateCast(.ZExt, cmp, ii.mType);
			}
			// umin(cttz(x), imm) --> cttz(x | (1 << const))
			if (let foldedCttz = FoldMinimumOverTrailingOrLeadingZeroCount(.Cttz, i0, i1, mLayout, mBuilder))
				return ReplaceInstUsesWith(ii, foldedCttz);
			// umin(ctlz(x), imm) --> ctlz(x | (SignedMin >> const))
			if (let foldedCtlz = FoldMinimumOverTrailingOrLeadingZeroCount(.Ctlz, i0, i1, mLayout, mBuilder))
				return ReplaceInstUsesWith(ii, foldedCtlz);
			fallthrough;
		case .Umax:
			let i0 = ii.GetOperand(0);
			let i1 = ii.GetOperand(1);
			Value x = null;
			Value y = null;
			if (Match(i0, m_ZExt(m_Value(ref x))) && Match(i1, m_ZExt(m_Value(ref y))) && (i0.HasOneUse || i1.HasOneUse) && (x.mType == y.mType))
			{
				let narrowMaxMin = mBuilder.CreateBinaryIntrinsic(iid, x, y);
				return Instruction.CreateCast(.ZExt, narrowMaxMin, ii.mType);
			}
			Constant c = null;
			if (Match(i0, m_ZExt(m_Value(ref x))) && Match(i1, m_Constant(ref c)) && i0.HasOneUse)
			{
				if (let narrowC = ConstantFolding.GetLosslessUnsignedTrunc(c, x.mType, mLayout))
				{
					let narrowMaxMin = mBuilder.CreateBinaryIntrinsic(iid, x, narrowC);
					return Instruction.CreateCast(.ZExt, narrowMaxMin, ii.mType);
				}
			}
			// If C is not 0:
			//   umax(nuw_shl(x, C), x + 1) -> x == 0 ? 1 : nuw_shl(x, C)
			// If C is not 0 or 1:
			//   umax(nuw_mul(x, C), x + 1) -> x == 0 ? 1 : nuw_mul(x, C)
			Instruction FoldMaxMulShift(Value a, Value b)
			{
				APInt c = default;
				Value x = null;
				if ((!Match(a, m_NUWShl(m_Value(ref x), m_APInt(ref c)))) && (!(Match(a, m_NUWMul(m_Value(ref x), m_APInt(ref c))) && !c.IsOne)))
					return null;
				if (c.IsZero)
					return null;
				if (!Match(b, m_OneUse(m_Add(m_Specific(x), m_One()))))
					return null;

				let cmp = mBuilder.CreateICmpEQ(x, ConstantInt.Get(x.mType, 0));
				let newSelect = mBuilder.CreateSelect(cmp, ConstantInt.Get(x.mType, 1), a);
				return ReplaceInstUsesWith(ii, newSelect);
			}

			if (iid == .Umax)
			{
				if (let inst = FoldMaxMulShift(i0, i1))
					return inst;
				if (let inst = FoldMaxMulShift(i1, i0))
					return inst;
			}

			// If both operands of unsigned min/max are sign-extended, it is still ok
			// to narrow the operation.
			fallthrough;
		case .Smax, .Smin:
			var i0 = ii.GetOperand(0);
			var i1 = ii.GetOperand(1);
			Value x = null;
			Value y = null;
			if (Match(i0, m_SExt(m_Value(ref x))) && Match(i1, m_SExt(m_Value(ref y))) && (i0.HasOneUse || i1.HasOneUse) && (x.mType == y.mType))
			{
				let narrowMaxMin = mBuilder.CreateBinaryIntrinsic(iid, x, y);
				return Instruction.CreateCast(.SExt, narrowMaxMin, ii.mType);
			}

			Constant c = null;
			if (Match(i0, m_SExt(m_Value(ref x))) && Match(i1, m_Constant(ref c)) && i0.HasOneUse)
			{
				if (let narrowC = ConstantFolding.GetLosslessSignedTrunc(c, x.mType, mLayout))
				{
					let narrowMaxMin = mBuilder.CreateBinaryIntrinsic(iid, x, narrowC);
					return Instruction.CreateCast(.SExt, narrowMaxMin, ii.mType);
				}
			}

			// smax(smin(X, MinC), MaxC) -> smin(smax(X, MaxC), MinC) if MinC s>= MaxC
			// umax(umin(X, MinC), MaxC) -> umin(umax(X, MaxC), MinC) if MinC u>= MaxC
			APInt minC = default;
			APInt maxC = default;
			Instruction CreateCanonicalClampForm(bool isSigned)
			{
				IntrinsicID maxIID = isSigned ? IntrinsicID.Smax : IntrinsicID.Umax;
				IntrinsicID minIID = isSigned ? IntrinsicID.Smin : IntrinsicID.Umin;
				let newMax = mBuilder.CreateBinaryIntrinsic(maxIID, x, ConstantInt.Get(x.mType, maxC));
				return ReplaceInstUsesWith(ii, mBuilder.CreateBinaryIntrinsic(minIID, newMax, ConstantInt.Get(x.mType, minC)));
			}
			if ((iid == .Smax) && Match(i0, m_OneUse(m_Intrinsic(.Smin, m_Value(ref x), m_APInt(ref minC)))) && Match(i1, m_APInt(ref maxC)) &&
				minC.SGt(maxC))
				return CreateCanonicalClampForm(true);
			if ((iid == .Umax) && Match(i0, m_OneUse(m_Intrinsic(.Umin, m_Value(ref x), m_APInt(ref minC)))) && Match(i1, m_APInt(ref maxC)) &&
				minC.UGt(maxC))
				return CreateCanonicalClampForm(false);

			// umin(i1 X, i1 Y) -> and i1 X, Y
			// smax(i1 X, i1 Y) -> and i1 X, Y
			if (((iid == .Umin) || (iid == .Smax)) && ii.mType.IsIntOrIntVectorOf(1))
				return Instruction.CreateAnd(i0, i1);

			// umax(i1 X, i1 Y) -> or i1 X, Y
			// smin(i1 X, i1 Y) -> or i1 X, Y
			if (((iid == .Umax) || (iid == .Smin)) && ii.mType.IsIntOrIntVectorOf(1))
				return Instruction.CreateOr(i0, i1);

			// smin(smax(X, -1), 1) -> scmp(X, 0)
			// smax(smin(X, 1), -1) -> scmp(X, 0)
			// At this point, smax(smin(X, 1), -1) is changed to smin(smax(X, -1)
			// And i1's have been changed to and/ors
			// So we only need to check for smin
			if (iid == .Smin)
			{
				if (Match(i0, m_OneUse(m_SMax(m_Value(ref x), m_AllOnes()))) && Match(i1, m_One()))
				{
					let zero = ConstantInt.Get(x.mType, 0);
					return ReplaceInstUsesWith(ci, mBuilder.CreateIntrinsic(ii.mType, IntrinsicID.Scmp, scope Value[](x, zero)));
				}
			}

			if ((iid == .Smax) || (iid == .Smin))
			{
				// smax (neg nsw X), (neg nsw Y) --> neg nsw (smin X, Y)
				// smin (neg nsw X), (neg nsw Y) --> neg nsw (smax X, Y)
				// TODO: Canonicalize neg after min/max if I1 is constant.
				if (Match(i0, m_NSWNeg(m_Value(ref x))) && Match(i1, m_NSWNeg(m_Value(ref y))) && (i0.HasOneUse || i1.HasOneUse))
				{
					IntrinsicID invID = iid.InverseMinMax;
					let invMaxMin = mBuilder.CreateBinaryIntrinsic(invID, x, y);
					return Instruction.CreateNSWNeg(invMaxMin);
				}
			}

			// (umax X, (xor X, Pow2))
			//      -> (or X, Pow2)
			// (umin X, (xor X, Pow2))
			//      -> (and X, ~Pow2)
			// (smax X, (xor X, Pos_Pow2))
			//      -> (or X, Pos_Pow2)
			// (smin X, (xor X, Pos_Pow2))
			//      -> (and X, ~Pos_Pow2)
			// (smax X, (xor X, Neg_Pow2))
			//      -> (and X, ~Neg_Pow2)
			// (smin X, (xor X, Neg_Pow2))
			//      -> (or X, Neg_Pow2)
			if ((Match(i0, m_c_Xor(m_Specific(i1), m_Value(ref x))) || Match(i1, m_c_Xor(m_Specific(i0), m_Value(ref x)))) &&
				IsKnownToBeAPowerOfTwo(x, true))
			{
				bool useOr = (iid == .Smax) || (iid == .Umax);
				bool useAndN = (iid == .Smin) || (iid == .Umin);

				if ((iid == .Smax) || (iid == .Smin))
				{
					bool? knownSign = GetKnownSign(x, mSQ.GetWithInstruction(ii));
					if (knownSign == null)
					{
						useOr = false;
						useAndN = false;
					}
					else if (knownSign.Value)
					{
						useOr ^= true;
						useAndN ^= true;
						let ty = i0.mType;
						// Negative power of 2 must be IntMin. It's possible to be able to
						// prove negative / power of 2 without actually having known bits, so
						// just get the value by hand.
						x = Constant.IntegerValue(ty, APInt.SignedMin(ty.ScalarSizeInBits));
					}
				}
				if (useOr)
					return Instruction.CreateOr(i0, x);
				else if (useAndN)
					return Instruction.CreateAnd(i0, mBuilder.CreateNot(x));
			}

			// If we can eliminate ~A and Y is free to invert:
			// max ~A, Y --> ~(min A, ~Y)
			//
			// Examples:
			// max ~A, ~Y --> ~(min A, Y)
			// max ~A, C --> ~(min A, ~C)
			// max ~A, (max ~Y, ~Z) --> ~min( A, (min Y, Z))
			Instruction MoveNotAfterMinMax(Value x, Value y)
			{
				Value a = null;
				if (Match(x, m_OneUse(m_Not(m_Value(ref a)))) && !IsFreeToInvert(a, a.HasOneUse))
				{
					if (let notY = GetFreelyInverted(y, y.HasOneUse, mBuilder))
					{
						IntrinsicID invID = iid.InverseMinMax;
						let invMaxMin = mBuilder.CreateBinaryIntrinsic(invID, a, notY);
						return Instruction.CreateNot(invMaxMin);
					}
				}
				return null;
			}

			if (let inst = MoveNotAfterMinMax(i0, i1))
				return inst;
			if (let inst = MoveNotAfterMinMax(i1, i0))
				return inst;

			if (let inst = MoveAddAfterMinMax(ii, mBuilder))
				return inst;

			// minmax (X & NegPow2C, Y & NegPow2C) --> minmax(X, Y) & NegPow2C
			APInt rhsc = default;
			if (Match(i0, m_OneUse(m_And(m_Value(ref x), m_NegatedPower2(ref rhsc)))) &&
				Match(i1, m_OneUse(m_And(m_Value(ref y), m_SpecificInt(rhsc)))))
				return Instruction.CreateAnd(mBuilder.CreateBinaryIntrinsic(iid, x, y), ConstantInt.Get(ii.mType, rhsc));

			// smax(X, -X) --> abs(X)
			// smin(X, -X) --> -abs(X)
			// umax(X, -X) --> -abs(X)
			// umin(X, -X) --> abs(X)
			if (ValueTracking.IsKnownNegation(i0, i1))
			{
				// We can choose either operand as the input to abs(), but if we can
				// eliminate the only use of a value, that's better for subsequent
				// transforms/analysis.
				if (i0.HasOneUse && !i1.HasOneUse)
					Swap!(i0, i1);

				// This is some variant of abs(). See if we can propagate 'nsw' to the abs
				// operation and potentially its negation.
				bool intMinIsPoison = ValueTracking.IsKnownNegation(i0, i1, true);
				var abs = mBuilder.CreateBinaryIntrinsic(IntrinsicID.Abs, i0, ConstantInt.Bool(ii.Context, intMinIsPoison));

				// We don't have a "nabs" intrinsic, so negate if needed based on the
				// max/min operation.
				if ((iid == .Smin) || (iid == .Umax))
					abs = mBuilder.CreateNeg(abs, "nabs", intMinIsPoison);
				return ReplaceInstUsesWith(ci, abs);
			}

			if (let sel = FoldClampRangeOfTwo(ii, mBuilder))
				return sel;

			if (let sAdd = MatchSAddSubSat(ii))
				return sAdd;

			if (let newMinMax = ReassociateMinMaxWithConstants(ii, mBuilder, mSQ))
				return ReplaceInstUsesWith(ii, newMinMax);

			if (let r = ReassociateMinMaxWithConstantInOperand(ii, mBuilder))
				return r;

			if (let newMinMax = FactorizeMinMaxTree(ii))
				return newMinMax;

			// Try to fold minmax with constant RHS based on range information
			if (Match(i1, m_APIntAllowPoison(ref rhsc)))
			{
				CmpPredicate pred = iid.MinMaxPredicate.NonStrict;
				bool isSigned = iid.IsSignedMinMax;
				let lhsCR = ComputeConstantRangeIncludingKnownBits(i0, isSigned, mSQ.GetWithInstruction(ii));
				if (!lhsCR.IsFullSet)
				{
					if (lhsCR.Icmp(pred, ConstantRange(rhsc)))
						return ReplaceInstUsesWith(ii, i0);
					if (lhsCR.Icmp(pred.Swapped, ConstantRange(rhsc)))
						return ReplaceInstUsesWith(ii, ConstantInt.Get(ii.mType, rhsc));
				}
			}

			if (let v = FoldIntrinsicUsingDistributiveLaws(ii, mBuilder))
				return ReplaceInstUsesWith(ii, v);
		case .Scmp:
			let i0 = ii.GetOperand(0);
			let i1 = ii.GetOperand(1);
			Value lhs = null;
			Value rhs = null;
			if (Match(i0, m_NSWSub(m_Value(ref lhs), m_Value(ref rhs))) && Match(i1, m_Zero()))
				return ReplaceInstUsesWith(ci, mBuilder.CreateIntrinsic(ii.mType, IntrinsicID.Scmp, scope Value[](lhs, rhs)));
		case .Bitreverse:
			let iiOperand = ii.GetOperand(0);
			// bitrev (zext i1 X to ?) --> X ? SignBitC : 0
			Value x = null;
			if (Match(iiOperand, m_ZExt(m_Value(ref x))) && x.mType.IsIntOrIntVectorOf(1))
			{
				let ty = ii.mType;
				let signBit = APInt.SignedMin(ty.ScalarSizeInBits);
				return Instruction.CreateSelect(x, ConstantInt.Get(ty, signBit), Constant.NullValue(ty));
			}

			if (let crossLogicOpFold = FoldBitOrderCrossLogicOp(.Bitreverse, iiOperand, mBuilder))
				return crossLogicOpFold;
		case .Bswap:
			let iiOperand = ii.GetOperand(0);

			// Try to canonicalize bswap-of-logical-shift-by-8-bit-multiple as
			// inverse-shift-of-bswap:
			// bswap (shl X, Y) --> lshr (bswap X), Y
			// bswap (lshr X, Y) --> shl (bswap X), Y
			Value x = null;
			Value y = null;
			if (Match(iiOperand, m_OneUse(m_LogicalShift(m_Value(ref x), m_Value(ref y)))))
			{
				int bitWidth = iiOperand.mType.ScalarSizeInBits;
				if (MaskedValueIsZero(y, APInt.LowBitsSet(bitWidth, 3)))
				{
					let newSwap = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Bswap, x);
					Opcode inverseShift = (((Instruction)iiOperand).mOpcode == .Shl) ? Opcode.LShr : Opcode.Shl;
					return Instruction.CreateBinary(inverseShift, newSwap, y);
				}
			}

			let known = ComputeKnownBits(iiOperand, ii);
			uint64 lz = (uint64)(known.CountMinLeadingZeros & ~7);
			uint64 tz = (uint64)(known.CountMinTrailingZeros & ~7);
			int bw = known.BitWidth;

			// bswap(x) -> shift(x) if x has exactly one "active byte"
			if (((((uint64)bw) - lz) - tz) == 8)
			{
				if (lz > tz)
				{
					// -> shl(x) if the "active byte" is in the low part of x
					return Instruction.CreateNUWShl(iiOperand, ConstantInt.Get(iiOperand.mType, lz - tz));
				}
				// -> lshr(x) if the "active byte" is in the high part of x
				return Instruction.CreateExactLShr(iiOperand, ConstantInt.Get(iiOperand.mType, tz - lz));
			}

			// bswap(trunc(bswap(x))) -> trunc(lshr(x, c))
			if (Match(iiOperand, m_Trunc(m_BSwap(m_Value(ref x)))))
			{
				int c = x.mType.ScalarSizeInBits - bw;
				let cv = ConstantInt.Get(x.mType, (uint64)c);
				let v = mBuilder.CreateLShr(x, cv);
				return Instruction.CreateCast(.Trunc, v, iiOperand.mType);
			}

			if (let crossLogicOpFold = FoldBitOrderCrossLogicOp(.Bswap, iiOperand, mBuilder))
				return crossLogicOpFold;

			// Try to fold into bitreverse if bswap is the root of the expression tree.
			if (let bitOp = MatchBSwapOrBitReverse(ii, false, true))
				return bitOp;
		case .MaskedLoad:
			if (let simplifiedMaskedOp = SimplifyMaskedLoad(ii))
				return ReplaceInstUsesWith(ci, simplifiedMaskedOp);
		case .MaskedStore:
			return SimplifyMaskedStore(ii);
		case .MaskedGather:
			return SimplifyMaskedGather(ii);
		case .MaskedScatter:
			return SimplifyMaskedScatter(ii);
		case .LaunderInvariantGroup, .StripInvariantGroup:
			if (let skippedBarrier = SimplifyInvariantGroupIntrinsic(ii, this))
				return ReplaceInstUsesWith(ii, skippedBarrier);
		case .Powi:
			if (let power = ii.GetOperand(1) as ConstantInt)
			{
				// 0 and 1 are handled in instsimplify
				// powi(x, -1) -> 1/x
				if (power.mValue.IsAllOnes)
					return Instruction.CreateFDivFMF(ConstantFP.Get(ci.mType, 1.0), ii.GetOperand(0), ii);
				// powi(x, 2) -> x*x
				if (power.EqualsInt(2))
					return Instruction.CreateFMulFMF(ii.GetOperand(0), ii.GetOperand(0), ii);

				if (!power.mValue[0])
				{
					Value x = null;
					// If power is even:
					// powi(-x, p) -> powi(x, p)
					// powi(fabs(x), p) -> powi(x, p)
					// powi(copysign(x, y), p) -> powi(x, p)
					if (Match(ii.GetOperand(0), m_FNeg(m_Value(ref x))) || Match(ii.GetOperand(0), m_FAbs(m_Value(ref x))) ||
						Match(ii.GetOperand(0), m_Intrinsic(.Copysign, m_Value(ref x), m_Value())))
						return ReplaceOperand(ii, 0, x);
				}
			}
		case .Cttz, .Ctlz:
			if (let inst = FoldCttzCtlz(ii, this))
				return inst;
		case .Ctpop:
			if (let inst = FoldCtpop(ii, this))
				return inst;
		case .Fshl, .Fshr:
			let op0 = ii.GetOperand(0);
			let op1 = ii.GetOperand(1);
			let ty = ii.mType;
			int bitWidth = ty.ScalarSizeInBits;
			Constant shAmtC = null;
			if (Match(ii.GetOperand(2), m_ImmConstant(ref shAmtC)))
			{
				// Canonicalize a shift amount constant operand to modulo the bit-width.
				let widthC = ConstantInt.Get(ty, (uint64)bitWidth);
				let moduloC = ConstantFolding.ConstantFoldBinaryOpOperands(.URem, shAmtC, widthC, mLayout);
				if (moduloC == null)
					return null;
				if (moduloC != shAmtC)
					return ReplaceOperand(ii, 2, moduloC);

				// Canonicalize funnel shift right by constant to funnel shift left. This
				// is not entirely arbitrary. For historical reasons, the backend may
				// recognize rotate left patterns but miss rotate right patterns.
				if (iid == .Fshr)
				{
					// fshr X, Y, C --> fshl X, Y, (BitWidth - C) if C is not zero.
					if (!ValueTracking.IsKnownNonZero(shAmtC, mSQ.GetWithInstruction(ii)))
						return null;

					let leftShiftC = ConstantExpr.Sub(widthC, shAmtC);
					let mod = ii.Module;
					let fshl = Intrinsic.Get(IntrinsicID.Fshl).Declare(mod, params scope IRType[](ty));
					return CallBase.Create(fshl, scope Value[](op0, op1, leftShiftC));
				}

				// fshl(X, 0, C) --> shl X, C
				// fshl(X, undef, C) --> shl X, C
				if (Match(op1, m_ZeroInt()) || Match(op1, m_Undef()))
					return Instruction.CreateShl(op0, shAmtC);

				// fshl(0, X, C) --> lshr X, (BW-C)
				// fshl(undef, X, C) --> lshr X, (BW-C)
				if (Match(op0, m_ZeroInt()) || Match(op0, m_Undef()))
					return Instruction.CreateLShr(op1, ConstantExpr.Sub(widthC, shAmtC));

				// fshl i16 X, X, 8 --> bswap i16 X (reduce to more-specific form)
				if ((op0 == op1) && (bitWidth == 16) && Match(shAmtC, m_SpecificInt(8)))
				{
					let mod = ii.Module;
					let bswap = Intrinsic.Get(IntrinsicID.Bswap).Declare(mod, params scope IRType[](ty));
					return CallBase.Create(bswap, scope Value[](op0));
				}
				if (let bitOp = MatchBSwapOrBitReverse(ii, true, true))
					return bitOp;

				// R = fshl(X, X, C2)
				// fshl(R, R, C1) --> fshl(X, X, (C1 + C2) % bitsize)
				Value innerOp = null;
				APInt shAmtInnerC = default;
				APInt shAmtOuterC = default;
				if (Match(op0, m_FShl(m_Value(ref innerOp), m_Deferred(ref innerOp), m_APInt(ref shAmtInnerC))) &&
					Match(shAmtC, m_APInt(ref shAmtOuterC)) && (op0 == op1))
				{
					let sum = shAmtOuterC + shAmtInnerC;
					let modulo = sum.URem(APInt(sum.Width, (uint64)bitWidth));
					if (modulo.IsZero)
						return ReplaceInstUsesWith(ii, innerOp);
					let moduloC = ConstantInt.Get(ty, modulo);
					return CallBase.Create(((CallBase)op0).CalledFunction, scope Value[](innerOp, innerOp, moduloC));
				}
			}

			// fshl(X, X, Neg(Y)) --> fshr(X, X, Y)
			// fshr(X, X, Neg(Y)) --> fshl(X, X, Y)
			// if BitWidth is a power-of-2
			Value y = null;
			if ((op0 == op1) && MathExtras.IsPowerOf2((uint64)bitWidth) && Match(ii.GetOperand(2), m_Neg(m_Value(ref y))))
			{
				let mod = ii.Module;
				let oppositeShift = Intrinsic.Get(((iid == .Fshl) ? IntrinsicID.Fshr : IntrinsicID.Fshl)).Declare(mod, params scope IRType[](ty));
				return CallBase.Create(oppositeShift, scope Value[](op0, op1, y));
			}

			// fshl(X, 0, Y) --> shl(X, and(Y, BitWidth - 1)) if bitwidth is a
			// power-of-2
			if ((iid == .Fshl) && MathExtras.IsPowerOf2((uint64)bitWidth) && Match(op1, m_ZeroInt()))
			{
				let op2 = ii.GetOperand(2);
				let and = mBuilder.CreateAnd(op2, ConstantInt.Get(ty, (uint64)(bitWidth - 1)));
				return Instruction.CreateShl(op0, and);
			}

			// Left or right might be masked.
			if (SimplifyDemandedInstructionBits(ii))
				return ci;

			// The shift amount (operand 2) of a funnel shift is modulo the bitwidth,
			// so only the low bits of the shift amount are demanded if the bitwidth is
			// a power-of-2.
			if (!MathExtras.IsPowerOf2((uint64)bitWidth))
				break;
			let op2Demanded = APInt.LowBitsSet(bitWidth, MathExtras.Log2Ceil((uint64)(bitWidth)));
			var op2Known = KnownBits(bitWidth);
			if (SimplifyDemandedBits(ii, 2, op2Demanded, ref op2Known))
				return ci;
		case .Ptrmask:
			int bitWidth = mLayout.PointerBits(ii.mType.AddressSpace);
			var known = KnownBits(bitWidth);
			if (SimplifyDemandedInstructionBits(ii, ref known))
				return ii;

			Value innerPtr = null;
			Value innerMask = null;
			bool changed = false;
			// Combine:
			// (ptrmask (ptrmask p, A), B)
			//    -> (ptrmask p, (and A, B))
			if (Match(ii.GetOperand(0), m_OneUse(m_Intrinsic(.Ptrmask, m_Value(ref innerPtr), m_Value(ref innerMask)))))
			{
				// TODO: If InnerMask == Op1, we could copy attributes from inner
				// callsite -> outer callsite.
				let newMask = mBuilder.CreateAnd(ii.GetOperand(1), innerMask);
				ReplaceOperand(ci, 0, innerPtr);
				ReplaceOperand(ci, 1, newMask);
				changed = true;
			}

			// See if we can deduce non-null.
			if (!ci.HasRetAttr(.NonNull) && (known.IsNonZero || ValueTracking.IsKnownNonZero(ii, SimplifyQuery.GetWithInstruction(ii))))
			{
				ci.AddRetAttr(.NonNull);
				changed = true;
			}

			int newAlignmentLog = Math.Min(cMaxAlignmentExponent, Math.Min(bitWidth - 1, known.CountMinTrailingZeros));
			// Known bits will capture if we had alignment information associated with
			// the pointer argument.
			if (newAlignmentLog > MathExtras.Log2(Math.Max(ci.RetAlign, 1)))
			{
				ci.AddRetAttr(.Alignment, ((uint64)1) << newAlignmentLog);
				changed = true;
			}
			if (changed)
				return ci;
		case .UaddWithOverflow, .SaddWithOverflow:
			if (let inst = FoldIntrinsicWithOverflowCommon(ii))
				return inst;

			// Given 2 constant operands whose sum does not overflow:
			// uaddo (X +nuw C0), C1 -> uaddo X, C0 + C1
			// saddo (X +nsw C0), C1 -> saddo X, C0 + C1
			Value x = null;
			APInt c0 = default;
			APInt c1 = default;
			let arg0 = ii.GetOperand(0);
			let arg1 = ii.GetOperand(1);
			bool isSigned = iid == .SaddWithOverflow;
			bool hasNWAdd = isSigned ? Match(arg0, m_NSWAddLike(m_Value(ref x), m_APInt(ref c0))) :
				Match(arg0, m_NUWAddLike(m_Value(ref x), m_APInt(ref c0)));
			if (hasNWAdd && Match(arg1, m_APInt(ref c1)))
			{
				bool overflow = false;
				let newC = isSigned ? c1.SAddOv(c0, out overflow) : c1.UAddOv(c0, out overflow);
				if (!overflow)
					return ReplaceInstUsesWith(ii, mBuilder.CreateBinaryIntrinsic(iid, x, ConstantInt.Get(arg1.mType, newC)));
			}
		case .UmulWithOverflow, .SmulWithOverflow, .UsubWithOverflow:
			if (let inst = FoldIntrinsicWithOverflowCommon(ii))
				return inst;
		case .SsubWithOverflow:
			if (let inst = FoldIntrinsicWithOverflowCommon(ii))
				return inst;

			Constant c = null;
			let arg0 = ii.GetOperand(0);
			let arg1 = ii.GetOperand(1);
			// Given a constant C that is not the minimum signed value
			// for an integer of a given bit width:
			//
			// ssubo X, C -> saddo X, -C
			if (Match(arg1, m_Constant(ref c)) && c.IsNotMinSignedValue)
			{
				let negVal = ConstantExpr.Neg(c);
				// Build a saddo call that is equivalent to the discovered
				// ssubo call.
				return ReplaceInstUsesWith(ii, mBuilder.CreateBinaryIntrinsic(IntrinsicID.SaddWithOverflow, arg0, negVal));
			}
		case .UaddSat, .SaddSat, .UsubSat, .SsubSat:
			let si = (CallBase)ii;
			let ty = si.mType;
			let arg0 = si.GetOperand(0);
			let arg1 = si.GetOperand(1);

			// Make use of known overflow information.
			OverflowResult or = ComputeOverflow(si.IntrinsicBinaryOp, si.IsSignedIntrinsic, arg0, arg1, si);
			switch (or)
			{
			case .MayOverflow:
				break;
			case .NeverOverflows:
				if (si.IsSignedIntrinsic)
					return Instruction.CreateNSW(si.IntrinsicBinaryOp, arg0, arg1);
				else
					return Instruction.CreateNUW(si.IntrinsicBinaryOp, arg0, arg1);
			case .AlwaysOverflowsLow:
				int bitWidth = ty.ScalarSizeInBits;
				let min = si.IsSignedIntrinsic ? APInt.SignedMin(bitWidth) : APInt(bitWidth, 0);
				return ReplaceInstUsesWith(si, ConstantInt.Get(ty, min));
			case .AlwaysOverflowsHigh:
				int bitWidth = ty.ScalarSizeInBits;
				let max = si.IsSignedIntrinsic ? APInt.SignedMax(bitWidth) : APInt.AllOnes(bitWidth);
				return ReplaceInstUsesWith(si, ConstantInt.Get(ty, max));
			default:
			}

			// usub_sat((sub nuw C, A), C1) -> usub_sat(usub_sat(C, C1), A)
			// which after that:
			// usub_sat((sub nuw C, A), C1) -> usub_sat(C - C1, A) if C1 u< C
			// usub_sat((sub nuw C, A), C1) -> 0 otherwise
			Constant c = null;
			Constant c1 = null;
			Value a = null;
			if ((iid == .UsubSat) && Match(arg0, m_NUWSub(m_ImmConstant(ref c), m_Value(ref a))) && Match(arg1, m_ImmConstant(ref c1)))
			{
				let newC = mBuilder.CreateBinaryIntrinsic(IntrinsicID.UsubSat, c, c1);
				let newSub = mBuilder.CreateBinaryIntrinsic(IntrinsicID.UsubSat, newC, a);
				return ReplaceInstUsesWith(si, newSub);
			}

			// ssub.sat(X, C) -> sadd.sat(X, -C) if C != MIN
			if ((iid == .SsubSat) && Match(arg1, m_Constant(ref c)) && c.IsNotMinSignedValue)
			{
				let negVal = ConstantExpr.Neg(c);
				return ReplaceInstUsesWith(ii, mBuilder.CreateBinaryIntrinsic(IntrinsicID.SaddSat, arg0, negVal));
			}

			// sat(sat(X + Val2) + Val) -> sat(X + (Val+Val2))
			// sat(sat(X - Val2) - Val) -> sat(X - (Val+Val2))
			// if Val and Val2 have the same sign
			if (let other = AsIntrinsicInst(arg0))
			{
				Value x = null;
				APInt val = default;
				APInt val2 = default;
				APInt newVal = default;
				bool isUnsigned = (iid == .UaddSat) || (iid == .UsubSat);
				if ((other.IntrinsicID == iid) && Match(arg1, m_APInt(ref val)) && Match(other.GetOperand(0), m_Value(ref x)) &&
					Match(other.GetOperand(1), m_APInt(ref val2)))
				{
					if (isUnsigned)
						newVal = val.UAddSat(val2);
					else if ((!val.IsNegative) == !val2.IsNegative)
					{
						bool overflow = false;
						newVal = val.SAddOv(val2, out overflow);
						if (overflow)
						{
							// Both adds together may add more than SignedMaxValue
							// without saturating the final result.
							break;
						}
					}
					else
					{
						// Cannot fold saturated addition with different signs.
						break;
					}

					return ReplaceInstUsesWith(ii, mBuilder.CreateBinaryIntrinsic(iid, x, ConstantInt.Get(ii.mType, newVal)));
				}
			}
		case .Minnum, .Maxnum, .Minimum, .Maximum:
			let arg0 = ii.GetOperand(0);
			let arg1 = ii.GetOperand(1);
			Value x = null;
			Value y = null;
			if (Match(arg0, m_FNeg(m_Value(ref x))) && Match(arg1, m_FNeg(m_Value(ref y))) && (arg0.HasOneUse || arg1.HasOneUse))
			{
				// If both operands are negated, invert the call and negate the result:
				// min(-X, -Y) --> -(max(X, Y))
				// max(-X, -Y) --> -(min(X, Y))
				IntrinsicID newIID = 0;
				switch (iid)
				{
				case .Maxnum:
					newIID = IntrinsicID.Minnum;
				case .Minnum:
					newIID = IntrinsicID.Maxnum;
				case .Maximum:
					newIID = IntrinsicID.Minimum;
				case .Minimum:
					newIID = IntrinsicID.Maximum;
				default:
					Runtime.FatalError("unexpected intrinsic ID");
				}
				let newCall = mBuilder.CreateBinaryIntrinsic(newIID, x, y, ii);
				let fNeg = Instruction.CreateFNeg(newCall);
				fNeg.CopyIRFlags(ii);
				return fNeg;
			}

			// m(m(X, C2), C1) -> m(X, C)
			APFloat c1 = default;
			APFloat c2 = default;
			if (let m = AsIntrinsicInst(arg0))
			{
				if ((m.IntrinsicID == iid) && Match(arg1, m_APFloat(ref c1)) &&
					((Match(m.GetOperand(0), m_Value(ref x)) && Match(m.GetOperand(1), m_APFloat(ref c2))) ||
					(Match(m.GetOperand(1), m_Value(ref x)) && Match(m.GetOperand(0), m_APFloat(ref c2)))))
				{
					var res = APFloat(0.0);
					switch (iid)
					{
					case .Maxnum:
						res = APFloat.MaxNum(c1, c2);
					case .Minnum:
						res = APFloat.MinNum(c1, c2);
					case .Maximum:
						res = APFloat.Maximum(c1, c2);
					case .Minimum:
						res = APFloat.Minimum(c1, c2);
					default:
						Runtime.FatalError("unexpected intrinsic ID");
					}
					// TODO: Conservatively intersecting FMF. If Res == C2, the transform
					//       was a simplification (so Arg0 and its original flags could
					//       propagate?)
					let v = mBuilder.CreateBinaryIntrinsic(iid, x, ConstantFP.Get(arg0.mType, res), FMFSource.Intersect(ii, m));
					return ReplaceInstUsesWith(ii, v);
				}
			}

			// m((fpext X), (fpext Y)) -> fpext (m(X, Y))
			if (Match(arg0, m_OneUse(m_FPExt(m_Value(ref x)))) && Match(arg1, m_OneUse(m_FPExt(m_Value(ref y)))) && (x.mType == y.mType))
			{
				let newCall = mBuilder.CreateBinaryIntrinsic(iid, x, y, ii, ii.Name);
				return Instruction.CreateCast(.FPExt, newCall, ii.mType);
			}

			// max X, -X --> fabs X
			// min X, -X --> -(fabs X)
			// TODO: Remove one-use limitation? That is obviously better for max,
			// hence why we don't check for one-use for that. However,
			// it would be an extra instruction for min (fnabs), but
			// that is still likely better for analysis and codegen.
			bool IsMinMaxOrXNegX(Value op0, Value op1)
			{
				if (Match(op0, m_FNeg(m_Value(ref x))) && Match(op1, m_Specific(x)))
					return op0.HasOneUse || ((iid != .Minimum) && (iid != .Minnum));
				return false;
			}

			if (IsMinMaxOrXNegX(arg0, arg1) || IsMinMaxOrXNegX(arg1, arg0))
			{
				Value r = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, x, ii);
				if ((iid == .Minimum) || (iid == .Minnum))
					r = mBuilder.CreateFNegFMF(r, ii);
				return ReplaceInstUsesWith(ii, r);
			}
		case .MatrixMultiply:

			// Optimize negation in matrix multiplication.
			// -A * -B -> A * B
			Value a = null;
			Value b = null;
			if (Match(ii.GetOperand(0), m_FNeg(m_Value(ref a))) && Match(ii.GetOperand(1), m_FNeg(m_Value(ref b))))
			{
				ReplaceOperand(ii, 0, a);
				ReplaceOperand(ii, 1, b);
				return ii;
			}

			let op0 = ii.GetOperand(0);
			let op1 = ii.GetOperand(1);
			Value opNotNeg = null;
			Value negatedOp = null;
			int negatedOpArg = 0;
			int otherOpArg = 0;
			if (Match(op0, m_FNeg(m_Value(ref opNotNeg))))
			{
				negatedOp = op0;
				negatedOpArg = 0;
				otherOpArg = 1;
			}
			else if (Match(op1, m_FNeg(m_Value(ref opNotNeg))))
			{
				negatedOp = op1;
				negatedOpArg = 1;
				otherOpArg = 0;
			}
			else
			{
				// Multiplication doesn't have a negated operand.
				break;
			}

			// Only optimize if the negated operand has only one use.
			if (!negatedOp.HasOneUse)
				break;

			let otherOp = ii.GetOperand(otherOpArg);
			let retTy = ii.mType;
			let negatedOpTy = negatedOp.mType;
			let otherOpTy = otherOp.mType;
			let negatedCount = negatedOpTy.ElementCount;
			let otherCount = otherOpTy.ElementCount;
			let retCount = retTy.ElementCount;
			// (-A) * B -> A * (-B), if it is cheaper to negate B and vice versa.
			if (IsKnownLess(otherCount, negatedCount) && IsKnownLess(otherCount, retCount))
			{
				let inverseOtherOp = mBuilder.CreateFNeg(otherOp);
				ReplaceOperand(ii, negatedOpArg, opNotNeg);
				ReplaceOperand(ii, otherOpArg, inverseOtherOp);
				return ii;
			}
			// (-A) * B -> -(A * B), if it is cheaper to negate the result
			if (IsKnownLess(retCount, negatedCount))
			{
				let newArgs = scope List<Value>()..AddRange(ii.Args);
				newArgs[negatedOpArg] = opNotNeg;
				let newMul = mBuilder.CreateIntrinsic(ii.mType, iid, newArgs, ii);
				return ReplaceInstUsesWith(ii, mBuilder.CreateFNegFMF(newMul, ii));
			}
		case .Fmuladd:
			// Try to simplify the underlying FMul.
			if (let v = InstructionSimplify.SimplifyFMulInst(ii.GetOperand(0), ii.GetOperand(1), ii.FastMathFlags, mSQ.GetWithInstruction(ii)))
				return Instruction.CreateFAddFMF(v, ii.GetOperand(2), ii.FastMathFlags);

			fallthrough;
		case .Fma:
			// fma fneg(x), fneg(y), z -> fma x, y, z
			let src0 = ii.GetOperand(0);
			let src1 = ii.GetOperand(1);
			let src2 = ii.GetOperand(2);
			Value x = null;
			Value y = null;
			if (Match(src0, m_FNeg(m_Value(ref x))) && Match(src1, m_FNeg(m_Value(ref y))))
			{
				ReplaceOperand(ii, 0, x);
				ReplaceOperand(ii, 1, y);
				return ii;
			}

			// fma fabs(x), fabs(x), z -> fma x, x, z
			if (Match(src0, m_FAbs(m_Value(ref x))) && Match(src1, m_FAbs(m_Specific(x))))
			{
				ReplaceOperand(ii, 0, x);
				ReplaceOperand(ii, 1, x);
				return ii;
			}

			// Try to simplify the underlying FMul. We can only apply simplifications
			// that do not require rounding.
			if (let v = InstructionSimplify.SimplifyFMAFMul(src0, src1, ii.FastMathFlags, mSQ.GetWithInstruction(ii)))
				return Instruction.CreateFAddFMF(v, src2, ii.FastMathFlags);

			// fma x, y, 0 -> fmul x, y
			// This is always valid for -0.0, but requires nsz for +0.0 as
			// -0.0 + 0.0 = 0.0, which would not be the same as the fmul on its own.
			if (Match(src2, m_NegZeroFP()) || (Match(src2, m_PosZeroFP()) && ii.FastMathFlags.NoSignedZeros))
				return Instruction.CreateFMulFMF(src0, src1, ii);

			// fma x, -1.0, y -> fsub y, x
			if (Match(src1, m_SpecificFP(-1.0)))
				return Instruction.CreateFSubFMF(src2, src0, ii);
		case .Copysign:
			let mag = ii.GetOperand(0);
			let sign = ii.GetOperand(1);
			if (let knownSignBit = ComputeKnownFPSignBit(sign, SimplifyQuery.GetWithInstruction(ii)))
			{
				if (knownSignBit)
				{
					// If we know that the sign argument is negative, reduce to FNABS:
					// copysign Mag, -Sign --> fneg (fabs Mag)
					let fabs = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, mag, ii);
					return ReplaceInstUsesWith(ii, mBuilder.CreateFNegFMF(fabs, ii));
				}

				// If we know that the sign argument is positive, reduce to FABS:
				// copysign Mag, +Sign --> fabs Mag
				let fabs = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, mag, ii);
				return ReplaceInstUsesWith(ii, fabs);
			}

			// Propagate sign argument through nested calls:
			// copysign Mag, (copysign ?, X) --> copysign Mag, X
			Value x = null;
			if (Match(sign, m_Intrinsic(.Copysign, m_Value(), m_Value(ref x))))
			{
				let copySign = mBuilder.CreateCopySign(mag, x, FMFSource.Intersect(ii, sign));
				return ReplaceInstUsesWith(ii, copySign);
			}

			// Clear sign-bit of constant magnitude:
			// copysign -MagC, X --> copysign MagC, X
			// TODO: Support constant folding for fabs
			APFloat magC = default;
			if (Match(mag, m_APFloat(ref magC)) && magC.IsNegative)
			{
				var posMagC = magC;
				posMagC = posMagC.Abs();
				return ReplaceOperand(ii, 0, ConstantFP.Get(mag.mType, posMagC));
			}

			// Peek through changes of magnitude's sign-bit. This call rewrites those:
			// copysign (fabs X), Sign --> copysign X, Sign
			// copysign (fneg X), Sign --> copysign X, Sign
			if (Match(mag, m_FAbs(m_Value(ref x))) || Match(mag, m_FNeg(m_Value(ref x))))
				return ReplaceOperand(ii, 0, x);
		case .Fabs:
			Value cond = null;
			Value tVal = null;
			Value fVal = null;
			let arg = ii.GetOperand(0);
			Value x = null;
			// fabs (-X) --> fabs (X)
			if (Match(arg, m_FNeg(m_Value(ref x))))
			{
				let fabs = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, x, ii);
				return ReplaceInstUsesWith(ci, fabs);
			}

			if (Match(arg, m_Select(m_Value(ref cond), m_Value(ref tVal), m_Value(ref fVal))))
			{
				// fabs (select Cond, TrueC, FalseC) --> select Cond, AbsT, AbsF
				if (arg.HasOneUse ? (tVal is Constant) || (fVal is Constant) : (tVal is Constant) && (fVal is Constant))
				{
					let absT = mBuilder.CreateCall(ii.CalledFunction, scope Value[](tVal));
					let absF = mBuilder.CreateCall(ii.CalledFunction, scope Value[](fVal));
					let si = Instruction.CreateSelect(cond, absT, absF);
					let fmf1 = ii.FastMathFlags;
					var fmf2 = ((Instruction)arg).FastMathFlags;
					fmf2.NoSignedZeros = false;
					si.SetFastMathFlags(fmf1 | fmf2);
					return si;
				}
				// fabs (select Cond, -FVal, FVal) --> fabs FVal
				if (Match(tVal, m_FNeg(m_Specific(fVal))))
					return ReplaceOperand(ii, 0, fVal);
				// fabs (select Cond, TVal, -TVal) --> fabs TVal
				if (Match(fVal, m_FNeg(m_Specific(tVal))))
					return ReplaceOperand(ii, 0, tVal);
			}

			Value magnitude = null;
			Value sign = null;
			if (Match(ii.GetOperand(0), m_CopySign(m_Value(ref magnitude), m_Value(ref sign))))
			{
				// fabs (copysign x, y) -> (fabs x)
				let absSign = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Fabs, magnitude, ii);
				return ReplaceInstUsesWith(ii, absSign);
			}

			fallthrough;
		case .Ceil, .Floor, .Round, .Roundeven, .Nearbyint, .Rint, .Trunc:
			Value extSrc = null;
			if (Match(ii.GetOperand(0), m_OneUse(m_FPExt(m_Value(ref extSrc)))))
			{
				// Narrow the call: intrinsic (fpext x) -> fpext (intrinsic x)
				let narrowII = mBuilder.CreateUnaryIntrinsic(iid, extSrc, ii);
				return Instruction.CreateCast(.FPExt, narrowII, ii.mType);
			}
		case .Cos, .AmdgcnCos, .Cosh:
			Value x = null;
			Value sign = null;
			let src = ii.GetOperand(0);
			if (Match(src, m_FNeg(m_Value(ref x))) || Match(src, m_FAbs(m_Value(ref x))) || Match(src, m_CopySign(m_Value(ref x), m_Value(ref sign))))
			{
				// f(-x) --> f(x)
				// f(fabs(x)) --> f(x)
				// f(copysign(x, y)) --> f(x)
				// for f in {cos, cosh}
				return ReplaceOperand(ii, 0, x);
			}
		case .Sin, .AmdgcnSin, .Sinh, .Tan, .Tanh:
			Value x = null;
			if (Match(ii.GetOperand(0), m_OneUse(m_FNeg(m_Value(ref x)))))
			{
				// f(-x) --> -f(x)
				// for f in {sin, sinh, tan, tanh}
				let newFunc = mBuilder.CreateUnaryIntrinsic(iid, x, ii);
				return Instruction.CreateFNegFMF(newFunc, ii);
			}
		case .Ldexp:
			// ldexp(ldexp(x, a), b) -> ldexp(x, a + b)
			//
			// The danger is if the first ldexp would overflow to infinity or underflow
			// to zero, but the combined exponent avoids it. We ignore this with
			// reassoc.
			//
			// It's also safe to fold if we know both exponents are >= 0 or <= 0 since
			// it would just double down on the overflow/underflow which would occur
			// anyway.
			//
			// TODO: Could do better if we had range tracking for the input value
			// exponent. Also could broaden sign check to cover == 0 case.
			let src = ii.GetOperand(0);
			let exp = ii.GetOperand(1);

			uint64 constExp = 0;
			if (Match(exp, m_ConstantInt(ref constExp)))
			{
				// ldexp(x, K) -> fmul x, 2^K
				let fpTy = src.mType.ScalarType.FloatKind;

				let scaled = APFloat.One(fpTy).Scalbn((int)(int32)constExp);
				if (!scaled.IsZero && !scaled.IsInfinity)
				{
					// Skip overflow and underflow cases.
					let fpConst = ConstantFP.Get(src.mType, scaled);
					return Instruction.CreateFMulFMF(src, fpConst, ii);
				}
			}

			Value innerSrc = null;
			Value innerExp = null;
			if (Match(src, m_OneUse(m_Intrinsic(.Ldexp, m_Value(ref innerSrc), m_Value(ref innerExp)))) && (exp.mType == innerExp.mType))
			{
				let fmf = ii.FastMathFlags;
				let innerFlags = ((User)src).FastMathFlags;

				if ((fmf.AllowReassoc && innerFlags.AllowReassoc) || SignBitMustBeTheSame(exp, innerExp, mSQ.GetWithInstruction(ii)))
				{
					// TODO: Add nsw/nuw probably safe if integer type exceeds exponent
					// width.
					let newExp = mBuilder.CreateAdd(innerExp, exp);
					ii.SetOperand(1, newExp);
					ii.SetFastMathFlags(innerFlags);
					// Or the inner flags.
					return ReplaceOperand(ii, 0, innerSrc);
				}
			}

			// ldexp(x, zext(i1 y)) -> fmul x, (select y, 2.0, 1.0)
			// ldexp(x, sext(i1 y)) -> fmul x, (select y, 0.5, 1.0)
			Value extSrc = null;
			if (Match(exp, m_ZExt(m_Value(ref extSrc))) && (extSrc.mType.ScalarSizeInBits == 1))
			{
				let select = mBuilder.CreateSelect(extSrc, ConstantFP.Get(ii.mType, 2.0), ConstantFP.Get(ii.mType, 1.0));
				return Instruction.CreateFMulFMF(src, select, ii);
			}
			if (Match(exp, m_SExt(m_Value(ref extSrc))) && (extSrc.mType.ScalarSizeInBits == 1))
			{
				let select = mBuilder.CreateSelect(extSrc, ConstantFP.Get(ii.mType, 0.5), ConstantFP.Get(ii.mType, 1.0));
				return Instruction.CreateFMulFMF(src, select, ii);
			}

			// ldexp(x, c ? exp : 0) -> c ? ldexp(x, exp) : x
			// ldexp(x, c ? 0 : exp) -> c ? x : ldexp(x, exp)
			//
			// TODO: If we cared, should insert a canonicalize for x
			Value selectCond = null;
			Value selectLHS = null;
			Value selectRHS = null;
			if (Match(ii.GetOperand(1), m_OneUse(m_Select(m_Value(ref selectCond), m_Value(ref selectLHS), m_Value(ref selectRHS)))))
			{
				Value newLdexp = null;
				Value select = null;
				if (Match(selectRHS, m_ZeroInt()))
				{
					newLdexp = mBuilder.CreateLdexp(src, selectLHS, ii);
					select = mBuilder.CreateSelect(selectCond, newLdexp, src);
				}
				else if (Match(selectLHS, m_ZeroInt()))
				{
					newLdexp = mBuilder.CreateLdexp(src, selectRHS, ii);
					select = mBuilder.CreateSelect(selectCond, src, newLdexp);
				}

				if (newLdexp != null)
				{
					select.TakeName(ii);
					return ReplaceInstUsesWith(ii, select);
				}
			}
		case .PtrauthAuth, .PtrauthResign:
			// We don't support this optimization on intrinsic calls with deactivation
			// symbols, which are represented using operand bundles.
			if (ii.HasOperandBundles)
				break;

			// (sign|resign) + (auth|resign) can be folded by omitting the middle
			// sign+auth component if the key and discriminator match.
			bool needSign = ii.IntrinsicID == .PtrauthResign;
			let ptr = ii.GetOperand(0);
			let key = ii.GetOperand(1);
			let disc = ii.GetOperand(2);

			// AuthKey will be the key we need to end up authenticating against in
			// whatever we replace this sequence with.
			Value authKey = null;
			Value authDisc = null;
			Value basePtr = null;
			if (let ci = ptr as CallBase)
			{
				// We don't support this optimization on intrinsic calls with deactivation
				// symbols, which are represented using operand bundles.
				if (ci.HasOperandBundles)
					break;

				basePtr = ci.GetOperand(0);
				if (ci.IntrinsicID == .PtrauthSign)
				{
					if ((ci.GetOperand(1) != key) || (ci.GetOperand(2) != disc))
						break;
				}
				else if (ci.IntrinsicID == .PtrauthResign)
				{
					if ((ci.GetOperand(3) != key) || (ci.GetOperand(4) != disc))
						break;
					authKey = ci.GetOperand(1);
					authDisc = ci.GetOperand(2);
				}
				else
					break;
			}
			else if (let ptrToInt = AsPtrToIntOperator(ptr))
			{
				// ptrauth constants are equivalent to a call to @llvm.ptrauth.sign for
				// our purposes, so check for that too.
				let cpa = ptrToInt.GetOperand(0) as ConstantPtrAuth;
				if ((cpa == null) || !CallBase.IsPtrAuthCompatible(cpa, key, disc, mLayout))
					break;

				// resign(ptrauth(p,ks,ds),ks,ds,kr,dr) -> ptrauth(p,kr,dr)
				if (needSign && (ii.GetOperand(4) is ConstantInt))
				{
					let signKey = (ConstantInt)ii.GetOperand(3);
					let signDisc = (ConstantInt)ii.GetOperand(4);
					let null_ = ConstantPointerNull.Get(mBuilder.mContext.GetPointer());
					let newCPA = ii.Context.GetPtrAuth(scope Constant[](cpa.GetOperand(0), signKey, signDisc, null_, null_));
					ReplaceInstUsesWith(ii, ConstantFold.GetCast(.PtrToInt, newCPA, ii.mType));
					return EraseInstFromFunction(ii);
				}

				// auth(ptrauth(p,k,d),k,d) -> p
				basePtr = mBuilder.CreatePtrToInt(cpa.GetOperand(0), ii.mType);
			}
			else
				break;

			IntrinsicID newIntrin = .PtrauthSign;
			if ((authKey != null) && needSign)
			{
				// resign(0,1) + resign(1,2) = resign(0, 2)
				newIntrin = IntrinsicID.PtrauthResign;
			}
			else if (authKey != null)
			{
				// resign(0,1) + auth(1) = auth(0)
				newIntrin = IntrinsicID.PtrauthAuth;
			}
			else if (needSign)
			{
				// sign(0) + resign(0, 1) = sign(1)
				newIntrin = IntrinsicID.PtrauthSign;
			}
			else
			{
				// sign(0) + auth(0) = nop
				ReplaceInstUsesWith(ii, basePtr);
				return EraseInstFromFunction(ii);
			}

			let callArgs = scope List<Value>();
			callArgs.Add(basePtr);
			if (authKey != null)
			{
				callArgs.Add(authKey);
				callArgs.Add(authDisc);
			}

			if (needSign)
			{
				callArgs.Add(ii.GetOperand(3));
				callArgs.Add(ii.GetOperand(4));
			}

			let newFn = Intrinsic.Get(newIntrin).Declare(ii.Module);
			return CallBase.Create(newFn, callArgs);
		case .ArmNeonVtbl1, .ArmNeonVtbl2, .ArmNeonVtbl3, .ArmNeonVtbl4, .Aarch64NeonTbl1, .Aarch64NeonTbl2, .Aarch64NeonTbl3, .Aarch64NeonTbl4:
			return SimplifyNeonTbl(ii, this, false);
		case .ArmNeonVtbx1, .ArmNeonVtbx2, .ArmNeonVtbx3, .ArmNeonVtbx4, .Aarch64NeonTbx1, .Aarch64NeonTbx2, .Aarch64NeonTbx3, .Aarch64NeonTbx4:
			return SimplifyNeonTbl(ii, this, true);
		case .ArmNeonVmulls, .ArmNeonVmullu, .Aarch64NeonSmull, .Aarch64NeonUmull:
			var arg0 = ii.GetOperand(0);
			var arg1 = ii.GetOperand(1);

			// Handle mul by zero first:
			if ((arg0 is ConstantAggregateZero) || (arg1 is ConstantAggregateZero))
				return ReplaceInstUsesWith(ci, Constant.NullValue(ii.mType));

			// Check for constant LHS & RHS - in this case we just simplify.
			bool zext = (iid == .ArmNeonVmullu) || (iid == .Aarch64NeonUmull);
			let newVT = ii.mType;
			if (let cv0 = arg0 as Constant)
			{
				if (let cv1 = arg1 as Constant)
				{
					let v0 = mBuilder.CreateIntCast(cv0, newVT, !zext);
					let v1 = mBuilder.CreateIntCast(cv1, newVT, !zext);
					return ReplaceInstUsesWith(ci, mBuilder.CreateMul(v0, v1));
				}

				// Couldn't simplify - canonicalize constant to the RHS.
				Swap!(arg0, arg1);
			}

			// Handle mul by one:
			if (let cv1 = arg1 as Constant)
			{
				if (let splat = cv1.GetSplatValue() as ConstantInt)
				{
					if (splat.mValue.IsOne)
						return Instruction.CreateIntegerCast(arg0, ii.mType, !zext);
				}
			}
		case .ArmNeonAesd, .ArmNeonAese, .Aarch64CryptoAesd, .Aarch64CryptoAese, .Aarch64SveAesd, .Aarch64SveAese:
			var dataArg = ii.GetOperand(0);
			var keyArg = ii.GetOperand(1);

			// Accept zero on either operand.
			if (!Match(keyArg, m_ZeroInt()))
				Swap!(keyArg, dataArg);

			// Try to use the builtin XOR in AESE and AESD to eliminate a prior XOR
			Value data = null;
			Value key = null;
			if (Match(keyArg, m_ZeroInt()) && Match(dataArg, m_Xor(m_Value(ref data), m_Value(ref key))))
			{
				ReplaceOperand(ii, 0, data);
				ReplaceOperand(ii, 1, key);
				return ii;
			}
		case .ArmNeonVshifts, .ArmNeonVshiftu, .Aarch64NeonSshl, .Aarch64NeonUshl:
			return FoldNeonShift(ii, this);
		case .HexagonV6Vandvrt, .HexagonV6Vandvrt128B:
			// Simplify Q -> V -> Q conversion.
			if (let op0 = AsIntrinsicInst(ii.GetOperand(0)))
			{
				IntrinsicID id0 = op0.IntrinsicID;
				if ((id0 != .HexagonV6Vandqrt) && (id0 != .HexagonV6Vandqrt128B))
					break;
				let bytes = op0.GetOperand(1);
				let mask = ii.GetOperand(1);
				uint64 bytes1 = ComputeKnownBits(bytes, op0).mOne.ZExtValue;
				uint64 mask1 = ComputeKnownBits(mask, ii).mOne.ZExtValue;
				// Check if every byte has common bits in Bytes and Mask.
				uint64 c = bytes1 & mask1;
				if (((c & 0xFF) != 0) && ((c & 0xFF00) != 0) && ((c & 0xFF0000) != 0) && ((c & 0xFF000000) != 0))
					return ReplaceInstUsesWith(ii, op0.GetOperand(0));
			}
		case .Stackrestore:
			ClassifyResult Classify(Instruction inst)
			{
				if (inst is AllocaInst)
					return .Alloca;

				if (let ci = AsCallInst(inst))
				{
					if (let ii = AsIntrinsicInst(ci))
					{
						if (ii.IntrinsicID == .Stackrestore)
							return .StackRestore;

						if (ii.MayHaveSideEffects)
							return .CallWithSideEffects;
					}
					else
					{
						// Consider all non-intrinsic calls to be side effects
						return .CallWithSideEffects;
					}
				}

				return .None;
			}

			// If the stacksave and the stackrestore are in the same BB, and there is
			// no intervening call, alloca, or stackrestore of a different stacksave,
			// remove the restore. This can happen when variable allocas are DCE'd.
			if (let ss = AsIntrinsicInst(ii.GetOperand(0)))
			{
				if ((ss.IntrinsicID == .Stacksave) && (ss.mParent == ii.mParent))
				{
					bool cannotRemove = false;
					for (Instruction bi = ss.mNext; bi != ii; bi = bi.mNext)
					{
						switch (Classify(bi))
						{
						case .None:
							// So far so good, look at next instructions.
						case .StackRestore:
							// If we found an intervening stackrestore for a different
							// stacksave, we can't remove the stackrestore. Otherwise, continue.
							if (((CallBase)bi).GetOperand(0) != ss)
								cannotRemove = true;
						case .Alloca, .CallWithSideEffects:
							// If we found an alloca, a non-intrinsic call, or an intrinsic
							// call with side effects, we can't remove the stackrestore.
							cannotRemove = true;
						default:
						}
						if (cannotRemove)
							break;
					}

					if (!cannotRemove)
						return EraseInstFromFunction(ci);
				}
			}

			// Scan down this block to see if there is another stack restore in the
			// same block without an intervening call/alloca.
			let ti = ii.mParent.Terminator;
			bool cannotRemove = false;
			for (Instruction bi = ii.mNext; bi != ti; bi = bi.mNext)
			{
				switch (Classify(bi))
				{
				case .None:
					// So far so good, look at next instructions.
				case .StackRestore:
					// If there is a stackrestore below this one, remove this one.
					return EraseInstFromFunction(ci);
				case .Alloca, .CallWithSideEffects:
					// If we found an alloca, a non-intrinsic call, or an intrinsic call
					// with side effects (such as llvm.stacksave and llvm.read_register),
					// we can't remove the stack restore.
					cannotRemove = true;
				default:
				}
				if (cannotRemove)
					break;
			}

			// If the stack restore is in a return, resume, or unwind block and if there
			// are no allocas or calls between the restore and the return, nuke the
			// restore.
			if (!cannotRemove && (IsReturnInst(ti) || IsResumeInst(ti)))
				return EraseInstFromFunction(ci);
		case .LifetimeEnd:
			// Asan needs to poison memory to detect invalid access which is possible
			// even for empty lifetime range.
			if (ii.Func.HasFnAttribute(.SanitizeAddress) || ii.Func.HasFnAttribute(.SanitizeMemory) || ii.Func.HasFnAttribute(.SanitizeHWAddress))
				break;

			if (RemoveTriviallyEmptyRange(ii, this, scope (inst) => inst.IntrinsicID == .LifetimeStart))
				return null;
		case .Assume:
			var iiOperand = ii.GetOperand(0);

			// This will remove the boolean Condition from the assume given as
			// argument and remove the assume if it becomes useless.
			// always returns nullptr for use as a return values.
			Instruction RemoveConditionFromAssume()
			{
				if (AssumeBundles.IsAssumeWithEmptyBundle(ii))
					return EraseInstFromFunction(ci);
				ReplaceUse(ii.GetOperandUse(0), ConstantInt.True(ii.Context));
				return null;
			}
			// Remove an assume if it is followed by an identical assume.
			// TODO: Do we need this? Unless there are conflicting assumptions, the
			// computeKnownBits(IIOperand) below here eliminates redundant assumes.
			let next = ii.mNext;
			if (Match(next, m_Intrinsic(.Assume, m_Specific(iiOperand))))
				return RemoveConditionFromAssume();

			// Canonicalize assume(a && b) -> assume(a); assume(b);
			// Note: New assumption intrinsics created here are registered by
			// the InstCombineIRInserter object.
			void CreateAssume(Value condition, bool withBundles)
			{
				let assume = new CallBase(.Call, ii.mFunctionType, ii.Callee, scope Value[](condition));
				if (withBundles)
					assume.CopyOperandBundles(ii);
				mBuilder.Insert(assume);
			}
			Value a = null;
			Value b = null;
			if (Match(iiOperand, m_LogicalAnd(m_Value(ref a), m_Value(ref b))))
			{
				CreateAssume(a, true);
				CreateAssume(b, false);
				return EraseInstFromFunction(ii);
			}
			// assume(!(a || b)) -> assume(!a); assume(!b);
			if (Match(iiOperand, m_Not(m_LogicalOr(m_Value(ref a), m_Value(ref b)))))
			{
				CreateAssume(mBuilder.CreateNot(a), true);
				CreateAssume(mBuilder.CreateNot(b), false);
				return EraseInstFromFunction(ii);
			}

			// assume( (load addr) != null ) -> add 'nonnull' metadata to load
			// (if assume is valid at the load)
			Instruction lhs = null;
			if (Match(iiOperand, m_SpecificICmp(SameSignPredicate(.INE), m_Instruction(ref lhs), m_Zero())) && (lhs.mOpcode == .Load) &&
				lhs.mType.IsPointer && IsValidAssumeForContext(ii, lhs, mTree))
			{
				let md = ii.Context.GetTuple();
				lhs.SetMetadata((int)MDKind.NonNull, md);
				lhs.SetMetadata((int)MDKind.NoUndef, md);
				return RemoveConditionFromAssume();
				// TODO: apply nonnull return attributes to calls and invokes
				// TODO: apply range metadata for range check patterns?
			}

			for (int idx = 0; idx < ii.NumOperandBundles; idx++)
			{
				let obu = ii.GetOperandBundleAt(idx);

				// Separate storage assumptions apply to the underlying allocations, not
				// any particular pointer within them. When evaluating the hints for AA
				// purposes we getUnderlyingObject them; by precomputing the answers here
				// we can avoid having to do so repeatedly there.
				if (obu.mTag == "separate_storage")
				{
					for (int input < 2)
					{
						let hint = ii.GetBundleInput(obu, input);
						// Not having a limit is safe because InstCombine removes unreachable
						// code.
						let underlyingObject = GetUnderlyingObject(hint, 0);
						if (hint != underlyingObject)
							ReplaceUse(ii.GetOperandUse(obu.mBegin + input), underlyingObject);
					}
				}

				// Try to remove redundant alignment assumptions.
				if ((obu.mTag == "align") && (obu.mCount == 2))
				{
					let rk = AssumeBundles.GetKnowledgeFromBundle(ii, BundleOfOperand(ii, ii.mNumArgs + idx));
					if (!rk.IsValid || (rk.mAttrKind != .Alignment) || !MathExtras.IsPowerOf2(rk.mArgValue) || (!(rk.mIRArgValue is ConstantInt)))
						continue;

					// Remove align 1 bundles; they don't add any useful information.
					if (rk.mArgValue == 1)
						return ii.CloneWithoutBundle(obu.mTag);

					// Don't try to remove align assumptions for pointers derived from
					// arguments. We might lose information if the function gets inline and
					// the align argument attribute disappears.
					let uo = GetUnderlyingObject(rk.mWasOn);
					if ((uo == null) || (uo is Argument))
						continue;

					// Compute known bits for the pointer, passing nullptr as context to
					// avoid computeKnownBits using the assumption we are about to remove
					// for reasoning.
					let known = ComputeKnownBits(rk.mWasOn, null);
					int tz = Math.Min(known.CountMinTrailingZeros, cMaxAlignmentExponent);
					if ((((uint64)1) << tz) < rk.mArgValue)
						continue;
					return ii.CloneWithoutBundle(obu.mTag);
				}
			}

			// Upstream moves nonnull and align conditions into operand bundles here when
			// knowledge retention is enabled, which is off by default.

			// If there is a dominating assume with the same condition as this one,
			// then this one is redundant, and should be removed.
			var known = KnownBits(1);
			ComputeKnownBits(iiOperand, ref known, ii);
			if (known.IsAllOnes && AssumeBundles.IsAssumeWithEmptyBundle(ii))
				return EraseInstFromFunction(ii);

			// assume(false) is unreachable.
			if (Match(iiOperand, m_CombineOr(m_Zero(), m_Undef())))
			{
				CreateNonTerminatorUnreachable(ii);
				return EraseInstFromFunction(ii);
			}

			// Update the cache of affected values for this assumption (we might be
			// here because we just simplified the condition).
			mAssumptions.Update(ii);
		case .ExperimentalGuard:
			// Is this guard followed by another guard?  We scan forward over a small
			// fixed window of instructions to handle common cases with conditions
			// computed between guards.
			var nextInst = ii.mNext;
			for (int i = 0; i < cGuardWideningWindow; i++)
			{
				// Note: Using context-free form to avoid compile time blow up
				if (!IsSafeToSpeculativelyExecute(nextInst))
					break;
				nextInst = nextInst.mNext;
			}
			Value nextCond = null;
			if (Match(nextInst, m_Intrinsic(.ExperimentalGuard, m_Value(ref nextCond))))
			{
				let currCond = ii.GetOperand(0);

				// Remove a guard that it is immediately preceded by an identical guard.
				// Otherwise canonicalize guard(a); guard(b) -> guard(a & b).
				if (currCond != nextCond)
				{
					var moveI = ii.mNext;
					while (moveI != nextInst)
					{
						let temp = moveI;
						moveI = moveI.mNext;
						temp.MoveBefore(ii);
					}
					ReplaceOperand(ii, 0, mBuilder.CreateAnd(currCond, nextCond));
				}
				EraseInstFromFunction(nextInst);
				return ii;
			}
		case .VectorInsert:
			let vec = ii.GetOperand(0);
			let subVec = ii.GetOperand(1);
			let idx = ii.GetOperand(2);
			let dstTy = ii.mType.AsFixedVector;
			let vecTy = vec.mType.AsFixedVector;
			let subVecTy = subVec.mType.AsFixedVector;

			// Only canonicalize if the destination vector, Vec, and SubVec are all
			// fixed vectors.
			if ((dstTy != null) && (vecTy != null) && (subVecTy != null))
			{
				int dstNumElts = (int)dstTy.NumElements;
				int vecNumElts = (int)vecTy.NumElements;
				int subVecNumElts = (int)subVecTy.NumElements;
				int idxN = (int)((ConstantInt)idx).ZExtValue;

				// An insert that entirely overwrites Vec with SubVec is a nop.
				if (vecNumElts == subVecNumElts)
					return ReplaceInstUsesWith(ci, subVec);

				// Widen SubVec into a vector of the same width as Vec, since
				// shufflevector requires the two input vectors to be the same width.
				// Elements beyond the bounds of SubVec within the widened vector are
				// undefined.
				let widenMask = scope List<int32>();
				int i = 0;
				for (; i != subVecNumElts; i++)
					widenMask.Add((.)i);
				for (; i != vecNumElts; i++)
					widenMask.Add(ShuffleVectorInst.cPoison);

				let widenShuffle = mBuilder.CreateShuffleVector(subVec, widenMask);

				let mask = scope List<int32>();
				for (int k = 0; k != idxN; k++)
					mask.Add((.)k);
				for (int k = dstNumElts; k != (dstNumElts + subVecNumElts); k++)
					mask.Add((.)k);
				for (int k = idxN + subVecNumElts; k != dstNumElts; k++)
					mask.Add((.)k);

				let shuffle = mBuilder.CreateShuffleVector(vec, widenShuffle, mask);
				return ReplaceInstUsesWith(ci, shuffle);
			}
		case .VectorExtract:
			let vec = ii.GetOperand(0);
			let idx = ii.GetOperand(1);

			let returnType = ii.mType;
			// (extract_vector (insert_vector InsertTuple, InsertValue, InsertIdx),
			// ExtractIdx)
			int extractIdx = (int)((ConstantInt)idx).ZExtValue;
			Value insertTuple = null;
			Value insertIdx = null;
			Value insertValue = null;
			if (Match(vec, m_Intrinsic(.VectorInsert, m_Value(ref insertTuple), m_Value(ref insertValue), m_Value(ref insertIdx))) &&
				(insertValue.mType == returnType))
			{
				int index = (int)((ConstantInt)insertIdx).ZExtValue;
				// Case where we get the same index right after setting it.
				// extract.vector(insert.vector(InsertTuple, InsertValue, Idx), Idx) -->
				// InsertValue
				if (extractIdx == index)
					return ReplaceInstUsesWith(ci, insertValue);
				else
				{
					// If we are getting a different index than what was set in the
					// insert.vector intrinsic. We can just set the input tuple to the one up
					// in the chain. extract.vector(insert.vector(InsertTuple, InsertValue,
					// InsertIndex), ExtractIndex)
					// --> extract.vector(InsertTuple, ExtractIndex)
					return ReplaceOperand(ci, 0, insertTuple);
				}
			}

			let dstTy = returnType.AsVector;
			let vecTy = vec.mType.AsVector;

			if ((dstTy != null) && (vecTy != null))
			{
				let dstEltCnt = dstTy.ElementCount;
				let vecEltCnt = vecTy.ElementCount;
				int idxN = (int)((ConstantInt)idx).ZExtValue;

				// Extracting the entirety of Vec is a nop.
				if (dstEltCnt == vecTy.ElementCount)
				{
					ReplaceInstUsesWith(ci, vec);
					return EraseInstFromFunction(ci);
				}

				// Only canonicalize to shufflevector if the destination vector and
				// Vec are fixed vectors.
				if (vecEltCnt.mScalable || dstEltCnt.mScalable)
					break;

				let mask = scope List<int32>();
				for (int i < (int)dstEltCnt.mCount)
					mask.Add((.)(idxN + i));

				let shuffle = mBuilder.CreateShuffleVector(vec, mask);
				return ReplaceInstUsesWith(ci, shuffle);
			}
		case .ExperimentalVpReverse:
			Value x = null;
			let vec = ii.GetOperand(0);
			let mask = ii.GetOperand(1);
			if (!Match(mask, m_AllOnes()))
				break;
			var evl = ii.GetOperand(2);
			// TODO: Canonicalize experimental.vp.reverse after unop/binops?
			// rev(unop rev(X)) --> unop X
			let oldUnOp = vec as Instruction;
			if ((oldUnOp != null) && (oldUnOp.mOpcode == .FNeg) && vec.HasOneUse &&
				Match(oldUnOp.GetOperand(0), m_Intrinsic(.ExperimentalVpReverse, m_Value(ref x), m_AllOnes(), m_Specific(evl))))
			{
				let newUnOp = new Instruction(oldUnOp.mOpcode, x.mType, x);
				newUnOp.CopyIRFlags(oldUnOp);
				if (oldUnOp.HasName)
					newUnOp.mName = new .(oldUnOp.Name);
				InsertNamed(newUnOp, ii.mParent, ii);
				return ReplaceInstUsesWith(ci, newUnOp);
			}
		case .VectorReduceOr, .VectorReduceAnd:
			// Canonicalize logical or/and reductions:
			// Or reduction for i1 is represented as:
			// %val = bitcast <ReduxWidth x i1> to iReduxWidth
			// %res = cmp ne iReduxWidth %val, 0
			// And reduction for i1 is represented as:
			// %val = bitcast <ReduxWidth x i1> to iReduxWidth
			// %res = cmp eq iReduxWidth %val, 11111
			let arg = ii.GetOperand(0);
			Value vect = null;

			if (let newOp = SimplifyReductionOperand(arg, true))
			{
				ReplaceUse(ii.GetOperandUse(0), newOp);
				return ii;
			}

			if (Match(arg, m_ZExtOrSExtOrSelf(m_Value(ref vect))))
			{
				if (let fTy = vect.mType.AsFixedVector)
				{
					if (fTy.ElementType == mBuilder.mContext.Int1Type)
					{
						Value res = mBuilder.CreateBitCast(vect, mBuilder.mContext.GetInt((int)fTy.NumElements));
						if (iid == .VectorReduceAnd)
							res = mBuilder.CreateICmpEQ(res, Constant.AllOnesValue(res.mType));
						else
							res = mBuilder.CreateIsNotNull(res);
						if (arg != vect)
							res = mBuilder.CreateCast(((Instruction)arg).mOpcode, res, ii.mType);
						return ReplaceInstUsesWith(ci, res);
					}
				}
			}
			fallthrough;
		case .VectorReduceAdd:
			if (iid == .VectorReduceAdd)
			{
				// Convert vector_reduce_add(ZExt(<n x i1>)) to
				// ZExtOrTrunc(ctpop(bitcast <n x i1> to in)).
				// Convert vector_reduce_add(SExt(<n x i1>)) to
				// -ZExtOrTrunc(ctpop(bitcast <n x i1> to in)).
				// Convert vector_reduce_add(<n x i1>) to
				// Trunc(ctpop(bitcast <n x i1> to in)).
				let arg = ii.GetOperand(0);
				Value vect = null;

				if (let newOp = SimplifyReductionOperand(arg, true))
				{
					ReplaceUse(ii.GetOperandUse(0), newOp);
					return ii;
				}

				if (Match(arg, m_ZExtOrSExtOrSelf(m_Value(ref vect))))
				{
					if (let fTy = vect.mType.AsFixedVector)
					{
						if (fTy.ElementType == mBuilder.mContext.Int1Type)
						{
							let v = mBuilder.CreateBitCast(vect, mBuilder.mContext.GetInt((int)fTy.NumElements));
							Value res = mBuilder.CreateUnaryIntrinsic(IntrinsicID.Ctpop, v);
							if (res.mType != ii.mType)
								res = mBuilder.CreateZExtOrTrunc(res, ii.mType);
							if ((arg != vect) && (((Instruction)arg).mOpcode == .SExt))
								res = mBuilder.CreateNeg(res);
							return ReplaceInstUsesWith(ci, res);
						}
					}
				}

				// vector.reduce.add.vNiM(splat(%x)) -> mul(%x, N)
				if (let splat = GetSplatValue(arg))
				{
					let vecToReduceCount = arg.mType.ElementCount;
					if (vecToReduceCount.IsFixed)
					{
						int vectorSize = (int)vecToReduceCount.mCount;
						return Instruction.CreateMul(splat, ConstantInt.Get(splat.mType, (uint64)vectorSize));
					}
				}
			}
			fallthrough;
		case .VectorReduceXor:
			if (iid == .VectorReduceXor)
			{
				// Exclusive disjunction reduction over the vector with
				// (potentially-extended) i1 element type is actually a
				// (potentially-extended) arithmetic `add` reduction over the original
				// non-extended value:
				//   vector_reduce_xor(?ext(<n x i1>))
				//     -->
				//   ?ext(vector_reduce_add(<n x i1>))
				let arg = ii.GetOperand(0);
				Value vect = null;

				if (let newOp = SimplifyReductionOperand(arg, true))
				{
					ReplaceUse(ii.GetOperandUse(0), newOp);
					return ii;
				}

				if (Match(arg, m_ZExtOrSExtOrSelf(m_Value(ref vect))))
				{
					if (let vTy = vect.mType.AsVector)
					{
						if (vTy.ElementType == mBuilder.mContext.Int1Type)
						{
							Value res = mBuilder.CreateAddReduce(vect);
							if (arg != vect)
								res = mBuilder.CreateCast(((Instruction)arg).mOpcode, res, ii.mType);
							return ReplaceInstUsesWith(ci, res);
						}
					}
				}
			}
			fallthrough;
		case .VectorReduceMul:
			if (iid == .VectorReduceMul)
			{
				// Multiplicative reduction over the vector with (potentially-extended)
				// i1 element type is actually a (potentially zero-extended)
				// logical `and` reduction over the original non-extended value:
				//   vector_reduce_mul(?ext(<n x i1>))
				//     -->
				//   zext(vector_reduce_and(<n x i1>))
				let arg = ii.GetOperand(0);
				Value vect = null;

				if (let newOp = SimplifyReductionOperand(arg, true))
				{
					ReplaceUse(ii.GetOperandUse(0), newOp);
					return ii;
				}

				if (Match(arg, m_ZExtOrSExtOrSelf(m_Value(ref vect))))
				{
					if (let vTy = vect.mType.AsVector)
					{
						if (vTy.ElementType == mBuilder.mContext.Int1Type)
						{
							Value res = mBuilder.CreateAndReduce(vect);
							if (res.mType != ii.mType)
								res = mBuilder.CreateZExt(res, ii.mType);
							return ReplaceInstUsesWith(ci, res);
						}
					}
				}
			}
			fallthrough;
		case .VectorReduceUmin, .VectorReduceUmax:
			if ((iid == .VectorReduceUmin) || (iid == .VectorReduceUmax))
			{
				// UMin/UMax reduction over the vector with (potentially-extended)
				// i1 element type is actually a (potentially-extended)
				// logical `and`/`or` reduction over the original non-extended value:
				//   vector_reduce_u{min,max}(?ext(<n x i1>))
				//     -->
				//   ?ext(vector_reduce_{and,or}(<n x i1>))
				let arg = ii.GetOperand(0);
				Value vect = null;

				if (let newOp = SimplifyReductionOperand(arg, true))
				{
					ReplaceUse(ii.GetOperandUse(0), newOp);
					return ii;
				}

				if (Match(arg, m_ZExtOrSExtOrSelf(m_Value(ref vect))))
				{
					if (let vTy = vect.mType.AsVector)
					{
						if (vTy.ElementType == mBuilder.mContext.Int1Type)
						{
							Value res = (iid == .VectorReduceUmin) ? mBuilder.CreateAndReduce(vect) : mBuilder.CreateOrReduce(vect);
							if (arg != vect)
								res = mBuilder.CreateCast(((Instruction)arg).mOpcode, res, ii.mType);
							return ReplaceInstUsesWith(ci, res);
						}
					}
				}
			}
			fallthrough;
		case .VectorReduceSmin, .VectorReduceSmax:
			if ((iid == .VectorReduceSmin) || (iid == .VectorReduceSmax))
			{
				// SMin/SMax reduction over the vector with (potentially-extended)
				// i1 element type is actually a (potentially-extended)
				// logical `and`/`or` reduction over the original non-extended value:
				//   vector_reduce_s{min,max}(<n x i1>)
				//     -->
				//   vector_reduce_{or,and}(<n x i1>)
				// and
				//   vector_reduce_s{min,max}(sext(<n x i1>))
				//     -->
				//   sext(vector_reduce_{or,and}(<n x i1>))
				// and
				//   vector_reduce_s{min,max}(zext(<n x i1>))
				//     -->
				//   zext(vector_reduce_{and,or}(<n x i1>))
				let arg = ii.GetOperand(0);
				Value vect = null;

				if (let newOp = SimplifyReductionOperand(arg, true))
				{
					ReplaceUse(ii.GetOperandUse(0), newOp);
					return ii;
				}

				if (Match(arg, m_ZExtOrSExtOrSelf(m_Value(ref vect))))
				{
					if (let vTy = vect.mType.AsVector)
					{
						if (vTy.ElementType == mBuilder.mContext.Int1Type)
						{
							// No extension counts as something other than zext.
							Opcode extOpc = (arg != vect) ? ((Instruction)arg).mOpcode : .SExt;
							Value res = ((iid == .VectorReduceSmin) == (extOpc == .ZExt)) ? mBuilder.CreateAndReduce(vect) :
								mBuilder.CreateOrReduce(vect);
							if (arg != vect)
								res = mBuilder.CreateCast(extOpc, res, ii.mType);
							return ReplaceInstUsesWith(ci, res);
						}
					}
				}
			}
			fallthrough;
		case .VectorReduceFmax, .VectorReduceFmin, .VectorReduceFadd, .VectorReduceFmul:
			bool canReorderLanes = ((iid != .VectorReduceFadd) && (iid != .VectorReduceFmul)) || ii.HasAllowReassoc;
			int argIdx = ((iid == .VectorReduceFadd) || (iid == .VectorReduceFmul)) ? 1 : 0;
			let arg = ii.GetOperand(argIdx);
			if (let newOp = SimplifyReductionOperand(arg, canReorderLanes))
			{
				ReplaceUse(ii.GetOperandUse(argIdx), newOp);
				return null;
			}
		case .IsFpclass:
			if (let inst = FoldIntrinsicIsFPClass(ii))
				return inst;
		case .ThreadlocalAddress:
			let minAlign = Local.GetKnownAlignment(ii.GetOperand(0), mLayout, ii, mAssumptions, mTree);
			let align = ii.RetAlign;
			if (minAlign > Math.Max(align, 1))
			{
				ii.AddRetAttr(.Alignment, minAlign);
				return ii;
			}
		case .Frexp:
			Value x = null;
			// The first result is idempotent with the added complication of the struct
			// return, and the second result is zero because the value is already
			// normalized.
			if (Match(ii.GetOperand(0), m_ExtractValue(m_Value(ref x))))
			{
				if (Match(x, m_Intrinsic(.Frexp, m_Value())))
				{
					x = mBuilder.CreateInsertValue(x, Constant.NullValue(ii.mType.mContained[1]), 1);
					return ReplaceInstUsesWith(ii, x);
				}
			}
		case .GetActiveLaneMask:
			APInt op0 = default;
			APInt op1 = default;
			if (Match(ii.GetOperand(0), m_StrictlyPositive(ref op0)) && Match(ii.GetOperand(1), m_APInt(ref op1)))
			{
				let opTy = ii.GetOperand(0).mType;
				return ReplaceInstUsesWith(ii,
					mBuilder.CreateIntrinsic(ii.mType, IntrinsicID.GetActiveLaneMask,
					scope Value[](Constant.NullValue(opTy), ConstantInt.Get(opTy, op1.USubSat(op0)))));
			}
		case .ExperimentalGetVectorLength:
			// get.vector.length(Cnt, MaxLanes) --> Cnt when Cnt <= MaxLanes
			int bitWidth = Math.Max(ii.GetOperand(0).mType.ScalarSizeInBits, ii.mType.ScalarSizeInBits);
			let cnt = (ComputeConstantRangeIncludingKnownBits(ii.GetOperand(0), false, mSQ.GetWithInstruction(ii))).ZExtOrTrunc(bitWidth);
			var maxLanes = ConstantRange(((ConstantInt)ii.GetOperand(1)).mValue.ZExtOrTrunc(cnt.BitWidth));
			if (((ConstantInt)ii.GetOperand(2)).mValue.IsOne)
				maxLanes = maxLanes.Multiply(GetVScaleRange(ii.Func, cnt.BitWidth));

			if (cnt.Icmp(.IULE, maxLanes))
				return ReplaceInstUsesWith(ii, mBuilder.CreateZExtOrTrunc(ii.GetOperand(0), ii.mType));
			return null;
		default:
			// Handle target specific intrinsics
			if ((mTarget != null) && mTarget.InstCombineIntrinsic(this, ii, let handled))
				return handled;
		}

		// Try to fold intrinsic into select/phi operands. This is legal if:
		//  * The intrinsic is speculatable.
		//  * The operand is one of the following:
		//    - a phi.
		//    - a select with a scalar condition.
		//    - a select with a vector condition and II is not a cross lane operation.
		if (IsSafeToSpeculativelyExecuteWithVariableReplaced(ci))
		{
			for (let op in ii.Args)
			{
				if (let sel = AsSelectInst(op))
				{
					bool isVectorCond = sel.GetOperand(0).mType.IsVector;
					if (isVectorCond && (!IsNotCrossLaneOperation(ii) || !ii.mType.IsVector))
						continue;
					// Don't replace a scalar select with a more expensive vector select if
					// we can't simplify both arms of the select.
					bool simplifyBothArms = !op.mType.IsVector && ii.mType.IsVector;
					if (let r = FoldOpIntoSelect(ii, sel, false, simplifyBothArms))
						return r;
				}
				if (let phi = op as PHINode)
				{
					if (let r = FoldOpIntoPhi(ii, phi))
						return r;
				}
			}
		}

		if (let shuf = FoldShuffledIntrinsicOperands(ii))
			return shuf;

		if (let reverse = FoldReversedIntrinsicOperands(ii))
			return ReplaceInstUsesWith(ii, reverse);

		if (let res = FoldIdempotentBinaryIntrinsicRecurrence(this, ii))
			return ReplaceInstUsesWith(ii, res);

		// Some intrinsics (like experimental_gc_statepoint) can be used in invoke
		// context, so it is handled in visitCallBase and we should trigger it.
		return VisitCallBase(ii);
	}

	static bool IsAtLeastOrStrongerThan(AtomicOrdering a, AtomicOrdering b)
	{
		// Acquire and release are not ordered.
		return (a >= b) && !((a == .Release) && (b == .Acquire));
	}

	// Fence instruction simplification
	public Instruction VisitFenceInst(MemoryInst fi)
	{
		let nfi = AsFenceInst(fi.mNext);
		// This check is solely here to handle arbitrary target-dependent syncscopes.
		// TODO: Can remove if does not matter in practice.
		if ((nfi != null) && fi.IsIdenticalTo(nfi))
			return EraseInstFromFunction(fi);

		// Returns true if FI1 is identical or stronger fence than FI2.
		bool IsIdenticalOrStrongerFence(Instruction first, Instruction second)
		{
			// Consider same scope, where scope is global or single-thread.
			let fi1 = (MemoryInst)first, fi2 = (MemoryInst)second;
			let scope_ = (fi1.mSyncScope != null) ? (StringView)fi1.mSyncScope : "";
			if ((scope_ != ((fi2.mSyncScope != null) ? (StringView)fi2.mSyncScope : "")) || ((scope_ != "") && (scope_ != "singlethread")))
				return false;

			return IsAtLeastOrStrongerThan(fi1.mOrdering, fi2.mOrdering);
		}
		if ((nfi != null) && IsIdenticalOrStrongerFence(nfi, fi))
			return EraseInstFromFunction(fi);

		if (let pfi = AsFenceInst(fi.mPrev))
		{
			if (IsIdenticalOrStrongerFence(pfi, fi))
				return EraseInstFromFunction(fi);
		}
		return null;
	}

	// InvokeInst simplification
	public Instruction VisitInvokeInst(CallBase ii)
	{
		return VisitCallBase(ii);
	}

	// CallBrInst simplification
	public Instruction VisitCallBrInst(CallBase cbi)
	{
		return VisitCallBase(cbi);
	}

	public Instruction TryOptimizeCall(CallBase ci)
	{
		if (ci.CalledFunction == null)
			return null;

		// Skip optimizing notail and musttail calls so
		// LibCallSimplifier::optimizeCall doesn't have to preserve those invariants.
		// LibCallSimplifier::optimizeCall should try to preserve tail calls though.
		if (ci.IsMustTailCall || ci.IsNoTailCall)
			return null;

		let simplifier = scope LibCallSimplifier(mLayout, mLibrary, mTree, mDomConditions, mAssumptions,
			scope (from, with) => { ReplaceInstUsesWith(from, with); }, scope (inst) => { EraseInstFromFunction(inst); });
		if (let with = simplifier.OptimizeCall(ci, mBuilder))
			return !ci.HasUses ? ci : ReplaceInstUsesWith(ci, with);

		if (let with = OptimizeModularFormat(ci, mBuilder))
			return (!ci.HasUses) ? ci : ReplaceInstUsesWith(ci, with);

		return null;
	}

	/// Try to optimize a call to the result of a ptrauth intrinsic, potentially
	/// into the ptrauth call bundle:
	/// - call(ptrauth.resign(p)), ["ptrauth"()] ->  call p, ["ptrauth"()]
	/// - call(ptrauth.sign(p)),   ["ptrauth"()] ->  call p
	/// as long as the key/discriminator are the same in sign and auth-bundle,
	/// and we don't change the key in the bundle (to a potentially-invalid key.)
	public Instruction FoldPtrAuthIntrinsicCallee(CallBase call)
	{
		let callee = call.Callee;
		let ipc = AsIntToPtrInst(callee);
		if ((ipc == null) || !ipc.IsNoopCast(mLayout))
			return null;

		let ii = AsIntrinsicInst(ipc.GetOperand(0));
		if (ii == null)
			return null;

		IntrinsicID iiid = ii.IntrinsicID;
		if ((iiid != .PtrauthResign) && (iiid != .PtrauthSign))
			return null;

		// Isolate the ptrauth bundle from the others.
		let ptrAuthBundleOrNone = call.GetOperandBundle("ptrauth");
		if (!ptrAuthBundleOrNone.HasValue)
			return null;
		let key = call.GetBundleInput(ptrAuthBundleOrNone.Value, 0), discriminator = call.GetBundleInput(ptrAuthBundleOrNone.Value, 1);

		// The key and discriminator the result was signed with should match the bundle.
		bool isResign = iiid == .PtrauthResign;
		if ((ii.GetOperand(isResign ? 3 : 1) != key) || (ii.GetOperand(isResign ? 4 : 2) != discriminator))
			return null;
		// Resign input (auth) key should also match: we can't change the key on
		// the new call we're generating, because we don't know what keys are valid.
		if (isResign && (ii.GetOperand(1) != key))
			return null;

		// call(ptrauth.sign(p)), ["ptrauth"()] ->  call p
		// Non-ptrauth indirect calls are undesirable, but so is ptrauth.sign.
		let newCallee = mBuilder.CreateBitOrPointerCast(ii.GetOperand(0), callee.mType);
		let newCall = call.CloneWithoutBundle("ptrauth");
		if (isResign)
			newCall.AddBundle("ptrauth", scope Value[](ii.GetOperand(1), ii.GetOperand(2)));
		newCall.SetOperand(newCall.NumOperands - 1, newCallee);
		return newCall;
	}

	/// Try to optimize a call to a ptrauth constant, into its ptrauth bundle:
	///   call(ptrauth(f)), ["ptrauth"()] ->  call f
	/// as long as the key/discriminator are the same in constant and bundle.
	public Instruction FoldPtrAuthConstantCallee(CallBase call)
	{
		let cpa = call.Callee as ConstantPtrAuth;
		if (cpa == null)
			return null;

		let calleeF = cpa.GetOperand(0) as IRFunction;
		// If the ptrauth constant isn't based on a function pointer, bail out.
		if (calleeF == null)
			return null;

		// Inspect the call ptrauth bundle to check it matches the ptrauth constant.
		let pab = call.GetOperandBundle("ptrauth");
		if (!pab.HasValue)
			return null;

		let key = call.GetBundleInput(pab.Value, 0);
		let discriminator = call.GetBundleInput(pab.Value, 1);

		// If the bundle doesn't match, this is probably going to fail to auth.
		if (!CallBase.IsPtrAuthCompatible(cpa, key, discriminator, mLayout))
			return null;

		// If the bundle matches the constant, proceed in making this a direct call.
		let newCall = call.CloneWithoutBundle("ptrauth");
		newCall.SetOperand(newCall.NumOperands - 1, calleeF);
		return newCall;
	}

	public bool AnnotateAnyAllocSite(CallBase call, TargetLibraryInfo tli)
	{
		// Note: We only handle cases which can't be driven from generic attributes
		// here.  So, for example, nonnull and noalias (which are common properties
		// of some allocation functions) are expected to be handled via annotation
		// of the respective allocator declaration with generic attributes.
		bool changed = false;

		if (!call.mType.IsPointer)
			return changed;

		if (MemoryBuiltins.GetAllocSize(call, tli, let size) && !size.IsZero)
		{
			// TODO: We really should just emit deref_or_null here and then
			// let the generic inference code combine that with nonnull.
			if (call.HasRetAttr(.NonNull))
			{
				changed = !call.HasRetAttr(.Dereferenceable);
				call.AddRetAttr(.Dereferenceable, size.LimitedValue());
			}
			else
			{
				changed = !call.HasRetAttr(.DereferenceableOrNull);
				call.AddRetAttr(.DereferenceableOrNull, size.LimitedValue());
			}
		}

		// Add alignment attribute if alignment is a power of two constant.
		let alignment = MemoryBuiltins.GetAllocAlignment(call, tli);
		if (alignment == null)
			return changed;

		let alignOpC = alignment as ConstantInt;
		if ((alignOpC != null) && alignOpC.mValue.ULt(((uint64)1) << cMaxAlignmentExponent))
		{
			uint64 alignmentVal = alignOpC.ZExtValue;
			if (MathExtras.IsPowerOf2(alignmentVal))
			{
				let existingAlign = Math.Max(call.RetAlign, 1);
				let newAlign = alignmentVal;
				if (newAlign > existingAlign)
				{
					call.AddRetAttr(.Alignment, newAlign);
					changed = true;
				}
			}
		}
		return changed;
	}

	/// Improvements for call, callbr and invoke instructions.
	public Instruction VisitCallBase(CallBase call)
	{
		var call;
		bool changed = AnnotateAnyAllocSite(call, mLibrary);

		// Mark any parameters that are known to be non-null with the nonnull
		// attribute.  This is helpful for inlining calls to functions with null
		// checks on their arguments.
		let argNos = scope List<int>();
		int argNo = 0;

		for (let v in call.Args)
		{
			if (v.mType.IsPointer)
			{
				// Simplify the nonnull operand if the parameter is known to be nonnull.
				// Otherwise, try to infer nonnull for it.
				bool hasDereferenceable = call.GetParamDereferenceableBytes(argNo) > 0;
				if (call.ParamHasAttr(argNo, .NonNull) || (hasDereferenceable && !IRFunction.IsNullPointerDefined(call.Func, v.mType.AddressSpace)))
				{
					if (let res = SimplifyNonNullOperand(v, hasDereferenceable))
					{
						ReplaceOperand(call, argNo, res);
						changed = true;
					}
				}
				else if (ValueTracking.IsKnownNonZero(v, SimplifyQuery.GetWithInstruction(call)))
					argNos.Add(argNo);
			}
			argNo++;
		}

		if (!argNos.IsEmpty)
		{
			for (let index in argNos)
				call.AddParamAttr(index, .NonNull);
			changed = true;
		}

		// If the callee is a pointer to a function, attempt to move any casts to the
		// arguments of the call/callbr/invoke.
		let callee = call.Callee;
		let calleeF = callee as IRFunction;
		if (((calleeF == null) || (calleeF.mValueType != call.mFunctionType)) && TransformConstExprCastCall(call))
			return null;

		if (calleeF != null)
		{
			// Remove the convergent attr on calls when the callee is not convergent.
			if (call.IsConvergent && !calleeF.HasFnAttribute(.Convergent) && !calleeF.IsIntrinsic)
			{
				call.RemoveFnAttr(.Convergent);
				return call;
			}

			// If the call and callee calling conventions don't match, and neither one
			// of the calling conventions is compatible with C calling convention
			// this call must be unreachable, as the call is undefined.
			if ((calleeF.mCallingConv != call.mCallingConv) &&
				!((calleeF.mCallingConv == CallingConv.cC) && TargetLibraryInfo.IsCallingConvCCompatible(call)) &&
				!((call.mCallingConv == CallingConv.cC) &&
				TargetLibraryInfo.IsCallingConvCCompatible(calleeF.mCallingConv, .(calleeF.mModule.mTargetTriple), calleeF.mValueType)) &&
				!calleeF.IsDeclaration)
			{
				// Only do this for calls to a function with a body.  A prototype may
				// not actually end up matching the implementation's calling conv for a
				// variety of reasons (e.g. it may be written in assembly).
				let oldCall = call;
				CreateNonTerminatorUnreachable(oldCall);
				// If OldCall does not return void then replaceInstUsesWith poison.
				// This allows ValueHandlers and custom metadata to adjust itself.
				if (!oldCall.mType.IsVoid)
					ReplaceInstUsesWith(oldCall, PoisonValue.Get(oldCall.mType));
				if (IsCallInst(oldCall))
					return EraseInstFromFunction(oldCall);

				// We cannot remove an invoke or a callbr, because it would change thexi
				// CFG, just change the callee to a null pointer.
				oldCall.mFunctionType = calleeF.mValueType;
				oldCall.SetOperand(oldCall.NumOperands - 1, Constant.NullValue(calleeF.mType));
				return null;
			}
		}

		// Calling a null function pointer is undefined if a null address isn't
		// dereferenceable.
		if (((callee is ConstantPointerNull) && !IRFunction.IsNullPointerDefined(call.Func)) || (callee is UndefValue))
		{
			// If Call does not return void then replaceInstUsesWith poison.
			// This allows ValueHandlers and custom metadata to adjust itself.
			if (!call.mType.IsVoid)
				ReplaceInstUsesWith(call, PoisonValue.Get(call.mType));

			if (call.IsTerminator)
			{
				// Can't remove an invoke or callbr because we cannot change the CFG.
				return null;
			}

			// This instruction is not reachable, just remove it.
			CreateNonTerminatorUnreachable(call);
			return EraseInstFromFunction(call);
		}

		if (let ii = FindInitTrampoline(callee))
			return TransformCallThroughTrampoline(call, ii);

		// Combine calls involving pointer authentication intrinsics.
		if (let newCall = FoldPtrAuthIntrinsicCallee(call))
			return newCall;

		// Combine calls to ptrauth constants.
		if (let newCall = FoldPtrAuthConstantCallee(call))
			return newCall;

		if ((callee is InlineAsm) && !call.DoesNotThrow)
		{
			let ia = (InlineAsm)callee;
			if (!ia.mCanThrow)
			{
				// Normal inline asm calls cannot throw - mark them
				// 'nounwind'.
				call.AddFnAttr(.NoUnwind);
				changed = true;
			}
		}

		// Try to optimize the call if possible, we require DataLayout for most of
		// this.  None of these calls are seen as possibly dead so go ahead and
		// delete the instruction now.
		if (let ci = AsCallInst(call))
		{
			let inst = TryOptimizeCall(ci);
			// If we changed something return the result, etc. Otherwise let
			// the fallthrough check.
			if (inst != null)
				return EraseInstFromFunction(inst);
		}

		if ((call.HasUses) && !call.IsMustTailCall)
		{
			if (let returnedArg = call.ReturnedArgOperand)
			{
				let callTy = call.mType;
				let retArgTy = returnedArg.mType;
				if (Verifier.CanLosslesslyBitCast(retArgTy, callTy))
					return ReplaceInstUsesWith(call, mBuilder.CreateBitOrPointerCast(returnedArg, callTy));
			}
		}

		// Drop unnecessary callee_type metadata from calls that were converted
		// into direct calls.
		if ((call.GetMetadata((int)MDKind.CalleeType) != null) && !call.IsIndirectCall)
		{
			call.SetMetadata((int)MDKind.CalleeType, null);
			changed = true;
		}

		// Drop unnecessary kcfi operand bundles from calls that were converted
		// into direct calls.
		if ((call.GetOperandBundle("kcfi") != null) && !call.IsIndirectCall)
			return call.CloneWithoutBundle("kcfi");

		if (MemoryBuiltins.IsRemovableAlloc(call, mLibrary))
			return VisitAllocSite(call);

		// Handle intrinsics which can be used in both call and invoke context.
		switch (call.IntrinsicID)
		{
		case .ExperimentalGcStatepoint:
			let gcsp = call;
			let relocates = GetGCRelocates(gcsp, .. scope .());
			let liveGcValues = scope HashSet<Value>();
			for (let reloc in relocates)
			{
				let gcr = reloc;

				// Remove the relocation if unused.
				if (!gcr.HasUses)
				{
					EraseInstFromFunction(gcr);
					continue;
				}

				let derivedPtr = gcr.DerivedPtr;
				let basePtr = gcr.BasePtr;

				// Undef is undef, even after relocation.
				if ((derivedPtr is UndefValue) || (basePtr is UndefValue))
				{
					ReplaceInstUsesWith(gcr, UndefValue.Get(gcr.mType));
					EraseInstFromFunction(gcr);
					continue;
				}

				if (let pt = gcr.mType.AsPointer)
				{
					// The relocation of null will be null for most any collector.
					// TODO: provide a hook for this in GCStrategy.  There might be some
					// weird collector this property does not hold for.
					if (derivedPtr is ConstantPointerNull)
					{
						// Use null-pointer of gc_relocate's type to replace it.
						ReplaceInstUsesWith(gcr, ConstantPointerNull.Get(pt));
						EraseInstFromFunction(gcr);
						continue;
					}

					// isKnownNonNull -> nonnull attribute
					if (!gcr.HasRetAttr(.NonNull) && ValueTracking.IsKnownNonZero(derivedPtr, SimplifyQuery.GetWithInstruction(call)))
					{
						gcr.AddRetAttr(.NonNull);
						// We discovered new fact, re-check users.
						mWorklist.PushUsersToWorkList(gcr);
					}
				}

				// If we have two copies of the same pointer in the statepoint argument
				// list, canonicalize to one.  This may let us common gc.relocates.
				if ((basePtr == derivedPtr) && (gcr.GetOperand(1) != gcr.GetOperand(2)))
				{
					gcr.SetOperand(2, ConstantInt.Get(gcr.GetOperand(2).mType, ((ConstantInt)gcr.GetOperand(1)).ZExtValue));
				}

				// TODO: bitcast(relocate(p)) -> relocate(bitcast(p))
				// Canonicalize on the type from the uses to the defs
				// TODO: relocate((gep p, C, C2, ...)) -> gep(relocate(p), C, C2, ...)
				liveGcValues.Add(basePtr);
				liveGcValues.Add(derivedPtr);
			}
			let bundle = gcsp.GetOperandBundle("gc-live");
			int numOfGCLives = liveGcValues.Count;
			if (!bundle.HasValue || (numOfGCLives == bundle.Value.mCount))
				break;
			// We can reduce the size of gc live bundle.
			let val2Idx = scope Dictionary<Value, int>();
			let newLiveGc = scope List<Value>();
			for (int i < bundle.Value.mCount)
			{
				let v = gcsp.GetBundleInput(bundle.Value, i);
				if (val2Idx.ContainsKey(v))
					continue;
				if (liveGcValues.Contains(v))
				{
					val2Idx[v] = newLiveGc.Count;
					newLiveGc.Add(v);
				}
				else
					val2Idx[v] = numOfGCLives;
			}
			// Update all gc.relocates
			for (let gcr in GetGCRelocates(gcsp, .. scope .()))
			{
				let basePtr = gcr.BasePtr;
				let opIntTy1 = gcr.GetOperand(1).mType;
				gcr.SetOperand(1, ConstantInt.Get(opIntTy1, (uint64)val2Idx[basePtr]));
				let derivedPtr = gcr.DerivedPtr;
				let opIntTy2 = gcr.GetOperand(2).mType;
				gcr.SetOperand(2, ConstantInt.Get(opIntTy2, (uint64)val2Idx[derivedPtr]));
			}
			// Create new statepoint instruction.
			let result = call.CloneWithoutBundle("gc-live");
			result.AddBundle("gc-live", newLiveGc);
			return result;
		default:
			break;
		}

		return changed ? call : null;
	}

	/// The relocates of a statepoint, including those on the exceptional path of an invoke.
	static void GetGCRelocates(CallBase statepoint, List<CallBase> result)
	{
		void AddUsers(Value token)
		{
			for (let user in token.Users)
			{
				if (let relocate = AsGCRelocateInst(user))
					result.Add(relocate);
			}
		}
		AddUsers(statepoint);
		if (statepoint.mOpcode == .Invoke)
		{
			for (let inst in statepoint.UnwindDest.Instructions)
			{
				if (inst is LandingPadInst)
				{
					AddUsers(inst);
					break;
				}
			}
		}
	}

	static bool HasTypeIncompatible(AttributeSet set, IRType type, bool safeToDrop = true)
	{
		if (set == null)
			return false;
		for (let attr in set.mAttrs)
		{
			if (Verifier.IsTypeIncompatible(attr, type, safeToDrop, true))
				return true;
		}
		return false;
	}

	static bool HasAttrSomewhere(AttributeList attributes, AttrKind kind, out int param)
	{
		param = -1;
		if (attributes.HasFn(kind) || attributes.HasRet(kind))
			return true;
		for (int i < attributes.mParams.Count)
		{
			if (attributes.HasParam(i, kind))
			{
				param = i;
				return true;
			}
		}
		return false;
	}

	static bool HasNoAttributes(AttributeList attributes)
	{
		if ((attributes.mFn != null) || (attributes.mRet != null))
			return false;
		for (let set in attributes.mParams)
		{
			if (set != null)
				return false;
		}
		return true;
	}

	/// If the callee is a constexpr cast of a function, attempt to move the cast to
	/// the arguments of the call/invoke.
	/// CallBrInst is not supported.
	public bool TransformConstExprCastCall(CallBase call)
	{
		let callee = call.Callee.StripPointerCasts() as IRFunction;
		if (callee == null)
			return false;

		// Don't perform the transform for declarations, which may not be fully
		// accurate. For example, void @foo() is commonly used as a placeholder for
		// unknown prototypes.
		if (callee.IsDeclaration)
			return false;

		// If this is a call to a thunk function, don't remove the cast. Thunks are
		// used to transparently forward all incoming parameters and outgoing return
		// values, so it's important to leave the cast in place.
		if (callee.HasFnAttribute("thunk"))
			return false;

		// If this is a call to a naked function, the assembly might be
		// using an argument, or otherwise rely on the frame layout,
		// the function prototype will mismatch.
		if (callee.HasFnAttribute(.Naked))
			return false;

		// If this is a musttail call, the callee's prototype must match the caller's
		// prototype with the exception of pointee types. The code below doesn't
		// implement that, so we can't do this transform.
		// TODO: Do the transform if it only requires adding pointer casts.
		if (call.IsMustTailCall)
			return false;

		let caller = call;
		let callerPAL = call.mAttributes;

		// Okay, this is a cast from a function to a different type.  Unless doing so
		// would cause a type conversion of one of our arguments, change this call to
		// be a direct call with arguments casted to the appropriate types.
		let ft = callee.mValueType;
		let oldRetTy = caller.mType;
		let newRetTy = ft.ReturnType;

		// Check to see if we are changing the return type...
		if (oldRetTy != newRetTy)
		{
			if (newRetTy.IsStruct)
				return false;

			// TODO: Handle multiple return values.
			if (!Instruction.IsBitOrNoopPointerCastable(newRetTy, oldRetTy, mLayout))
			{
				if (caller.HasUses)
					return false;
				// Cannot transform this return value.
			}

			// Attribute not compatible with transformed value.
			if (caller.HasUses && HasTypeIncompatible(callerPAL.mRet, newRetTy))
				return false;

			// If the callbase is an invoke instruction, and the return value is
			// used by a PHI node in a successor, we cannot change the return type of
			// the call because there is no place to put the cast instruction (without
			// breaking the critical edge).  Bail out in this case.
			if (caller.HasUses)
			{
				BasicBlock phisNotSupportedBlock = null;
				if (let ii = AsInvokeInst(caller))
					phisNotSupportedBlock = ii.NormalDest;
				if (phisNotSupportedBlock != null)
				{
					for (let u in caller.Users)
					{
						if (let pn = u as PHINode)
						{
							if (pn.mParent == phisNotSupportedBlock)
								return false;
						}
					}
				}
			}
		}

		int numActualArgs = call.mNumArgs;
		int numCommonArgs = Math.Min(ft.NumParams, numActualArgs);

		// Prevent us turning:
		// declare void @takes_i32_inalloca(i32* inalloca)
		//  call void bitcast (void (i32*)* @takes_i32_inalloca to void (i32)*)(i32 0)
		//
		// into:
		//  call void @takes_i32_inalloca(i32* null)
		//
		//  Similarly, avoid folding away bitcasts of byval calls.
		if (HasAttrSomewhere(callee.mAttributes, .InAlloca, ?) || HasAttrSomewhere(callee.mAttributes, .Preallocated, ?))
			return false;

		for (int i < numCommonArgs)
		{
			let paramTy = ft.GetParam(i);

			// Cannot transform this parameter value.
			if (!Instruction.IsBitOrNoopPointerCastable(call.GetOperand(i).mType, paramTy, mLayout))
				return false;

			// Check if there are any incompatible attributes we cannot drop safely.
			if (HasTypeIncompatible(callerPAL.GetParam(i), paramTy, false))
				return false;

			// Attribute not compatible with transformed value.
			if (call.ParamHasAttr(i, .InAlloca) || callerPAL.HasParam(i, .Preallocated))
				return false;

			// Cannot transform to and from inalloca/preallocated.
			if (callerPAL.HasParam(i, .SwiftError))
				return false;

			if (callerPAL.HasParam(i, .ByVal) != callee.mAttributes.HasParam(i, .ByVal))
				return false;
			// Cannot transform to or from byval.
		}

		if ((ft.NumParams < numActualArgs) && ft.mVarArg && !HasNoAttributes(callerPAL))
		{
			// In this case we have more arguments than the new function type, but we
			// won't be dropping them.  Check that these extra arguments have attributes
			// that are compatible with being a vararg call argument.
			if (HasAttrSomewhere(callerPAL, .StructRet, let sRetIdx) && (sRetIdx >= ft.NumParams))
				return false;
		}

		// Okay, we decided that this is a safe thing to do: go ahead and start
		// inserting cast instructions as necessary.
		let args = scope List<Value>();
		let argAttrs = scope List<AttributeSet>();
		args.Reserve(numActualArgs);
		argAttrs.Reserve(numActualArgs);

		// If the return value is not being used, the type may not be compatible
		// with the existing attributes.  Wipe out any problematic attributes.
		let ctx = call.Context;
		let rAttrs = Verifier.WithoutTypeIncompatible(callerPAL.mRet, newRetTy, true, ctx);

		for (int i < numCommonArgs)
		{
			let paramTy = ft.GetParam(i);

			var newArg = call.GetOperand(i);
			if (newArg.mType != paramTy)
				newArg = mBuilder.CreateBitOrPointerCast(newArg, paramTy);
			args.Add(newArg);

			// Add any parameter attributes except the ones incompatible with the new
			// type. Note that we made sure all incompatible ones are safe to drop.
			argAttrs.Add(Verifier.WithoutTypeIncompatible(callerPAL.GetParam(i), paramTy, false, ctx));
		}

		// If the function takes more arguments than the call was taking, add them
		// now.
		for (int i = numCommonArgs; i != ft.NumParams; i++)
		{
			args.Add(Constant.NullValue(ft.GetParam(i)));
			argAttrs.Add(null);
		}

		// If we are removing arguments to the function, emit an obnoxious warning.
		if (ft.NumParams < numActualArgs)
		{
			// TODO: if (!FT->isVarArg()) this call may be unreachable. PR14722
			if (ft.mVarArg)
			{
				// Add all of the arguments in their promoted form to the arg list.
				for (int i = ft.NumParams; i < numActualArgs; i++)
				{
					var newArg = call.GetOperand(i);
					if (newArg.mType.IsInteger && (newArg.mType.BitWidth < 32))
					{
						// Must promote to pass through va_arg area!
						newArg = mBuilder.CreateCast(.ZExt, newArg, ctx.Int32Type);
					}
					args.Add(newArg);

					// Add any parameter attributes.
					argAttrs.Add(callerPAL.GetParam(i));
				}
			}
		}

		let newCall = caller.CreateLike(ft, callee, args);
		newCall.CopyOperandBundles(caller);
		mBuilder.Insert(newCall);
		// Void type should not have a name.
		if (!newRetTy.IsVoid)
			newCall.TakeName(caller);
		newCall.mAttributes.mFn = callerPAL.mFn;
		newCall.mAttributes.mRet = rAttrs;
		newCall.mAttributes.mParams.AddRange(argAttrs);

		// Preserve prof metadata if any.
		newCall.CopyMetadata(caller, .Prof);

		// Insert a cast of the return type as necessary.
		Instruction nv = newCall;
		if ((oldRetTy != nv.mType) && (caller.HasUses))
		{
			nv = Instruction.CreateBitOrPointerCast(newCall, oldRetTy);
			nv.DebugLoc = caller.DebugLoc;

			InsertNewInstBefore(nv, newCall.InsertionPointAfterDef);
			mWorklist.PushUsersToWorkList(caller);
		}

		if (caller.HasUses)
			ReplaceInstUsesWith(caller, nv);
		else if (oldRetTy == nv.mType)
			// The inliner wants to know what became of an indirect call.
			caller.Context.NotifyHandles(caller, nv);

		EraseInstFromFunction(caller);
		return true;
	}

	/// Turn a call to a function created by init_trampoline / adjust_trampoline
	/// intrinsic pair into a direct call to the underlying function.
	public Instruction TransformCallThroughTrampoline(CallBase call, CallBase tramp)
	{
		var call;
		let fTy = call.mFunctionType;
		let attrs = call.mAttributes;

		// If the call already has the 'nest' attribute somewhere then give up -
		// otherwise 'nest' would occur twice after splicing in the chain.
		if (HasAttrSomewhere(attrs, .Nest, ?))
			return null;

		let nestF = (IRFunction)tramp.GetOperand(1).StripPointerCasts();
		let nestFTy = nestF.mValueType;

		// Look for a parameter marked with the 'nest' attribute.
		int nestArgNo = 0;
		while ((nestArgNo < nestFTy.NumParams) && !nestF.mAttributes.HasParam(nestArgNo, .Nest))
			nestArgNo++;
		if (nestArgNo < nestFTy.NumParams)
		{
			let nestTy = nestFTy.GetParam(nestArgNo);

			// Insert the nest argument into the call argument list, which may
			// mean appending it.  Likewise for attributes.
			let newArgs = scope List<Value>();
			let newArgAttrs = scope List<AttributeSet>();
			for (int argNo = 0; ; argNo++)
			{
				if (argNo == nestArgNo)
				{
					// Add the chain argument and attributes.
					var nestVal = tramp.GetOperand(2);
					if (nestVal.mType != nestTy)
						nestVal = mBuilder.CreateBitCast(nestVal, nestTy, "nest");
					newArgs.Add(nestVal);
					newArgAttrs.Add(nestF.mAttributes.GetParam(nestArgNo));
				}
				if (argNo == call.mNumArgs)
					break;

				// Add the original argument and attributes.
				newArgs.Add(call.GetOperand(argNo));
				newArgAttrs.Add(attrs.GetParam(argNo));
			}

			// The trampoline may have been bitcast to a bogus type (FTy).
			// Handle this by synthesizing a new function type, equal to FTy
			// with the chain parameter inserted.
			let newTypes = scope List<IRType>();
			for (int argNo = 0; ; argNo++)
			{
				if (argNo == nestArgNo)
					newTypes.Add(nestTy);
				if (argNo == fTy.NumParams)
					break;
				newTypes.Add(fTy.GetParam(argNo));
			}

			// Replace the trampoline call with a direct call.  Let the generic
			// code sort out any function type mismatches.
			let newFTy = call.Context.GetFunction(fTy.ReturnType, newTypes, fTy.mVarArg);
			let newCaller = call.CreateLike(newFTy, nestF, newArgs);
			newCaller.CopyOperandBundles(call);
			newCaller.mAttributes.mFn = attrs.mFn;
			newCaller.mAttributes.mRet = attrs.mRet;
			newCaller.mAttributes.mParams.AddRange(newArgAttrs);
			newCaller.DebugLoc = call.DebugLoc;
			return newCaller;
		}

		// Replace the trampoline call with a direct call.  Since there is no 'nest'
		// parameter, there is no need to adjust the argument list.  Let the generic
		// code sort out any function type mismatches.
		call.SetOperand(call.NumOperands - 1, nestF);
		return call;
	}
}
