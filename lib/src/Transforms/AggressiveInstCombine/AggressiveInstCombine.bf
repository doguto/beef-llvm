// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/AggressiveInstCombine/AggressiveInstCombine.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.AggressiveInstCombine;

/// Folds patterns that are too expensive or too rare for instcombine.
class AggressiveInstCombinePass : FunctionPass
{
	const String cName = "aggressive-instcombine";

	DataLayout mLayout;
	TargetTransformInfo mTarget;
	TargetLibraryInfo mLibrary;
	AssumptionCache mAssumptions;
	DominatorTree mTree;
	AAResults mAA;
	bool mChangedCFG;
	int mMaxScannedInstrs, mStrNCmpThreshold, mMemChrThreshold;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mLayout = func.mModule.mDataLayout;
		mTarget = analyses.Get<TargetTransformInfo>(func);
		mLibrary = analyses.Get<TargetLibraryInfo>(func);
		mAssumptions = analyses.Get<AssumptionCache>(func);
		mTree = analyses.Get<DominatorTree>(func);
		mAA = analyses.Get<AAResults>(func);
		mChangedCFG = false;
		mMaxScannedInstrs = analyses.GetOption("aggressive-instcombine-max-scan-instrs", 64);
		mStrNCmpThreshold = analyses.GetOption("strncmp-inline-threshold", 3);
		mMemChrThreshold = analyses.GetOption("memchr-inline-threshold", 3);

		bool changed = scope TruncInstCombine(mAssumptions, mLibrary, mLayout, mTree).Run(func);
		changed |= FoldUnusualPatterns(func);
		if (!changed)
			return .All();
		return mChangedCFG ? PreservedAnalyses.None().Preserve<DominatorTree>() : .CFG();
	}

	bool FoldUnusualPatterns(IRFunction func)
	{
		bool changed = false;
		// Blocks may be split.
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			if (!mTree.IsReachable(block))
				continue;
			// From the end, so that the last instruction of a pattern is seen first
			Instruction previous;
			for (var inst = block.mLast; inst != null; inst = previous)
			{
				previous = inst.mPrev;
				changed |= FoldAnyOrAllBitsSet(inst);
				changed |= FoldGuardedFunnelShift(inst);
				changed |= RecognizePopCount(inst);
				changed |= FoldFPToSat(inst);
				changed |= RecognizeTableBasedCttz(inst);
				changed |= FoldConsecutiveLoads(inst);
				changed |= FoldPatternedLoads(inst);
				changed |= FoldICmpOrChain(inst);
				changed |= scope MulHighMatcher(inst).Fold();
				changed |= FoldLibCalls(inst);
			}
			changed |= FoldConsecutiveStores(block);
		}
		if (changed)
		{
			for (let block in func.Blocks)
				Local.SimplifyInstructionsInBlock(block);
		}
		return changed;
	}

	// Funnel shifts

	/// Fshl or Fshr, or null
	static IntrinsicID? MatchFunnelShift(Value value, out Value first, out Value second, out Value amount)
	{
		first = null;
		second = null;
		amount = null;
		let width = (uint64)value.mType.ScalarSizeInBits;
		// fshl(ShVal0, ShVal1, ShAmt) == (ShVal0 << ShAmt) | (ShVal1 >> (Width -ShAmt))
		if (Match(value, m_OneUse(m_c_Or(m_Shl(m_Value(ref first), m_Value(ref amount)),
			m_LShr(m_Value(ref second), m_Sub(m_SpecificInt(width), m_Deferred(ref amount)))))))
			return IntrinsicID.Fshl;
		// fshr(ShVal0, ShVal1, ShAmt) == (ShVal0 >> ShAmt) | (ShVal1 << (Width - ShAmt))
		if (Match(value, m_OneUse(m_c_Or(m_Shl(m_Value(ref first), m_Sub(m_SpecificInt(width), m_Value(ref amount))),
			m_LShr(m_Value(ref second), m_Deferred(ref amount))))))
			return IntrinsicID.Fshr;
		return null;
	}

	/// Match a pattern for a bitwise funnel/rotate operation that partially guards against undefined behavior by branching
	/// around the funnel-shift/rotation when the shift amount is 0.
	bool FoldGuardedFunnelShift(Instruction inst)
	{
		if ((inst.mOpcode != .PHI) || (((PHINode)inst).NumIncoming != 2))
			return false;
		// As with the one-use checks below, this is not strictly necessary, but we are being cautious to avoid potential perf regressions.
		let width = inst.mType.ScalarSizeInBits;
		if ((width == 0) || ((width & (width - 1)) != 0))
			return false;
		let phi = (PHINode)inst;
		// One phi operand must be a funnel/rotate operation, and the other phi operand must be the source value of that.
		int funnel = 0, guard = 1;
		Value first, second, amount;
		var id = MatchFunnelShift(phi.GetIncomingValue(0), out first, out second, out amount);
		if (!id.HasValue || (((id.Value == .Fshl) ? first : second) != phi.GetIncomingValue(1)))
		{
			id = MatchFunnelShift(phi.GetIncomingValue(1), out first, out second, out amount);
			if (!id.HasValue || (((id.Value == .Fshl) ? first : second) != phi.GetIncomingValue(0)))
				return false;
			funnel = 1;
			guard = 0;
		}
		// The incoming block with our source operand is the "guard" block. That must contain a cmp+branch to avoid the
		// funnel/rotate when the shift amount is equal to 0. The other incoming block is the block with the funnel/rotate.
		let guardBlock = phi.GetIncomingBlock(guard), funnelBlock = phi.GetIncomingBlock(funnel);
		let terminator = guardBlock.Terminator;
		// Ensure that the shift values dominate each block.
		if (!mTree.Dominates(first, terminator) || !mTree.Dominates(second, terminator))
			return false;
		let block = phi.mParent;
		if (!Match(terminator, m_Br(m_SpecificICmp(CmpPredicate.IEQ, m_Specific(amount), m_ZeroInt()), m_SpecificBB(block), m_SpecificBB(funnelBlock))))
			return false;
		let builder = scope FoldingBuilder(block.FirstInsertionPoint);
		let isLeft = id.Value == .Fshl;
		// If this is not a rotate then the select was blocking poison from the 'shift-by-zero' non-TVal, but a funnel shift won't - so freeze it.
		if (first != second)
		{
			if (isLeft && !ValueTracking.IsGuaranteedNotToBePoison(second))
				second = builder.CreateFreeze(second);
			else if (!isLeft && !ValueTracking.IsGuaranteedNotToBePoison(first))
				first = builder.CreateFreeze(first);
		}
		phi.ReplaceAllUsesWith(builder.CreateIntrinsic(id.Value, scope IRType[](phi.mType), scope Value[](first, second, amount)));
		return true;
	}

	// Bit tests

	/// The bits that a chain of and or or takes from one value.
	struct MaskOps
	{
		public Value mRoot;
		public APInt mMask;
		public bool mMatchAnd;
		public bool mFoundAnd1;
	}

	/// This is a recursive helper for FoldAnyOrAllBitsSet() that walks through a chain of 'and' or 'or' instructions looking for shift ops of a
	/// common source value.
	static bool MatchAndOrChain(Value value, ref MaskOps ops)
	{
		Value a = null, b = null;
		if (ops.mMatchAnd)
		{
			// Recurse through a chain of 'and' operands. This requires an extra check vs. the 'or' matcher: we must find an "and X, 1"
			// instruction somewhere in the chain to know that all of the high bits are cleared.
			if (Match(value, m_And(m_Value(ref a), m_One())))
			{
				ops.mFoundAnd1 = true;
				return MatchAndOrChain(a, ref ops);
			}
			if (Match(value, m_And(m_Value(ref a), m_Value(ref b))))
				return MatchAndOrChain(a, ref ops) && MatchAndOrChain(b, ref ops);
		}
		else if (Match(value, m_Or(m_Value(ref a), m_Value(ref b))))
			return MatchAndOrChain(a, ref ops) && MatchAndOrChain(b, ref ops);

		// We need a shift-right or a bare value representing a compare of bit 0 of the original source operand.
		Value candidate = null;
		APInt index = default;
		int bit = 0;
		if (Match(value, m_LShr(m_Value(ref candidate), m_APInt(ref index))))
		{
			if (ops.mRoot == null)
				ops.mRoot = candidate;
			if (index.UGe(APInt(index.Width, (.)ops.mMask.Width)))
				return false;
			bit = (.)index.ZExtValue;
		}
		else
			candidate = value;
		if (ops.mRoot == null)
			ops.mRoot = candidate;
		ops.mMask.SetBit(bit);
		return ops.mRoot == candidate;
	}

	/// Match patterns that correspond to "any-bits-set" and "all-bits-set". These will include a chain of 'or' or 'and'-shifted bits from a
	/// common source value.
	static bool FoldAnyOrAllBitsSet(Instruction inst)
	{
		bool matchAll;
		if (Match(inst, m_c_And(m_OneUse(m_And(m_Value(), m_Value())), m_Value())))
			matchAll = true;
		else if (Match(inst, m_And(m_OneUse(m_Or(m_Value(), m_Value())), m_One())))
			matchAll = false;
		else
			return false;
		MaskOps ops = .();
		ops.mMask = APInt(inst.mType.ScalarSizeInBits, 0);
		ops.mMatchAnd = matchAll;
		if (matchAll)
		{
			if (!MatchAndOrChain(inst, ref ops) || !ops.mFoundAnd1)
				return false;
		}
		else if (!MatchAndOrChain(inst.GetOperand(0), ref ops))
			return false;
		// The pattern was found. Create a masked compare that replaces all of the shift and logic ops.
		let builder = scope FoldingBuilder(inst);
		let mask = ConstantInt.Get(inst.mType, ops.mMask);
		let masked = builder.CreateAnd(ops.mRoot, mask);
		let compare = matchAll ? builder.CreateICmpEQ(masked, mask) : builder.CreateIsNotNull(masked);
		inst.ReplaceAllUsesWith(builder.CreateZExt(compare, inst.mType));
		return true;
	}

	/// Recognizes the parallel sum of bits with a final multiplication.
	bool RecognizePopCount(Instruction inst)
	{
		if ((inst.mOpcode != .LShr) || !inst.mType.IsIntOrIntVector)
			return false;
		let width = inst.mType.ScalarSizeInBits;
		if ((width > 128) || (width <= 8) || (width % 8 != 0))
			return false;
		let mask55 = APInt.Splat(width, APInt(8, 0x55)), mask33 = APInt.Splat(width, APInt(8, 0x33));
		let mask0F = APInt.Splat(width, APInt(8, 0x0F)), mask01 = APInt.Splat(width, APInt(8, 0x01));
		Value multiplied = null;
		// Matching "(i * 0x01010101...) >> 24".
		if (!Match(inst.GetOperand(0), m_Mul(m_Value(ref multiplied), m_SpecificInt(mask01))) ||
			!Match(inst.GetOperand(1), m_SpecificInt(APInt(width, (.)(width - 8)))))
			return false;
		// Matching "((i + (i >> 4)) & 0x0F0F0F0F...)".
		Value fours = null;
		if (!Match(multiplied, m_And(m_c_Add(m_LShr(m_Value(ref fours), m_SpecificInt((uint64)4)), m_Deferred(ref fours)), m_SpecificInt(mask0F))))
			return false;
		// Matching "(i & 0x33333333...) + ((i >> 2) & 0x33333333...)".
		Value twos = null;
		if (!Match(fours, m_c_Add(m_And(m_Value(ref twos), m_SpecificInt(mask33)),
			m_And(m_LShr(m_Deferred(ref twos), m_SpecificInt((uint64)2)), m_SpecificInt(mask33)))))
			return false;
		// Matching "(i - ((i >> 1) & 0x55555555...))".
		Value root = null, subtracted = null;
		APInt mask = default;
		if (!Match(twos, m_Sub(m_Value(ref root), m_Value(ref subtracted))) ||
			!Match(subtracted, m_And(m_LShr(m_Specific(root), m_SpecificInt((uint64)1)), m_APInt(ref mask))))
			return false;
		if (mask != mask55)
		{
			// Exact match failed. Maybe the bits missing are known zero.
			if (!(mask & ~mask55).IsZero ||
				!ValueTracking.MaskedValueIsZero(((Instruction)subtracted).GetOperand(0), mask55 & ~mask, SimplifyQuery(mLayout)))
				return false;
		}
		let builder = scope FoldingBuilder(inst);
		inst.ReplaceAllUsesWith(builder.CreateIntrinsic(.Ctpop, scope IRType[](inst.mType), scope Value[](root)));
		return true;
	}

	/// Fold smin(smax(fptosi(x), C1), C2) to llvm.fptosi.sat(x), providing C1 and C2 saturate the value of the fp conversion. The transform is not
	/// reversable as the fptosi.sat is more defined than the input - all values produce a valid value for the fptosi.sat, where as some produce
	/// poison for original that were out of range of the integer conversion.
	bool FoldFPToSat(Instruction inst)
	{
		Value input = null;
		APInt min = default, max = default;
		// Look for min(max(fptosi, ..)) or max(min(fptosi, ..))
		if (!Match(inst, m_SMax(m_OneUse(m_SMin(m_OneUse(m_FPToSI(m_Value(ref input))), m_APInt(ref min))), m_APInt(ref max))) &&
			!Match(inst, m_SMin(m_OneUse(m_SMax(m_OneUse(m_FPToSI(m_Value(ref input))), m_APInt(ref max))), m_APInt(ref min))))
			return false;
		// Check that the constants clamp a saturate.
		let limit = min + 1;
		if (!limit.IsPowerOf2 || (-max != limit))
			return false;
		let type = inst.mType, context = inst.Context;
		var saturated = context.GetInt(limit.ExactLogBase2 + 1);
		if (type.IsVector)
			saturated = type.WithNewType(saturated);
		// Get the cost of the intrinsic, and check that against the cost of fptosi+smin+smax
		InstructionCost newCost = mTarget.GetIntrinsicInstrCost("llvm.fptosi.sat", saturated, scope Value[](input), null, .RecipThroughput);
		newCost += mTarget.GetCastInstrCost(.SExt, type, saturated, .None, .RecipThroughput);
		InstructionCost oldCost = mTarget.GetCastInstrCost(.FPToSI, type, input.mType, .None, .RecipThroughput);
		let arguments = scope Value[](context.GetPoison(type), context.GetPoison(type));
		oldCost += mTarget.GetIntrinsicInstrCost("llvm.smin", type, arguments, null, .RecipThroughput);
		oldCost += mTarget.GetIntrinsicInstrCost("llvm.smax", type, arguments, null, .RecipThroughput);
		if (newCost >= oldCost)
			return false;
		let builder = scope FoldingBuilder(inst);
		let result = builder.CreateIntrinsic(.FptosiSat, scope IRType[](saturated, input.mType), scope Value[](input));
		inst.ReplaceAllUsesWith(builder.CreateSExt(result, type));
		return true;
	}

	// Tables

	/// Check if this array of constants represents a cttz table.
	bool IsCTTZTable(Constant table, APInt multiplier, APInt shift, APInt mask, IRType accessType, int inputBits, APInt indexFactor)
	{
		for (int i < inputBits)
		{
			let index = (APInt(inputBits, 1).Shl(i) * multiplier).LShr(shift) & mask;
			let entry = ConstantFolding.ConstantFoldLoadFromConst(table, accessType, index * indexFactor, mLayout) as ConstantInt;
			if ((entry == null) || (entry.mValue != (uint64)i))
				return false;
		}
		return true;
	}

	/// Try to recognize table-based ctz implementation.
	/// E.g., an example in C (for more cases please see the llvm/tests):
	/// int f(unsigned x) {
	///    static const char table[32] =
	///      {0, 1, 28, 2, 29, 14, 24, 3, 30,
	///       22, 20, 15, 25, 17, 4, 8, 31, 27,
	///       13, 23, 21, 19, 16, 7, 26, 12, 18, 6, 11, 5, 10, 9};
	///    return table[((unsigned)((x & -x) * 0x077CB531U)) >> 27];
	/// }
	bool RecognizeTableBasedCttz(Instruction inst)
	{
		let load = inst as MemoryInst;
		if ((load == null) || (load.mOpcode != .Load) || !load.mType.IsInteger)
			return false;
		let gep = load.Pointer as GetElementPtrInst;
		if ((gep == null) || !gep.mFlags.HasFlag(.NUSW))
			return false;
		let table = gep.GetOperand(0) as GlobalVariable;
		if ((table == null) || (table.Initializer == null) || !table.mIsConstant)
			return false;
		var offset = APInt(mLayout.IndexBits(gep.mType.AddressSpace), 0);
		let variable = scope List<(Value index, APInt scale)>();
		if (!GEPOperator.Match(gep, let operation) || !operation.CollectOffset(mLayout, variable, ref offset) || (variable.Count != 1) || !offset.IsZero)
			return false;
		var index = variable[0].index;
		let scale = variable[0].scale;
		Value input = null;
		APInt multiplier = default, shift = default, mask = default;
		// Check that the gep variable index is ((x & -x) * MulConst) >> ShiftConst. This represents the extraction of an index into the table.
		bool MatchInner(Value value, ref bool hasMask)
		{
			hasMask = false;
			let isolated = m_c_And(m_Neg(m_Value(ref input)), m_Deferred(ref input));
			if (Match(value, m_LShr(m_Mul(isolated, m_APInt(ref multiplier)), m_APInt(ref shift))))
				return true;
			hasMask = true;
			return Match(value, m_And(m_LShr(m_Mul(isolated, m_APInt(ref multiplier)), m_APInt(ref shift)), m_APInt(ref mask)));
		}
		bool hasMask = false;
		if (!MatchInner(index, ref hasMask))
		{
			let cast = index as Instruction;
			if ((cast == null) || !cast.mOpcode.IsCast || !MatchInner(cast.GetOperand(0), ref hasMask))
				return false;
		}
		let type = input.mType, accessType = load.mType;
		let inputBits = type.ScalarSizeInBits;
		if ((inputBits != 16) && (inputBits != 32) && (inputBits != 64) && (inputBits != 128))
			return false;
		if (!scale.IsIntN(inputBits) || !IsCTTZTable(table.Initializer, multiplier, shift, hasMask ? mask : APInt.AllOnes(inputBits), accessType, inputBits,
			scale.ZExtOrTrunc(inputBits)))
			return false;
		let zeroEntry = (ConstantInt)ConstantFolding.ConstantFoldLoadFromConst(table.Initializer, accessType, mLayout);
		let definedForZero = zeroEntry.mValue == (uint64)inputBits;
		let context = inst.Context;
		let builder = scope FoldingBuilder(load);
		var result = (Value)builder.CreateIntrinsic(.Cttz, scope IRType[](type), scope Value[](input, context.GetBool(!definedForZero)));
		if (!definedForZero)
		{
			// If the value in elem 0 isn't the same as InputBits, we still want to produce the value from the table.
			let compare = builder.CreateICmpEQ(input, Constant.NullValue(type));
			result = builder.CreateSelect(compare, builder.CreateZExt(zeroEntry, type), result);
			// The true branch of select handles the cttz(0) case, which is rare.
			if (let select = result as Instruction)
				select.SetMetadata((.)MDKind.Prof, ProfData.CreateBranchWeights(context, scope uint64[](1, 1048575)));
		}
		load.ReplaceAllUsesWith(builder.CreateZExtOrTrunc(result, accessType));
		return true;
	}

	/// The loads have the same distance between them and to a multiple of it.
	(APInt mStride, APInt mOffset) GetStrideAndOffset(Value pointer)
	{
		let width = mLayout.IndexBits(pointer.mType.AddressSpace);
		APInt? stride = null;
		var offset = APInt(width, 0);
		var current = pointer;
		while (GEPOperator.Match(current, let gep))
		{
			let variable = scope List<(Value index, APInt scale)>();
			if (!gep.CollectOffset(mLayout, variable, ref offset))
				break;
			for (let item in variable)
			{
				// Only keep a power of two factor for non-inbounds
				var scale = item.scale;
				if (!gep.mFlags.HasFlag(.NUSW))
					scale = APInt.OneBit(scale.Width, scale.CountTrailingZeros());
				stride = stride.HasValue ? stride.Value.GreatestCommonDivisor(scale) : scale;
			}
			current = gep.Pointer;
		}
		// Check whether pointer arrives back at Global Variable via at least one GEP. Even if it doesn't, we can check by alignment.
		if (!(current is GlobalVariable) || !stride.HasValue)
			return (APInt(width, 1), APInt(width, 0));
		// In consideration of signed GEP indices, non-negligible offset become remainder of division by minimum GEP stride.
		offset = offset.SRem(stride.Value);
		if (offset.IsNegative)
			offset += stride.Value;
		return (stride.Value, offset);
	}

	/// If C is a constant patterned array and all valid loaded results for given alignment are same to a constant, return that constant.
	bool FoldPatternedLoads(Instruction inst)
	{
		let load = inst as MemoryInst;
		if ((load == null) || (load.mOpcode != .Load) || load.IsVolatile)
			return false;
		// We can only fold the load if it is from a constant global with definitive initializer. Skip expensive logic if this is not the case.
		let global = ValueTracking.GetUnderlyingObject(load.Pointer) as GlobalVariable;
		if ((global == null) || !global.mIsConstant || !global.HasDefinitiveInitializer)
			return false;
		// Bail for large initializers in excess of 4K to avoid too many scans.
		let initializer = global.Initializer;
		let size = mLayout.AllocSize(initializer.mType);
		if ((size == 0) || (size > 4096))
			return false;
		let type = load.mType;
		let width = mLayout.IndexBits(load.Pointer.mType.AddressSpace);
		var (stride, offset) = GetStrideAndOffset(load.Pointer);
		// Any possible offset could be multiple of GEP stride. And any valid offset is multiple of load alignment, so checking only multiples of
		// bigger one is sufficient to say results' equality.
		if ((load.mAlign <= Math.Max(global.mAlign, 1)) && (stride.ZExtValue < load.mAlign))
		{
			offset = APInt(width, 0);
			stride = APInt(width, load.mAlign);
		}
		let constant = ConstantFolding.ConstantFoldLoadFromConst(initializer, type, offset, mLayout);
		if (constant == null)
			return false;
		let end = (uint32)(size - mLayout.StoreSize(type));
		while (offset.ZExtValue <= end)
		{
			if (constant != ConstantFolding.ConstantFoldLoadFromConst(initializer, type, offset, mLayout))
				return false;
			offset += stride;
		}
		inst.ReplaceAllUsesWith(constant);
		return true;
	}

	// Consecutive loads

	/// This is used by FoldLoadsRecursive() to capture a Root Load node which is of type or(load, load) and recursively build the wide load.
	struct LoadOps
	{
		public MemoryInst mRoot, mRootInsert;
		public bool mFoundRoot;
		public uint64 mLoadSize, mShift;
		public IRType mZExtType;
		public AAMDNodes mTags;
	}

	/// Identify and Merge consecutive loads recursively which is of the form
	/// (ZExt(L1) << shift1) | (ZExt(L2) << shift2) -> ZExt(L3) << shift1
	/// (ZExt(L1) << shift1) | ZExt(L2) -> ZExt(L3)
	bool FoldLoadsRecursive(Value value, ref LoadOps ops)
	{
		uint64 shift1 = 0, shift2 = 0;
		Value rest = null;
		Instruction inst1 = null, inst2 = null;
		// Go to the last node with loads.
		if (!Match(value, m_OneUse(m_c_Or(m_Value(ref rest), m_OneUse(m_ShlOrSelf(m_OneUse(m_ZExt(m_Instruction(ref inst2))), ref shift2))))))
			return false;
		if (!FoldLoadsRecursive(rest, ref ops) && ops.mFoundRoot)
			// Avoid Partial chain merge.
			return false;
		// Check if the pattern has loads
		var load1 = ops.mRoot;
		shift1 = ops.mShift;
		if (!ops.mFoundRoot && Match(rest, m_OneUse(m_ShlOrSelf(m_OneUse(m_ZExt(m_Instruction(ref inst1))), ref shift1))))
			load1 = AsLoad(inst1);
		var load2 = AsLoad(inst2);
		// Check if loads are same, atomic, volatile and having same address space.
		if ((load1 == load2) || (load1 == null) || (load2 == null) || !load1.IsSimple || !load2.IsSimple ||
			(load1.Pointer.mType.AddressSpace != load2.Pointer.mType.AddressSpace))
			return false;
		// Check if Loads come from same BB.
		if (load1.mParent != load2.mParent)
			return false;
		// Find the data layout
		let isBigEndian = mLayout.mBigEndian;
		// Check if loads are consecutive and same size.
		var offset1 = APInt(mLayout.IndexBits(load1.Pointer.mType.AddressSpace), 0);
		let pointer1 = load1.Pointer.StripAndAccumulateConstantOffsets(mLayout, ref offset1, true);
		var offset2 = APInt(mLayout.IndexBits(load2.Pointer.mType.AddressSpace), 0);
		let pointer2 = load2.Pointer.StripAndAccumulateConstantOffsets(mLayout, ref offset2, true);
		// Verify if both loads have same base pointers
		var size1 = (uint64)load1.mType.PrimitiveSizeInBits, size2 = (uint64)load2.mType.PrimitiveSizeInBits;
		if (pointer1 != pointer2)
			return false;
		// Make sure that there are no padding bits.
		if (!mLayout.TypeSizeEqualsStoreSize(load1.mType) || !mLayout.TypeSizeEqualsStoreSize(load2.mType))
			return false;
		// Alias Analysis to check for stores b/w the loads.
		var start = ops.mFoundRoot ? ops.mRootInsert : load1, end = load2;
		MemoryLocation location;
		if (!start.ComesBefore(end))
		{
			Swap!(start, end);
			// If LOps.RootInsert comes after LI2, since we use LI2 as the new insert point, we should make sure whether the memory region
			// accessed by LOps isn't modified.
			location = ops.mFoundRoot ? MemoryLocation(ops.mRoot.Pointer, .Precise((ops.mLoadSize + 7) / 8), ops.mTags) : MemoryLocation.Get(end);
		}
		else
			location = MemoryLocation.Get(end);
		int numScanned = 0;
		for (Instruction inst = start; inst != end; inst = inst.mNext)
		{
			if (inst.MayWriteMemory && mAA.GetModRefInfo(inst, location).HasFlag(.Mod))
				return false;
			// Ignore debug info so that's not counted against MaxInstrsToScan. Otherwise debug info could affect codegen.
			if (++numScanned > mMaxScannedInstrs)
				return false;
		}
		// Make sure Load with lower Offset is at LI1
		bool isReverse = false;
		if (offset2.SLt(offset1))
		{
			Swap!(load1, load2);
			Swap!(shift1, shift2);
			Swap!(offset1, offset2);
			Swap!(size1, size2);
			isReverse = true;
		}
		// Big endian swap the shifts
		if (isBigEndian)
			Swap!(shift1, shift2);
		// First load is always LI1. This is where we put the new load. Use the merged load size available from LI1 for forward loads.
		if (ops.mFoundRoot)
		{
			if (!isReverse)
				size1 = ops.mLoadSize;
			else
				size2 = ops.mLoadSize;
		}
		// Verify if shift amount and load index aligns and verifies that loads are consecutive.
		let shiftDifference = isBigEndian ? size2 : size1;
		if ((shift2 &- shift1 != shiftDifference) || (offset2 - offset1 != (size1 + 7) / 8))
			return false;
		// Update LOps
		var tags1 = ops.mTags;
		let tags2 = AAMDNodes(load2);
		if (!ops.mFoundRoot)
		{
			ops.mFoundRoot = true;
			tags1 = AAMDNodes(load1);
		}
		ops.mLoadSize = size1 + size2;
		ops.mRootInsert = start;
		// Concatenate the AATags of the Merged Loads.
		ops.mTags = tags1.Concat(tags2);
		ops.mRoot = load1;
		ops.mShift = shift1;
		ops.mZExtType = rest.mType;
		return true;
	}

	static MemoryInst AsLoad(Instruction inst) => (inst.mOpcode == .Load) ? (MemoryInst)inst : null;

	/// For a given BB instruction, evaluate all loads in the chain that form a pattern which suggests that the loads can be combined. The one and
	/// only use of the loads is to form a wider load.
	bool FoldConsecutiveLoads(Instruction inst)
	{
		// Only consider load chains of scalar values.
		if (inst.mType.IsVector)
			return false;
		LoadOps ops = .();
		if (!FoldLoadsRecursive(inst, ref ops) || !ops.mFoundRoot)
			return false;
		let builder = scope FoldingBuilder(inst);
		let root = ops.mRoot;
		let wideType = inst.Context.GetInt((.)ops.mLoadSize);
		// TTI based checks if we want to proceed with wider load
		if (!mTarget.IsTypeLegal(wideType))
			return false;
		if (!mTarget.AllowsMisalignedMemoryAccesses((.)ops.mLoadSize, root.Pointer.mType.AddressSpace, root.mAlign, let isFast) || !isFast)
			return false;
		// Make sure the Load pointer of type GEP/non-GEP is above insert point
		var pointer = root.Pointer;
		builder.SetInsertPoint(ops.mRootInsert);
		if (!mTree.Dominates(pointer, ops.mRootInsert))
		{
			var offset = APInt(mLayout.IndexBits(pointer.mType.AddressSpace), 0);
			pointer = pointer.StripAndAccumulateConstantOffsets(mLayout, ref offset, true);
			pointer = builder.CreatePtrAdd(pointer, ConstantInt.Get(inst.Context.GetInt(offset.Width), offset));
		}
		// Generate wider load.
		let load = builder.CreateAlignedLoad(wideType, pointer, root.mAlign, root.IsVolatile);
		load.TakeName(root);
		// Set the New Load AATags Metadata.
		if (!ops.mTags.IsEmpty)
			ops.mTags.ApplyTo(load);
		Value result = load;
		// Check if zero extend needed.
		if (ops.mZExtType != null)
			result = builder.CreateZExt(result, ops.mZExtType);
		// Check if shift needed. We need to shift with the amount of load1 shift if not zero.
		if (ops.mShift != 0)
			result = builder.CreateShl(result, ops.mShift);
		inst.ReplaceAllUsesWith(result);
		return true;
	}

	/// Combine away instructions providing they are still equivalent when compared against 0. i.e do they have any bits set.
	static Value OptimizeShiftInOrChain(Value value, FoldingBuilder builder)
	{
		let inst = value as Instruction;
		if ((inst == null) || (inst.mOpcode != .Or) || !inst.HasOneUse)
			return null;
		Value Get(Value operand)
		{
			// Look at the operands, combining away any shifts so long as they are nuw/nsw.
			Value shifted = null;
			if (Match(operand, m_CombineOr(m_NSWShl(m_Value(ref shifted), m_Value()), m_NUWShl(m_Value(ref shifted), m_Value()))))
				return shifted;
			return OptimizeShiftInOrChain(operand, builder) ?? operand;
		}
		let a = Get(inst.GetOperand(0));
		let b = Get(inst.GetOperand(1));
		return ((a != inst.GetOperand(0)) || (b != inst.GetOperand(1))) ? builder.CreateOr(a, b) : null;
	}

	bool FoldICmpOrChain(Instruction inst)
	{
		SameSignPredicate predicate = default;
		Value operand = null;
		if (!Match(inst, m_ICmp(ref predicate, m_Value(ref operand), m_Zero())) || !((CmpPredicate)predicate).IsEquality)
			return false;
		// If the chain or or's matches a load, combine to that before attempting to remove shifts.
		if (let or = operand as Instruction)
		{
			if ((or.mOpcode == .Or) && FoldConsecutiveLoads(or))
				return true;
		}
		let builder = scope FoldingBuilder(inst);
		// icmp eq/ne or(shl(a), b), 0 -> icmp eq/ne or(a, b), 0
		if (let result = OptimizeShiftInOrChain(operand, builder))
		{
			inst.ReplaceAllUsesWith(builder.CreateICmp(predicate, result, inst.GetOperand(1)));
			return true;
		}
		return false;
	}

	// Consecutive stores

	/// ValWidth bits starting at ValOffset of Val stored at PtrBase+PtrOffset.
	struct PartStore
	{
		public Value mBase;
		public APInt mOffset;
		public Value mValue;
		public uint64 mValueOffset, mValueWidth;
		public MemoryInst mStore;

		public bool IsCompatibleWith(PartStore other) => (mBase == other.mBase) && (mValue == other.mValue);
	}

	bool MatchPartStore(Instruction inst, out PartStore part)
	{
		part = .();
		let store = inst as MemoryInst;
		if ((store == null) || (store.mOpcode != .Store) || !store.IsSimple)
			return false;
		let stored = store.GetOperand(0);
		if (!stored.mType.IsInteger || !mLayout.TypeSizeEqualsStoreSize(stored.mType))
			return false;
		if (!Match(stored, m_Trunc(m_LShrOrSelf(m_Value(ref part.mValue), ref part.mValueOffset))))
			return false;
		part.mValueWidth = (.)stored.mType.PrimitiveSizeInBits;
		part.mOffset = APInt(mLayout.IndexBits(store.Pointer.mType.AddressSpace), 0);
		part.mBase = store.Pointer.StripAndAccumulateConstantOffsets(mLayout, ref part.mOffset, true);
		part.mStore = store;
		return true;
	}

	bool MergeConsecutivePartStores(Span<PartStore> parts, int width)
	{
		if (parts.Length < 2)
			return false;
		// Check whether combining the stores is profitable.
		// FIXME: We could generate smaller stores if we can't produce a large one.
		let first = parts[0];
		let store = first.mStore;
		let type = store.Context.GetInt(width);
		bool isFast = false;
		if (!mTarget.IsTypeLegal(type) || !mTarget.AllowsMisalignedMemoryAccesses(width, store.Pointer.mType.AddressSpace, store.mAlign, out isFast) || !isFast)
			return false;
		// Perform the combining.
		let builder = scope FoldingBuilder(store);
		var value = first.mValue;
		if (first.mValueOffset != 0)
			value = builder.CreateLShr(value, first.mValueOffset);
		value = builder.CreateZExtOrTrunc(value, type);
		let merged = builder.CreateAlignedStore(value, store.Pointer, store.mAlign);
		// Merge various metadata onto the new store.
		var tags = AAMDNodes(store);
		let stores = scope List<Instruction>();
		stores.Add(store);
		var location = store.DebugLoc;
		for (let part in parts.Slice(1))
		{
			tags = tags.Concat(AAMDNodes(part.mStore));
			stores.Add(part.mStore);
			location = DebugInfo.GetMergedLocation(location, part.mStore.DebugLoc);
		}
		tags.ApplyTo(merged);
		Local.MergeDIAssignID(merged, params (Span<Instruction>)stores);
		merged.DebugLoc = location;
		// Remove the old stores.
		for (let old in stores)
			old.EraseFromParent();
		return true;
	}

	bool MergePartStores(List<PartStore> parts)
	{
		if (parts.Count < 2)
			return false;
		// We now have multiple parts of the same value stored to the same pointer. Sort the parts by pointer offset, and make sure they are
		// consistent with the value offsets. Also check that the value is fully covered without overlaps.
		bool changed = false;
		Algorithms.StableSort(parts, scope (a, b) => a.mOffset.SLt(b.mOffset));
		int64 lastEnd = 0;
		int first = 0;
		for (int i < parts.Count)
		{
			let distance = parts[i].mOffset - parts[first].mOffset;
			let valueDistance = (int64)parts[i].mValueOffset - (int64)parts[first].mValueOffset;
			if ((distance * APInt(distance.Width, 8) != APInt(distance.Width, (.)valueDistance, true)) || (lastEnd != valueDistance))
			{
				changed |= MergeConsecutivePartStores(.(&parts[first], i - first), (.)lastEnd);
				first = i;
				lastEnd = (.)parts[i].mValueWidth;
				continue;
			}
			lastEnd = valueDistance + (int64)parts[i].mValueWidth;
		}
		changed |= MergeConsecutivePartStores(.(&parts[first], parts.Count - first), (.)lastEnd);
		return changed;
	}

	bool FoldConsecutiveStores(BasicBlock block)
	{
		// FIXME: Add big endian support.
		if (mLayout.mBigEndian)
			return false;
		let parts = scope List<PartStore>();
		bool changed = false;
		for (let inst in block.Instructions)
		{
			if (MatchPartStore(inst, let part))
			{
				if (!parts.IsEmpty && !part.IsCompatibleWith(parts[0]))
				{
					changed |= MergePartStores(parts);
					parts.Clear();
				}
				parts.Add(part);
				continue;
			}
			if (parts.IsEmpty)
				continue;
			if (inst.MayThrow || (inst.MayReadOrWriteMemory && (mAA.GetModRefInfo(inst, MemoryLocation.GetBeforeOrAfter(parts[0].mBase)) != .NoModRef)))
			{
				changed |= MergePartStores(parts);
				parts.Clear();
			}
		}
		changed |= MergePartStores(parts);
		return changed;
	}

	// Library calls

	bool FoldLibCalls(Instruction inst)
	{
		let call = inst as CallBase;
		if ((call == null) || (call.mOpcode != .Call) || call.IsNoBuiltin || (call.CalledFunction == null))
			return false;
		if (!mLibrary.GetLibFunc(call.CalledFunction, let which) || !BuildLibCalls.IsLibFuncEmittable(call.Func.mModule, mLibrary, which))
			return false;
		switch (which)
		{
		case .Sqrt, .Sqrtf, .Sqrtl: return FoldSqrt(call);
		case .Strcmp, .Strncmp:
			if (!InlineStrNCmp(call, which))
				return false;
			mChangedCFG = true;
			return true;
		case .Memchr:
			if (!InlineMemChr(call))
				return false;
			mChangedCFG = true;
			return true;
		default: return false;
		}
	}

	/// Try to replace a mathlib call to sqrt with the LLVM intrinsic. This avoids pessimistic codegen that has to account for setting errno and can
	/// enable vectorization.
	bool FoldSqrt(CallBase call)
	{
		// If (1) this is a sqrt libcall, (2) we can assume that NAN is not created (because NNAN or the operand arg must not be less than -0.0) and
		// (2) we would not end up lowering to a libcall anyway (which could change the value of errno), then:
		// (1) errno won't be set.
		// (2) it is safe to convert this to an intrinsic call.
		if (!mTarget.HaveFastSqrt(call.mType))
			return false;
		if (!call.HasNoNaNs && !ValueTracking.CannotBeOrderedLessThanZero(call.GetOperand(0), SimplifyQuery(mLayout, mLibrary, mTree, mAssumptions, call)))
			return false;
		let builder = scope FoldingBuilder(call);
		call.ReplaceAllUsesWith(builder.CreateIntrinsic(.Sqrt, scope IRType[](call.mType), scope Value[](call.GetOperand(0)), call, "sqrt"));
		call.EraseFromParent();
		return true;
	}

	static BasicBlock NewBlock(StringView name, BasicBlock before)
	{
		let result = new BasicBlock(before.Context);
		before.mFunc.Insert(result, before);
		before.mFunc.mSymbols.SetName(result, name);
		return result;
	}

	/// Compares a short string with a constant byte by byte.
	bool InlineStrNCmp(CallBase call, LibFunc which)
	{
		if ((mStrNCmpThreshold < 2) || !ValueTracking.IsOnlyUsedInZeroComparison(call))
			return false;
		let a = call.GetOperand(0), b = call.GetOperand(1);
		// Should be handled elsewhere.
		if (a == b)
			return false;
		StringView textA = default, textB = default;
		let hasA = ValueTracking.GetConstantStringInfo(a, ref textA, false);
		let hasB = ValueTracking.GetConstantStringInfo(b, ref textB, false);
		if (hasA == hasB)
			return false;
		// Note that `TrimAtNul` is set to false, so that the NUL terminator is included.
		let text = hasA ? textA : textB;
		let pointer = hasA ? b : a;
		let end = text.IndexOf('\0');
		uint64 count = (end < 0) ? uint64.MaxValue : (uint64)end + 1;
		if (which == .Strncmp)
		{
			let limit = call.GetOperand(2) as ConstantInt;
			if (limit == null)
				return false;
			count = Math.Min(count, limit.mValue.ZExtValue);
		}
		// Now N means how many bytes we need to compare at most.
		if ((count > (uint64)text.Length) || (count < 2) || (count > (uint64)mStrNCmpThreshold))
			return false;
		// Cases where StrP has two or more dereferenceable bytes might be better optimized elsewhere.
		if (pointer.GetDereferenceableBytes(mLayout, ?) > 1)
			return false;
		InlineCompare(call, pointer, text, (.)count, hasA);
		return true;
	}

	void InlineCompare(CallBase call, Value pointer, StringView text, int count, bool isSwapped)
	{
		let context = call.Context;
		let type = call.mType;
		let builder = scope FoldingBuilder(context);
		builder.mLocation = call.DebugLoc;
		// Split the block of the call, and make a block for each byte and one for the result.
		let head = call.mParent;
		let tail = BasicBlockUtils.SplitBlock(head, call, mTree, null, scope $"{head.Name}.tail");
		let blocks = scope List<BasicBlock>();
		for (int i < count)
			blocks.Add(NewBlock(scope $"sub_{i}", tail));
		let resultBlock = NewBlock("ne", tail);
		head.Terminator.SetSuccessor(0, blocks[0]);
		builder.SetInsertPoint(resultBlock);
		let phi = builder.CreatePHI(type, count);
		builder.CreateBr(tail);
		for (int i < count)
		{
			builder.SetInsertPoint(blocks[i]);
			let address = builder.CreateInBoundsPtrAdd(pointer, context.GetInt(context.GetInt(64), (.)i));
			let loaded = builder.CreateZExt(builder.CreateLoad(context.GetInt(8), address), type);
			let wanted = context.GetInt(type, (uint8)text[i]);
			let difference = isSwapped ? builder.CreateSub(wanted, loaded) : builder.CreateSub(loaded, wanted);
			if (i < count - 1)
			{
				let branch = builder.CreateCondBr(builder.CreateICmpNE(difference, Constant.NullValue(type)), resultBlock, blocks[i + 1]);
				ProfData.SetUnknownIfProfiled(branch, cName);
			}
			else
				builder.CreateBr(resultBlock);
			phi.AddIncoming(difference, blocks[i]);
		}
		call.ReplaceAllUsesWith(phi);
		call.EraseFromParent();

		let updates = scope List<CFGUpdate>();
		updates.Add(.Insert(head, blocks[0]));
		for (int i < count)
		{
			if (i < count - 1)
				updates.Add(.Insert(blocks[i], blocks[i + 1]));
			updates.Add(.Insert(blocks[i], resultBlock));
		}
		updates.Add(.Insert(resultBlock, tail));
		updates.Add(.Delete(head, tail));
		mTree.ApplyUpdates(updates);
	}

	/// Convert memchr with a small constant string into a switch
	bool InlineMemChr(CallBase call)
	{
		if (call.GetOperand(1) is Constant)
			return false;
		StringView text = default;
		let pointer = call.GetOperand(0);
		if (!ValueTracking.GetConstantStringInfo(pointer, ref text, false))
			return false;
		let size = call.GetOperand(2) as ConstantInt;
		if ((size == null) || (size.mValue.ZExtValue > (uint64)text.Length))
			return false;
		let count = (int)size.mValue.ZExtValue;
		if (count > mMemChrThreshold)
			return false;

		let context = call.Context;
		let block = call.mParent;
		let next = BasicBlockUtils.SplitBlock(block, call, mTree);
		let builder = scope FoldingBuilder(context);
		builder.mLocation = call.DebugLoc;
		let byteType = context.GetInt(8);
		block.Terminator.EraseFromParent();
		builder.SetInsertPoint(block);
		let switchInst = builder.CreateSwitch(builder.CreateTrunc(call.GetOperand(1), byteType), next, count);
		ProfData.SetUnknownIfProfiled(switchInst, cName);
		let indexType = context.GetInt(mLayout.IndexBits(call.mType.AddressSpace));
		let updates = scope List<CFGUpdate>();
		let success = NewBlock("memchr.success", next);
		builder.SetInsertPoint(success);
		let index = builder.CreatePHI(indexType, count, "memchr.idx");
		let found = builder.CreateInBoundsPtrAdd(pointer, index);
		builder.CreateBr(next);
		updates.Add(.Insert(success, next));
		let cases = scope List<char8>();
		for (int i < count)
		{
			if (cases.Contains(text[i]))
				continue;
			cases.Add(text[i]);
			let caseBlock = NewBlock("memchr.case", success);
			switchInst.AddCase((ConstantInt)context.GetInt(byteType, (uint8)text[i]), caseBlock);
			builder.SetInsertPoint(caseBlock);
			index.AddIncoming(context.GetInt(indexType, (.)i), caseBlock);
			builder.CreateBr(success);
			updates.Add(.Insert(block, caseBlock));
			updates.Add(.Insert(caseBlock, success));
		}
		let phi = new PHINode(call.mType);
		phi.InsertBefore(next.mFirst);
		call.Func.mSymbols.SetName(phi, call.Name);
		phi.AddIncoming(Constant.NullValue(call.mType), block);
		phi.AddIncoming(found, success);
		call.ReplaceAllUsesWith(phi);
		call.EraseFromParent();
		mTree.ApplyUpdates(updates);
		return true;
	}
}
