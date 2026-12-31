// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86TargetTransformInfo.cpp and of the parts of llvm/include/llvm/CodeGen/BasicTTIImpl.h that it falls back to
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Target;

/// The cost model of X86. Complete for the kinds of costs other than throughput, except for vectors that get split into
/// scalars and for some intrinsics. Throughput is there for scalar integers. What is missing ends in Unsupported.
class X86TTIImpl : TargetTransformInfo
{
	X86Subtarget mSubtarget ~ delete _;
	/// Created when a query needs it.
	X86TargetLowering mLowering ~ delete _;

	public this(DataLayout layout, AnalysisManager analyses, X86Subtarget subtarget) : base(layout, analyses)
	{
		mSubtarget = subtarget;
	}

	bool Has(X86Feature feature) => mSubtarget.Has(feature);
	EVT TypeOf(IRType type) => EVT.Of(type, mLayout);

	static int? Find(Span<X86CostEntry> table, X86CostOp op, EVT type, TargetCostKind kind, EVT from = .Other)
	{
		for (let entry in ref table)
		{
			if ((entry.mOp == op) && (entry.mType == type) && (entry.mFrom == from))
				return entry.GetCost(kind);
		}
		return null;
	}

	/// Looks up a cost if the condition holds.
	static mixin Lookup(var found, bool condition, var table, X86CostOp op, EVT type, TargetCostKind kind)
	{
		if ((found == null) && condition)
			found = Find(table, op, type, kind);
	}

	X86TargetLowering Lowering => mLowering ?? (mLowering = new .(mSubtarget));

	public override bool HasDivRemOp(IRType type, bool isSigned) => Lowering.IsOperationLegal(isSigned ? ISD.SDIVREM : ISD.UDIVREM, TypeOf(type));
	public override bool IsFPOpExpensive(IRType type) => !Lowering.IsOperationLegalOrCustomOrPromote(ISD.FADD, TypeOf(type));

	public override int EstimateCaseClusters(Instruction switchInst, out uint64 jumpTableSize, ProfileSummaryInfo summary, BlockFrequencyInfo frequencies)
	{
		jumpTableSize = 0;
		let count = switchInst.NumCases;
		let allowsTables = Lowering.AreJTsAllowed(switchInst.Func);
		let wordBits = mLayout.IndexBits();
		if ((count < 1) || (!allowsTables && (wordBits < count)))
			return count;
		var low = switchInst.GetCaseValue(0).mValue;
		var high = low;
		for (int i < count)
		{
			let value = switchInst.GetCaseValue(i).mValue;
			if (value.SGt(high))
				high = value;
			if (value.SLt(low))
				low = value;
		}
		if (count <= wordBits)
		{
			let comparisons = scope Dictionary<BasicBlock, int>();
			int most = 0;
			for (int i < count)
			{
				let dest = switchInst.GetCaseBlock(i);
				let total = comparisons.GetValueOrDefault(dest) + 1;
				comparisons[dest] = total;
				most = Math.Max(most, total);
			}
			if (Lowering.IsSuitableForBitTests(comparisons.Count, count, most, low, high, mLayout))
				return 1;
		}
		if (allowsTables && (count >= 2) && (count >= Lowering.MinimumJumpTableEntries))
		{
			let range = (high - low).LimitedValue(uint64.MaxValue - 1) + 1;
			let optSize = (summary != null) ? summary.ShouldOptimizeForSize(switchInst.mParent, frequencies) : switchInst.Func.HasOptSize;
			if (Lowering.IsSuitableForJumpTable(optSize, (uint64)count, range))
			{
				jumpTableSize = range;
				return 1;
			}
		}
		return count;
	}

	// Queries that are not costs.

	public override InstructionCost BranchMispredictPenalty => 14;
	/// The convention would use registers that only some of the functions have.
	public override bool UseFastCCForInternalCall(IRFunction func)
	{
		for (let use in func.Uses)
		{
			let call = use.mUser as CallBase;
			if ((call != null) && (call.Callee == func) && ((scope X86Subtarget(call.Func, null, mSubtarget.mTM)).HasEGPR != mSubtarget.HasEGPR))
				return false;
		}
		return true;
	}

	/// Says nothing about which code can run, or how values are passed.
	static bool IsIgnoredByInliner(X86Feature feature)
	{
		switch (feature)
		{
		case .X86_64, .NOPL, .CX16, .LAHFSAHF64, .SSEUnalignedMem, .Fast11ByteNOP, .Fast15ByteNOP, .FastBEXTR, .FastHorizontalOps, .FastLZCNT,
			.FastScalarFSQRT, .FastSHLDRotate, .FastScalarShiftMasks, .FastVectorShiftMasks, .FastVariableCrossLaneShuffle, .FastVariablePerLaneShuffle,
			.FastVectorFSQRT, .LEAForSP, .LEAUsesAG, .LZCNTFalseDeps, .BranchFusion, .MacroFusion, .PadShortFunctions, .POPCNTFalseDeps, .MULCFalseDeps,
			.PERMFalseDeps, .RANGEFalseDeps, .GETMANTFalseDeps, .MULLQFalseDeps, .Slow3OpsLEA, .SlowDivide32, .SlowDivide64, .SlowIncDec, .SlowLEA,
			.SlowPMADDWD, .SlowPMULLD, .SlowSHLD, .SlowTwoMemOps, .SlowUAMem16, .PreferMaskRegisters, .InsertVZEROUPPER, .UseSLMArithCosts,
			.UseGLMDivSqrtCosts, .NoDomainDelay, .NoDomainDelayMov, .NoDomainDelayShuffle, .NoDomainDelayBlend, .PreferShiftShuffle, .FastImmVectorShift,
			.FastDPWSSD, .FastGather, .SlowUAMem32, .AllowLight256Bit, .Prefer128Bit, .Prefer256Bit, .ProcIntelAtom:
			return true;
		default: return false;
		}
	}

	public override bool AreInlineCompatible(IRFunction caller, IRFunction callee)
	{
		let callerTarget = scope X86Subtarget(caller, null, mSubtarget.mTM), calleeTarget = scope X86Subtarget(callee, null, mSubtarget.mTM);
		bool isSame = true;
		for (int i < X86Subtarget.cFeatureCount)
		{
			let feature = (X86Feature)i;
			if (IsIgnoredByInliner(feature) || (callerTarget.Has(feature) == calleeTarget.Has(feature)))
				continue;
			if (calleeTarget.Has(feature))
				return false;
			isSame = false;
		}
		if (isSame)
			return true;
		// Calls in the callee could pass values in another way when the caller makes them.
		for (let block in callee.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call == null) || (call.Callee is InlineAsm) || (call.CalledFunction?.mIntrinsic != null))
					continue;
				let types = scope List<IRType>();
				for (int i < call.mNumArgs)
					types.Add(call.GetOperand(i).mType);
				if (!call.mType.IsVoid)
					types.Add(call.mType);
				if (HasVectorOrAggregate(types) && !AreTypesABICompatible(caller, callee, types))
					return false;
			}
		}
		return true;
	}

	static bool HasVectorOrAggregate(Span<IRType> types)
	{
		for (let type in types)
		{
			if (type.IsVector || type.IsStruct || type.IsArray)
				return true;
		}
		return false;
	}

	public override bool AreTypesABICompatible(IRFunction caller, IRFunction callee, Span<IRType> types)
	{
		if (!base.AreTypesABICompatible(caller, callee, types))
			return false;
		return ((scope X86Subtarget(caller, null, mSubtarget.mTM)).UseAVX512Regs == (scope X86Subtarget(callee, null, mSubtarget.mTM)).UseAVX512Regs)
			|| !HasVectorOrAggregate(types);
	}

	public override int ScheduledMispredictPenalty => mSubtarget.mMispredictPenalty;

	public override bool IsTypeLegal(IRType type)
	{
		let valueType = TypeOf(type);
		return (valueType != .Other) && mSubtarget.IsLegalType(valueType);
	}

	/// The conditional moves with memory of APX.
	public override bool HasConditionalLoadStoreForType(IRType type, bool isStore)
	{
		if (!Has(.CF))
			return false;
		if (type == null)
			return true;
		if (!type.IsInteger && !((type.mKind == .FixedVector) && (type.NumElements == 1) && type.ElementType.IsInteger))
			return false;
		switch (type.ScalarSizeInBits)
		{
		case 16, 32, 64: return true;
		default: return false;
		}
	}

	bool IsLegalMaskedLoadStore(IRType type, bool isStore)
	{
		let scalar = type.ScalarType;
		// The backend can't handle a single element vector w/o CFCMOV.
		if ((type.mKind == .FixedVector) && (type.NumElements == 1))
			return Has(.CF) && HasConditionalLoadStoreForType(scalar, isStore);
		if (!Has(.AVX))
			return false;
		if (scalar.IsPointer || (scalar.mKind == .Float) || (scalar.mKind == .Double))
			return true;
		if (scalar.mKind == .Half)
			return Has(.BWI);
		if (scalar.mKind == .BFloat)
			return Has(.BF16);
		if (!scalar.IsInteger)
			return false;
		let width = scalar.PrimitiveSizeInBits;
		return (width == 32) || (width == 64) || (((width == 8) || (width == 16)) && Has(.BWI));
	}

	public override bool IsLegalMaskedLoad(IRType type, uint64 align) => IsLegalMaskedLoadStore(type, false);
	public override bool IsLegalMaskedStore(IRType type, uint64 align) => IsLegalMaskedLoadStore(type, true);

	public override bool IsLegalMaskedExpandLoad(IRType type, uint64 align)
	{
		// The backend can't handle a single element vector.
		if (!type.IsVector || !Has(.AVX512) || (type.NumElements == 1))
			return false;
		let scalar = type.ElementType;
		if ((scalar.mKind == .Float) || (scalar.mKind == .Double))
			return true;
		if (!scalar.IsInteger)
			return false;
		let width = scalar.PrimitiveSizeInBits;
		return (width == 32) || (width == 64) || (((width == 8) || (width == 16)) && Has(.VBMI2));
	}

	public override bool IsLegalMaskedCompressStore(IRType type, uint64 align) => IsLegalMaskedExpandLoad(type, align);

	/// Some CPUs have better gather performance than others.
	bool SupportsGather => Has(.AVX512) || (Has(.FastGather) && Has(.AVX2));

	public override bool ForceScalarizeMaskedGather(IRType type, uint64 align)
	{
		// Gather / Scatter for vector 2 is not profitable on KNL / SKX
		// Vector-4 of gather/scatter instruction does not exist on KNL. We can extend
		// it to 8 elements, but zeroing upper bits of the mask vector will add more
		// instructions. Right now we give the scalar cost of vector-4 for KNL. TODO:
		// Check, maybe the gather/scatter instruction is better in the VariableMask
		// case.
		let count = type.NumElements;
		return (count == 1) || (Has(.AVX512) && ((count == 2) || ((count == 4) && !Has(.VLX))));
	}

	public override bool ForceScalarizeMaskedScatter(IRType type, uint64 align) => ForceScalarizeMaskedGather(type, align);

	static bool IsLegalMaskedGatherScatter(IRType type)
	{
		let scalar = type.ScalarType;
		if (scalar.IsPointer || (scalar.mKind == .Float) || (scalar.mKind == .Double))
			return true;
		return scalar.IsInteger && ((scalar.PrimitiveSizeInBits == 32) || (scalar.PrimitiveSizeInBits == 64));
	}

	public override bool IsLegalMaskedGather(IRType type, uint64 align) => SupportsGather && !Has(.PreferNoGather) && IsLegalMaskedGatherScatter(type);
	/// AVX2 doesn't support scatter.
	public override bool IsLegalMaskedScatter(IRType type, uint64 align) => Has(.AVX512) && !Has(.PreferNoScatter) && IsLegalMaskedGatherScatter(type);

	public override bool IsLegalAddressingMode(IRType accessType, GlobalValue global, int offset, bool hasBase, int scale, int addressSpace) =>
		(mSubtarget.mTM != null) ? mSubtarget.IsLegalAddressForMachine(global, offset, hasBase, scale) : mSubtarget.IsLegalAddress(global, offset, hasBase, scale);

	// Costs.

	static X86CostOp? OpOf(Opcode opcode)
	{
		switch (opcode)
		{
		case .FNeg: return .FNEG;
		case .Add: return .ADD;
		case .FAdd: return .FADD;
		case .Sub: return .SUB;
		case .FSub: return .FSUB;
		case .Mul: return .MUL;
		case .FMul: return .FMUL;
		case .UDiv: return .UDIV;
		case .SDiv: return .SDIV;
		case .FDiv: return .FDIV;
		case .URem: return .UREM;
		case .SRem: return .SREM;
		case .Shl: return .SHL;
		case .LShr: return .SRL;
		case .AShr: return .SRA;
		case .And: return .AND;
		case .Or: return .OR;
		case .Xor: return .XOR;
		case .Trunc: return .TRUNCATE;
		case .ZExt: return .ZERO_EXTEND;
		case .SExt: return .SIGN_EXTEND;
		case .FPToUI: return .FP_TO_UINT;
		case .FPToSI: return .FP_TO_SINT;
		case .UIToFP: return .UINT_TO_FP;
		case .SIToFP: return .SINT_TO_FP;
		case .FPTrunc: return .FP_ROUND;
		case .FPExt: return .FP_EXTEND;
		case .ICmp, .FCmp: return .SETCC;
		case .Select: return .SELECT;
		default: return null;
		}
	}

	/// The width that the elements of an operand of a multiplication really need.
	static int GetRequiredElementSize(Value value, out bool isSigned)
	{
		isSigned = false;
		let bits = value.mType.ScalarSizeInBits;
		if ((value is ConstantAggregate) && value.mType.IsVector)
		{
			int needed = 0;
			let vector = (Constant)value;
			for (int i < vector.NumOperands)
			{
				let number = vector.GetOperand(i) as ConstantInt;
				if (number == null)
					return bits;
				isSigned |= number.mValue.IsNegative;
				needed = Math.Max(needed, number.mValue.SignificantBits - 1);
			}
			return needed;
		}
		if (let cast = value as Instruction)
		{
			if (cast.mOpcode == .SExt)
			{
				isSigned = true;
				return cast.GetOperand(0).mType.ScalarSizeInBits - 1;
			}
			if (cast.mOpcode == .ZExt)
				return cast.GetOperand(0).mType.ScalarSizeInBits;
		}
		return bits;
	}

	public override InstructionCost GetArithmeticInstrCost(Opcode opcode, IRType type, TargetCostKind kind, OperandValueInfo info1 = default,
		OperandValueInfo info2 = default, Span<Value> operands = default, Instruction context = null)
	{
		let valueType = TypeOf(type);
		if (valueType == .Other)
			return Unsupported(scope $"arithmetic on {type}");
		// Multiplications of bytes are done on words, which small vectors have room for.
		if ((opcode == .Mul) && valueType.IsVector && (valueType.ScalarBits == 8) && (valueType.Bits <= 64))
		{
			let wide = type.ExtendedType;
			return GetCastInstrCost(.ZExt, wide, type, .None, kind) + GetCastInstrCost(.Trunc, type, wide, .None, kind) +
				GetArithmeticInstrCost(opcode, wide, kind, info1, info2);
		}
		var (count, legal) = mSubtarget.GetLegalizationCost(valueType);
		if (opcode == .FRem)
			return (kind == .RecipThroughput) ? Unsupported("frem") : base.GetArithmeticInstrCost(opcode, type, kind, info1, info2, operands, context);
		var op = OpOf(opcode).Value;

		if ((op == .MUL) && (operands.Length == 2) && legal.IsVector && (legal.ScalarBits >= 32))
		{
			let size1 = GetRequiredElementSize(operands[0], let signed1);
			let size2 = GetRequiredElementSize(operands[1], let signed2);
			let size = Math.Max(size1, size2);
			let isSigned = signed1 || signed2;
			if ((size <= 15) && !Has(.SlowPMADDWD) && (legal.ScalarBits == 32))
			{
				// PMADDWD multiplies such numbers at the cost of words.
				bool IsConstantVector(Value value) => (value is ConstantAggregate) && value.mType.IsVector;
				bool IsExtendedWord(Value value, int needed) => ((value as Instruction)?.mOpcode == .SExt) && ((needed == 15) || ((needed < 15) && !Has(.SSE41)));
				if (!signed1 || !signed2 || IsConstantVector(operands[0]) || IsConstantVector(operands[1]) || IsExtendedWord(operands[0], size1) ||
					IsExtendedWord(operands[1], size2))
					legal = .Vector(.i16, legal.Count * 2);
			}
			if (Has(.UseSLMArithCosts) && (legal == .v4i32))
			{
				if (size <= (isSigned ? 7 : 8))
					return count * 3;
				if (size <= (isSigned ? 15 : 16))
					return count * 5;
			}
			// One PMULUDQ does it.
			if (!isSigned && (size <= 32) && (legal.ScalarBits == 64))
				op = .PMULUDQ;
		}

		let plain1 = info1.WithoutProperties;
		let plain2 = info2.WithoutProperties;
		InstructionCost Other(Opcode other) => GetArithmeticInstrCost(other, type, kind, plain1, plain2);
		if (info2.IsConstant && (info2.IsPowerOf2 || info2.IsNegatedPowerOf2) && (op == .MUL))
		{
			let shift = Other(.Shl);
			return info2.IsNegatedPowerOf2 ? shift + GetArithmeticInstrCost(.Sub, type, kind) : shift;
		}
		if (info2.IsConstant && info2.IsPowerOf2)
		{
			switch (op)
			{
			case .SDIV, .SREM:
				// Shifts that round towards zero; the remainder is then the difference to the product.
				let quotient = 2 * Other(.AShr) + Other(.LShr) + Other(.Add);
				return (op == .SREM) ? quotient + Other(.Mul) + Other(.Sub) : quotient;
			case .UDIV: return Other(.LShr);
			case .UREM: return Other(.And);
			default:
			}
		}

		int? found = null;
		let isConstant = info2.IsConstant;
		let isUniform = info2.IsUniform;
		let isUniformConstant = isConstant && isUniform;
		// XOP shifts bytes faster.
		let noXOPBytes = !Has(.XOP) || (legal.ScalarBits != 8);
		Lookup!(found, isUniformConstant && Has(.GFNI), X86CostTables.cArithmeticGFNIUniformConst, op, legal, kind);
		Lookup!(found, isUniformConstant && Has(.BWI), X86CostTables.cArithmeticAVX512BWUniformConst, op, legal, kind);
		Lookup!(found, isUniformConstant && Has(.AVX512), X86CostTables.cArithmeticAVX512UniformConst, op, legal, kind);
		Lookup!(found, isUniformConstant && Has(.AVX2), X86CostTables.cArithmeticAVX2UniformConst, op, legal, kind);
		Lookup!(found, isUniformConstant && Has(.AVX) && noXOPBytes, X86CostTables.cArithmeticAVXUniformConst, op, legal, kind);
		Lookup!(found, isUniformConstant && Has(.SSE2) && noXOPBytes, X86CostTables.cArithmeticSSE2UniformConst, op, legal, kind);
		Lookup!(found, isConstant && Has(.BWI), X86CostTables.cArithmeticAVX512BWConst, op, legal, kind);
		Lookup!(found, isConstant && Has(.AVX512), X86CostTables.cArithmeticAVX512Const, op, legal, kind);
		Lookup!(found, isConstant && Has(.AVX2), X86CostTables.cArithmeticAVX2Const, op, legal, kind);
		Lookup!(found, isConstant && Has(.AVX), X86CostTables.cArithmeticAVXConst, op, legal, kind);
		Lookup!(found, isConstant && Has(.SSE41), X86CostTables.cArithmeticSSE41Const, op, legal, kind);
		Lookup!(found, isConstant && Has(.SSE2), X86CostTables.cArithmeticSSE2Const, op, legal, kind);
		Lookup!(found, isUniform && Has(.BWI), X86CostTables.cArithmeticAVX512BWUniform, op, legal, kind);
		Lookup!(found, isUniform && Has(.AVX512), X86CostTables.cArithmeticAVX512Uniform, op, legal, kind);
		Lookup!(found, isUniform && Has(.AVX2), X86CostTables.cArithmeticAVX2Uniform, op, legal, kind);
		Lookup!(found, isUniform && Has(.AVX) && noXOPBytes, X86CostTables.cArithmeticAVXUniform, op, legal, kind);
		Lookup!(found, isUniform && Has(.SSE2) && noXOPBytes, X86CostTables.cArithmeticSSE2Uniform, op, legal, kind);
		Lookup!(found, Has(.DQI), X86CostTables.cArithmeticAVX512DQ, op, legal, kind);
		Lookup!(found, Has(.BWI), X86CostTables.cArithmeticAVX512BW, op, legal, kind);
		Lookup!(found, Has(.AVX512), X86CostTables.cArithmeticAVX512, op, legal, kind);
		if (found == null)
		{
			// Shifts of words by constants become multiplications.
			if ((op == .SHL) && isConstant && ((Has(.AVX512) && (legal == .v32i16)) || (Has(.AVX2) && (legal == .v16i16))))
				return Other(.Mul);
			if (!(Has(.XOP) && (legal == .v4i32)))
				Lookup!(found, Has(.AVX2), X86CostTables.cArithmeticAVX2Shift, op, legal, kind);
			// XOP shifts to the right by a negated count, which costs nothing if it is constant.
			Lookup!(found, Has(.XOP), X86CostTables.cArithmeticXOPShift, (isConstant && ((op == .SRL) || (op == .SRA))) ? X86CostOp.SHL : op, legal, kind);
			if ((op == .SHL) && isConstant && !isUniform && ((((legal == .v8i16) || (legal == .v4i32)) && Has(.SSE2)) ||
				(((legal == .v16i16) || (legal == .v8i32)) && Has(.AVX))))
				op = .MUL;
		}
		Lookup!(found, Has(.UseGLMDivSqrtCosts), X86CostTables.cArithmeticGLM, op, legal, kind);
		Lookup!(found, Has(.UseSLMArithCosts), X86CostTables.cArithmeticSLM, op, legal, kind);
		Lookup!(found, Has(.AVX2), X86CostTables.cArithmeticAVX2, op, legal, kind);
		Lookup!(found, Has(.AVX), X86CostTables.cArithmeticAVX1, op, legal, kind);
		Lookup!(found, Has(.SSE42), X86CostTables.cArithmeticSSE42, op, legal, kind);
		Lookup!(found, Has(.SSE41), X86CostTables.cArithmeticSSE41, op, legal, kind);
		Lookup!(found, Has(.SSSE3), X86CostTables.cArithmeticSSSE3, op, legal, kind);
		Lookup!(found, Has(.SSE2), X86CostTables.cArithmeticSSE2, op, legal, kind);
		Lookup!(found, Has(.SSE1), X86CostTables.cArithmeticSSE1, op, legal, kind);
		Lookup!(found, mSubtarget.mIs64Bit, X86CostTables.cArithmeticX64, op, legal, kind);
		Lookup!(found, true, X86CostTables.cArithmeticX86, op, legal, kind);
		if (found != null)
			return count * found.Value;

		if (kind == .RecipThroughput)
		{
			if (!type.IsInteger)
				return Unsupported(scope $"throughput of '{opcode.Name}' on {type}");
			switch (op)
			{
			case .UDIV, .SDIV: return cBasic;
			case .UREM, .SREM:
				return GetArithmeticInstrCost((op == .SREM) ? .SDiv : .UDiv, type, kind, info1, info2) + GetArithmeticInstrCost(.Mul, type, kind) +
					GetArithmeticInstrCost(.Sub, type, kind);
			default: return count;
			}
		}
		if (kind == .CodeSize)
		{
			switch (op)
			{
			case .FADD, .FSUB, .FMUL, .FDIV, .FNEG, .AND, .OR, .XOR: return count;
			default:
			}
		}
		return base.GetArithmeticInstrCost(opcode, type, kind, info1, info2, operands, context);
	}

	int? FindCast(X86CostOp op, EVT to, EVT from, TargetCostKind kind)
	{
		int? found = null;
		mixin LookupCast(bool condition, var table)
		{
			if ((found == null) && condition)
				found = Find(table, op, to, kind, from);
		}
		let wide = mSubtarget.UsesAVX512Registers;
		LookupCast!(wide && Has(.BWI), X86CostTables.cCastAVX512BW);
		LookupCast!(wide && Has(.DQI), X86CostTables.cCastAVX512DQ);
		LookupCast!(wide, X86CostTables.cCastAVX512F);
		LookupCast!(Has(.BWI), X86CostTables.cCastAVX512BWVL);
		LookupCast!(Has(.DQI), X86CostTables.cCastAVX512DQVL);
		LookupCast!(Has(.AVX512), X86CostTables.cCastAVX512VL);
		LookupCast!(Has(.AVX2), X86CostTables.cCastAVX2);
		LookupCast!(Has(.AVX), X86CostTables.cCastAVX);
		LookupCast!(Has(.F16C), X86CostTables.cCastF16);
		LookupCast!(Has(.SSE41), X86CostTables.cCastSSE41);
		LookupCast!(Has(.SSE2), X86CostTables.cCastSSE2);
		return found;
	}

	public override InstructionCost GetCastInstrCost(Opcode opcode, IRType to, IRType from, CastContextHint hint, TargetCostKind kind, Instruction inst = null)
	{
		let toType = TypeOf(to);
		let fromType = TypeOf(from);
		if ((toType == .Other) || (fromType == .Other))
			return Unsupported(scope $"cast from {from} to {to}");
		let op = OpOf(opcode);
		let (fromCount, legalFrom) = mSubtarget.GetLegalizationCost(fromType);
		let (toCount, legalTo) = mSubtarget.GetLegalizationCost(toType);
		if (op != null)
		{
			// The tables have both types as they are, for special cases, and legal types.
			if (let cost = FindCast(op.Value, toType, fromType, kind))
				return cost;
			// Conversions of half that no table has call the library.
			if (((op == .FP_ROUND) && (toType == .f16)) || ((op == .FP_EXTEND) && (fromType == .f16)))
				return 64;
			if ((op == .TRUNCATE) && (legalFrom == legalTo))
				return cFree;
			if (let cost = FindCast(op.Value, legalTo, legalFrom, kind))
				return Math.Max(fromCount, toCount) * cost;
			let fromBits = from.ScalarSizeInBits;
			if (((op == .SINT_TO_FP) || (op == .UINT_TO_FP)) && (fromBits > 1) && (fromBits < 32))
			{
				// By way of i32. A load extends for free.
				let wide = from.WithNewBitWidth(32);
				InstructionCost cost = 0;
				if (!(from.IsInteger && ((inst?.GetOperand(0) as Instruction)?.mOpcode == .Load)))
					cost = GetCastInstrCost((op == .SINT_TO_FP) ? .SExt : .ZExt, wide, from, hint, kind);
				return cost + GetCastInstrCost(.SIToFP, to, wide, .None, kind);
			}
			let toBits = to.ScalarSizeInBits;
			if (((op == .FP_TO_SINT) || (op == .FP_TO_UINT)) && (toBits > 1) && (toBits < 32))
			{
				let wide = to.WithNewBitWidth(32);
				return GetCastInstrCost(.FPToSI, wide, from, hint, kind) + GetCastInstrCost(.Trunc, to, wide, .None, kind);
			}
		}
		if ((kind == .RecipThroughput) && !(from.IsInteger && to.IsInteger))
			return Unsupported(scope $"throughput of '{opcode.Name}' from {from} to {to}");
		// Upstream knows no finer cost than free or not for the other kinds.
		if (base.GetCastInstrCost(opcode, to, from, hint, kind, inst) == 0)
			return 0;
		let isScalar = !from.IsVector && !to.IsVector;
		int cost = ((kind == .RecipThroughput) && (fromCount == toCount)) ? fromCount : 1;
		switch (opcode)
		{
		case .Trunc:
			if (legalFrom.IsScalarInteger && legalTo.IsScalarInteger && (legalFrom.Bits > legalTo.Bits))
				return 0;
			return ((fromCount == toCount) && (from.IsInteger == to.IsInteger) && (legalFrom.Bits == legalTo.Bits)) ? 0 : cost;
		case .BitCast:
			// Through the elements, which are in registers of their own already if the vectors are not legal.
			if ((from.IsVector && !to.IsVector && !legalFrom.IsVector) || (to.IsVector && !from.IsVector && !legalTo.IsVector))
				return 0;
			return ((fromCount == toCount) && ((from.IsInteger || from.IsPointer) == (to.IsInteger || to.IsPointer)) && (legalFrom.Bits == legalTo.Bits)) ? 0 : cost;
		case .ZExt, .SExt:
			// 32-bit instructions clear the upper half of the register.
			if ((opcode == .ZExt) && (legalFrom == .i32) && (legalTo == .i64) && mSubtarget.mIs64Bit)
				return 0;
			// Loads can extend.
			return ((hint == .Normal) && isScalar && (fromCount == toCount) && (fromType.Bits >= 8) && IsPlainInteger(fromType) && IsPlainInteger(toType)) ? 0 : cost;
		case .AddrSpaceCast:
			return ((from.AddressSpace < 256) && (to.AddressSpace < 256) &&
				(mLayout.PointerBits(from.AddressSpace) == mLayout.PointerBits(to.AddressSpace))) ? 0 : cost;
		default:
			return cost;
		}
	}

	static bool IsPlainInteger(EVT type)
	{
		switch (type)
		{
		case .i8, .i16, .i32, .i64, .i128: return true;
		default: return false;
		}
	}

	public override InstructionCost GetCmpSelInstrCost(Opcode opcode, IRType type, IRType conditionType, CmpPredicate? predicate, TargetCostKind kind,
		OperandValueInfo info1 = default, OperandValueInfo info2 = default, Instruction inst = null)
	{
		let valueType = TypeOf(type);
		if (type.IsScalableVector)
			return Unsupported(scope $"'{opcode.Name}' on {type}");
		if (valueType == .Other)
			return 1;
		let (count, legal) = mSubtarget.GetLegalizationCost(valueType);
		if (type.IsIntOrIntVector || type.IsFPOrFPVector)
		{
			int extra = 0;
			if ((opcode != .Select) && legal.IsVector && !((Has(.XOP) && (!Has(.AVX2) || (legal.Bits == 128))) ||
				(Has(.AVX512) && (legal.ScalarBits >= 32)) || Has(.BWI)))
			{
				// Not every predicate has an instruction.
				let compare = inst as CmpInst;
				let withConstant = (compare != null) && (compare.GetOperand(1) is Constant);
				if (let known = predicate ?? compare?.mPredicate)
				{
					switch (known)
					{
					case .INE, .ISGE, .ISLE:
						extra = withConstant ? 0 : 1;
					case .IULT, .IUGT:
						extra = withConstant ? 1 : 2;
					case .IULE, .IUGE:
						if ((Has(.SSE41) && (legal.ScalarBits == 32)) || (Has(.SSE2) && (legal.ScalarBits < 32)))
							extra = 1;
						else
							extra = withConstant ? 2 : 3;
					case .ONE, .UEQ:
						if ((conditionType != null) && !Has(.AVX))
						{
							return GetCmpSelInstrCost(opcode, type, conditionType, .UNO, kind, info1, info2) +
								GetCmpSelInstrCost(opcode, type, conditionType, .OEQ, kind, info1, info2) + GetArithmeticInstrCost(.Or, conditionType, kind);
						}
					default:
					}
				}
				else
					extra = 3;
			}
			let op = (opcode == .Select) ? X86CostOp.SELECT : X86CostOp.SETCC;
			int? found = null;
			Lookup!(found, Has(.UseSLMArithCosts), X86CostTables.cCmpSelSLM, op, legal, kind);
			Lookup!(found, Has(.BWI), X86CostTables.cCmpSelAVX512BW, op, legal, kind);
			Lookup!(found, Has(.AVX512), X86CostTables.cCmpSelAVX512, op, legal, kind);
			Lookup!(found, Has(.AVX2), X86CostTables.cCmpSelAVX2, op, legal, kind);
			Lookup!(found, Has(.XOP), X86CostTables.cCmpSelXOP, op, legal, kind);
			Lookup!(found, Has(.AVX), X86CostTables.cCmpSelAVX1, op, legal, kind);
			Lookup!(found, Has(.SSE42), X86CostTables.cCmpSelSSE42, op, legal, kind);
			Lookup!(found, Has(.SSE41), X86CostTables.cCmpSelSSE41, op, legal, kind);
			Lookup!(found, Has(.SSE2), X86CostTables.cCmpSelSSE2, op, legal, kind);
			Lookup!(found, Has(.SSE1), X86CostTables.cCmpSelSSE1, op, legal, kind);
			if (found != null)
				return count * (extra + found.Value);
			if ((kind == .Latency) && (opcode == .Select) && type.IsFPOrFPVector)
				return 3;
		}
		if (type.IsVector && (!legal.IsVector || ((legal.ScalarBits == 1) && (opcode == .Select) && (conditionType != null) && conditionType.IsVector)))
			return Unsupported(scope $"'{opcode.Name}' on {type}");
		return count;
	}

	public override InstructionCost GetMemoryOpCost(Opcode opcode, IRType type, uint64 alignment, int addressSpace, TargetCostKind kind,
		OperandValueInfo info = default, Instruction inst = null)
	{
		if (kind == .RecipThroughput)
			return Unsupported("throughput of memory accesses");
		if ((inst != null) && (inst.mOpcode == .Store))
		{
			// A store with an index register takes two micro-operations.
			if (let gep = ((MemoryInst)inst).Pointer as GetElementPtrInst)
			{
				for (int i = 1; i < gep.NumOperands; i++)
				{
					if (!(gep.GetOperand(i) is Constant))
						return 2;
				}
			}
		}
		return cBasic;
	}

	public override InstructionCost GetCFInstrCost(Opcode opcode, TargetCostKind kind, Instruction inst = null) =>
		(kind == .RecipThroughput) ? cFree : ((opcode == .PHI) ? cFree : cBasic);

	public override InstructionCost GetIntrinsicInstrCost(StringView name, IRType type, Span<Value> operands, CallBase call, TargetCostKind kind)
	{
		var operationType = type;
		X86CostOp? op = null;
		switch (name)
		{
		case "llvm.abs": op = .ABS;
		case "llvm.bitreverse": op = .BITREVERSE;
		case "llvm.bswap": op = .BSWAP;
		case "llvm.ctlz": op = .CTLZ;
		case "llvm.ctpop": op = .CTPOP;
		case "llvm.cttz": op = .CTTZ;
		case "llvm.fshl", "llvm.fshr":
			op = .FSHL;
			if (operands[0] == operands[1])
			{
				APInt amount = ?;
				if (Match(operands[2], m_APIntAllowPoison(ref amount)))
					op = .VROTLI;
				else
					op = (name == "llvm.fshl") ? .ROTL : .ROTR;
			}
		case "llvm.lrint", "llvm.llrint":
			return GetCastInstrCost(.FPToSI, type, operands[0].mType, .None, kind);
		case "llvm.maxnum", "llvm.minnum": op = .FMAXNUM;
		case "llvm.sadd.sat": op = .SADDSAT;
		case "llvm.smax": op = .SMAX;
		case "llvm.smin": op = .SMIN;
		case "llvm.ssub.sat": op = .SSUBSAT;
		case "llvm.uadd.sat": op = .UADDSAT;
		case "llvm.umax": op = .UMAX;
		case "llvm.umin": op = .UMIN;
		case "llvm.usub.sat": op = .USUBSAT;
		case "llvm.sqrt": op = .FSQRT;
		case "llvm.sadd.with.overflow", "llvm.ssub.with.overflow": op = .SADDO;
		case "llvm.uadd.with.overflow", "llvm.usub.with.overflow": op = .UADDO;
		case "llvm.smul.with.overflow": op = .SMULO;
		case "llvm.umul.with.overflow": op = .UMULO;
		default:
		}
		if (type.IsStruct && (op != null))
			operationType = type.mContained[0];
		if (op != null)
		{
			let valueType = TypeOf(operationType);
			if (valueType == .Other)
				return Unsupported(scope $"{name} on {type}");
			let (count, legal) = mSubtarget.GetLegalizationCost(valueType);
			if ((op == .CTTZ) || (op == .CTLZ))
			{
				let hasInstruction = Has((op == .CTTZ) ? .BMI : .LZCNT);
				if (!hasInstruction && !legal.IsVector && ((operands[1] as ConstantInt)?.mValue.IsAllOnes ?? false))
					op = (op == .CTTZ) ? .CTTZ_ZERO_UNDEF : .CTLZ_ZERO_UNDEF;
			}
			if ((op == .FSQRT) && (kind == .CodeSize))
				return count;
			if (let cost = FindIntrinsic(op.Value, legal, kind))
			{
				// Without NaNs a single instruction does.
				if ((op == .FMAXNUM) && (call != null) && call.mFlags.HasFlag(.NoNaNs))
					return count;
				if ((op == .BSWAP) && legal.IsScalarInteger && Has(.MOVBE) && Has(.FastMOVBE) && (call != null))
				{
					// Part of the load or store.
					if ((call.HasOneUse && ((call.mUseList.mUser as Instruction)?.mOpcode == .Store)) ||
						(((operands[0] as Instruction)?.mOpcode == .Load) && operands[0].HasOneUse))
						return cFree;
				}
				return count * cost;
			}
		}
		if (base.GetIntrinsicInstrCost(name, type, operands, call, kind) == 0)
			return 0;
		return GetBasicIntrinsicCost(name, type, operands, kind);
	}

	int? FindIntrinsic(X86CostOp op, EVT legal, TargetCostKind kind)
	{
		let is64Bit = mSubtarget.mIs64Bit;
		int? found = null;
		Lookup!(found, Has(.UseGLMDivSqrtCosts), X86CostTables.cIntrinsicGLM, op, legal, kind);
		Lookup!(found, Has(.UseSLMArithCosts), X86CostTables.cIntrinsicSLM, op, legal, kind);
		Lookup!(found, Has(.VBMI2), X86CostTables.cIntrinsicAVX512VBMI2, op, legal, kind);
		Lookup!(found, Has(.BITALG), X86CostTables.cIntrinsicAVX512BITALG, op, legal, kind);
		Lookup!(found, Has(.VPOPCNTDQ), X86CostTables.cIntrinsicAVX512VPOPCNTDQ, op, legal, kind);
		Lookup!(found, Has(.GFNI), X86CostTables.cIntrinsicGFNI, op, legal, kind);
		Lookup!(found, Has(.CDI), X86CostTables.cIntrinsicAVX512CD, op, legal, kind);
		Lookup!(found, Has(.BWI), X86CostTables.cIntrinsicAVX512BW, op, legal, kind);
		Lookup!(found, Has(.AVX512), X86CostTables.cIntrinsicAVX512, op, legal, kind);
		Lookup!(found, Has(.XOP), X86CostTables.cIntrinsicXOP, op, legal, kind);
		Lookup!(found, Has(.AVX2), X86CostTables.cIntrinsicAVX2, op, legal, kind);
		Lookup!(found, Has(.AVX), X86CostTables.cIntrinsicAVX1, op, legal, kind);
		Lookup!(found, Has(.SSE42), X86CostTables.cIntrinsicSSE42, op, legal, kind);
		Lookup!(found, Has(.SSE41), X86CostTables.cIntrinsicSSE41, op, legal, kind);
		Lookup!(found, Has(.SSSE3), X86CostTables.cIntrinsicSSSE3, op, legal, kind);
		Lookup!(found, Has(.SSE2), X86CostTables.cIntrinsicSSE2, op, legal, kind);
		Lookup!(found, Has(.SSE1), X86CostTables.cIntrinsicSSE1, op, legal, kind);
		Lookup!(found, Has(.BMI) && is64Bit, X86CostTables.cIntrinsicBMI64, op, legal, kind);
		Lookup!(found, Has(.BMI), X86CostTables.cIntrinsicBMI32, op, legal, kind);
		Lookup!(found, Has(.LZCNT) && is64Bit, X86CostTables.cIntrinsicLZCNT64, op, legal, kind);
		Lookup!(found, Has(.LZCNT), X86CostTables.cIntrinsicLZCNT32, op, legal, kind);
		Lookup!(found, Has(.POPCNT) && is64Bit, X86CostTables.cIntrinsicPOPCNT64, op, legal, kind);
		Lookup!(found, Has(.POPCNT), X86CostTables.cIntrinsicPOPCNT32, op, legal, kind);
		Lookup!(found, is64Bit, X86CostTables.cIntrinsicX64, op, legal, kind);
		Lookup!(found, true, X86CostTables.cIntrinsicX86, op, legal, kind);
		return found;
	}

	/// The part of BasicTTIImpl for operations that are either an instruction, a few or a call.
	InstructionCost GetBasicIntrinsicCost(StringView name, IRType type, Span<Value> operands, TargetCostKind kind)
	{
		if (name.StartsWith("llvm.x86."))
			return cBasic;
		bool isScalar = !type.IsVector && !type.IsStruct;
		for (let operand in operands)
			isScalar &= !operand.mType.IsVector;
		let valueType = TypeOf(type);
		if (valueType.IsFloatingPoint)
		{
			let (count, legal) = mSubtarget.GetLegalizationCost(valueType);
			let isCommon = Has(.SSE2) && legal.IsFloatingPoint && ((legal.ScalarBits == 32) || (legal.ScalarBits == 64));
			let legalCost = (count > 1) ? count * 2 : count;
			switch (name)
			{
			case "llvm.fabs", "llvm.copysign", "llvm.canonicalize", "llvm.minimum", "llvm.maximum", "llvm.minimumnum", "llvm.maximumnum":
				if (isCommon)
					return count * 2;
			case "llvm.floor", "llvm.ceil", "llvm.trunc", "llvm.rint", "llvm.nearbyint", "llvm.roundeven":
				if (isCommon && Has(.SSE41))
					return legalCost;
				if (isCommon && isScalar)
					return LibraryCallCost(name, valueType, kind);
			case "llvm.round":
				if (isCommon && Has(.SSE41))
					return count * 2;
				if (isCommon && isScalar)
					return LibraryCallCost(name, valueType, kind);
			case "llvm.fma", "llvm.fmuladd":
				if (isCommon && (Has(.FMA) || Has(.FMA4) || Has(.AVX512)))
					return legalCost;
				// Half is promoted. Vectors of it are not modelled.
				if (legal == .f16)
					return cBasic;
				if ((name == "llvm.fmuladd") && legal.IsFloatingPoint && (legal.ScalarBits != 16))
					return GetArithmeticInstrCost(.FMul, type, kind) + GetArithmeticInstrCost(.FAdd, type, kind);
				if (isCommon && isScalar)
					return LibraryCallCost(name, valueType, kind);
			case "llvm.sin", "llvm.cos", "llvm.tan", "llvm.asin", "llvm.acos", "llvm.atan", "llvm.atan2", "llvm.sinh", "llvm.cosh", "llvm.tanh",
				"llvm.exp", "llvm.exp2", "llvm.exp10", "llvm.log", "llvm.log10", "llvm.log2", "llvm.pow", "llvm.ldexp":
				if (isCommon && isScalar)
					return LibraryCallCost(name, valueType, kind);
			default:
			}
		}
		switch (name)
		{
		case "llvm.ucmp", "llvm.scmp":
			// Two comparisons, extended and subtracted.
			let compared = operands[0].mType;
			let conditionType = type.WithNewBitWidth(1);
			let isSigned = name == "llvm.scmp";
			return GetCmpSelInstrCost(.ICmp, compared, conditionType, isSigned ? .ISGT : .IUGT, kind) +
				GetCmpSelInstrCost(.ICmp, compared, conditionType, isSigned ? .ISLT : .IULT, kind) +
				2 * GetCastInstrCost(.ZExt, type, conditionType, .None, kind) + GetArithmeticInstrCost(.Sub, type, kind);
		case "llvm.memcpy", "llvm.memcpy.inline":
			return (name == "llvm.memcpy") ? cExpensive : cBasic;
		case "llvm.masked.load", "llvm.masked.store", "llvm.masked.gather", "llvm.masked.scatter", "llvm.masked.compressstore",
			"llvm.masked.expandload", "llvm.lround", "llvm.llround", "llvm.fptosi.sat", "llvm.fptoui.sat", "llvm.powi", "llvm.modf", "llvm.sincos",
			"llvm.sincospi", "llvm.smul.fix", "llvm.umul.fix", "llvm.arithmetic.fence", "llvm.get.active.lane.mask":
			return Unsupported(scope $"{name} on {type}");
		}
		if (isScalar && !valueType.IsFloatingPoint && !name.StartsWith("llvm.vector.") && !name.StartsWith("llvm.vp.") && !name.StartsWith("llvm.experimental.v") &&
			!name.StartsWith("llvm.experimental.constrained."))
			return cBasic;
		return Unsupported(scope $"{name} on {type}");
	}

	InstructionCost LibraryCallCost(StringView name, EVT type, TargetCostKind kind)
	{
		if (kind == .CodeSize)
			return 1;
		if ((type == .f32) && mSubtarget.PromotesFloatCalls)
		{
			// The 32-bit library of Microsoft only has these functions for double.
			switch (name)
			{
			case "llvm.acos", "llvm.asin", "llvm.atan", "llvm.ceil", "llvm.cos", "llvm.cosh", "llvm.exp", "llvm.floor", "llvm.log", "llvm.log10",
				"llvm.pow", "llvm.sin", "llvm.sinh", "llvm.tan", "llvm.tanh":
				return 1;
			}
		}
		return 10;
	}
}
