// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/{TargetTransformInfo,TargetTransformInfoImpl}.h and llvm/lib/Analysis/TargetTransformInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Target;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Analysis;

/// What a cost measures.
enum TargetCostKind
{
	RecipThroughput,
	Latency,
	CodeSize,
	/// The weighted sum of size and latency: micro-operations, in short.
	SizeAndLatency
}

/// What is known about an operand of an instruction whose cost is asked for.
struct OperandValueInfo
{
	public enum Kind { AnyValue, UniformValue, UniformConstant, NonUniformConstant }
	public enum Properties { None, PowerOf2, NegatedPowerOf2 }

	public Kind mKind;
	public Properties mProperties;

	public this(Kind kind, Properties properties)
	{
		mKind = kind;
		mProperties = properties;
	}

	public bool IsConstant => (mKind == .UniformConstant) || (mKind == .NonUniformConstant);
	public bool IsUniform => (mKind == .UniformConstant) || (mKind == .UniformValue);
	public bool IsPowerOf2 => mProperties == .PowerOf2;
	public bool IsNegatedPowerOf2 => mProperties == .NegatedPowerOf2;
	public Self WithoutProperties => .(mKind, .None);
}

enum ShuffleKind
{
	Broadcast,
	Reverse,
	Select,
	Transpose,
	InsertSubvector,
	ExtractSubvector,
	PermuteTwoSrc,
	PermuteSingleSrc,
	Splice
}

/// How the value to extend is loaded, or the truncated value stored.
enum CastContextHint
{
	None,
	Normal,
	Masked,
	GatherScatter,
	Interleave,
	Reversed
}

/// Answers questions about the target that optimizations ask. This class answers as if nothing was known about the
/// target; targets derive from it. As upstream, that is also the answer for modules without a target triple.
///
/// A query that a target does not answer yet has to call Unsupported, which makes the whole run fail with a message:
/// passes would decide otherwise than upstream on an invented answer.
class TargetTransformInfo : IAnalysis<TargetTransformInfo>
{
	public const int cFree = 0;
	public const int cBasic = 1;
	public const int cExpensive = 4;

	protected DataLayout mLayout;
	AnalysisManager mAnalyses;

	public static bool DependsOnlyOnCFG => true;
	public static bool IsStateless => true;

	public this(DataLayout layout, AnalysisManager analyses)
	{
		mLayout = layout;
		mAnalyses = analyses;
	}

	/// Functions that only this module calls may use the fast calling convention.
	public virtual bool UseFastCCForInternalCall(IRFunction func) => true;

	/// The caller may take in the code of the callee, which was written for the target features of that one.
	public virtual bool AreInlineCompatible(IRFunction caller, IRFunction callee) => HaveSameTargetAttributes(caller, callee);

	/// Caller and callee agree on how values of these types are passed.
	public virtual bool AreTypesABICompatible(IRFunction caller, IRFunction callee, Span<IRType> types) => HaveSameTargetAttributes(caller, callee);

	static bool HaveSameTargetAttributes(IRFunction a, IRFunction b)
	{
		for (let key in StringView[2]("target-cpu", "target-features"))
		{
			let first = a.GetFnAttribute(key), second = b.GetFnAttribute(key);
			if (((first == null) != (second == null)) || ((first != null) && (StringView(first.mString) != second.mString)))
				return false;
		}
		return true;
	}

	/// Added to the threshold of the inliner when the callee has many vector instructions, in percent.
	public virtual int InlinerVectorBonusPercent => 150;
	/// What a call costs less to inline when the callee goes away with it.
	public virtual int LastCallToStaticBonus => 15000;
	/// How much the cycles saved by inlining count: where they decide for it, and where they decide against it if there are too few.
	public virtual int InlineSavingsMultiplier => 8;
	public virtual int InlineSavingsProfitableMultiplier => 8;

	/// Whether operations on a floating point type take a library call.
	public virtual bool IsFPOpExpensive(IRType type) => false;

	/// How many comparisons a switch takes about, or 1 and the size of the table for a jump table.
	public virtual int EstimateCaseClusters(Instruction switchInst, out uint64 jumpTableSize, ProfileSummaryInfo summary, BlockFrequencyInfo frequencies)
	{
		jumpTableSize = 0;
		return switchInst.NumSuccessors - 1;
	}

	public static TargetTransformInfo Run(IRFunction func, AnalysisManager analyses)
	{
		let module = func.mModule;
		StringView triple = module.mTargetTriple;
		if (!triple.IsEmpty)
		{
			if (X86Subtarget.IsKnownTriple(triple))
				return new X86TTIImpl(module.mDataLayout, analyses, new X86Subtarget(func, analyses, analyses.mMachine));
			analyses.ReportUnsupported(scope $"cost model of target '{triple}'");
		}
		return new TargetTransformInfo(module.mDataLayout, analyses);
	}

	/// To be returned by queries that are not ported.
	protected InstructionCost Unsupported(StringView query)
	{
		mAnalyses.ReportUnsupported(scope $"target query {query}");
		return .Invalid;
	}

	// Queries that are not costs.

	/// Chance above which a branch counts as predictable, in percent.
	public virtual int PredictableBranchThreshold => 99;
	public virtual InstructionCost BranchMispredictPenalty => 0;
	/// The same according to the scheduling model. (MCSchedModel::MispredictPenalty)
	public virtual int ScheduledMispredictPenalty => 10;

	/// Should the SelectOptimize pass treat an instruction as a select?
	public virtual bool ShouldTreatInstructionLikeSelect(Instruction inst)
	{
		if (InstCast.AsSelectInst(inst) == null)
			return false;
		// A select with two constant operands will usually be better left as a select.
		if ((inst.GetOperand(1) is Constant) && (inst.GetOperand(2) is Constant))
			return false;
		// If the select is a logical-and/logical-or then it is better treated as a and/or by the backend.
		return !PatternMatch.Match(inst, PatternMatch.m_LogicalAnd()) && !PatternMatch.Match(inst, PatternMatch.m_LogicalOr());
	}
	public virtual bool IsProfitableToHoist(Instruction inst) => true;
	public virtual bool IsTypeLegal(IRType type) => false;
	public virtual bool ShouldBuildLookupTables => true;
	public virtual bool ShouldBuildLookupTablesForConstant(Constant constant) => true;
	/// Whether there are loads (or stores) that a condition turns off. Without a type: for any type at all.
	public virtual bool HasConditionalLoadStoreForType(IRType type, bool isStore) => false;
	// Whether there are instructions for the masked memory intrinsics.
	public virtual bool IsLegalMaskedLoad(IRType type, uint64 align) => false;
	public virtual bool IsLegalMaskedStore(IRType type, uint64 align) => false;
	public virtual bool IsLegalMaskedGather(IRType type, uint64 align) => false;
	public virtual bool IsLegalMaskedScatter(IRType type, uint64 align) => false;
	public virtual bool ForceScalarizeMaskedGather(IRType type, uint64 align) => false;
	public virtual bool ForceScalarizeMaskedScatter(IRType type, uint64 align) => false;
	public virtual bool IsLegalMaskedExpandLoad(IRType type, uint64 align) => false;
	public virtual bool IsLegalMaskedCompressStore(IRType type, uint64 align) => false;
	public virtual bool IsLegalMaskedVectorHistogram(IRType addressType, IRType dataType) => false;
	/// For the address global + offset + base register + scale * index register.
	public virtual bool IsLegalAddressingMode(IRType accessType, GlobalValue global, int offset, bool hasBase, int scale, int addressSpace) =>
		(global == null) && (offset == 0) && ((scale == 0) || (scale == 1));

	/// The target has an instruction that gives quotient and remainder.
	public virtual bool HasDivRemOp(IRType type, bool isSigned) => false;

	/// Whether a call of the function becomes a call, not a few instructions.
	public virtual bool IsLoweredToCall(IRFunction func)
	{
		if (func.IsIntrinsic)
			return false;
		if (func.mLinkage.IsLocal || func.Name.IsEmpty)
			return true;
		switch (func.Name)
		{
		case "copysign", "copysignf", "copysignl", "fabs", "fabsf", "fabsl", "fmin", "fminf", "fminl", "fmax", "fmaxf", "fmaxl",
			"sin", "sinf", "sinl", "cos", "cosf", "cosl", "tan", "tanf", "tanl", "asin", "asinf", "asinl", "acos", "acosf", "acosl",
			"atan", "atanf", "atanl", "atan2", "atan2f", "atan2l", "sinh", "sinhf", "sinhl", "cosh", "coshf", "coshl",
			"tanh", "tanhf", "tanhl", "sqrt", "sqrtf", "sqrtl", "exp10", "exp10l", "exp10f",
			"pow", "powf", "powl", "exp2", "exp2l", "exp2f", "floor", "floorf", "ceil", "round", "ffs", "ffsl", "abs", "labs", "llabs":
			return false;
		default:
			return true;
		}
	}

	// Costs. Missing operands may be left out.

	public virtual InstructionCost GetArithmeticInstrCost(Opcode opcode, IRType type, TargetCostKind kind, OperandValueInfo info1 = default,
		OperandValueInfo info2 = default, Span<Value> operands = default, Instruction context = null)
	{
		switch (opcode)
		{
		case .FDiv, .FRem, .SDiv, .SRem, .UDiv, .URem:
			return cExpensive;
		case .And, .Or:
			// Widenable conditions become constants in the end.
			for (let operand in operands)
			{
				if (let call = operand as CallBase)
				{
					if (call.IntrinsicBase == "llvm.experimental.widenable.condition")
						return cFree;
				}
			}
		default:
		}
		return ((kind == .Latency) && type.IsFPOrFPVector) ? 3 : 1;
	}

	public virtual InstructionCost GetCastInstrCost(Opcode opcode, IRType to, IRType from, CastContextHint hint, TargetCostKind kind, Instruction inst = null)
	{
		let fromSize = from.ScalarSizeInBits;
		let toSize = to.ScalarSizeInBits;
		switch (opcode)
		{
		case .IntToPtr:
			return (mLayout.IsLegalInteger(fromSize) && (fromSize <= PointerSize(to))) ? 0 : 1;
		case .PtrToAddr:
			return mLayout.IsLegalInteger(toSize) ? 0 : 1;
		case .PtrToInt:
			return (mLayout.IsLegalInteger(toSize) && (toSize >= PointerSize(from))) ? 0 : 1;
		case .BitCast:
			return ((to == from) || (to.IsPointer && from.IsPointer)) ? 0 : 1;
		case .Trunc:
			// Assuming that the target compares and shifts right in that width.
			return (!to.IsScalable && mLayout.IsLegalInteger((int)mLayout.SizeInBits(to))) ? 0 : 1;
		default:
			return 1;
		}
	}

	int PointerSize(IRType type) => (int)mLayout.SizeInBits(type.ScalarType);

	public virtual InstructionCost GetCmpSelInstrCost(Opcode opcode, IRType type, IRType conditionType, CmpPredicate? predicate, TargetCostKind kind,
		OperandValueInfo info1 = default, OperandValueInfo info2 = default, Instruction inst = null) => 1;

	public virtual InstructionCost GetMemoryOpCost(Opcode opcode, IRType type, uint64 alignment, int addressSpace, TargetCostKind kind,
		OperandValueInfo info = default, Instruction inst = null) => 1;

	public virtual InstructionCost GetCFInstrCost(Opcode opcode, TargetCostKind kind, Instruction inst = null) =>
		// A phi is free unless it needs a register.
		((opcode == .PHI) && (kind != .RecipThroughput)) ? 0 : 1;

	public virtual InstructionCost GetInsertExtractValueCost(Opcode opcode, TargetCostKind kind) =>
		((opcode == .InsertValue) && (kind != .RecipThroughput)) ? cBasic : cFree;

	/// For an unknown position the index is null.
	public virtual InstructionCost GetVectorInstrCost(Opcode opcode, IRType vectorType, TargetCostKind kind, int? index, Value operand0 = null, Value operand1 = null) => 1;

	public virtual InstructionCost GetShuffleCost(ShuffleKind shuffle, IRType to, IRType from, Span<int32> mask, TargetCostKind kind, int index,
		IRType subType, Span<Value> operands = default, Instruction context = null) => 1;

	/// Repeats each element. Without demanded elements, all of the result count.
	public virtual InstructionCost GetReplicationShuffleCost(IRType elementType, int factor, int count, TargetCostKind kind, APInt? demanded = null) => 1;

	/// The name is without the suffix for the types. The call may be missing.
	public virtual InstructionCost GetIntrinsicInstrCost(StringView name, IRType type, Span<Value> operands, CallBase call, TargetCostKind kind)
	{
		if (name.StartsWith("llvm.coro."))
		{
			switch (name.Substring(10))
			{
			case "alloc", "begin", "begin.custom.abi", "free", "end", "frame", "size", "align", "suspend", "subfn.addr":
				return 0;
			}
		}
		switch (name)
		{
		case "llvm.allow.runtime.check", "llvm.allow.ubsan.check", "llvm.annotation", "llvm.assume", "llvm.sideeffect", "llvm.pseudoprobe",
			"llvm.arithmetic.fence", "llvm.dbg.assign", "llvm.dbg.declare", "llvm.dbg.value", "llvm.dbg.label", "llvm.invariant.start",
			"llvm.invariant.end", "llvm.launder.invariant.group", "llvm.strip.invariant.group", "llvm.is.constant", "llvm.lifetime.start",
			"llvm.lifetime.end", "llvm.experimental.noalias.scope.decl", "llvm.objectsize", "llvm.ptr.annotation", "llvm.var.annotation",
			"llvm.experimental.gc.result", "llvm.experimental.gc.relocate", "llvm.threadlocal.address",
			"llvm.experimental.widenable.condition", "llvm.ssa.copy":
			// These become no code.
			return 0;
		default:
			return 1;
		}
	}

	/// An intrinsic of which only the types are known.
	public virtual InstructionCost GetIntrinsicTypeCost(IntrinsicID id, IRType type, Span<IRType> arguments, TargetCostKind kind) =>
		GetIntrinsicInstrCost(Intrinsic.Get(id).mName, type, default, null, kind);

	// Vectors

	/// Whether there are registers for vectors.
	public virtual bool HasVectorRegisters => true;
	public virtual int VectorRegisterBitWidth => 32;
	public virtual int MinVectorRegisterBitWidth => 128;
	/// To insert or extract the demanded elements one by one.
	public virtual InstructionCost GetScalarizationOverhead(IRType type, APInt demandedElements, bool isInsert, bool isExtract, TargetCostKind kind) => 0;
	/// Flags are given if the order matters without permission to reassociate.
	public virtual InstructionCost GetArithmeticReductionCost(Opcode opcode, IRType type, TargetCostKind kind, InstFlags? flags = null) => 1;
	/// Of extended elements.
	public virtual InstructionCost GetExtendedReductionCost(Opcode opcode, bool isUnsigned, IRType result, IRType type, TargetCostKind kind) => 1;
	/// Of the products of extended elements.
	public virtual InstructionCost GetMulAccReductionCost(bool isUnsigned, Opcode opcode, IRType result, IRType type, TargetCostKind kind) => 1;
	public virtual InstructionCost GetAddressComputationCost(IRType pointerType, TargetCostKind kind) => 0;

	/// For a getelementptr whose result is used to access the type, if that is known.
	public virtual InstructionCost GetGEPCost(User gep, Span<Value> operands, IRType accessType, TargetCostKind kind)
	{
		var accessType;
		let pointer = operands[0];
		let global = pointer.StripPointerCasts() as GlobalValue;
		if (operands.Length == 1)
			return (global == null) ? cFree : cBasic;
		var offset = APInt(mLayout.PointerBits(pointer.mType.AddressSpace), 0);
		let width = offset.Width;
		int scale = 0;
		IRType target = null;
		for (var step = GepTypes.GepTypeBegin(gep); step.OperandIndex < operands.Length; step.Next())
		{
			target = step.IndexedType;
			let operand = operands[step.OperandIndex];
			let constant = (operand as ConstantInt) ?? (VectorUtils.GetSplatValue(operand) as ConstantInt);
			if (step.IsStruct)
			{
				offset += APInt(width, mLayout.GetStructLayout(step.StructType).mOffsets[(int)constant.ZExtValue]);
				continue;
			}
			if (target.IsScalable)
				return cBasic;
			let size = (int)step.GetSequentialElementStride(mLayout).FixedValue;
			if (constant != null)
				offset += constant.mValue.SExtOrTrunc(width) * APInt(width, (uint64)size);
			else
			{
				// No address has two scaled registers.
				if (scale != 0)
					return cBasic;
				scale = size;
			}
		}
		if (accessType == null)
			accessType = target;
		// Such an address is computed by the access itself.
		return IsLegalAddressingMode(accessType, global, offset.SExtOrTrunc(64).SExtValue, global == null, scale, pointer.mType.AddressSpace) ? cFree : cBasic;
	}

	public static OperandValueInfo GetOperandInfo(Value value)
	{
		if (value is UndefValue)
			return default;
		if (value is ConstantFP)
			return .(.UniformConstant, .None);
		OperandValueInfo.Properties PropertiesOf(Value constant)
		{
			if (let number = constant as ConstantInt)
			{
				if (number.mValue.IsPowerOf2)
					return .PowerOf2;
				if (number.mValue.IsNegatedPowerOf2)
					return .NegatedPowerOf2;
			}
			return .None;
		}
		if ((value is ConstantInt) && value.mType.IsInteger)
			return .(.UniformConstant, PropertiesOf(value));
		OperandValueInfo.Kind kind = .AnyValue;
		if (let shuffle = value as ShuffleVectorInst)
		{
			if (shuffle.IsZeroEltSplat)
				kind = .UniformValue;
		}
		if (let splat = VectorUtils.GetSplatValue(value))
		{
			// Not aware of loops, so only what is obviously uniform.
			if ((splat is Argument) || (splat is GlobalValue))
				return .(.UniformValue, .None);
			if (splat is Constant)
				return .(.UniformConstant, PropertiesOf(splat));
			return .(kind, .None);
		}
		let constant = value as Constant;
		if ((constant == null) || !(value is ConstantAggregate) || !value.mType.IsVector)
			return .(kind, .None);
		// Upstream looks only at vectors of plain numbers of common sizes.
		OperandValueInfo.Properties common = .None;
		for (int i < constant.NumOperands)
		{
			let properties = PropertiesOf(constant.GetOperand(i));
			if ((properties == .None) || ((i > 0) && (properties != common)))
				return .(.NonUniformConstant, .None);
			common = properties;
		}
		switch (value.mType.ElementType.BitWidth)
		{
		case 8, 16, 32, 64: return .(.NonUniformConstant, common);
		default: return .(.NonUniformConstant, .None);
		}
	}

	public static CastContextHint GetCastContextHint(Instruction inst)
	{
		CastContextHint HintOf(Value value, Opcode access, StringView masked, StringView gathered)
		{
			let user = value as Instruction;
			if (user == null)
				return .None;
			if (user.mOpcode == access)
				return .Normal;
			if (let call = user as CallBase)
			{
				let name = call.IntrinsicBase;
				if (name == masked)
					return .Masked;
				if (name == gathered)
					return .GatherScatter;
			}
			return .None;
		}
		if (inst == null)
			return .None;
		switch (inst.mOpcode)
		{
		case .ZExt, .SExt, .FPExt:
			return HintOf(inst.GetOperand(0), .Load, "llvm.masked.load", "llvm.masked.gather");
		case .Trunc, .FPTrunc:
			if (!inst.HasOneUse)
				return .None;
			return HintOf(inst.mUseList.mUser, .Store, "llvm.masked.store", "llvm.masked.scatter");
		default:
			return .None;
		}
	}

	public InstructionCost GetInstructionCost(User user, TargetCostKind kind)
	{
		let operands = scope Value[user.NumOperands];
		for (int i < operands.Count)
			operands[i] = user.GetOperand(i);
		return GetInstructionCost(user, operands, kind);
	}

	/// The cost of an instruction or constant expression as if it had these operands.
	public virtual InstructionCost GetInstructionCost(User user, Span<Value> operands, TargetCostKind kind)
	{
		let inst = user as Instruction;
		let type = user.mType;
		if (let call = user as CallBase)
		{
			if (call.IntrinsicBase.IsEmpty)
			{
				if (let func = call.CalledFunction)
					return IsLoweredToCall(func) ? cBasic * (func.mArgs.Count + 1) : cBasic;
				return cBasic * (call.mNumArgs + 1);
			}
			return GetIntrinsicInstrCost(call.IntrinsicBase, type, operands.Slice(0, call.mNumArgs), call, kind);
		}
		let opcode = (inst != null) ? inst.mOpcode : ((ConstantExpr)user).mOpcode;
		switch (opcode)
		{
		case .Br, .Ret, .PHI, .Switch:
			return GetCFInstrCost(opcode, kind, inst);
		case .Freeze:
			return cFree;
		case .ExtractValue, .InsertValue:
			return GetInsertExtractValueCost(opcode, kind);
		case .Alloca:
			return ((AllocaInst)inst).IsStatic ? cFree : cBasic;
		case .GetElementPtr:
			IRType access = null;
			if ((inst != null) && inst.HasOneUser)
				access = GetAccessedType((Instruction)inst.mUseList.mUser);
			return GetGEPCost(user, operands, access, kind);
		case .FNeg:
			return GetArithmeticInstrCost(opcode, type, kind, GetOperandInfo(operands[0]), default, operands, inst);
		case .Store:
			let memory = (MemoryInst)inst;
			return GetMemoryOpCost(opcode, operands[0].mType, memory.mAlign, memory.Pointer.mType.AddressSpace, kind, GetOperandInfo(operands[0]), inst);
		case .Load:
			if (kind == .Latency)
				return 4;
			let memory = (MemoryInst)inst;
			var loaded = type;
			// If the only use is a truncation to the size of a register, instruction selection makes one load of both.
			if ((kind == .CodeSize) && inst.HasOneUse && !type.IsVector)
			{
				if (let truncation = inst.mUseList.mUser as Instruction)
				{
					if (truncation.mOpcode == .Trunc)
						loaded = truncation.mType;
				}
			}
			return GetMemoryOpCost(opcode, loaded, memory.mAlign, memory.Pointer.mType.AddressSpace, kind, default, inst);
		case .Select:
			Value a = null, b = null;
			if (Match(user, m_LogicalAnd(m_Value(ref a), m_Value(ref b))))
				return GetArithmeticInstrCost(.And, type, kind, GetOperandInfo(a), GetOperandInfo(b), scope Value[](a, b), inst);
			if (Match(user, m_LogicalOr(m_Value(ref a), m_Value(ref b))))
				return GetArithmeticInstrCost(.Or, type, kind, GetOperandInfo(a), GetOperandInfo(b), scope Value[](a, b), inst);
			return GetCmpSelInstrCost(opcode, type, operands[0].mType, null, kind, GetOperandInfo(operands[1]), GetOperandInfo(operands[2]), inst);
		case .ICmp, .FCmp:
			return GetCmpSelInstrCost(opcode, operands[0].mType, type, (inst as CmpInst)?.mPredicate, kind, GetOperandInfo(operands[0]), GetOperandInfo(operands[1]), inst);
		case .InsertElement:
			return (inst == null) ? cBasic : GetVectorInstrCost(opcode, type, kind, IndexOf(operands[2]), inst.GetOperand(0), inst.GetOperand(1));
		case .ExtractElement:
			return (inst == null) ? cBasic : GetVectorInstrCost(opcode, operands[0].mType, kind, IndexOf(operands[1]));
		case .ShuffleVector:
			return (inst == null) ? cBasic : GetShuffleVectorCost((ShuffleVectorInst)inst, operands, kind);
		default:
			if (opcode.IsBinaryOp)
				return GetArithmeticInstrCost(opcode, type, kind, GetOperandInfo(operands[0]), GetOperandInfo(operands[1]), operands, inst);
			if (opcode.IsCast)
				return GetCastInstrCost(opcode, type, operands[0].mType, GetCastContextHint(inst), kind, inst);
			// By default, instructions are simple.
			return cBasic;
		}
	}

	/// The type that an instruction loads or stores, or null.
	static IRType GetAccessedType(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Store: return inst.GetOperand(0).mType;
		case .Load, .AtomicRMW: return inst.mType;
		case .AtomicCmpXchg: return inst.GetOperand(2).mType;
		case .Call, .Invoke:
			switch (((CallBase)inst).IntrinsicBase)
			{
			case "llvm.masked.load", "llvm.masked.gather", "llvm.masked.expandload", "llvm.vp.load", "llvm.vp.gather", "llvm.experimental.vp.strided.load":
				return inst.mType;
			case "llvm.masked.store", "llvm.masked.scatter", "llvm.masked.compressstore", "llvm.vp.store", "llvm.vp.scatter", "llvm.experimental.vp.strided.store":
				return inst.GetOperand(0).mType;
			default: return null;
			}
		default: return null;
		}
	}

	static int? IndexOf(Value value)
	{
		let index = value as ConstantInt;
		return ((index != null) && (index.mValue.ActiveBits <= 32)) ? (int)index.ZExtValue : null;
	}

	/// Whether each element of the source is repeated the same number of times: <0, 0, 1, 1>.
	static bool IsReplicationMask(Span<int32> mask, int sourceCount)
	{
		if (mask.Length % sourceCount != 0)
			return false;
		let factor = mask.Length / sourceCount;
		for (let element in mask)
		{
			if ((element >= 0) && (element != @element.Index / factor))
				return false;
		}
		return true;
	}

	InstructionCost GetShuffleVectorCost(ShuffleVectorInst shuffle, Span<Value> operands, TargetCostKind kind)
	{
		let type = shuffle.mType;
		let from = operands[0].mType;
		let mask = scope List<int32>(shuffle.mMask);
		Span<int32> maskSpan = mask;
		bool isPoison = true;
		for (let element in mask)
			isPoison &= element < 0;
		if (isPoison)
			return cFree;
		let context = shuffle.Context;
		int sourceCount = (int)from.NumElements;
		int index = 0;
		int subCount = 0;
		InstructionCost Cost(ShuffleKind shuffleKind, int index = 0, IRType subType = null) =>
			GetShuffleCost(shuffleKind, type, from, shuffle.mMask, kind, index, subType, operands, shuffle);
		if (shuffle.ChangesLength)
		{
			// A source that only becomes wider needs no code.
			if (shuffle.IncreasesLength && shuffle.IsIdentityWithPadding)
				return cFree;
			if (!type.IsScalable)
			{
				if (ShuffleVectorInst.IsExtractSubvectorMask(maskSpan, sourceCount, ref index))
					return Cost(.ExtractSubvector, index, type);
				if (ShuffleVectorInst.IsInsertSubvectorMask(maskSpan, sourceCount, ref subCount, ref index))
					return Cost(.InsertSubvector, index, context.GetVector(type.ElementType, (uint64)subCount, false));
				if (IsReplicationMask(maskSpan, sourceCount))
					return GetReplicationShuffleCost(from.ElementType, mask.Count / sourceCount, sourceCount, kind);
			}
			let permute = (operands[1] is UndefValue) ? ShuffleKind.PermuteSingleSrc : ShuffleKind.PermuteTwoSrc;
			if (shuffle.IncreasesLength)
			{
				// Widens the sources, which is free, and shuffles in the new width.
				for (var element in ref mask)
				{
					if (element >= sourceCount)
						element += (int32)(mask.Count - sourceCount);
				}
				return GetShuffleCost(permute, type, type, mask, kind, 0, null, operands, shuffle);
			}
			// Shuffles in the old width and takes the lower elements.
			let extract = scope List<int32>();
			for (int32 i < (.)mask.Count)
				extract.Add(i);
			while (mask.Count < sourceCount)
				mask.Add(-1);
			return GetShuffleCost(permute, from, from, mask, kind, 0, null, operands, shuffle) +
				GetShuffleCost(.ExtractSubvector, type, from, extract, kind, 0, type, default, shuffle);
		}
		if (shuffle.IsIdentity)
			return cFree;
		if (shuffle.IsReverse)
			return Cost(.Reverse);
		if (shuffle.IsTranspose)
			return Cost(.Transpose);
		if (shuffle.IsZeroEltSplat)
			return Cost(.Broadcast);
		if (shuffle.IsSingleSource)
			return Cost(.PermuteSingleSrc);
		if (!type.IsScalable && ShuffleVectorInst.IsInsertSubvectorMask(maskSpan, sourceCount, ref subCount, ref index))
			return Cost(.InsertSubvector, index, context.GetVector(type.ElementType, (uint64)subCount, false));
		if (shuffle.IsSelect)
			return Cost(.Select);
		if (ShuffleVectorInst.IsSpliceMask(maskSpan, sourceCount, ref index))
			return Cost(.Splice, index);
		return Cost(.PermuteTwoSrc);
	}
}
