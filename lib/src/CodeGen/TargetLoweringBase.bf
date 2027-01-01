// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/TargetLowering.h (TargetLoweringBase) and llvm/lib/CodeGen/TargetLoweringBase.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.TargetParser;

namespace BeefLLVM.CodeGen;

/// What to do with an operation that is not selected as it is.
enum LegalizeAction : uint8
{
	/// The target has it.
	case Legal;
	/// Do it with a larger type.
	case Promote;
	/// Make it of other operations, or call a library function.
	case Expand;
	case LibCall;
	/// The target lowers it in LowerOperation.
	case Custom;
}

/// What to do with a type that no register class has.
enum LegalizeTypeAction : uint8
{
	case Legal, PromoteInteger, ExpandInteger, SoftenFloat, ExpandFloat, ScalarizeVector, SplitVector, WidenVector, PromoteFloat, SoftPromoteHalf, ScalarizeScalableVector;
}

/// What the bits above the lowest one hold in the result of a comparison.
enum BooleanContent : uint8
{
	case Undefined, ZeroOrOne, ZeroOrNegativeOne;
}

enum SchedPreference : uint8
{
	case None, Source, RegPressure, Hybrid, ILP, VLIW, Fast, Linearize;
}

/// base + offset + global + scale * index
struct AddrMode
{
	public GlobalValue mBaseGlobal;
	public int64 mBaseOffset;
	public bool mHasBaseReg;
	public int64 mScale;
	public int64 mScalableOffset;
}

/// What the target can do with which types. Everything is legal at first but what the constructor says.
abstract class TargetLoweringBase
{
	const int cTypes = (int)MVT.cLast + 1;
	const int cOps = ISD.BUILTIN_OP_END;

	public readonly TargetMachine mTM;
	public readonly MCRegisterInfo mRegisterInfo;
	/// Whether library functions are those of 32-bit processors.
	readonly bool mIs32Bit;

	// Tables by type.
	MCRegisterClass[] mRegClassForVT = new .[cTypes] ~ delete _;
	uint16[] mNumRegistersForVT = new .[cTypes] ~ delete _;
	MVT[] mRegisterTypeForVT = new .[cTypes] ~ delete _;
	MVT[] mTransformToType = new .[cTypes] ~ delete _;
	LegalizeTypeAction[] mTypeActions = new .[cTypes] ~ delete _;

	LegalizeAction[] mOpActions = new .[cTypes * cOps] ~ delete _;
	/// 4 bits for each kind of extension.
	uint16[] mLoadExtActions = new .[cTypes * cTypes] ~ delete _;
	uint16[] mAtomicLoadExtActions = new .[cTypes * cTypes] ~ delete _;
	LegalizeAction[] mTruncStoreActions = new .[cTypes * cTypes] ~ delete _;
	/// 4 bits each for loads, stores, masked loads and masked stores.
	uint16[] mIndexedModeActions = new .[cTypes * cIndexedModes] ~ delete _;
	LegalizeAction[] mCondCodeActions = new .[cTypes * (int)CondCode.SETCC_INVALID] ~ delete _;
	bool[] mTargetDAGCombine = new .[cOps] ~ delete _;
	Dictionary<int, MVT> mPromoteToType = new .() ~ delete _;
	Dictionary<int, LegalizeAction> mPartialReduceActions = new .() ~ delete _;

	const int cIndexedModes = 5;
	const int cIndexedStore = 0, cIndexedLoad = 4, cIndexedMaskedStore = 8, cIndexedMaskedLoad = 12;

	// Settings of the target.
	protected int mMaxStoresPerMemset = 8, mMaxStoresPerMemsetOptSize = 4;
	protected int mMaxStoresPerMemcpy = 8, mMaxStoresPerMemcpyOptSize = 4;
	protected int mMaxStoresPerMemmove = 8, mMaxStoresPerMemmoveOptSize = 4;
	protected int mMaxLoadsPerMemcmp = 8, mMaxLoadsPerMemcmpOptSize = 4;
	protected int mMaxGluedStoresPerMemcpy;
	public int mGatherAllAliasesMaxDepth = 18;
	public bool mHasExtractBitsInsn;
	public bool mJumpIsExpensive = CodeGenTuning.sIsJumpExpensive == true;
	public bool mPredictableSelectIsExpensive;
	public bool mEnableExtLdPromotion;
	public bool mIsStrictFPEnabled;
	public bool mSupportsUnalignedAtomics;
	public Register mStackPointerRegister = .(0);
	protected BooleanContent mBooleanContents;
	protected BooleanContent mBooleanFloatContents;
	protected BooleanContent mBooleanVectorContents;
	public SchedPreference mSchedPreference = .ILP;
	public uint64 mMinStackArgumentAlignment = 1;
	public uint64 mMinFunctionAlignment = 1;
	public uint64 mPrefFunctionAlignment = 1;
	protected uint64 mPrefLoopAlignment = 1;
	protected int mMaxBytesForAlignment;
	public int mMaxAtomicSizeInBits;
	public int mMaxDivRemBitWidth = 128;
	public int mMaxLargeFPConvertBitWidth = 1 << 23;
	public int mMinCmpXchgSizeInBits;
	protected int mMinimumBitTestCmps = 2;
	/// Narrower divisions to try first at run time, by width.
	public Dictionary<int, int> mBypassSlowDivWidths = new .() ~ delete _;

	/// The machine is null if only costs are asked for.
	public this(TargetMachine machine, MCRegisterInfo registerInfo, bool is32BitX86)
	{
		mTM = machine;
		mRegisterInfo = registerInfo;
		mIs32Bit = is32BitX86;
		InitActions();
	}

	void InitActions()
	{
		for (int value = 1; value < cTypes; value++)
		{
			for (int memory = 1; memory < cTypes; memory++)
				mAtomicLoadExtActions[value * cTypes + memory] = (uint16)LegalizeAction.Expand << (4 * (int)LoadExtType.SExtLoad) | (uint16)LegalizeAction.Expand << (4 * (int)LoadExtType.ZExtLoad);
		}
		for (int32 opcode < (int32)cOps)
			SetOperationAction(opcode, .Expand, .i2, .i4);
		for (int value = 1; value < cTypes; value++)
		{
			for (let memory in MVT[?](.i2, .i4, .v128i2, .v64i4))
			{
				SetTruncStoreAction((.)value, memory, .Expand);
				SetLoadExtAction(.ExtLoad, (.)value, memory, .Expand);
				SetLoadExtAction(.ZExtLoad, (.)value, memory, .Expand);
			}
		}
		for (int type = 1; type < cTypes; type++)
		{
			let vt = (MVT)type;
			if (vt.IsFloatingPoint)
			{
				let integer = MVT.Integer(vt.Bits);
				if ((integer != .Invalid) && !vt.IsVector)
				{
					SetOperationAction(ISD.ATOMIC_SWAP, vt, .Promote);
					AddPromotedToType(ISD.ATOMIC_SWAP, vt, integer);
				}
			}
		}
		AddPromotedToType(ISD.FMA, .f16, .f64);
		AddPromotedToType(ISD.STRICT_FMA, .f16, .f64);

		for (int type = 1; type < cTypes; type++)
		{
			let vt = (MVT)type;
			for (int mode = (int)MemIndexedMode.PreInc; mode < cIndexedModes; mode++)
			{
				SetIndexedLoadAction((.)mode, vt, .Expand);
				SetIndexedStoreAction((.)mode, vt, .Expand);
				SetIndexedMaskedLoadAction((.)mode, vt, .Expand);
				SetIndexedMaskedStoreAction((.)mode, vt, .Expand);
			}
			SetOperationActions(vt, .Expand, ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS, ISD.FGETSIGN, ISD.CONCAT_VECTORS, ISD.FMINNUM, ISD.FMAXNUM, ISD.FMINNUM_IEEE,
				ISD.FMAXNUM_IEEE, ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM, ISD.FMAD, ISD.SMIN, ISD.SMAX, ISD.UMIN, ISD.UMAX, ISD.ABS,
				ISD.FSHL, ISD.FSHR, ISD.SADDSAT, ISD.UADDSAT, ISD.SSUBSAT, ISD.USUBSAT, ISD.SSHLSAT, ISD.USHLSAT, ISD.SMULFIX, ISD.SMULFIXSAT, ISD.UMULFIX,
				ISD.UMULFIXSAT, ISD.SDIVFIX, ISD.SDIVFIXSAT, ISD.UDIVFIX, ISD.UDIVFIXSAT, ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT, ISD.IS_FPCLASS, ISD.FCBRT,
				ISD.FLOG, ISD.FLOG2, ISD.FLOG10, ISD.FEXP, ISD.FEXP2, ISD.FEXP10, ISD.FFLOOR, ISD.FNEARBYINT, ISD.FCEIL, ISD.FRINT, ISD.FTRUNC, ISD.FROUNDEVEN,
				ISD.FTAN, ISD.FACOS, ISD.FASIN, ISD.FATAN, ISD.FCOSH, ISD.FSINH, ISD.FTANH, ISD.FATAN2, ISD.FMULADD);
			SetOperationActions(vt, .Expand, ISD.SADDO, ISD.SSUBO, ISD.UADDO, ISD.USUBO, ISD.SMULO, ISD.UMULO, ISD.UADDO_CARRY, ISD.USUBO_CARRY, ISD.SETCCCARRY,
				ISD.SADDO_CARRY, ISD.SSUBO_CARRY, ISD.ADDC, ISD.ADDE, ISD.SUBC, ISD.SUBE, ISD.UCMP, ISD.SCMP, ISD.AVGFLOORS, ISD.AVGFLOORU, ISD.AVGCEILS, ISD.AVGCEILU,
				ISD.ABDS, ISD.ABDU, ISD.CLMUL, ISD.CLMULR, ISD.CLMULH, ISD.TRUNCATE_SSAT_S, ISD.TRUNCATE_SSAT_U, ISD.TRUNCATE_USAT_U, ISD.CTLZ_ZERO_UNDEF,
				ISD.CTTZ_ZERO_UNDEF, ISD.CTLS, ISD.BITREVERSE, ISD.PARITY, ISD.FROUND, ISD.FPOWI, ISD.FLDEXP, ISD.FFREXP, ISD.FSINCOS, ISD.FSINCOSPI, ISD.FMODF);
			if (vt.IsVector)
				SetOperationActions(vt, .Expand, ISD.FCOPYSIGN, ISD.SIGN_EXTEND_INREG, ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG,
					ISD.ZERO_EXTEND_VECTOR_INREG, ISD.SPLAT_VECTOR, ISD.LRINT, ISD.LLRINT, ISD.LROUND, ISD.LLROUND);
			for (int32 opcode < (int32)cOps)
			{
				if (IsConstrainedOp(opcode) || ISD.IsVPOpcode(opcode))
					SetOperationAction(opcode, vt, .Expand);
			}
			SetOperationActions(vt, .Expand, ISD.GET_DYNAMIC_AREA_OFFSET, ISD.VECREDUCE_FADD, ISD.VECREDUCE_FMUL, ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND,
				ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR, ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN, ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN, ISD.VECREDUCE_FMAX,
				ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMAXIMUM, ISD.VECREDUCE_FMINIMUM, ISD.VECREDUCE_SEQ_FADD, ISD.VECREDUCE_SEQ_FMUL, ISD.VECTOR_SPLICE_LEFT,
				ISD.VECTOR_SPLICE_RIGHT, ISD.VECTOR_COMPRESS, ISD.VECTOR_FIND_LAST_ACTIVE, ISD.LOOP_DEPENDENCE_RAW_MASK, ISD.LOOP_DEPENDENCE_WAR_MASK, ISD.GET_FPENV,
				ISD.SET_FPENV, ISD.RESET_FPENV, ISD.MSTORE);
		}

		SetOperationAction(ISD.PREFETCH, .Other, .Expand);
		SetOperationAction(ISD.READCYCLECOUNTER, .i64, .Expand);
		SetOperationAction(ISD.READSTEADYCOUNTER, .i64, .Expand);
		SetOperationAction(ISD.ConstantFP, .Expand, .bf16, .f16, .f32, .f64, .f80, .f128);
		SetOperationAction(ISD.FCANONICALIZE, .Expand, .f16, .f32, .f64, .f128);
		for (let vt in MVT[?](.f32, .f64, .f128))
			SetOperationActions(vt, .LibCall, ISD.LRINT, ISD.LLRINT, ISD.LROUND, ISD.LLROUND);
		SetOperationActions(.f16, .Promote, ISD.FTAN, ISD.FACOS, ISD.FASIN, ISD.FATAN, ISD.FCOSH, ISD.FSINH, ISD.FTANH, ISD.FATAN2);
		SetOperationActions(.Other, .Expand, ISD.TRAP, ISD.DEBUGTRAP, ISD.UBSANTRAP, ISD.GET_FPENV_MEM, ISD.SET_FPENV_MEM, ISD.RESET_FPMODE, ISD.STACKADDRESS);
		SetOperationAction(ISD.GET_FPMODE, .Expand, .i8, .i16, .i32, .i64);
		SetOperationAction(ISD.SET_FPMODE, .Expand, .i8, .i16, .i32, .i64);
		SetOperationAction(ISD.CLEAR_CACHE, .Other, .LibCall);
	}

	static bool IsConstrainedOp(int32 opcode) => ISD.GetNonStrictOpcode(opcode) != null;

	// Filling the tables

	/// The registers for a type, which makes it legal.
	/// Floating point constants that an instruction can make.
	protected List<APFloat> mLegalFPImmediates = new .() ~ delete _;

	protected void AddLegalFPImmediate(APFloat value) => mLegalFPImmediates.Add(value);
	public bool IsFPImmLegal(APFloat value)
	{
		for (let legal in mLegalFPImmediates)
		{
			if (legal == value)
				return true;
		}
		return false;
	}

	protected void AddRegisterClass(MVT type, MCRegisterClass regClass) => mRegClassForVT[(int)type] = regClass;
	protected void ClearRegisterClasses()
	{
		for (var regClass in ref mRegClassForVT)
			regClass = null;
	}

	public void SetOperationAction(int32 opcode, MVT type, LegalizeAction action) => mOpActions[(int)type * cOps + opcode] = action;
	/// For several types.
	public void SetOperationAction(int32 opcode, LegalizeAction action, params MVT[] types)
	{
		for (let type in types)
			SetOperationAction(opcode, type, action);
	}
	/// For several operations.
	public void SetOperationActions(MVT type, LegalizeAction action, params int32[] opcodes)
	{
		for (let opcode in opcodes)
			SetOperationAction(opcode, type, action);
	}

	static void SetNibble(ref uint16 bits, int shift, LegalizeAction action) => bits = (.)((bits & ~(0xF << shift)) | ((int)action << shift));

	public void SetLoadExtAction(LoadExtType extType, MVT value, MVT memory, LegalizeAction action) =>
		SetNibble(ref mLoadExtActions[(int)value * cTypes + (int)memory], 4 * (int)extType, action);
	/// For all kinds of extension.
	public void SetLoadExtActions(MVT value, MVT memory, LegalizeAction action)
	{
		SetLoadExtAction(.SExtLoad, value, memory, action);
		SetLoadExtAction(.ZExtLoad, value, memory, action);
		SetLoadExtAction(.ExtLoad, value, memory, action);
	}
	public void SetAtomicLoadExtAction(LoadExtType extType, MVT value, MVT memory, LegalizeAction action) =>
		SetNibble(ref mAtomicLoadExtActions[(int)value * cTypes + (int)memory], 4 * (int)extType, action);
	public void SetTruncStoreAction(MVT value, MVT memory, LegalizeAction action) => mTruncStoreActions[(int)value * cTypes + (int)memory] = action;
	void SetIndexedModeAction(MemIndexedMode mode, MVT type, int shift, LegalizeAction action) => SetNibble(ref mIndexedModeActions[(int)type * cIndexedModes + (int)mode], shift, action);
	public void SetIndexedLoadAction(MemIndexedMode mode, MVT type, LegalizeAction action) => SetIndexedModeAction(mode, type, cIndexedLoad, action);
	public void SetIndexedStoreAction(MemIndexedMode mode, MVT type, LegalizeAction action) => SetIndexedModeAction(mode, type, cIndexedStore, action);
	public void SetIndexedMaskedLoadAction(MemIndexedMode mode, MVT type, LegalizeAction action) => SetIndexedModeAction(mode, type, cIndexedMaskedLoad, action);
	public void SetIndexedMaskedStoreAction(MemIndexedMode mode, MVT type, LegalizeAction action) => SetIndexedModeAction(mode, type, cIndexedMaskedStore, action);
	public void SetCondCodeAction(CondCode condition, MVT type, LegalizeAction action) => mCondCodeActions[(int)type * (int)CondCode.SETCC_INVALID + (int)condition] = action;
	public void SetPartialReduceMLAAction(int32 opcode, MVT accumulator, MVT input, LegalizeAction action) => mPartialReduceActions[PartialReduceKey(opcode, accumulator, input)] = action;
	static int PartialReduceKey(int32 opcode, MVT accumulator, MVT input) => ((int)opcode * cTypes + (int)accumulator) * cTypes + (int)input;

	/// The type to do an operation with whose action is Promote. Otherwise the next larger legal one that does it is taken.
	public void AddPromotedToType(int32 opcode, MVT from, MVT to) => mPromoteToType[(int)opcode * cTypes + (int)from] = to;
	public void SetOperationPromotedToType(int32 opcode, MVT from, MVT to)
	{
		SetOperationAction(opcode, from, .Promote);
		AddPromotedToType(opcode, from, to);
	}

	/// Operations that PerformDAGCombine wants to see.
	public void SetTargetDAGCombine(params int32[] opcodes)
	{
		for (let opcode in opcodes)
			mTargetDAGCombine[opcode] = true;
	}

	// Actions

	public LegalizeAction GetOperationAction(int32 opcode, EVT type)
	{
		if ((opcode < 0) || (opcode >= cOps))
			return .Custom;
		if (type.IsExtended)
			return .Expand;
		return mOpActions[(int)type.Simple * cOps + opcode];
	}

	/// For operations that Custom does not settle.
	public virtual LegalizeAction GetCustomOperationAction(SDNode node) => .Legal;
	public virtual bool IsSupportedFixedPointOperation(int32 opcode, EVT type, int scale) => false;
	public LegalizeAction GetFixedPointOperationAction(int32 opcode, EVT type, int scale)
	{
		let action = GetOperationAction(opcode, type);
		if (action != .Legal)
			return action;
		return IsSupportedFixedPointOperation(opcode, type, scale) ? .Legal : .Expand;
	}

	/// What to do with a strict floating point operation goes by the plain one.
	public LegalizeAction GetStrictFPOperationAction(int32 opcode, EVT type) => GetOperationAction(ISD.GetNonStrictOpcode(opcode).Value, type);

	bool IsUsable(EVT type) => (type == .Other) || IsTypeLegal(type);
	public bool IsOperationLegal(int32 opcode, EVT type) => IsUsable(type) && (GetOperationAction(opcode, type) == .Legal);
	public bool IsOperationCustom(int32 opcode, EVT type) => GetOperationAction(opcode, type) == .Custom;
	public bool IsOperationLegalOrCustom(int32 opcode, EVT type, bool legalOnly = false)
	{
		if (!IsUsable(type))
			return false;
		let action = GetOperationAction(opcode, type);
		return (action == .Legal) || (!legalOnly && (action == .Custom));
	}
	public bool IsOperationLegalOrPromote(int32 opcode, EVT type, bool legalOnly = false)
	{
		if (!IsUsable(type))
			return false;
		let action = GetOperationAction(opcode, type);
		return (action == .Legal) || (!legalOnly && (action == .Promote));
	}
	public bool IsOperationLegalOrCustomOrPromote(int32 opcode, EVT type, bool legalOnly = false)
	{
		if (!IsUsable(type))
			return false;
		let action = GetOperationAction(opcode, type);
		return (action == .Legal) || (!legalOnly && ((action == .Custom) || (action == .Promote)));
	}
	public bool IsOperationExpand(int32 opcode, EVT type) => !IsTypeLegal(type) || (GetOperationAction(opcode, type) == .Expand);
	public bool IsOperationExpandOrLibCall(int32 opcode, EVT type) => IsOperationExpand(opcode, type) || (GetOperationAction(opcode, type) == .LibCall);

	static LegalizeAction GetNibble(uint16 bits, int shift) => (.)((bits >> shift) & 0xF);

	public LegalizeAction GetLoadExtAction(LoadExtType extType, EVT value, EVT memory) => (value.IsExtended || memory.IsExtended) ? LegalizeAction.Expand :
		GetNibble(mLoadExtActions[(int)value.Simple * cTypes + (int)memory.Simple], 4 * (int)extType);
	public bool IsLoadExtLegal(LoadExtType extType, EVT value, EVT memory) => GetLoadExtAction(extType, value, memory) == .Legal;
	public bool IsLoadExtLegalOrCustom(LoadExtType extType, EVT value, EVT memory)
	{
		let action = GetLoadExtAction(extType, value, memory);
		return (action == .Legal) || (action == .Custom);
	}
	public LegalizeAction GetAtomicLoadExtAction(LoadExtType extType, EVT value, EVT memory) => (value.IsExtended || memory.IsExtended) ? LegalizeAction.Expand :
		GetNibble(mAtomicLoadExtActions[(int)value.Simple * cTypes + (int)memory.Simple], 4 * (int)extType);
	public bool IsAtomicLoadExtLegal(LoadExtType extType, EVT value, EVT memory) => GetAtomicLoadExtAction(extType, value, memory) == .Legal;

	public LegalizeAction GetTruncStoreAction(EVT value, EVT memory) => (value.IsExtended || memory.IsExtended) ? LegalizeAction.Expand :
		mTruncStoreActions[(int)value.Simple * cTypes + (int)memory.Simple];
	public bool IsTruncStoreLegal(EVT value, EVT memory) => IsTypeLegal(value) && (GetTruncStoreAction(value, memory) == .Legal);
	public bool IsTruncStoreLegalOrCustom(EVT value, EVT memory)
	{
		if (!IsTypeLegal(value))
			return false;
		let action = GetTruncStoreAction(value, memory);
		return (action == .Legal) || (action == .Custom);
	}
	public virtual bool CanCombineTruncStore(EVT value, EVT memory, bool legalOnly) => legalOnly ? IsTruncStoreLegal(value, memory) : IsTruncStoreLegalOrCustom(value, memory);

	LegalizeAction GetIndexedModeAction(MemIndexedMode mode, MVT type, int shift) => GetNibble(mIndexedModeActions[(int)type * cIndexedModes + (int)mode], shift);
	bool IsIndexedLegal(MemIndexedMode mode, EVT type, int shift)
	{
		if (!type.IsSimple)
			return false;
		let action = GetIndexedModeAction(mode, type.Simple, shift);
		return (action == .Legal) || (action == .Custom);
	}
	public bool IsIndexedLoadLegal(MemIndexedMode mode, EVT type) => IsIndexedLegal(mode, type, cIndexedLoad);
	public bool IsIndexedStoreLegal(MemIndexedMode mode, EVT type) => IsIndexedLegal(mode, type, cIndexedStore);
	public bool IsIndexedMaskedLoadLegal(MemIndexedMode mode, EVT type) => IsIndexedLegal(mode, type, cIndexedMaskedLoad);
	public bool IsIndexedMaskedStoreLegal(MemIndexedMode mode, EVT type) => IsIndexedLegal(mode, type, cIndexedMaskedStore);

	public LegalizeAction GetCondCodeAction(CondCode condition, MVT type) => mCondCodeActions[(int)type * (int)CondCode.SETCC_INVALID + (int)condition];
	public bool IsCondCodeLegal(CondCode condition, MVT type) => GetCondCodeAction(condition, type) == .Legal;
	public bool IsCondCodeLegalOrCustom(CondCode condition, MVT type)
	{
		let action = GetCondCodeAction(condition, type);
		return (action == .Legal) || (action == .Custom);
	}

	public LegalizeAction GetPartialReduceMLAAction(int32 opcode, EVT accumulator, EVT input)
	{
		if (accumulator.IsSimple && input.IsSimple && mPartialReduceActions.TryGetValue(PartialReduceKey(opcode, accumulator.Simple, input.Simple), let action))
			return action;
		return .Expand;
	}
	public bool IsPartialReduceMLALegalOrCustom(int32 opcode, EVT accumulator, EVT input)
	{
		let action = GetPartialReduceMLAAction(opcode, accumulator, input);
		return (action == .Legal) || (action == .Custom);
	}

	public MVT GetTypeToPromoteTo(int32 opcode, MVT type)
	{
		if (mPromoteToType.TryGetValue((int)opcode * cTypes + (int)type, let promoted))
			return promoted;
		var next = type;
		repeat
		{
			next = (.)((int)next + 1);
			Runtime.Assert((next.IsInteger == type.IsInteger) && (next.IsFloatingPoint == type.IsFloatingPoint), "there is no type to promote an operation to");
		}
		while ((type.ScalarBits >= next.ScalarBits) || !IsTypeLegal(next) || (GetOperationAction(opcode, next) == .Promote));
		return next;
	}

	public bool HasTargetDAGCombine(int32 opcode) => mTargetDAGCombine[opcode];

	// Types

	/// Whether there are registers for the type.
	public bool IsTypeLegal(EVT type) => type.IsSimple && (mRegClassForVT[(int)type.Simple] != null);
	public virtual MCRegisterClass GetRegClassFor(MVT type, bool isDivergent = false)
	{
		let regClass = mRegClassForVT[(int)type];
		if (regClass == null)
			CodeGenError.Fatal(scope $"values of type {EVT(type)} in registers are not supported yet");
		return regClass;
	}

	/// The class that stands for the pressure on registers that values of the type make, and by how much. The class is null if there are no registers.
	public virtual (MCRegisterClass regClass, int cost) FindRepresentativeClass(MVT type)
	{
		var best = mRegClassForVT[(int)type];
		if (best == null)
			return (null, 0);
		// Find the first legal register class with the largest spill size, of those that have registers of this one as parts.
		let supers = scope BitVector(mRegisterInfo.NumRegClasses);
		for (let classes in best.mSuperRegClasses)
		{
			for (int i < mRegisterInfo.NumRegClasses)
			{
				if (((classes.mClasses[i >> 6] >> (i & 63)) & 1) != 0)
					supers.Add(i);
			}
		}
		for (int i < mRegisterInfo.NumRegClasses)
		{
			let regClass = mRegisterInfo.GetRegClass(i);
			if (supers[i] && (regClass.mSpillSize > best.mSpillSize) && IsLegalClass(regClass))
				best = regClass;
		}
		return (best, 1);
	}

	/// Whether the class has a type that fits into registers.
	bool IsLegalClass(MCRegisterClass regClass)
	{
		for (int i < cTypes)
		{
			if ((mRegClassForVT[i] != null) && TargetRegisterInfo.HasType(regClass, (.)i))
				return true;
		}
		return false;
	}

	public virtual bool UseSoftFloat => false;

	/// TargetSubtargetInfo::useAA: whether the combiner asks alias analysis. X86 doesn't.
	public virtual bool UseAA => false;
	/// Whether to keep f16 in integer registers where the target does not have it.
	public virtual bool SoftPromoteHalfType => true;
	public virtual bool UseFPRegsForHalfType => false;
	/// How to make a vector type legal that is not.
	public virtual LegalizeTypeAction GetPreferredVectorAction(MVT type)
	{
		if ((type.Count == 1) && !type.IsScalableVector)
			return .ScalarizeVector;
		if ((type.Count & (type.Count - 1)) != 0)
			return .WidenVector;
		return .PromoteInteger;
	}

	static MVT Pow2Vector(MVT type) => EVT(type).Pow2Vector.SimpleOrInvalid;

	/// Finds out what to do with all types. Call it when the register classes are set.
	protected void ComputeRegisterProperties()
	{
		for (int i < cTypes)
		{
			mNumRegistersForVT[i] = 1;
			mRegisterTypeForVT[i] = mTransformToType[i] = (.)i;
			mTypeActions[i] = .Legal;
		}
		mNumRegistersForVT[(int)MVT.isVoid] = 0;

		var largest = (int)MVT.cLastInteger;
		while (mRegClassForVT[largest] == null)
		{
			Runtime.Assert(largest != (int)MVT.i1, "the target has no integer registers");
			largest--;
		}
		for (int i = largest + 1; i <= (int)MVT.cLastInteger; i++)
		{
			mNumRegistersForVT[i] = mNumRegistersForVT[i - 1] * 2;
			mRegisterTypeForVT[i] = (.)largest;
			mTransformToType[i] = (.)(i - 1);
			mTypeActions[i] = .ExpandInteger;
		}
		var legal = largest;
		for (int i = largest - 1; i >= (int)MVT.i1; i--)
		{
			if (mRegClassForVT[i] != null)
			{
				legal = i;
				continue;
			}
			mRegisterTypeForVT[i] = mTransformToType[i] = (.)legal;
			mTypeActions[i] = .PromoteInteger;
		}

		/// Handles a floating point type like another type.
		void Handle(MVT type, MVT like, int factor, MVT transformTo, LegalizeTypeAction action)
		{
			mNumRegistersForVT[(int)type] = (.)(factor * mNumRegistersForVT[(int)like]);
			mRegisterTypeForVT[(int)type] = mRegisterTypeForVT[(int)like];
			mTransformToType[(int)type] = transformTo;
			mTypeActions[(int)type] = action;
		}
		if (!IsTypeLegal(MVT.ppcf128))
		{
			if (IsTypeLegal(MVT.f64))
				Handle(.ppcf128, .f64, 2, .f64, .ExpandFloat);
			else
				Handle(.ppcf128, .i128, 1, .i128, .SoftenFloat);
		}
		if (!IsTypeLegal(MVT.f128))
			Handle(.f128, .i128, 1, .i128, .SoftenFloat);
		if (!IsTypeLegal(MVT.f80))
			Handle(.f80, .i32, 3, .i32, .SoftenFloat);
		if (!IsTypeLegal(MVT.f64))
			Handle(.f64, .i64, 1, .i64, .SoftenFloat);
		if (!IsTypeLegal(MVT.f32))
			Handle(.f32, .i32, 1, .i32, .SoftenFloat);
		if (!IsTypeLegal(MVT.f16))
			Handle(.f16, (!SoftPromoteHalfType || UseFPRegsForHalfType) ? .f32 : .i16, 1, .f32, SoftPromoteHalfType ? .SoftPromoteHalf : .PromoteFloat);
		if (!IsTypeLegal(MVT.bf16))
			Handle(.bf16, .f32, 1, .f32, .SoftPromoteHalf);

		for (int i = (int)MVT.cFirstVector; i <= (int)MVT.cLastVector; i++)
		{
			if (mRegClassForVT[i] == null)
				ComputeVectorProperties(i);
		}
	}

	void ComputeVectorProperties(int index)
	{
		let type = (MVT)index;
		let element = type.Scalar;
		let count = type.Count;
		let preferred = GetPreferredVectorAction(type);

		void UseRegister(MVT register, LegalizeTypeAction action)
		{
			mTransformToType[index] = register;
			mRegisterTypeForVT[index] = register;
			mNumRegistersForVT[index] = 1;
			mTypeActions[index] = action;
		}

		if (preferred == .PromoteInteger)
		{
			// Larger elements, as many of them.
			let last = type.IsScalableVector ? (int)MVT.cLastIntegerScalableVector : (int)MVT.cLastIntegerFixedlenVector;
			for (int i = index + 1; i <= last; i++)
			{
				let candidate = (MVT)i;
				if ((candidate.ScalarBits > element.Bits) && (candidate.Count == count) && (candidate.IsScalableVector == type.IsScalableVector) && IsTypeLegal(candidate))
				{
					UseRegister(candidate, .PromoteInteger);
					return;
				}
			}
		}
		if ((preferred == .PromoteInteger) || (preferred == .WidenVector))
		{
			if ((count & (count - 1)) == 0)
			{
				// More elements of the same type.
				for (int i = index + 1; i <= (int)MVT.cLastVector; i++)
				{
					let candidate = (MVT)i;
					if (candidate.IsVector && (candidate.Scalar == element) && (candidate.IsScalableVector == type.IsScalableVector) && (candidate.Count > count) && IsTypeLegal(candidate))
					{
						UseRegister(candidate, .WidenVector);
						return;
					}
				}
			}
			else
			{
				let widened = Pow2Vector(type);
				if ((widened != .Invalid) && IsTypeLegal(widened))
				{
					UseRegister(widened, .WidenVector);
					return;
				}
			}
		}

		mNumRegistersForVT[index] = (.)GetVectorTypeBreakdownMVT(type, let registerType);
		mRegisterTypeForVT[index] = registerType;
		let widened = Pow2Vector(type);
		if (widened != type)
		{
			mTransformToType[index] = widened;
			mTypeActions[index] = .WidenVector;
			return;
		}
		mTransformToType[index] = .Other;
		if ((preferred == .ScalarizeVector) || (preferred == .SplitVector))
			mTypeActions[index] = preferred;
		else if (count > 1)
			mTypeActions[index] = .SplitVector;
		else
			mTypeActions[index] = type.IsScalableVector ? .ScalarizeScalableVector : .ScalarizeVector;
	}

	int GetVectorTypeBreakdownMVT(MVT type, out MVT registerType)
	{
		var count = type.Count;
		var isScalable = type.IsScalableVector;
		let element = type.Scalar;
		int registers = 1;
		if ((count & (count - 1)) != 0)
		{
			Runtime.Assert(!isScalable, "cannot split a scalable vector whose count is not a power of 2");
			registers = count;
			count = 1;
		}
		while ((count > 1) && !IsTypeLegal(MVT.Vector(element, count, isScalable)))
		{
			count /= 2;
			registers *= 2;
		}
		var part = MVT.Vector(element, count, isScalable);
		if ((part == .Invalid) || !IsTypeLegal(part))
			part = element;
		int laneBits = 1;
		while (laneBits < part.ScalarBits)
			laneBits *= 2;
		registerType = mRegisterTypeForVT[(int)part];
		if (registerType.Bits < part.Bits)
			return registers * (laneBits / registerType.ScalarBits);
		return registers;
	}

	/// What to do with a type, and the type that makes of it.
	public LegalizeTypeAction GetTypeConversion(EVT type, out EVT result)
	{
		if (type.IsSimple)
		{
			let action = mTypeActions[(int)type.Simple];
			if (action == .SplitVector)
				result = type.HalfCount;
			else if (action == .ScalarizeVector)
				result = type.Scalar;
			else
				result = mTransformToType[(int)type.Simple];
			return action;
		}
		if (!type.IsVector)
		{
			let bits = type.Bits;
			if ((bits < 8) || ((bits & (bits - 1)) != 0))
			{
				// Rounding up comes first, to see what becomes of that.
				let rounded = type.RoundInteger;
				if (GetTypeConversion(rounded, out result) == .PromoteInteger)
					return .PromoteInteger;
				result = rounded;
				return .PromoteInteger;
			}
			result = .Integer(bits / 2);
			return .ExpandInteger;
		}

		let element = type.Scalar;
		let isScalable = type.IsScalableVector;
		var count = type.Count;
		if ((count == 1) && !isScalable)
		{
			result = element;
			return .ScalarizeVector;
		}
		if (element.IsInteger)
		{
			if (!type.IsPow2Vector)
			{
				// Making it a power of 2 comes before splitting.
				result = type.ChangeCount(NextPowerOf2(count));
				return .WidenVector;
			}
			if (GetTypeConversion(element, let transformed) == .ExpandInteger)
			{
				if (isScalable && (count == 1))
				{
					result = element;
					return .ScalarizeScalableVector;
				}
				result = type.HalfCount;
				return .SplitVector;
			}
			// Is there a legal type with larger elements?
			var larger = element;
			while (true)
			{
				larger = EVT.Integer(larger.Bits + 1).RoundInteger;
				if (!larger.IsSimple)
					break;
				let vector = MVT.Vector(larger.Simple, count, isScalable);
				if ((vector != .Invalid) && (mTypeActions[(int)vector] == .Legal))
				{
					result = vector;
					return .PromoteInteger;
				}
			}
		}
		// Is there a legal type with more elements?
		while (element.IsSimple)
		{
			count = NextPowerOf2(count);
			let larger = MVT.Vector(element.Simple, count, isScalable);
			if (larger == .Invalid)
				break;
			if (mTypeActions[(int)larger] == .Legal)
			{
				result = larger;
				return .WidenVector;
			}
		}
		if (!type.IsPow2Vector)
		{
			result = type.Pow2Vector;
			return .WidenVector;
		}
		if (isScalable && (type.Count == 1))
		{
			result = element;
			return .ScalarizeScalableVector;
		}
		result = type.HalfCount;
		return .SplitVector;
	}

	/// The smallest power of 2 that is larger.
	static int NextPowerOf2(int value)
	{
		int result = 1;
		while (result <= value)
			result *= 2;
		return result;
	}

	public LegalizeTypeAction GetTypeAction(EVT type) => GetTypeConversion(type, ?);
	/// The type after one step of making it legal.
	public virtual EVT GetTypeToTransformTo(EVT type)
	{
		GetTypeConversion(type, let result);
		return result;
	}
	/// The type after all steps.
	public EVT GetLegalTypeToTransformTo(EVT type)
	{
		var current = type;
		while (true)
		{
			let next = GetTypeToTransformTo(current);
			if (next == current)
				return current;
			current = next;
		}
	}
	/// The legal integer type that a type is split into.
	public EVT GetTypeToExpandTo(EVT type)
	{
		var current = type;
		while (true)
		{
			switch (GetTypeAction(current))
			{
			case .Legal: return current;
			case .ExpandInteger: current = GetTypeToTransformTo(current);
			default: Runtime.FatalError("a type is neither legal nor expanded");
			}
		}
	}

	/// How many registers hold a vector. It is made of numIntermediates values of the intermediate type first.
	public int GetVectorTypeBreakdown(EVT type, out EVT intermediate, out int numIntermediates, out MVT registerType)
	{
		var count = type.Count;
		let isScalable = type.IsScalableVector;
		let action = GetTypeAction(type);
		if (((count != 1) || isScalable) && ((action == .WidenVector) || (action == .PromoteInteger)))
		{
			let register = GetTypeToTransformTo(type);
			if (IsTypeLegal(register))
			{
				intermediate = register;
				registerType = register.Simple;
				numIntermediates = 1;
				return 1;
			}
		}
		let element = type.Scalar;
		int registers = 1;
		if (isScalable)
		{
			var part = type;
			while (true)
			{
				let step = GetTypeConversion(part, let next);
				part = next;
				if (step == .Legal)
					break;
			}
			if (!part.IsVector)
				Runtime.FatalError("cannot make a scalable vector type legal");
			numIntermediates = (type.Count + part.Count - 1) / part.Count;
			intermediate = part;
			registerType = GetRegisterType(part);
			return numIntermediates;
		}
		if ((count & (count - 1)) != 0)
		{
			registers = count;
			count = 1;
		}
		while ((count > 1) && !IsTypeLegal(EVT.Vector(element, count)))
		{
			count /= 2;
			registers *= 2;
		}
		numIntermediates = registers;
		var part = EVT.Vector(element, count);
		if (!IsTypeLegal(part))
			part = element;
		intermediate = part;
		registerType = GetRegisterType(part);
		if (registerType.Bits < part.Bits)
		{
			var bits = part.Bits;
			if ((bits & (bits - 1)) != 0)
				bits = NextPowerOf2(bits);
			return registers * (bits / registerType.Bits);
		}
		return registers;
	}

	public virtual int GetVectorTypeBreakdownForCallingConv(uint32 convention, EVT type, out EVT intermediate, out int numIntermediates, out MVT registerType) =>
		GetVectorTypeBreakdown(type, out intermediate, out numIntermediates, out registerType);

	/// The type of the registers that hold a value.
	public MVT GetRegisterType(EVT type)
	{
		if (type.IsSimple)
			return mRegisterTypeForVT[(int)type.Simple];
		if (type.IsVector)
		{
			GetVectorTypeBreakdown(type, ?, ?, let registerType);
			return registerType;
		}
		return GetRegisterType(GetTypeToTransformTo(type));
	}
	/// How many registers hold a value.
	public virtual int GetNumRegisters(EVT type)
	{
		if (type.IsSimple)
			return mNumRegistersForVT[(int)type.Simple];
		if (type.IsVector)
			return GetVectorTypeBreakdown(type, ?, ?, ?);
		let width = GetRegisterType(type).Bits;
		return (type.Bits + width - 1) / width;
	}
	public virtual MVT GetRegisterTypeForCallingConv(uint32 convention, EVT type) => GetRegisterType(type);
	public virtual int GetNumRegistersForCallingConv(uint32 convention, EVT type) => GetNumRegisters(type);

	public virtual MVT GetPointerTy(DataLayout layout, int addressSpace = 0) => .Integer(layout.PointerBits(addressSpace));
	/// Pointers in memory.
	public virtual MVT GetPointerMemTy(DataLayout layout, int addressSpace = 0) => .Integer(layout.PointerBits(addressSpace));
	public MVT GetFrameIndexTy(DataLayout layout) => GetPointerTy(layout, layout.mAllocaAddressSpace);
	public MVT GetProgramPointerTy(DataLayout layout) => GetPointerTy(layout, layout.mProgramAddressSpace);
	public virtual MVT GetFenceOperandTy(DataLayout layout) => GetPointerTy(layout);
	public virtual MVT GetScalarShiftAmountTy(DataLayout layout, EVT type) => .Integer(layout.PointerBits());
	public EVT GetShiftAmountTy(EVT type, DataLayout layout)
	{
		Runtime.Assert(type.IsInteger, "only integers are shifted");
		if (type.IsVector)
			return type;
		let shiftType = GetScalarShiftAmountTy(layout, type);
		int needed = 0;
		while ((1 << needed) < type.Bits)
			needed++;
		return (shiftType.Bits < needed) ? MVT.i32 : shiftType;
	}
	public virtual int GetVectorIdxWidth(DataLayout layout) => layout.PointerBits();
	public MVT GetVectorIdxTy(DataLayout layout) => .Integer(GetVectorIdxWidth(layout));
	public virtual MVT VPExplicitVectorLengthTy => .i32;
	/// Of values of a type of IR. With allowUnknown, types without one give Other.
	public EVT GetValueType(DataLayout layout, IRType type, bool allowUnknown = false) => GetValueType(layout, type, allowUnknown, false);
	/// Of values in memory.
	public EVT GetMemValueType(DataLayout layout, IRType type, bool allowUnknown = false) => GetValueType(layout, type, allowUnknown, true);
	EVT GetValueType(DataLayout layout, IRType type, bool allowUnknown, bool inMemory)
	{
		if (!type.ScalarType.IsPointer)
			return .Of(type, allowUnknown);
		let pointer = inMemory ? GetPointerMemTy(layout, type.ScalarType.AddressSpace) : GetPointerTy(layout, type.ScalarType.AddressSpace);
		return type.IsVector ? .Vector(pointer, (int)type.NumElements, type.IsScalableVector) : pointer;
	}

	/// The type of the result of a comparison.
	public virtual EVT GetSetCCResultType(DataLayout layout, EVT type)
	{
		Runtime.Assert(!type.IsVector, "the target must say what comparisons of vectors return");
		return GetPointerTy(layout);
	}
	public virtual MVT CmpLibcallReturnType => .i32;
	public BooleanContent GetBooleanContents(bool isVector, bool isFloat) => isVector ? mBooleanVectorContents : (isFloat ? mBooleanFloatContents : mBooleanContents);
	/// Of the result of comparing values of the type.
	public BooleanContent GetBooleanContents(EVT type) => GetBooleanContents(type.IsVector, type.IsFloatingPoint);
	public static int32 GetExtendForContent(BooleanContent content)
	{
		switch (content)
		{
		case .Undefined: return ISD.ANY_EXTEND;
		case .ZeroOrOne: return ISD.ZERO_EXTEND;
		case .ZeroOrNegativeOne: return ISD.SIGN_EXTEND;
		}
	}

	// Memory

	/// How fast an access with less than the natural alignment is, 0 if slow. Returns false if it is not allowed.
	public virtual bool AllowsMisalignedMemoryAccesses(EVT type, int addressSpace, uint64 alignment, MachineMemOperand.Flags flags, out int fast)
	{
		fast = 0;
		return false;
	}
	public bool AllowsMemoryAccessForAlignment(Context context, DataLayout layout, EVT type, int addressSpace, uint64 alignment, MachineMemOperand.Flags flags, out int fast)
	{
		if (type.IsZeroSized || (alignment >= layout.ABIAlign(type.GetType(context))))
		{
			fast = 1;
			return true;
		}
		return AllowsMisalignedMemoryAccesses(type, addressSpace, alignment, flags, out fast);
	}
	public virtual bool AllowsMemoryAccess(Context context, DataLayout layout, EVT type, int addressSpace, uint64 alignment, MachineMemOperand.Flags flags, out int fast) =>
		AllowsMemoryAccessForAlignment(context, layout, type, addressSpace, alignment, flags, out fast);
	public bool AllowsMemoryAccess(Context context, DataLayout layout, EVT type, MachineMemOperand mmo, out int fast) =>
		AllowsMemoryAccess(context, layout, type, mmo.AddressSpace, mmo.Align, mmo.mFlags, out fast);

	public bool AllowsMemoryAccess(Context context, DataLayout layout, EVT type, MachineMemOperand mmo) => AllowsMemoryAccess(context, layout, type, mmo, ?);
	public bool AllowsMemoryAccessForAlignment(Context context, DataLayout layout, EVT type, MachineMemOperand mmo) =>
		AllowsMemoryAccessForAlignment(context, layout, type, mmo.AddressSpace, mmo.Align, mmo.mFlags, ?);

	public int GetMaxStoresPerMemset(bool optSize) => optSize ? mMaxStoresPerMemsetOptSize : mMaxStoresPerMemset;
	public int GetMaxStoresPerMemcpy(bool optSize) => optSize ? mMaxStoresPerMemcpyOptSize : mMaxStoresPerMemcpy;
	public int GetMaxStoresPerMemmove(bool optSize) => optSize ? mMaxStoresPerMemmoveOptSize : mMaxStoresPerMemmove;
	public int GetMaxExpandSizeMemcmp(bool optSize) => optSize ? mMaxLoadsPerMemcmpOptSize : mMaxLoadsPerMemcmp;
	public virtual int MaxGluedStoresPerMemcpy => mMaxGluedStoresPerMemcpy;
	public virtual uint64 GetByValTypeAlignment(IRType type, DataLayout layout) => layout.ABIAlign(type);
	public virtual bool IsLegalAddressingMode(DataLayout layout, AddrMode mode, IRType type, int addressSpace, Instruction inst = null)
	{
		if ((mode.mScalableOffset != 0) || (mode.mBaseOffset <= -(1L << 16)) || (mode.mBaseOffset >= (1L << 16) - 1) || (mode.mBaseGlobal != null))
			return false;
		switch (mode.mScale)
		{
		case 0: return true;
		case 1: return !(mode.mHasBaseReg && (mode.mBaseOffset != 0));
		case 2: return !mode.mHasBaseReg && (mode.mBaseOffset == 0);
		default: return false;
		}
	}
	public virtual bool IsLoadBitCastBeneficial(EVT load, EVT bitcast, SelectionDAG dag, MachineMemOperand mmo)
	{
		// A vector of one element is made a scalar again.
		if (load.IsFixedLengthVector && bitcast.IsFixedLengthVector && (bitcast.Count == 1))
			return false;
		if (!load.IsSimple || !bitcast.IsSimple)
			return true;
		// Would be undone.
		if ((GetOperationAction(ISD.LOAD, load) == .Promote) && (GetTypeToPromoteTo(ISD.LOAD, load.Simple) == bitcast.Simple))
			return false;
		return AllowsMemoryAccess(dag.mContext, dag.mDataLayout, bitcast, mmo, let fast) && (fast != 0);
	}
	public virtual bool IsStoreBitCastBeneficial(EVT store, EVT bitcast, SelectionDAG dag, MachineMemOperand mmo) => IsLoadBitCastBeneficial(store, bitcast, dag, mmo);
	public virtual bool IsFreeAddrSpaceCast(int from, int to) => mTM.IsNoopAddrSpaceCast(from, to);

	// Switches

	public virtual int MinimumJumpTableEntries => CodeGenTuning.sMinJumpTableEntries;
	public int GetMinimumJumpTableDensity(bool optSize) => optSize ? CodeGenTuning.sJumpTableDensityForSize : CodeGenTuning.sJumpTableDensity;
	public int MaximumJumpTableSize => CodeGenTuning.sMaxJumpTableSize;
	public int MinimumBitTestCmps => mMinimumBitTestCmps;
	public virtual bool IsJumpTableRelative => mTM.IsPositionIndependent;
	public virtual bool AreJTsAllowed(IRFunction func) => !IsTrue(func.GetFnAttribute("no-jump-tables")) &&
		(IsOperationLegalOrCustom(ISD.BR_JT, MVT.Other) || IsOperationLegalOrCustom(ISD.BRIND, MVT.Other));
	static bool IsTrue(IRAttribute attribute) => (attribute != null) && (attribute.mString == "true");
	public bool RangeFitsInWord(APInt low, APInt high, DataLayout layout) => (high - low).LimitedValue(uint64.MaxValue - 1) + 1 <= (uint64)layout.IndexBits();
	public virtual bool IsSuitableForJumpTable(bool optSize, uint64 cases, uint64 range) => (optSize || (range <= (uint64)MaximumJumpTableSize)) &&
		(cases * 100 >= range * (uint64)GetMinimumJumpTableDensity(optSize));
	/// The largest count of comparisons for one destination decides too.
	public bool IsSuitableForBitTests(int destinations, int comparisons, int maxPerDestination, APInt low, APInt high, DataLayout layout)
	{
		if (!RangeFitsInWord(low, high, layout) || (maxPerDestination < MinimumBitTestCmps))
			return false;
		return ((destinations == 1) && (comparisons >= 3)) || ((destinations == 2) && (comparisons >= 5)) || ((destinations == 3) && (comparisons >= 6));
	}
	public virtual MVT GetPreferredSwitchConditionType(EVT type) => GetRegisterType(type);
	public virtual uint64 PrefLoopAlignment => CodeGenTuning.sLoopAlignment ?? mPrefLoopAlignment;

	/// Whether an operation can have effects that forbid to do it when it is not needed.
	public virtual bool CanOpTrap(int32 opcode, EVT type) => (opcode == ISD.SDIV) || (opcode == ISD.UDIV) || (opcode == ISD.SREM) || (opcode == ISD.UREM);

	public virtual bool IsCommutativeBinOp(int32 opcode)
	{
		switch (opcode)
		{
		case ISD.ADD, ISD.SMIN, ISD.SMAX, ISD.UMIN, ISD.UMAX, ISD.MUL, ISD.MULHU, ISD.MULHS, ISD.SMUL_LOHI, ISD.UMUL_LOHI, ISD.FADD,
			ISD.FMUL, ISD.AND, ISD.OR, ISD.XOR, ISD.SADDO, ISD.UADDO, ISD.ADDC, ISD.ADDE, ISD.SADDSAT, ISD.UADDSAT, ISD.FMINNUM, ISD.FMAXNUM, ISD.FMINNUM_IEEE,
			ISD.FMAXNUM_IEEE, ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM, ISD.AVGFLOORS, ISD.AVGFLOORU, ISD.AVGCEILS, ISD.AVGCEILU, ISD.ABDS, ISD.ABDU:
			return true;
		default:
			return false;
		}
	}
}
