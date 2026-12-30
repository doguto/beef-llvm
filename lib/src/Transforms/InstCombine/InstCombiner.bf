// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Transforms/InstCombine/InstCombiner.h and llvm/lib/Transforms/InstCombine/InstCombineInternal.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Target;
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.Analysis.ValueTracking;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.InstCombine;

/// Combines instructions into fewer or simpler ones, without changing the control flow graph. Methods that visit or fold an
/// instruction return null when nothing changed, the same instruction when it was changed or has no users any more, and
/// otherwise a new instruction that is not in a block yet, to take the place of the old one.
class InstCombiner
{
	const String cPassName = "instcombine";

	/// Folds intrinsics of the target. Null for targets without a port.
	TargetInstCombine mTarget;
	uint64 mMaxArraySizeForCombine = 1024;
	FoldingBuilder mBuilder;
	public InstructionWorklist mWorklist;
	IRFunction mFunc;
	bool mMinimizeSize;
	AAResults mAA;
	AssumptionCache mAssumptions;
	TargetLibraryInfo mLibrary;
	DominatorTree mTree;
	DataLayout mLayout;
	SimplifyQuery mSQ;
	DomConditionCache mDomConditions = new .() ~ delete _;
	List<BasicBlock> mOrder;
	bool mMadeIRChange;
	/// Edges that are known to be never taken.
	HashSet<BasicBlockEdge> mDeadEdges = new .() ~ delete _;
	/// Order of predecessors to be used for new phi nodes of a block.
	Dictionary<BasicBlock, List<BasicBlock>> mPredOrder = new .() ~ DeleteDictionaryAndValues!(_);
	/// Backedges, used to avoid pushing instructions across backedges in cases where this may result in infinite combine loops.
	/// Only valid if mComputedBackEdges is set.
	HashSet<BasicBlockEdge> mBackEdges = new .() ~ delete _;
	bool mComputedBackEdges;

	/// order: the blocks in reverse post-order.
	public this(InstructionWorklist worklist, FoldingBuilder builder, IRFunction func, AAResults aa, AssumptionCache assumptions,
		TargetLibraryInfo library, DominatorTree tree, List<BasicBlock> order)
	{
		mTarget = TargetInstCombine.For(func);
		mBuilder = builder;
		mWorklist = worklist;
		mFunc = func;
		mMinimizeSize = func.HasFnAttribute(.MinSize);
		mAA = aa;
		mAssumptions = assumptions;
		mLibrary = library;
		mTree = tree;
		mLayout = func.DataLayout;
		mSQ = SimplifyQuery(mLayout, library, tree, assumptions, null, true, true, mDomConditions);
		mOrder = order;
	}

	public ~this()
	{
		delete mTarget;
	}

	/// The source operand of a potentially bitcasted value. If there is no bitcast or it has users that count, returns the value.
	public static Value PeekThroughBitcast(Value value, bool oneUseOnly = false)
	{
		if (let bitCast = AsBitCastInst(value))
		{
			if (!oneUseOnly || bitCast.HasOneUse)
				return bitCast.GetOperand(0);
		}
		return value;
	}

	/// Operands of commutative operations are ordered so that the more complex one is on the left: undef 0, constants 1,
	/// casts and negations 2, others 3.
	public static int GetComplexity(Value value)
	{
		if (value is Constant)
			return (value is UndefValue) ? 0 : 1;
		if (IsCastInst(value) || Match(value, m_Neg(m_Value())) || Match(value, m_Not(m_Value())) || Match(value, m_FNeg(m_Value())))
			return 2;
		return 3;
	}

	/// Predicates with canonical inverses have the inverse here.
	public static bool IsCanonicalPredicate(SameSignPredicate predicate)
	{
		switch (predicate.mPredicate)
		{
		case .INE, .IULE, .ISLE, .IUGE, .ISGE, .ONE, .OLE, .OGE: return false;
		default: return true;
		}
	}

	public static Constant AddOne(Constant value) => ConstantExpr.Add(value, ConstantInt.Get(value.mType, 1));
	public static Constant SubOne(Constant value) => ConstantExpr.Sub(value, ConstantInt.Get(value.mType, 1));

	/// The select is a logical and or or, which other folds want to see as such.
	public static bool ShouldAvoidAbsorbingNotIntoSelect(Instruction select) =>
		Match(select, m_LogicalAnd(m_Value(), m_Value())) || Match(select, m_LogicalOr(m_Value(), m_Value()));

	/// Gives the not of the value if it takes no additional instruction. Without a builder, only tells whether there is one, by
	/// some value other than null. doesConsume: an existing not goes away in turn.
	public Value GetFreelyInverted(Value value, bool willInvertAllUses, FoldingBuilder builder, ref bool doesConsume)
	{
		doesConsume = false;
		return GetFreelyInvertedImpl(value, willInvertAllUses, builder, ref doesConsume, 0);
	}

	public Value GetFreelyInverted(Value value, bool willInvertAllUses, FoldingBuilder builder)
	{
		bool unused = false;
		return GetFreelyInverted(value, willInvertAllUses, builder, ref unused);
	}

	public bool IsFreeToInvert(Value value, bool willInvertAllUses, ref bool doesConsume) =>
		GetFreelyInverted(value, willInvertAllUses, null, ref doesConsume) != null;

	public bool IsFreeToInvert(Value value, bool willInvertAllUses)
	{
		bool unused = false;
		return IsFreeToInvert(value, willInvertAllUses, ref unused);
	}

	/// Given the users of an i1, whether all of them can take its not without additional instructions.
	/// See also: IsFreeToInvert()
	public bool CanFreelyInvertAllUsersOf(Instruction value, Value ignoredUser)
	{
		for (let use in value.Uses)
		{
			if (use.mUser == ignoredUser)
				continue;
			let user = (Instruction)use.mUser;
			switch (user.mOpcode)
			{
			case .Select:
				// Only the condition can be inverted by swapping the others.
				if ((use.OperandIndex != 0) || ShouldAvoidAbsorbingNotIntoSelect(user))
					return false;
			case .Br:
				break;
			case .Xor:
				if (!Match(user, m_Not(m_Value())))
					return false;
			default:
				return false;
			}
		}
		return true;
	}

	/// Some binary operators require special handling to avoid poison and undefined behavior. If a constant vector has undef
	/// elements, replaces those undefs with identity constants if possible because those are always safe to execute. If no
	/// identity constant exists, replaces them with some other safe constant.
	public static Constant GetSafeVectorConstantForBinop(Opcode opcode, Constant value, bool isRHSConstant)
	{
		let type = value.mType;
		let elementType = type.ElementType;
		var safe = ConstantExpr.BinOpIdentity(opcode, elementType, isRHSConstant);
		if (safe == null)
		{
			if (isRHSConstant)
			{
				switch (opcode)
				{
				// X % 1 = 0
				case .SRem, .URem: safe = ConstantInt.Get(elementType, 1);
				// X % 1.0 (doesn't simplify, but it is safe)
				case .FRem: safe = ConstantFP.Get(elementType, 1.0);
				default: Runtime.FatalError("Only rem opcodes have no identity constant for RHS");
				}
			}
			else
				safe = Constant.NullValue(elementType);
		}
		let count = (int)type.NumElements;
		let elements = scope Constant[count];
		for (int i < count)
		{
			let element = value.GetAggregateElement(i);
			elements[i] = (element is UndefValue) ? safe : element;
		}
		return ConstantAggregate.Get(elements);
	}

	public void AddToWorklist(Instruction inst) => mWorklist.Push(inst);

	public FoldingBuilder Builder => mBuilder;
	public DataLayout DataLayout => mLayout;
	public DominatorTree DominatorTree => mTree;
	public SimplifyQuery SimplifyQuery => mSQ;

	public bool IsBackEdge(BasicBlock from, BasicBlock to)
	{
		if (!mComputedBackEdges)
			ComputeBackEdges();
		return mBackEdges.Contains(BasicBlockEdge(from, to));
	}

	/// Names given before an instruction was in a function have to be unique in it.
	static void InsertNamed(Instruction inst, BasicBlock block, Instruction before, bool atHead = false)
	{
		block.Insert(inst, before, atHead);
		if (inst.HasName)
			block.mFunc.mSymbols.SetName(inst, scope String(inst.Name));
	}

	/// Inserts in front of old and adds to the worklist.
	public Instruction InsertNewInstBefore(Instruction inst, Instruction old)
	{
		InsertNamed(inst, old.mParent, old);
		mWorklist.Add(inst);
		return inst;
	}

	public Instruction InsertNewInstBefore(Instruction inst, InsertPt old)
	{
		InsertNamed(inst, old.mInst.mParent, old.mInst, old.mAtHead);
		mWorklist.Add(inst);
		return inst;
	}

	public Instruction InsertNewInstWith(Instruction inst, InsertPt old)
	{
		inst.DebugLoc = old.mInst.DebugLoc;
		return InsertNewInstBefore(inst, old);
	}

	/// Same, and sets the debug location to that of old.
	public Instruction InsertNewInstWith(Instruction inst, Instruction old)
	{
		inst.DebugLoc = old.DebugLoc;
		return InsertNewInstBefore(inst, old);
	}

	/// Replaces all uses of the instruction, whose users go to the worklist. The result is for visitors to return.
	public Instruction ReplaceInstUsesWith(Instruction inst, Value value)
	{
		// If there are no uses to replace, then we return null to indicate that no changes were made to the program.
		if (!inst.HasUses)
			return null;
		mWorklist.PushUsersToWorkList(inst);
		// If we are replacing the instruction with itself, this must be in a segment of unreachable code, so just clobber the
		// instruction.
		let replacement = (inst == value) ? PoisonValue.Get(inst.mType) : value;
		// If we are replacing with a new unnamed instruction, transfer the name.
		if (!replacement.HasUses && (replacement is Instruction) && !replacement.HasName && inst.HasName)
			Local.TakeName(replacement, inst);
		inst.ReplaceAllUsesWith(replacement);
		return inst;
	}

	/// Replaces an operand and puts the old one on the worklist.
	public Instruction ReplaceOperand(Instruction inst, int index, Value value)
	{
		let old = inst.GetOperand(index);
		inst.SetOperand(index, value);
		mWorklist.HandleUseCountDecrement(old);
		return inst;
	}

	public void ReplaceUse(Use* use, Value value)
	{
		let old = use.mValue;
		use.Set(value);
		mWorklist.HandleUseCountDecrement(old);
	}

	/// A select whose profile cannot be calculated from existing metadata: in functions with a profile, it is recorded as unknown.
	Instruction CreateSelectInstWithUnknownProfile(Value condition, Value ifTrue, Value ifFalse, StringView name = "")
	{
		let select = Instruction.CreateSelect(condition, ifTrue, ifFalse, name);
		ProfData.SetUnknownIfProfiled(select, "instcombine", mFunc);
		return select;
	}

	/// Inserts the idiom we use to indicate a block is unreachable without having to rewrite the CFG from here.
	void CreateNonTerminatorUnreachable(Instruction insertAt)
	{
		let context = insertAt.Context;
		let store = MemoryInst.CreateStore(context.GetBool(true), PoisonValue.Get(context.GetPointer()), false, 1);
		InsertNewInstWith(store, insertAt);
	}

	/// Erases an instruction with side effects or without value, which are not deleted as dead code. Visitors return the result.
	public Instruction EraseInstFromFunction(Instruction inst)
	{
		Local.SalvageDebugInfo(inst);
		// Make sure that we reprocess all operands now that we reduced their use counts.
		let operands = scope List<Value>();
		for (int i < inst.NumOperands)
			operands.Add(inst.GetOperand(i));
		mWorklist.Remove(inst);
		mDomConditions.RemoveValue(inst);
		inst.EraseFromParent();
		for (let operand in operands)
			mWorklist.HandleUseCountDecrement(operand);
		mMadeIRChange = true;
		return null;
	}

	// Value tracking with the analyses at hand

	public KnownFPClass ComputeKnownFPClass(Value value, FastMathFlags flags, FPClassTest interested = .All, Instruction context = null, int depth = 0) =>
		ValueTracking.ComputeKnownFPClass(value, flags, interested, mSQ.GetWithInstruction(context), depth);
	public KnownFPClass ComputeKnownFPClass(Value value, FPClassTest interested = .All, Instruction context = null, int depth = 0) =>
		ValueTracking.ComputeKnownFPClass(value, interested, mSQ.GetWithInstruction(context), depth);

	public void ComputeKnownBits(Value value, ref KnownBits known, Instruction context, int depth = 0) =>
		ValueTracking.ComputeKnownBits(value, ref known, mSQ.GetWithInstruction(context), depth);
	public KnownBits ComputeKnownBits(Value value, Instruction context, int depth = 0) =>
		ValueTracking.ComputeKnownBits(value, mSQ.GetWithInstruction(context), depth);
	public bool IsKnownToBeAPowerOfTwo(Value value, bool orZero = false, Instruction context = null, int depth = 0) =>
		ValueTracking.IsKnownToBeAPowerOfTwo(value, orZero, mSQ.GetWithInstruction(context), depth);
	public bool MaskedValueIsZero(Value value, APInt mask, Instruction context = null, int depth = 0) =>
		ValueTracking.MaskedValueIsZero(value, mask, mSQ.GetWithInstruction(context), depth);
	public int ComputeNumSignBits(Value value, Instruction context = null, int depth = 0) =>
		ValueTracking.ComputeNumSignBits(value, mLayout, mAssumptions, context, mTree, true, depth);
	public int ComputeMaxSignificantBits(Value value, Instruction context = null, int depth = 0) =>
		ValueTracking.ComputeMaxSignificantBits(value, mLayout, mAssumptions, context, mTree, depth);

	public OverflowResult ComputeOverflowForUnsignedMul(Value a, Value b, Instruction context, bool isNSW = false) =>
		ValueTracking.ComputeOverflowForUnsignedMul(a, b, mSQ.GetWithInstruction(context), isNSW);
	public OverflowResult ComputeOverflowForSignedMul(Value a, Value b, Instruction context) =>
		ValueTracking.ComputeOverflowForSignedMul(a, b, mSQ.GetWithInstruction(context));
	public OverflowResult ComputeOverflowForUnsignedAdd(Value a, Value b, Instruction context) =>
		ValueTracking.ComputeOverflowForUnsignedAdd(a, b, mSQ.GetWithInstruction(context));
	public OverflowResult ComputeOverflowForSignedAdd(Value a, Value b, Instruction context) =>
		ValueTracking.ComputeOverflowForSignedAdd(a, b, mSQ.GetWithInstruction(context));
	public OverflowResult ComputeOverflowForUnsignedSub(Value a, Value b, Instruction context) =>
		ValueTracking.ComputeOverflowForUnsignedSub(a, b, mSQ.GetWithInstruction(context));
	public OverflowResult ComputeOverflowForSignedSub(Value a, Value b, Instruction context) =>
		ValueTracking.ComputeOverflowForSignedSub(a, b, mSQ.GetWithInstruction(context));

	bool WillNotOverflowSignedAdd(Value a, Value b, Instruction context) => ComputeOverflowForSignedAdd(a, b, context) == .NeverOverflows;
	bool WillNotOverflowUnsignedAdd(Value a, Value b, Instruction context) => ComputeOverflowForUnsignedAdd(a, b, context) == .NeverOverflows;
	bool WillNotOverflowSignedSub(Value a, Value b, Instruction context) => ComputeOverflowForSignedSub(a, b, context) == .NeverOverflows;
	bool WillNotOverflowUnsignedSub(Value a, Value b, Instruction context) => ComputeOverflowForUnsignedSub(a, b, context) == .NeverOverflows;
	bool WillNotOverflowSignedMul(Value a, Value b, Instruction context) => ComputeOverflowForSignedMul(a, b, context) == .NeverOverflows;
	bool WillNotOverflowUnsignedMul(Value a, Value b, Instruction context, bool isNSW = false) =>
		ComputeOverflowForUnsignedMul(a, b, context, isNSW) == .NeverOverflows;

	bool WillNotOverflowAdd(Value a, Value b, Instruction context, bool isSigned) =>
		isSigned ? WillNotOverflowSignedAdd(a, b, context) : WillNotOverflowUnsignedAdd(a, b, context);
	bool WillNotOverflowSub(Value a, Value b, Instruction context, bool isSigned) =>
		isSigned ? WillNotOverflowSignedSub(a, b, context) : WillNotOverflowUnsignedSub(a, b, context);
	bool WillNotOverflowMul(Value a, Value b, Instruction context, bool isSigned) =>
		isSigned ? WillNotOverflowSignedMul(a, b, context) : WillNotOverflowUnsignedMul(a, b, context);

	bool WillNotOverflow(Opcode opcode, Value a, Value b, Instruction context, bool isSigned)
	{
		switch (opcode)
		{
		case .Add: return WillNotOverflowAdd(a, b, context, isSigned);
		case .Sub: return WillNotOverflowSub(a, b, context, isSigned);
		case .Mul: return WillNotOverflowMul(a, b, context, isSigned);
		default: Runtime.FatalError("Unexpected opcode for overflow query");
		}
	}

	public bool SimplifyDemandedBits(Instruction inst, int index, APInt demandedMask, ref KnownBits known) =>
		SimplifyDemandedBits(inst, index, demandedMask, ref known, mSQ.GetWithInstruction(inst));

	/// The binary logarithm of the value if it takes no additional instruction, or null.
	Value TryGetLog2(Value value, bool assumeNonZero)
	{
		if (TakeLog2(value, 0, assumeNonZero, false) == null)
			return null;
		return TakeLog2(value, 0, assumeNonZero, true);
	}

	Instruction Visit(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Ret: return VisitReturnInst(inst);
		case .Br: return VisitBranchInst(inst);
		case .Switch: return VisitSwitchInst(inst);
		case .Unreachable: return VisitUnreachableInst(inst);
		case .Invoke: return VisitInvokeInst((.)inst);
		case .CallBr: return VisitCallBrInst((.)inst);
		case .Call: return (((CallBase)inst).IntrinsicID == .VaEnd) ? VisitVAEndInst((.)inst) : VisitCallInst((.)inst);
		case .FNeg: return VisitFNeg(inst);
		case .Add: return VisitAdd(inst);
		case .FAdd: return VisitFAdd(inst);
		case .Sub: return VisitSub(inst);
		case .FSub: return VisitFSub(inst);
		case .Mul: return VisitMul(inst);
		case .FMul: return VisitFMul(inst);
		case .UDiv: return VisitUDiv(inst);
		case .SDiv: return VisitSDiv(inst);
		case .FDiv: return VisitFDiv(inst);
		case .URem: return VisitURem(inst);
		case .SRem: return VisitSRem(inst);
		case .FRem: return VisitFRem(inst);
		case .Shl: return VisitShl(inst);
		case .LShr: return VisitLShr(inst);
		case .AShr: return VisitAShr(inst);
		case .And: return VisitAnd(inst);
		case .Or: return VisitOr(inst);
		case .Xor: return VisitXor(inst);
		case .Alloca: return VisitAllocaInst((.)inst);
		case .Load: return VisitLoadInst((.)inst);
		case .Store: return VisitStoreInst((.)inst);
		case .Fence: return VisitFenceInst((.)inst);
		case .AtomicRMW: return VisitAtomicRMWInst((.)inst);
		case .GetElementPtr: return VisitGetElementPtrInst((.)inst);
		case .Trunc: return VisitTrunc(inst);
		case .ZExt: return VisitZExt(inst);
		case .SExt: return VisitSExt(inst);
		case .FPTrunc: return VisitFPTrunc(inst);
		case .FPExt: return VisitFPExt(inst);
		case .FPToUI: return VisitFPToUI(inst);
		case .FPToSI: return VisitFPToSI(inst);
		case .UIToFP: return VisitUIToFP(inst);
		case .SIToFP: return VisitSIToFP(inst);
		case .PtrToInt: return VisitPtrToInt(inst);
		case .PtrToAddr: return VisitPtrToAddr(inst);
		case .IntToPtr: return VisitIntToPtr(inst);
		case .BitCast: return VisitBitCast(inst);
		case .AddrSpaceCast: return VisitAddrSpaceCast(inst);
		case .ICmp: return VisitICmpInst((.)inst);
		case .FCmp: return VisitFCmpInst((.)inst);
		case .PHI: return VisitPHINode((.)inst);
		case .Select: return VisitSelectInst(inst);
		case .ExtractElement: return VisitExtractElementInst(inst);
		case .InsertElement: return VisitInsertElementInst(inst);
		case .ShuffleVector: return VisitShuffleVectorInst((.)inst);
		case .ExtractValue: return VisitExtractValueInst((.)inst);
		case .InsertValue: return VisitInsertValueInst((.)inst);
		case .LandingPad: return VisitLandingPadInst((.)inst);
		case .Freeze: return VisitFreeze(inst);
		default: return null;
		}
	}
}

/// The GEP chains between two pointers and the pointer that both are based on.
class CommonPointerBase
{
	/// Common base pointer.
	public Value mPtr;
	/// GEPs until common base.
	public List<User> mLHSGEPs = new .() ~ delete _;
	public List<User> mRHSGEPs = new .() ~ delete _;
	/// No-wrap flags of the GEPs until common base.
	public GEPNoWrapFlags mLHSNW = GEPNoWrapFlags.All();
	public GEPNoWrapFlags mRHSNW = GEPNoWrapFlags.All();
}

/// Port of the parts of TargetTransformInfo that fold intrinsics of a target.
abstract class TargetInstCombine
{
	/// The folds for the target of a function, or null. The folds of the other
	/// targets are not ported.
	public static TargetInstCombine For(IRFunction func)
	{
		return Triple(func.mModule.mTargetTriple).IsX86 ? new X86InstCombine() : null;
	}

	/// Whether the intrinsic was handled. If so, result is what the visitor returns.
	public virtual bool InstCombineIntrinsic(InstCombiner combiner, CallBase call, out Instruction result)
	{
		result = null;
		return false;
	}

	public virtual bool SimplifyDemandedUseBitsIntrinsic(InstCombiner combiner, CallBase call, APInt demandedMask, ref KnownBits known,
		ref bool knownBitsComputed, out Value result)
	{
		result = null;
		return false;
	}

	/// The demanded elements go to simplifyOperand by reference, as the compiler
	/// generates invalid code for delegates that take a structure of 12 bytes.
	public virtual bool SimplifyDemandedVectorEltsIntrinsic(InstCombiner combiner, CallBase call, APInt demandedElts, ref APInt undefElts,
		ref APInt undefElts2, ref APInt undefElts3, delegate void(Instruction inst, int index, in APInt demanded, ref APInt undef) simplifyOperand,
		out Value result)
	{
		result = null;
		return false;
	}
}
