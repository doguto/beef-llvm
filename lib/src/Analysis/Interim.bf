// Stand-ins for the parts of ValueTracking, InstructionSimplify and AssumptionCache that the memory passes need, until the
// full ports are merged. They only answer the easy cases.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

struct SimplifyQuery
{
	public DataLayout mLayout;
	public DominatorTree mTree;
	public AssumptionCache mAssumptions;
	public Instruction mContext;

	public this(DataLayout layout, DominatorTree tree = null, AssumptionCache assumptions = null, Instruction context = null)
	{
		mLayout = layout;
		mTree = tree;
		mAssumptions = assumptions;
		mContext = context;
	}
}

class AssumptionCache : IAnalysis<AssumptionCache>
{
	public static AssumptionCache Run(IRFunction func, AnalysisManager analyses) => new .();
	public static bool DependsOnlyOnCFG => true;
	public void Register(CallBase call) { }

	public const int cExprResultIndex = int.MaxValue;
	public struct Element
	{
		public int mIndex;
		public CallBase mAssume => null;
	}
	public Span<Element> AssumptionsFor(Value value) => default;
}

static class ValueTracking
{
	public static bool IsKnownNonZero(Value value, SimplifyQuery query)
	{
		if (let constant = value as ConstantInt)
			return !constant.IsNullValue;
		if (value is GlobalValue)
			return (value.mType.AddressSpace == 0) && !((GlobalValue)value).IsInterposable;
		if (let argument = value as Argument)
			return argument.mFunc.mAttributes.HasParam(argument.mIndex, .NonNull);
		return (value is AllocaInst) && (value.mType.AddressSpace == 0);
	}

	/// Whether inst always runs before the context, or is known to be reached when the context is.
	public static bool IsValidAssumeForContext(Instruction inst, Instruction context, DominatorTree tree, bool allowEphemerals = false)
	{
		if (inst.mParent == context.mParent)
			return inst.ComesBefore(context);
		return (tree != null) ? tree.Dominates(inst, context) : (inst.mParent == context.mParent.SinglePredecessor);
	}

	public static bool IsIntrinsicReturningPointerAliasingArgumentWithoutCapturing(CallBase call, bool mustPreserveNullness)
	{
		switch (call.IntrinsicBase)
		{
		case "llvm.launder.invariant.group", "llvm.strip.invariant.group", "llvm.aarch64.irg", "llvm.aarch64.tagp", "llvm.amdgcn.make.buffer.rsrc":
			return true;
		case "llvm.ptrmask": return !mustPreserveNullness;
		// Another thread may resume a coroutine.
		case "llvm.threadlocal.address": return !call.Func.mAttributes.HasFn(.PresplitCoroutine);
		default: return false;
		}
	}

	/// The argument that a call returns unchanged, as far as aliasing is concerned, or null.
	public static Value GetArgumentAliasingToReturnedPointer(CallBase call, bool mustPreserveNullness) =>
		call.ReturnedArgument ?? (IsIntrinsicReturningPointerAliasingArgumentWithoutCapturing(call, mustPreserveNullness) ? call.GetOperand(0) : null);

	public static Value GetUnderlyingObject(Value value, int maxLookup = 10)
	{
		var current = value;
		for (int i = 0; (i < maxLookup) || (maxLookup == 0); i++)
		{
			Value next = null;
			if (GEPOperator.Match(current, let gep))
				next = gep.Pointer;
			else if (let alias = current as GlobalIndirect)
				next = (alias.mIsIFunc || alias.IsInterposable) ? null : alias.Target;
			else if (let phi = current as PHINode)
				next = (phi.NumIncoming == 1) ? phi.GetIncomingValue(0) : null;
			else if (let call = current as CallBase)
				next = GetArgumentAliasingToReturnedPointer(call, false);
			else if (let user = current as User)
			{
				let opcode = user.OperatorOpcode;
				if ((opcode == .BitCast) || (opcode == .AddrSpaceCast))
					next = user.GetOperand(0);
			}
			if ((next == null) || !next.mType.IsPointer)
				return current;
			current = next;
		}
		return current;
	}

	public static KnownBits ComputeKnownBits(Value value, DataLayout layout, AssumptionCache assumptions = null, Instruction context = null, DominatorTree tree = null)
	{
		if (let constant = value as ConstantInt)
			return KnownBits.MakeConstant(constant.mValue);
		return KnownBits(value.mType.BitWidth);
	}

	public static ConstantRange ComputeConstantRange(Value value, bool forSigned, bool useInstrInfo = true, AssumptionCache assumptions = null, Instruction context = null) =>
		ConstantRange(value.mType.BitWidth, true);
	public static bool IsKnownNonEqual(Value a, Value b, SimplifyQuery query) => false;
	public static ConstantRange GetVScaleRange(IRFunction func, int width)
	{
		let attr = func.mAttributes.mFn?.Get(.VScaleRange);
		if ((attr == null) || ((uint32)attr.mInt == uint32.MaxValue) || ((uint32)attr.mInt == 0) || (width < 32))
			return ConstantRange(APInt.One(width), APInt.Zero(width));
		return ConstantRange(APInt(width, attr.mInt >> 32), APInt(width, (uint64)(uint32)attr.mInt + 1));
	}
	/// 0 stands for not known.
	public static uint64 GetStringLength(Value value) => 0;

	public static bool IsGuaranteedNotToBePoison(Value value)
	{
		if (value is PoisonValue)
			return false;
		if ((value is ConstantData) || (value is GlobalValue) || (value is AllocaInst))
			return true;
		if (let argument = value as Argument)
			return argument.mFunc.mAttributes.HasParam(argument.mIndex, .NoUndef);
		let inst = value as Instruction;
		return (inst != null) && ((inst.mOpcode == .Freeze) || (inst.GetMetadata((.)MDKind.NoUndef) != null));
	}
}

static class Local
{
	/// Without users, and removing it changes nothing. Calls to allocation functions are not recognized.
	public static bool IsTriviallyDead(Instruction inst) => !inst.HasUses && WouldBeTriviallyDead(inst);

	/// Ends the block with unreachable in front of inst. Phi nodes in successors are not folded.
	public static void ChangeToUnreachable(Instruction inst)
	{
		let block = inst.mParent;
		for (let successor in block.GetSuccessors(.. scope .()))
			successor.RemovePredecessor(block);
		let end = new Instruction(.Unreachable, block.Context.VoidType);
		end.InsertBefore(inst);
		end.DebugLoc = inst.DebugLoc;
		while (end.mNext != null)
		{
			let dead = end.mNext;
			if (dead.HasUses)
				dead.ReplaceAllUsesWith(dead.Context.GetPoison(dead.mType));
			dead.DropDbgRecords();
			dead.EraseFromParent();
		}
	}

	public static bool WouldBeTriviallyDead(Instruction inst)
	{
		if (inst.IsTerminator || inst.IsEHPad)
			return false;
		if (!inst.WillReturn)
			return false;
		if (!inst.MayHaveSideEffects)
			return true;
		if (let call = inst as CallBase)
		{
			switch (call.IntrinsicBase)
			{
			case "llvm.stacksave", "llvm.launder.invariant.group", "llvm.allow.runtime.check", "llvm.allow.ubsan.check": return true;
			case "llvm.lifetime.start", "llvm.lifetime.end":
				let pointer = call.GetOperand(0);
				if (pointer is PoisonValue)
					return true;
				for (let use in pointer.Uses)
				{
					let user = use.mUser as CallBase;
					if ((user == null) || !user.IsLifetimeMarker)
						return false;
				}
				return true;
			case "llvm.assume":
				if (call.mBundles != null)
				{
					for (let bundle in call.mBundles)
					{
						if (bundle.mTag != "ignore")
							return false;
					}
				}
				let condition = call.GetOperand(0) as ConstantInt;
				return (condition != null) && !condition.IsNullValue;
			}
		}
		if (inst.mOpcode == .Load)
		{
			let global = inst.GetOperand(0).StripPointerCasts() as GlobalVariable;
			return (global != null) && global.mIsConstant && !inst.IsVolatile;
		}
		return false;
	}

	/// Metadata of a load for another load of the same memory as another type.
	public static void CopyMetadataForLoad(MemoryInst dest, MemoryInst source)
	{
		if (source.mMetadata == null)
			return;
		let type = dest.mType, context = dest.Context;
		for (let attachment in source.mMetadata)
		{
			let node = attachment.mNode;
			switch ((MDKind)attachment.mKind)
			{
			case .Dbg, .TBAA, .Prof, .FPMath, .TBAAStruct, .InvariantLoad, .AliasScope, .NoAlias, .NonTemporal, .MemParallelLoopAccess, .AccessGroup,
				.NoUndef, .NoAliasAddrSpace:
				dest.SetMetadata(attachment.mKind, node);
			case .NonNull:
				if (type.IsPointer)
					dest.SetMetadata(attachment.mKind, node);
				else if (type.IsInteger)
				{
					let zero = ConstantFold.GetCast(.PtrToInt, context.GetNull(source.Pointer.mType), type);
					let one = ConstantFold.GetBinary(.Add, zero, context.GetInt(type, 1));
					dest.SetMetadata((.)MDKind.Range, context.GetTuple(context.GetValueMetadata(one), context.GetValueMetadata(zero)));
				}
			case .Align, .Dereferenceable, .DereferenceableOrNull:
				if (type.IsPointer)
					dest.SetMetadata(attachment.mKind, node);
			case .Range:
				if (type == source.mType)
					dest.SetMetadata(attachment.mKind, node);
				else if (type.IsPointer && (source.Module.mDataLayout.PointerBits(type.AddressSpace) == source.mType.ScalarType.PrimitiveSizeInBits)
					&& !RangeContainsZero(node))
					dest.SetMetadata((.)MDKind.NonNull, context.GetTuple());
			default:
			}
		}
	}

	static bool RangeContainsZero(MDNode node)
	{
		for (int i = 0; i < node.mOperands.Count; i += 2)
		{
			let low = ((ConstantInt)((ValueAsMetadata)node.mOperands[i]).Value).mValue;
			let high = ((ConstantInt)((ValueAsMetadata)node.mOperands[i + 1]).Value).mValue;
			// Ranges may wrap around.
			if (low.IsZero || (low.UGt(high) && !high.IsZero))
				return true;
		}
		return false;
	}
}

static class InstructionSimplify
{
	public static Value SimplifyCast(Opcode opcode, Value value, IRType type, SimplifyQuery query)
	{
		let constant = value as Constant;
		return (constant != null) ? ConstantFold.GetCast(opcode, constant, type) : null;
	}

	public static Value SimplifyGEP(IRType sourceType, Value pointer, Span<Value> indices, InstFlags flags, SimplifyQuery query) => null;

	public static Value SimplifyAdd(Value a, Value b, bool nsw, bool nuw, SimplifyQuery query)
	{
		if ((a is ConstantInt) && (b is ConstantInt))
			return ConstantFold.GetBinary(.Add, (Constant)a, (Constant)b);
		return null;
	}

	public static Value Simplify(Instruction inst, SimplifyQuery query)
	{
		let phi = inst as PHINode;
		if (phi == null)
			return null;
		Value common = null;
		bool hasPoison = false, hasUndef = false;
		for (int i < phi.NumIncoming)
		{
			let value = phi.GetIncomingValue(i);
			if (value == phi)
				continue;
			if (value is PoisonValue)
				hasPoison = true;
			else if (value is UndefValue)
				hasUndef = true;
			else if ((common != null) && (value != common))
				return null;
			else
				common = value;
		}
		if (common == null)
			return hasUndef ? phi.Context.GetUndef(phi.mType) : phi.Context.GetPoison(phi.mType);
		if (hasPoison || hasUndef)
		{
			if ((common is Instruction) && !query.mTree.Dominates(common, phi))
				return null;
			if (hasUndef && !ValueTracking.IsGuaranteedNotToBePoison(common))
				return null;
		}
		return common;
	}
}

namespace BeefLLVM.IR;

extension Module
{
	public Value GetModuleFlag(StringView name)
	{
		for (let named in mNamedMetadata)
		{
			if (named.mName != "llvm.module.flags")
				continue;
			for (let flag in named.mOperands)
			{
				if ((flag.mOperands.Count == 3) && ((flag.mOperands[1] as MDString)?.mString == name))
					return (flag.mOperands[2] as ValueAsMetadata)?.Value;
			}
		}
		return null;
	}
}

extension IRType
{
	public bool IsFixedVector => mKind == .FixedVector;
}

extension CallBase
{
	public bool IsNoBuiltin => HasFnAttr(.NoBuiltin) && !HasFnAttr(.Builtin);
}
