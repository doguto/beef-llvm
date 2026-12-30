// Stand-ins for the parts of ValueTracking, InstructionSimplify and AssumptionCache that the memory passes need, until the
// full ports are merged. They only answer the easy cases.
using System;
using System.Collections;
using BeefLLVM.IR;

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

static class InstructionSimplify
{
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
