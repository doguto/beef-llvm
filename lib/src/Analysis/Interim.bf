// Stand-ins for the parts of ValueTracking, InstructionSimplify and AssumptionCache that the memory passes need, until the
// full ports are merged. They only answer the easy cases.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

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

