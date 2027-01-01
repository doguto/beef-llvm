// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/GlobalISel/LegalizerInfo.h and llvm/lib/CodeGen/GlobalISel/{LegalizerInfo,LegacyLegalizerInfo,LegalityPredicates,LegalizeMutations}.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// What to do with an instruction to make it legal.
enum GLegalizeAction : uint8
{
	/// The operation is expected to be selectable directly by the target, and no transformation is necessary.
	case Legal;
	/// The operation should be synthesized from multiple instructions acting on a narrower scalar base-type.
	case NarrowScalar;
	/// The operation should be implemented in terms of a wider scalar base-type.
	case WidenScalar;
	/// The (vector) operation should be implemented by splitting it into sub-vectors where the operation is legal.
	case FewerElements;
	/// The (vector) operation should be implemented by widening the input vector and ignoring the lanes added by doing so.
	case MoreElements;
	/// Perform the operation on a different, but equivalently sized type.
	case Bitcast;
	/// The operation itself must be expressed in terms of simpler actions on this target.
	case Lower;
	/// The operation should be implemented as a call to some kind of runtime support library.
	case Libcall;
	/// The target wants to do something special with this combination of operand and type.
	case Custom;
	/// This operation is completely unsupported on the target.
	case Unsupported;
	/// Sentinel value for when no action was found in the specified table.
	case NotFound;
	/// Fall back onto the old rules, which are only defaults for instructions without rules here.
	case UseLegacyRules;
}

enum LegalizeResult
{
	/// Instruction was already legal and no change was made to the MachineFunction.
	case AlreadyLegal;
	/// Instruction has been legalized and the MachineFunction changed.
	case Legalized;
	/// Some kind of error has occurred and we could not legalize this instruction.
	case UnableToLegalize;
}

/// The information that's needed to decide whether a given operation is legal or not.
struct LegalityQuery
{
	public struct MemDesc
	{
		public LLT mMemoryTy;
		public uint64 mAlignInBits;
		public AtomicOrdering mOrdering;

		public this(LLT memoryTy, uint64 alignInBits, AtomicOrdering ordering)
		{
			mMemoryTy = memoryTy;
			mAlignInBits = alignInBits;
			mOrdering = ordering;
		}
		public this(MachineMemOperand memory) : this(memory.mType, memory.Align * 8, memory.mOrdering)
		{
		}
	}

	public int mOpcode;
	public Span<LLT> mTypes;
	public Span<MemDesc> mMMODescrs;

	public this(int opcode, Span<LLT> types, Span<MemDesc> memory = default)
	{
		mOpcode = opcode;
		mTypes = types;
		mMMODescrs = memory;
	}
}

struct LegalizeActionStep
{
	public GLegalizeAction mAction;
	/// If describing an action that modifies a type, the index of that type in the instruction.
	public int mTypeIdx;
	/// The type it should get.
	public LLT mNewType;

	public this(GLegalizeAction action, int typeIdx = 0, LLT newType = .None)
	{
		mAction = action;
		mTypeIdx = typeIdx;
		mNewType = newType;
	}
}

typealias LegalityPredicate = delegate bool(LegalityQuery query);
typealias LegalizeMutation = delegate LLT(LegalityQuery query);

/// An action, and the types it is for.
class LegalizeRule
{
	public readonly GLegalizeAction mAction;
	/// Holds for everything if it is null and there are no sets either.
	readonly LegalityPredicate mPredicate ~ delete _;
	public readonly int mTypeIdx;
	readonly LegalizeMutation mMutation ~ delete _;
	/// If mTupleSize is set, combinations of so many types, one after another. If it is 0, types that the first types must be among.
	LLT[] mTypes ~ delete _;
	LLT[] mSecondTypes ~ delete _;
	int mTupleSize;
	/// The third type of a tuple is that in memory.
	bool mHasMemory;

	public this(GLegalizeAction action, LegalityPredicate predicate = null, int typeIdx = 0, LegalizeMutation mutation = null)
	{
		mAction = action;
		mPredicate = predicate;
		mTypeIdx = typeIdx;
		mMutation = mutation;
	}

	static LLT[] Copy(Span<LLT> types)
	{
		let copy = new LLT[types.Length];
		types.CopyTo(copy);
		return copy;
	}

	public this(GLegalizeAction action, Span<LLT> types, int tupleSize, bool hasMemory = false)
	{
		mAction = action;
		mTypes = Copy(types);
		mTupleSize = tupleSize;
		mHasMemory = hasMemory;
	}
	public this(GLegalizeAction action, Span<LLT> types, Span<LLT> secondTypes)
	{
		mAction = action;
		mTypes = Copy(types);
		mSecondTypes = Copy(secondTypes);
	}

	public bool Match(LegalityQuery query)
	{
		if (mPredicate != null)
			return mPredicate(query);
		if (mTypes == null)
			return true;
		if (mTupleSize == 0)
			return mTypes.Contains(query.mTypes[0]) && mSecondTypes.Contains(query.mTypes[1]);
		for (int start = 0; start < mTypes.Count; start += mTupleSize)
		{
			bool matches = true;
			for (int i < mTupleSize)
			{
				if (mHasMemory && (i == 2))
					matches &= query.mMMODescrs[0].mMemoryTy.Bits == mTypes[start + i].Bits;
				else
					matches &= query.mTypes[i] == mTypes[start + i];
			}
			if (matches)
				return true;
		}
		return false;
	}

	public LLT NewType(LegalityQuery query) => (mMutation != null) ? mMutation(query) : .None;
}

/// The rules for an opcode, in the order in which they are tried. Methods return the set itself to make chains.
class LegalizeRuleSet
{
	/// The opcode with the rules, or 0.
	public int mAliasOf;
	List<LegalizeRule> mRules = new .() ~ DeleteContainerAndItems!(_);

	/// If the predicate is true, the type gets another one.
	Self Change(GLegalizeAction action, int typeIdx, LegalityPredicate predicate, LegalizeMutation mutation)
	{
		mRules.Add(new .(action, predicate, typeIdx, mutation));
		return this;
	}
	Self Add(LegalizeRule rule)
	{
		mRules.Add(rule);
		return this;
	}

	// All of these take the ownership of predicates and mutations.

	public Self LegalIf(LegalityPredicate predicate) => Add(new .(.Legal, predicate));
	/// The first type is one of these.
	public Self LegalFor(params Span<LLT> types) => Add(new .(.Legal, types, 1));
	public Self LegalFor(bool condition, params Span<LLT> types) => condition ? Add(new .(.Legal, types, 1)) : this;
	/// The first two types are one of these pairs.
	public Self LegalForPairs(params Span<LLT> types) => Add(new .(.Legal, types, 2));
	public Self LegalForPairs(bool condition, params Span<LLT> types) => condition ? Add(new .(.Legal, types, 2)) : this;
	/// Two types, and one of the same size as that in memory.
	public Self LegalForTypesWithMemDesc(params Span<LLT> types) => Add(new .(.Legal, types, 3, true));
	/// Any combination of a type in the first set and one in the second set.
	public Self LegalForCartesianProduct(Span<LLT> types0, Span<LLT> types1) => Add(new .(.Legal, types0, types1));
	public Self Lower() => Add(new .(.Lower));
	public Self LowerIf(LegalityPredicate predicate) => Add(new .(.Lower, predicate));
	public Self Libcall() => Add(new .(.Libcall));
	public Self LibcallFor(params Span<LLT> types) => Add(new .(.Libcall, types, 1));
	public Self CustomIf(LegalityPredicate predicate) => Add(new .(.Custom, predicate));
	public Self CustomFor(params Span<LLT> types) => Add(new .(.Custom, types, 1));
	public Self CustomForCartesianProduct(bool condition, Span<LLT> types0, Span<LLT> types1) => condition ? Add(new .(.Custom, types0, types1)) : this;

	static int NextPow2(int bits, int min) => Math.Max(1 << MathExtras.Log2Ceil((uint32)bits), min);

	/// Widen the scalar to the next power of two that is at least minSize. No effect if the type is a power of two.
	public Self WidenScalarToNextPow2(int typeIdx, int minSize = 0) => Change(.WidenScalar, typeIdx,
		new [=] (query) => query.mTypes[typeIdx].IsScalar && !MathExtras.IsPowerOf2((.)query.mTypes[typeIdx].Bits),
		new [=] (query) => query.mTypes[typeIdx].ChangeElementSize(NextPow2(query.mTypes[typeIdx].ScalarBits, minSize)));
	public Self WidenScalarOrEltToNextPow2(int typeIdx, int minSize = 0) => Change(.WidenScalar, typeIdx,
		new [=] (query) => !MathExtras.IsPowerOf2((.)query.mTypes[typeIdx].ScalarBits),
		new [=] (query) => query.mTypes[typeIdx].ChangeElementSize(NextPow2(query.mTypes[typeIdx].ScalarBits, minSize)));
	/// Splits vectors into their elements.
	public Self Scalarize(int typeIdx) => Change(.FewerElements, typeIdx, new [=] (query) => query.mTypes[typeIdx].IsVector,
		new [=] (query) => query.mTypes[typeIdx].Element);
	public Self ScalarizeIfEltWiderThan(int typeIdx, int bits) => Change(.FewerElements, typeIdx,
		new [=] (query) => query.mTypes[typeIdx].IsVector && (query.mTypes[typeIdx].ScalarBits > bits), new [=] (query) => query.mTypes[typeIdx].Element);
	/// Ensure the scalar or element is at least as wide as the type.
	public Self MinScalarOrElt(int typeIdx, LLT type) => Change(.WidenScalar, typeIdx,
		new [=] (query) => query.mTypes[typeIdx].ScalarBits < type.ScalarBits, new [=] (query) => query.mTypes[typeIdx].ChangeElement(type));
	public Self MaxScalarOrElt(int typeIdx, LLT type) => Change(.NarrowScalar, typeIdx,
		new [=] (query) => query.mTypes[typeIdx].ScalarBits > type.ScalarBits, new [=] (query) => query.mTypes[typeIdx].ChangeElement(type));
	public Self MinScalar(int typeIdx, LLT type) => Change(.WidenScalar, typeIdx,
		new [=] (query) => query.mTypes[typeIdx].IsScalar && (query.mTypes[typeIdx].Bits < type.Bits), new [=] (query) => type);
	public Self MaxScalar(int typeIdx, LLT type) => Change(.NarrowScalar, typeIdx,
		new [=] (query) => query.mTypes[typeIdx].IsScalar && (query.mTypes[typeIdx].Bits > type.Bits), new [=] (query) => type);
	public Self WidenScalarIfType(int typeIdx, LLT from, LLT to) => Change(.WidenScalar, typeIdx, new [=] (query) => query.mTypes[typeIdx] == from,
		new [=] (query) => to);
	/// Limit the range of scalar sizes to between the two types.
	public Self ClampScalar(int typeIdx, LLT min, LLT max) => MinScalar(typeIdx, min).MaxScalar(typeIdx, max);
	public Self ClampScalarOrElt(int typeIdx, LLT min, LLT max) => MinScalarOrElt(typeIdx, min).MaxScalarOrElt(typeIdx, max);

	/// Change the type typeIdx to have the same scalar size as type sameSizeIdx.
	public Self ScalarSameSizeAs(int typeIdx, int sameSizeIdx)
	{
		LegalizeMutation Mutation() => new [=] (query) => query.mTypes[typeIdx].ChangeElementSize(query.mTypes[sameSizeIdx].ScalarBits);
		Change(.WidenScalar, typeIdx, new [=] (query) => query.mTypes[sameSizeIdx].ScalarBits > query.mTypes[typeIdx].Bits, Mutation());
		return Change(.NarrowScalar, typeIdx, new [=] (query) => query.mTypes[sameSizeIdx].ScalarBits < query.mTypes[typeIdx].Bits, Mutation());
	}

	/// Add more elements to the vector to reach the next power of two.
	public Self MoreElementsToNextPow2(int typeIdx) => Change(.MoreElements, typeIdx,
		new [=] (query) => query.mTypes[typeIdx].IsFixedVector && !MathExtras.IsPowerOf2((.)query.mTypes[typeIdx].Count),
		new [=] (query) => LLT.Vector(NextPow2(query.mTypes[typeIdx].Count, 0), query.mTypes[typeIdx].Element));
	/// Limit the number of elements in elementType vectors to at least minElements.
	public Self ClampMinNumElements(int typeIdx, LLT elementType, int minElements) => Change(.MoreElements, typeIdx,
		new [=] (query) => query.mTypes[typeIdx].IsFixedVector && (query.mTypes[typeIdx].Element == elementType) && (query.mTypes[typeIdx].Count < minElements),
		new [=] (query) => LLT.Vector(minElements, elementType));
	public Self ClampMaxNumElements(int typeIdx, LLT elementType, int maxElements) => Change(.FewerElements, typeIdx,
		new [=] (query) => query.mTypes[typeIdx].IsFixedVector && (query.mTypes[typeIdx].Element == elementType) && (query.mTypes[typeIdx].Count > maxElements),
		new [=] (query) => LLT.ScalarOrVector(maxElements, elementType));
	public Self ClampNumElements(int typeIdx, LLT min, LLT max) =>
		ClampMinNumElements(typeIdx, min.Element, min.Count).ClampMaxNumElements(typeIdx, min.Element, max.Count);

	/// Apply the ruleset to the given query.
	public LegalizeActionStep Apply(LegalityQuery query)
	{
		if (mRules.IsEmpty)
			return .(.UseLegacyRules);
		for (let rule in mRules)
		{
			if (rule.Match(query))
				return .(rule.mAction, rule.mTypeIdx, rule.NewType(query));
		}
		return .(.Unsupported);
	}
}

/// What a target can do with which types.
abstract class LegalizerInfo
{
	const int cFirstOp = TargetOpcode.PRE_ISEL_GENERIC_OPCODE_START;
	const int cLastOp = TargetOpcode.PRE_ISEL_GENERIC_OPCODE_END;

	LegalizeRuleSet[] mRulesForOpcode = new LegalizeRuleSet[cLastOp - cFirstOp + 1] ~ DeleteContainerAndItems!(_);

	public this()
	{
		for (var rules in ref mRulesForOpcode)
			rules = new .();
	}

	LegalizeRuleSet RulesFor(int opcode)
	{
		let rules = mRulesForOpcode[opcode - cFirstOp];
		return (rules.mAliasOf != 0) ? mRulesForOpcode[rules.mAliasOf - cFirstOp] : rules;
	}

	/// The rules to add to, for one or several opcodes.
	protected LegalizeRuleSet Rules(params Span<int> opcodes)
	{
		for (let opcode in opcodes.Slice(1))
			mRulesForOpcode[opcode - cFirstOp].mAliasOf = opcodes[0];
		return RulesFor(opcodes[0]);
	}

	/// What the legacy tables upstream say by default. No target that is supported here adds to them.
	static LegalizeActionStep GetLegacyAction(LegalityQuery query)
	{
		int count;
		GLegalizeAction action = .Legal;
		switch (query.mOpcode)
		{
		case TargetOpcode.G_TRUNC: count = 2;
		case TargetOpcode.G_INTRINSIC, TargetOpcode.G_INTRINSIC_W_SIDE_EFFECTS, TargetOpcode.G_INTRINSIC_CONVERGENT,
			TargetOpcode.G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS: count = 1;
		case TargetOpcode.G_FNEG:
			count = 1;
			action = .Lower;
		default: count = 0;
		}
		for (let type in query.mTypes)
		{
			if (!type.IsScalar)
				return .(.NotFound, @type.Index, type.IsVector ? type : .None);
			if (@type.Index >= count)
				return .(.NotFound, @type.Index);
			if (action != .Legal)
				return .(action, @type.Index, type);
		}
		return .(.Legal);
	}

	/// Determine what action should be taken to legalize the described instruction.
	public LegalizeActionStep GetAction(LegalityQuery query)
	{
		let step = RulesFor(query.mOpcode).Apply(query);
		return (step.mAction != .UseLegacyRules) ? step : GetLegacyAction(query);
	}

	public LegalizeActionStep GetAction(MachineInstr inst, MachineRegisterInfo regInfo)
	{
		let types = scope List<LLT>(4);
		uint32 seen = 0;
		let operands = inst.mDesc.mOperands;
		for (int i < inst.mDesc.NumOperands)
		{
			let typeIdx = (int)operands[i].mType - 6;
			// We must only record actions once for each TypeIdx; otherwise we'd try to legalize operands multiple times down the line.
			if ((typeIdx < 0) || (typeIdx >= 6) || ((seen & (1U << typeIdx)) != 0))
				continue;
			seen |= 1U << typeIdx;
			// G_UNMERGE_VALUES has variable number of operands, but there is only one source type and one destination type as all destinations must be
			// the same type. So, get the last operand if TypeIdx == 1.
			let operand = ((inst.Opcode == TargetOpcode.G_UNMERGE_VALUES) && (typeIdx == 1)) ? inst.NumOperands - 1 : i;
			types.Add(regInfo.GetType(inst[operand].Reg));
		}
		let memory = scope List<LegalityQuery.MemDesc>(1);
		for (let operand in inst.MemOperands)
			memory.Add(.(operand));
		return GetAction(.(inst.Opcode, types, memory));
	}

	public bool IsLegal(LegalityQuery query) => GetAction(query).mAction == .Legal;
	public bool IsLegal(MachineInstr inst, MachineRegisterInfo regInfo) => GetAction(inst, regInfo).mAction == .Legal;
	public bool IsLegalOrCustom(LegalityQuery query)
	{
		let action = GetAction(query).mAction;
		return (action == .Legal) || (action == .Custom);
	}
	/// If the action is custom, it may not necessarily modify the instruction, so we have to assume it's legal.
	public bool IsLegalOrCustom(MachineInstr inst, MachineRegisterInfo regInfo)
	{
		let action = GetAction(inst, regInfo).mAction;
		return (action == .Legal) || (action == .Custom);
	}

	/// Called for instructions with the action Custom. Returns false if it could not be legalized.
	public abstract bool LegalizeCustom(LegalizerHelper helper, MachineInstr inst);
	/// The same for intrinsics.
	public virtual bool LegalizeIntrinsic(LegalizerHelper helper, MachineInstr inst) => true;

	/// The opcode to extend a constant of a small type with when it has to be wider.
	public virtual int GetExtOpcodeForWideningConstant(LLT smallTy) => smallTy.IsByteSized ? TargetOpcode.G_SEXT : TargetOpcode.G_ZEXT;
}
