// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/CorrelatedValuePropagation.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// correlated-propagation: uses what is known about values where they are used.
class CorrelatedValuePropagationPass : FunctionPass
{
	enum Domain
	{
		NonNegative,
		NonPositive,
		Unknown
	}

	LazyValueInfo mValues;
	DominatorTree mTree;

	ConstantRange GetRange(Instruction inst, int operand, bool undefAllowed = false) =>
		mValues.GetConstantRangeAtUse(&inst.mOperands[operand], undefAllowed);

	static void Replace(Instruction inst, Value value)
	{
		inst.ReplaceAllUsesWith(value);
		inst.EraseFromParent();
	}

	/// Makes exactly the instructions asked for.
	static FoldingBuilder PlainBuilder(Instruction inst) => new FoldingBuilder(inst) { mNoFolding = true };

	Constant GetConstantAt(Value value, Instruction at)
	{
		let constant = mValues.GetConstant(value, at);
		if (constant != null)
			return constant;
		let compare = value as CmpInst;
		let right = compare?.GetOperand(1) as Constant;
		if (right == null)
			return null;
		return mValues.GetPredicateAt(compare.mPredicate, compare.GetOperand(0), right, at, false);
	}

	bool ProcessSelect(Instruction select)
	{
		let condition = select.GetOperand(0);
		if (select.mType.IsVector || (condition is Constant))
			return false;
		bool changed = false;
		for (Use* use = select.mUseList; use != null;)
		{
			let next = use.mNext;
			let user = (Instruction)use.mUser;
			Constant known;
			if (let phi = user as PHINode)
				known = mValues.GetConstantOnEdge(condition, phi.GetIncomingBlock(use), phi.mParent, phi);
			else
				known = GetConstantAt(condition, user);
			if (let number = known as ConstantInt)
			{
				use.Set(number.mValue.IsOne ? select.GetOperand(1) : select.GetOperand(2));
				changed = true;
			}
			use = next;
		}
		if (changed && !select.HasUses)
			select.EraseFromParent();
		return changed;
	}

	/// A phi node of one value and of constants that the value has on their edges.
	bool SimplifyCommonValuePhi(PHINode phi)
	{
		Value common = null;
		bool hasConstants = false;
		for (int i < phi.NumIncoming)
		{
			let incoming = phi.GetIncomingValue(i);
			if (incoming is Constant)
				hasConstants = true;
			else if (common == null)
				common = incoming;
			else if (incoming != common)
				return false;
		}
		if ((common == null) || !hasConstants)
			return false;
		let block = phi.mParent;
		if ((let inst = common as Instruction) && !mTree.Dominates(inst, block))
			return false;
		for (int i < phi.NumIncoming)
		{
			if ((let constant = phi.GetIncomingValue(i) as Constant) &&
				(constant != mValues.GetConstantOnEdge(common, phi.GetIncomingBlock(i), block, phi)))
				return false;
		}
		if (!ValueTracking.IsGuaranteedNotToBePoison(common, null, phi, mTree))
			return false;
		Replace(phi, common);
		return true;
	}

	bool IsDifferentOnEdge(Instruction select, Value value, BasicBlock from, BasicBlock to, Instruction context)
	{
		let constant = value as Constant;
		if (constant == null)
			return false;
		let equal = mValues.GetPredicateOnEdge(.IEQ, select, constant, from, to, context) as ConstantInt;
		return (equal != null) && equal.mValue.IsZero;
	}

	Value GetValueOnEdge(Value incoming, BasicBlock from, BasicBlock to, Instruction context)
	{
		let constant = mValues.GetConstantOnEdge(incoming, from, to, context);
		if (constant != null)
			return constant;
		let select = incoming as Instruction;
		if ((select == null) || (select.mOpcode != .Select))
			return null;
		let condition = select.GetOperand(0);
		if (!condition.mType.IsVector)
		{
			if (let known = mValues.GetConstantOnEdge(condition, from, to, context) as ConstantInt)
				return select.GetOperand(known.mValue.IsOne ? 1 : 2);
		}
		if (IsDifferentOnEdge(select, select.GetOperand(2), from, to, context))
			return select.GetOperand(1);
		if (IsDifferentOnEdge(select, select.GetOperand(1), from, to, context))
			return select.GetOperand(2);
		return null;
	}

	bool ProcessPhi(PHINode phi, SimplifyQuery query)
	{
		bool changed = false;
		for (int i < phi.NumIncoming)
		{
			let incoming = phi.GetIncomingValue(i);
			if (incoming is Constant)
				continue;
			let value = GetValueOnEdge(incoming, phi.GetIncomingBlock(i), phi.mParent, phi);
			if (value != null)
			{
				phi.SetIncomingValue(i, value);
				changed = true;
			}
		}
		let simple = InstructionSimplify.Simplify(phi, query);
		if (simple != null)
		{
			Replace(phi, simple);
			return true;
		}
		return changed || SimplifyCommonValuePhi(phi);
	}

	bool ProcessCompare(CmpInst compare)
	{
		let result = mValues.GetPredicateAt(compare.mPredicate, compare.GetOperand(0), compare.GetOperand(1), compare, true);
		if (result != null)
		{
			Replace(compare, result);
			return true;
		}
		if ((compare.mOpcode != .ICmp) || !compare.GetOperand(0).mType.IsIntOrIntVector)
			return false;
		let isSigned = compare.mPredicate.IsSigned;
		if (!isSigned && (!compare.mPredicate.IsUnsigned || compare.HasSameSign))
			return false;
		let left = GetRange(compare, 0), right = GetRange(compare, 1);
		bool changed = false;
		if (isSigned)
		{
			let predicate = ConstantRange.GetEquivalentPredWithFlippedSignedness(compare.mPredicate, left, right);
			if (!predicate.IsUnsigned)
				return false;
			compare.mPredicate = predicate;
			changed = true;
		}
		if (ConstantRange.AreInsensitiveToSignednessOfICmpPredicate(left, right))
		{
			compare.SetSameSign();
			changed = true;
		}
		return changed;
	}

	bool ProcessSwitch(Instruction inst)
	{
		let block = inst.mParent;
		let func = block.mFunc;
		let before = block.GetSuccessors(.. scope .());
		if (!RemoveDeadCases(inst))
			return false;
		Local.ConstantFoldTerminator(block);
		let after = block.GetSuccessors(.. scope .());
		let updates = scope List<CFGUpdate>();
		for (int i < before.Count)
		{
			if (!after.Contains(before[i]) && (before.IndexOf(before[i]) == i))
				updates.Add(.Delete(block, before[i]));
		}
		for (int i < after.Count)
		{
			if (!before.Contains(after[i]) && (after.IndexOf(after[i]) == i))
				updates.Add(.Insert(block, after[i]));
		}
		if (func.mFirst != null)
			mTree.ApplyUpdates(updates);
		return true;
	}

	bool RemoveDeadCases(Instruction inst)
	{
		let block = inst.mParent;
		bool changed = false;
		// Sets the weights when it goes out of scope.
		let profile = scope SwitchProfile(inst);
		let range = GetRange(inst, 0);
		int reachable = 0;
		for (int i = 0; i < inst.NumCases;)
		{
			let number = inst.GetCaseValue(i);
			bool? isTaken = null;
			if (!range.Contains(number.mValue))
				isTaken = false;
			else if (range.IsSingleElement)
				isTaken = true;
			else if (let known = mValues.GetPredicateAt(.IEQ, inst.GetOperand(0), number, inst, true) as ConstantInt)
				isTaken = known.mValue.IsOne;
			if (!isTaken.HasValue)
			{
				i++;
				reachable++;
				continue;
			}
			changed = true;
			if (isTaken.Value)
			{
				inst.SetOperand(0, number);
				break;
			}
			inst.GetCaseBlock(i).RemovePredecessor(block, true);
			profile.RemoveCase(i);
		}
		let other = inst.SwitchDefault;
		if ((other.FirstNonPhi.mOpcode != .Unreachable) && !range.IsSizeLargerThan((.)reachable))
		{
			let unreachable = block.mFunc.AddBlock("default.unreachable");
			BasicBlockUtils.MoveBefore(unreachable, other);
			unreachable.Insert(new Instruction(.Unreachable, inst.Context.VoidType));
			other.RemovePredecessor(block, true);
			inst.SetOperand(1, unreachable);
			changed = true;
		}
		return changed;
	}

	bool WillNotOverflow(CallBase call)
	{
		let left = GetRange(call, 0), right = GetRange(call, 1);
		return ConstantRange.MakeGuaranteedNoWrapRegion(call.IntrinsicBinaryOp, right, call.IntrinsicNoWrapKind).Contains(left);
	}

	bool ProcessAbs(CallBase call)
	{
		let value = call.GetOperand(0);
		let isMinPoison = ((ConstantInt)call.GetOperand(1)).mValue.IsOne;
		let min = APInt.SignedMin(value.mType.ScalarSizeInBits);
		let range = GetRange(call, 0, isMinPoison);
		if (range.Icmp(.IULE, ConstantRange(min)))
		{
			Replace(call, value);
			return true;
		}
		if (!range.SignedMax.IsStrictlyPositive)
		{
			let negated = (scope FoldingBuilder(call)).Binary(.Sub, Constant.NullValue(value.mType), value, call.Name, isMinPoison ? .NSW : .None);
			Replace(call, negated);
			if (let inst = negated as Instruction)
				ProcessBinary(inst);
			return true;
		}
		if (!isMinPoison && !range.Contains(min))
		{
			call.SetOperand(1, call.Context.GetBool(true));
			return true;
		}
		return false;
	}

	bool ProcessThreeWayCompare(CallBase call, bool isSigned)
	{
		let left = GetRange(call, 0), right = GetRange(call, 1);
		int64 result;
		if (left.Icmp(isSigned ? .ISGT : .IUGT, right))
			result = 1;
		else if (left.Icmp(isSigned ? .ISLT : .IULT, right))
			result = -1;
		else if (left.Icmp(.IEQ, right))
			result = 0;
		else
			return false;
		Replace(call, ConstantInt.Get(call.mType, APInt(call.mType.ScalarSizeInBits, (uint64)result, true)));
		return true;
	}

	bool ProcessMinMax(CallBase call)
	{
		let predicate = call.MinMaxPredicate.NonStrict;
		let left = GetRange(call, 0), right = GetRange(call, 1);
		if (left.Icmp(predicate, right))
		{
			Replace(call, call.LHS);
			return true;
		}
		if (right.Icmp(predicate, left))
		{
			Replace(call, call.RHS);
			return true;
		}
		if (call.IsSignedIntrinsic && ConstantRange.AreInsensitiveToSignednessOfICmpPredicate(left, right))
		{
			Replace(call, (scope FoldingBuilder(call)).CreateBinaryIntrinsic((call.IntrinsicID == .Smin) ? .Umin : .Umax, call.LHS, call.RHS));
			return true;
		}
		return false;
	}

	/// The operation of an intrinsic that never overflows.
	Value MakeOperation(CallBase call, FoldingBuilder builder)
	{
		let value = builder.Binary(call.IntrinsicBinaryOp, call.LHS, call.RHS, call.Name);
		if (let inst = value as Instruction)
		{
			if (call.IsSignedIntrinsic)
				inst.SetHasNoSignedWrap();
			else
				inst.SetHasNoUnsignedWrap();
		}
		return value;
	}

	bool ProcessCall(CallBase call)
	{
		let id = call.IntrinsicID;
		switch (id)
		{
		case .Abs: return ProcessAbs(call);
		case .Scmp, .Ucmp: return ProcessThreeWayCompare(call, id == .Scmp);
		case .Smin, .Smax, .Umin, .Umax: return ProcessMinMax(call);
		default:
		}
		if (InstCast.IsWithOverflowInst(call) && WillNotOverflow(call))
		{
			let builder = scope FoldingBuilder(call);
			let operation = MakeOperation(call, builder);
			let type = call.mType;
			let parts = call.Context.GetAggregate(type, scope Constant[](PoisonValue.Get(call.LHS.mType), Constant.NullValue(type.GetTypeAtIndex(1))));
			Replace(call, builder.InsertValue(parts, operation, scope uint32[](0)));
			if (let inst = operation as Instruction)
				ProcessBinary(inst);
			return true;
		}
		if (InstCast.IsSaturatingInst(call) && WillNotOverflow(call))
		{
			let builder = PlainBuilder(call);
			let operation = MakeOperation(call, builder);
			delete builder;
			Replace(call, operation);
			ProcessBinary((Instruction)operation);
			return true;
		}
		bool changed = false;
		if (call.mBundles != null)
		{
			for (let bundle in call.mBundles)
			{
				if (bundle.mTag != "deopt")
					continue;
				for (int i = bundle.mBegin; i < bundle.mBegin + bundle.mCount; i++)
				{
					let value = call.GetOperand(i);
					if (value.mType.IsVector || (value is Constant))
						continue;
					let constant = mValues.GetConstant(value, call);
					if (constant == null)
						continue;
					call.SetOperand(i, constant);
					changed = true;
				}
			}
		}
		let nonNull = scope List<int>();
		for (int i < call.mNumArgs)
		{
			let value = call.GetOperand(i);
			if (!value.mType.IsPointer || call.ParamHasAttr(i, .NonNull) || (value is Constant))
				continue;
			let isNull = mValues.GetPredicateAt(.IEQ, value, Constant.NullValue(value.mType), call, false) as ConstantInt;
			if ((isNull != null) && isNull.mValue.IsZero)
				nonNull.Add(i);
		}
		for (let i in nonNull)
			call.AddParamAttr(i, .NonNull);
		return changed || !nonNull.IsEmpty;
	}

	static Domain GetDomain(ConstantRange range)
	{
		if (range.IsAllNonNegative)
			return .NonNegative;
		return range.Icmp(.ISLE, ConstantRange(APInt(range.BitWidth, 0))) ? .NonPositive : .Unknown;
	}

	/// Divides in fewer bits.
	static bool Narrow(Instruction inst, int bits, bool isSigned)
	{
		let type = inst.mType;
		let width = Math.Max(MathExtras.PowerOf2Ceil(bits), 8);
		if (width >= type.ScalarSizeInBits)
			return false;
		let builder = scope FoldingBuilder(inst);
		let name = inst.Name;
		let narrowType = type.WithNewBitWidth(width);
		let left = builder.Cast(.Trunc, inst.GetOperand(0), narrowType, scope $"{name}.lhs.trunc");
		let right = builder.Cast(.Trunc, inst.GetOperand(1), narrowType, scope $"{name}.rhs.trunc");
		let result = builder.Binary(inst.mOpcode, left, right, name);
		let extended = builder.Cast(isSigned ? .SExt : .ZExt, result, type, scope $"{name}{isSigned ? ".sext" : ".zext"}");
		if ((let narrow = result as Instruction) && ((narrow.mOpcode == .SDiv) || (narrow.mOpcode == .UDiv)))
			narrow.SetIsExact(inst.IsExact);
		Replace(inst, extended);
		return true;
	}

	/// The quotient is 0 or 1.
	static bool ExpandUnsigned(Instruction inst, ConstantRange left, ConstantRange right)
	{
		let isRem = inst.mOpcode == .URem;
		let x = inst.GetOperand(0), y = inst.GetOperand(1);
		if (left.Icmp(.IULT, right))
		{
			Replace(inst, isRem ? x : (Value)Constant.NullValue(inst.mType));
			return true;
		}
		if (!left.Icmp(.IULT, right.UaddSat(right)) && !right.IsAllNegative)
			return false;
		let builder = scope FoldingBuilder(inst);
		let name = inst.Name;
		Value expanded;
		if (left.Icmp(.IUGE, right))
			expanded = isRem ? builder.Binary(.Sub, x, y, default, .NUW) : (Value)ConstantInt.Get(inst.mType, 1);
		else if (isRem)
		{
			var frozenX = x, frozenY = y;
			if (!ValueTracking.IsGuaranteedNotToBeUndef(x))
				frozenX = builder.Insert(Instruction.CreateFreeze(x), scope $"{x.Name}.frozen");
			if (!ValueTracking.IsGuaranteedNotToBeUndef(y))
				frozenY = builder.Insert(Instruction.CreateFreeze(y), scope $"{y.Name}.frozen");
			let adjusted = builder.Binary(.Sub, frozenX, frozenY, scope $"{name}.urem", .NUW);
			let compare = builder.Compare(.IULT, frozenX, frozenY, scope $"{name}.cmp");
			expanded = builder.Select(compare, frozenX, adjusted);
		}
		else
		{
			let compare = builder.Compare(.IUGE, x, y, scope $"{name}.cmp");
			expanded = builder.Cast(.ZExt, compare, inst.mType, scope $"{name}.udiv");
		}
		if (expanded is Instruction)
			Local.TakeName(expanded, inst);
		Replace(inst, expanded);
		return true;
	}

	bool ProcessUnsignedDivision(Instruction inst)
	{
		let left = GetRange(inst, 0), right = GetRange(inst, 1, true);
		return ExpandUnsigned(inst, left, right) || Narrow(inst, Math.Max(left.ActiveBits, right.ActiveBits), false);
	}

	bool ProcessSignedDivision(Instruction inst)
	{
		let left = GetRange(inst, 0), right = GetRange(inst, 1, true);
		let isRem = inst.mOpcode == .SRem;
		if (isRem)
		{
			if (left.Abs().Icmp(.IULT, right.Abs()))
			{
				Replace(inst, inst.GetOperand(0));
				return true;
			}
		}
		else
		{
			let quotient = left.SDiv(right).SingleElement;
			if (quotient.HasValue)
			{
				Replace(inst, ConstantInt.Get(inst.mType, quotient.Value));
				return true;
			}
		}
		let leftDomain = GetDomain(left), rightDomain = GetDomain(right);
		if ((leftDomain != .Unknown) && (rightDomain != .Unknown))
		{
			let builder = PlainBuilder(inst);
			defer delete builder;
			let zero = Constant.NullValue(inst.mType);
			Value x = inst.GetOperand(0), y = inst.GetOperand(1);
			if (leftDomain != .NonNegative)
				x = builder.Binary(.Sub, zero, x, scope $"{x.Name}.nonneg");
			if (rightDomain != .NonNegative)
				y = builder.Binary(.Sub, zero, y, scope $"{y.Name}.nonneg");
			let operation = (Instruction)builder.Binary(isRem ? .URem : .UDiv, x, y, inst.Name);
			if (!isRem)
				operation.SetIsExact(inst.IsExact);
			Value result = operation;
			if (isRem ? (leftDomain == .NonPositive) : (leftDomain != rightDomain))
				result = builder.Binary(.Sub, zero, result, scope $"{result.Name}.neg");
			Replace(inst, result);
			ProcessUnsignedDivision(operation);
			return true;
		}
		var bits = Math.Max(left.MinSignedBits, right.MinSignedBits);
		let width = inst.mType.ScalarSizeInBits;
		// The smallest number divided by -1 does not fit.
		if (right.Contains(APInt.AllOnes(width)) && left.Contains(APInt.SignedMin(bits).SExt(width)))
			bits++;
		return Narrow(inst, bits, true);
	}

	/// Replaces inst by one with another opcode and the same operands.
	static void ReplaceOpcode(Instruction inst, Opcode opcode, InstFlags flags)
	{
		let other = (inst.NumOperands == 2) ? new Instruction(opcode, inst.mType, inst.GetOperand(0), inst.GetOperand(1)) :
			new Instruction(opcode, inst.mType, inst.GetOperand(0));
		other.mFlags = flags;
		(scope FoldingBuilder(inst)).Insert(other);
		Local.TakeName(other, inst);
		Replace(inst, other);
	}

	bool ProcessAShr(Instruction inst)
	{
		let range = GetRange(inst, 0);
		let width = inst.mType.ScalarSizeInBits;
		if (ConstantRange(APInt.AllOnes(width), APInt(width, 1)).Contains(range))
		{
			Replace(inst, inst.GetOperand(0));
			return true;
		}
		if (!range.IsAllNonNegative)
			return false;
		ReplaceOpcode(inst, .LShr, inst.IsExact ? .Exact : .None);
		return true;
	}

	bool ProcessSignedCast(Instruction inst, Opcode opcode)
	{
		if (!GetRange(inst, 0).IsAllNonNegative)
			return false;
		ReplaceOpcode(inst, opcode, .NonNeg);
		return true;
	}

	bool ProcessUnsignedCast(Instruction inst)
	{
		if (inst.HasNonNeg || !GetRange(inst, 0).IsAllNonNegative)
			return false;
		inst.SetNonNeg();
		return true;
	}

	bool ProcessBinary(Instruction inst)
	{
		if (inst.HasNoSignedWrap && inst.HasNoUnsignedWrap)
			return false;
		let left = GetRange(inst, 0), right = GetRange(inst, 1);
		let unsigned = !inst.HasNoUnsignedWrap && ConstantRange.MakeGuaranteedNoWrapRegion(inst.mOpcode, right, .NUW).Contains(left);
		let signed = !inst.HasNoSignedWrap && ConstantRange.MakeGuaranteedNoWrapRegion(inst.mOpcode, right, .NSW).Contains(left);
		if (signed)
			inst.SetHasNoSignedWrap();
		if (unsigned)
			inst.SetHasNoUnsignedWrap();
		return signed || unsigned;
	}

	bool ProcessAnd(Instruction inst)
	{
		APInt mask = default;
		if (!PatternMatch.m_LowBitMask(ref mask).Match(inst.GetOperand(1)) || !GetRange(inst, 0).UnsignedMax.ULe(mask))
			return false;
		Replace(inst, inst.GetOperand(0));
		return true;
	}

	bool ProcessTrunc(Instruction inst)
	{
		if (inst.HasNoSignedWrap && inst.HasNoUnsignedWrap)
			return false;
		let range = GetRange(inst, 0);
		let width = inst.mType.ScalarSizeInBits;
		bool changed = false;
		if (!inst.HasNoUnsignedWrap && (range.ActiveBits <= width))
		{
			inst.SetHasNoUnsignedWrap();
			changed = true;
		}
		if (!inst.HasNoSignedWrap && (range.MinSignedBits <= width))
		{
			inst.SetHasNoSignedWrap();
			changed = true;
		}
		return changed;
	}

	bool ProcessInstruction(Instruction inst, SimplifyQuery query)
	{
		switch (inst.mOpcode)
		{
		case .Select: return ProcessSelect(inst);
		case .PHI: return ProcessPhi((PHINode)inst, query);
		case .ICmp, .FCmp: return ProcessCompare((CmpInst)inst);
		case .Call, .Invoke: return ProcessCall((CallBase)inst);
		case .SRem, .SDiv: return ProcessSignedDivision(inst);
		case .UDiv, .URem: return ProcessUnsignedDivision(inst);
		case .AShr: return ProcessAShr(inst);
		case .SExt: return ProcessSignedCast(inst, .ZExt);
		case .SIToFP: return ProcessSignedCast(inst, .UIToFP);
		case .ZExt, .UIToFP: return ProcessUnsignedCast(inst);
		case .Add, .Sub, .Mul, .Shl: return ProcessBinary(inst);
		case .And: return ProcessAnd(inst);
		case .Trunc: return ProcessTrunc(inst);
		default: return false;
		}
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mValues = analyses.Get<LazyValueInfo>(func);
		mTree = analyses.Get<DominatorTree>(func);
		let query = InstructionSimplify.GetBestSimplifyQuery(analyses, func);
		bool changed = false;
		let returnType = func.mValueType.ReturnType;
		ConstantRange? returned = null;
		if (func.HasExactDefinition && returnType.IsIntOrIntVector)
			returned = ConstantRange.GetEmpty(returnType.ScalarSizeInBits);
		// Depth first; the successors are looked at after the block has been changed.
		let visited = scope HashSet<BasicBlock>()..Add(func.mFirst);
		let blocks = scope List<BasicBlock>()..Add(func.mFirst);
		let nextIndices = scope List<int>()..Add(-1);
		while (!blocks.IsEmpty)
		{
			let block = blocks.Back;
			let index = ++nextIndices.Back;
			if (index == 0)
				changed |= ProcessBlock(block, query, ref returned);
			let end = block.Terminator;
			if (index >= end.NumSuccessors)
			{
				blocks.PopBack();
				nextIndices.PopBack();
				continue;
			}
			let successor = end.GetSuccessor(index);
			if (visited.Add(successor))
			{
				blocks.Add(successor);
				nextIndices.Add(-1);
			}
		}
		if (returned.HasValue && !returned.Value.IsFullSet)
		{
			var range = returned.Value;
			let old = func.mAttributes.mRet?.Get(.Range);
			if (old != null)
				range = range.IntersectWith(ConstantRange(old.mBounds[0], old.mBounds[1]));
			if (!range.IsEmptySet && !range.IsSingleElement)
			{
				func.AddRangeRetAttr(range);
				changed = true;
			}
		}
		analyses.Abandon<LazyValueInfo>(func);
		mValues = null;
		return changed ? PreservedAnalyses.None()..Preserve<DominatorTree>() : .All();
	}

	bool ProcessBlock(BasicBlock block, SimplifyQuery query, ref ConstantRange? returned)
	{
		bool changed = false;
		for (var inst = block.mFirst; inst != null;)
		{
			let next = inst.mNext;
			changed |= ProcessInstruction(inst, query);
			inst = next;
		}
		let end = block.Terminator;
		if (end.mOpcode == .Switch)
			changed |= ProcessSwitch(end);
		else if ((end.mOpcode == .Ret) && (end.NumOperands != 0))
		{
			let value = end.GetOperand(0);
			if (returned.HasValue && !returned.Value.IsFullSet)
				returned = returned.Value.UnionWith(mValues.GetConstantRange(value, end, false));
			if (value is Constant)
				return changed;
			let constant = GetConstantAt(value, end);
			if (constant != null)
			{
				end.ReplaceUsesOfWith(value, constant);
				changed = true;
			}
		}
		return changed;
	}
}
