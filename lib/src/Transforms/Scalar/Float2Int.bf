// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/Float2Int.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms.Scalar;

/// float2int: computes with integers where floating point values come from integers and become integers again.
class Float2IntPass : FunctionPass
{
	int mMaxWidth;
	SetVector<Instruction> mRoots = new .() ~ delete _;
	/// In the order in which they were first seen.
	SetVector<Instruction> mSeen = new .() ~ delete _;
	Dictionary<Instruction, ConstantRange> mRanges = new .() ~ delete _;
	/// Sets of instructions that use each other. The first member of each stands for it.
	Dictionary<Instruction, int> mSetIndices = new .() ~ delete _;
	List<List<Instruction>> mSets = new .() ~ DeleteContainerAndItems!(_);
	List<Instruction> mConvertedOrder = new .() ~ delete _;
	Dictionary<Instruction, Value> mConverted = new .() ~ delete _;

	static CmpPredicate? GetIntPredicate(CmpPredicate predicate)
	{
		switch (predicate)
		{
		case .OEQ, .UEQ: return .IEQ;
		case .OGT, .UGT: return .ISGT;
		case .OGE, .UGE: return .ISGE;
		case .OLT, .ULT: return .ISLT;
		case .OLE, .ULE: return .ISLE;
		case .ONE, .UNE: return .INE;
		default: return null;
		}
	}

	ConstantRange BadRange => .GetFull(mMaxWidth + 1);
	ConstantRange UnknownRange => .GetEmpty(mMaxWidth + 1);

	void See(Instruction inst, ConstantRange range)
	{
		mSeen.Add(inst);
		mRanges[inst] = range;
	}

	int GetSet(Instruction inst)
	{
		if (mSetIndices.TryGetValue(inst, let index))
			return index;
		mSetIndices[inst] = mSets.Count;
		mSets.Add(new List<Instruction>()..Add(inst));
		return mSets.Count - 1;
	}

	void Unite(Instruction a, Instruction b)
	{
		let setA = GetSet(a), setB = GetSet(b);
		if (setA == setB)
			return;
		for (let inst in mSets[setB])
		{
			mSetIndices[inst] = setA;
			mSets[setA].Add(inst);
		}
		mSets[setB].Clear();
	}

	void FindRoots(IRFunction func, DominatorTree tree)
	{
		for (let block in func.Blocks)
		{
			if (!tree.IsReachable(block))
				continue;
			for (let inst in block.Instructions)
			{
				if (inst.mType.IsVector)
					continue;
				if ((inst.mOpcode == .FPToUI) || (inst.mOpcode == .FPToSI) ||
					((inst.mOpcode == .FCmp) && GetIntPredicate(((CmpInst)inst).mPredicate).HasValue))
					mRoots.Add(inst);
			}
		}
	}

	/// Finds what the roots are computed from, and gives those that cannot be integers up.
	void WalkBackwards()
	{
		let work = scope List<Instruction>();
		work.AddRange(mRoots.mItems);
		while (!work.IsEmpty)
		{
			let inst = work.PopBack();
			if (mRanges.ContainsKey(inst))
				continue;
			switch (inst.mOpcode)
			{
			case .UIToFP, .SIToFP:
				let width = inst.GetOperand(0).mType.PrimitiveSizeInBits;
				let range = ConstantRange.GetFull(width).CastOp(inst.mOpcode, mMaxWidth + 1);
				See(inst, (range.BitWidth > mMaxWidth + 1) ? BadRange : range);
				continue;
			case .FNeg, .FAdd, .FSub, .FMul, .FPToUI, .FPToSI, .FCmp: See(inst, UnknownRange);
			default: See(inst, BadRange);
			}
			for (int i < inst.NumOperands)
			{
				let operand = inst.GetOperand(i);
				if (let source = operand as Instruction)
				{
					Unite(inst, source);
					if (!mRanges[inst].IsFullSet)
						work.Add(source);
				}
				else if (!(operand is ConstantFP))
					See(inst, BadRange);
			}
		}
	}

	/// Returns null while a range that it depends on is unknown.
	ConstantRange? Compute(Instruction inst)
	{
		let ranges = scope List<ConstantRange>();
		for (int i < inst.NumOperands)
		{
			let operand = inst.GetOperand(i);
			if (let source = operand as Instruction)
			{
				let range = mRanges[source];
				if (range.IsEmptySet)
					return (ConstantRange?)null;
				ranges.Add(range);
				continue;
			}
			let value = ((ConstantFP)operand).mValue;
			if (!value.IsFinite || (value.IsNegZero && inst.IsFPMathOperation && !inst.HasNoSignedZeros))
				return BadRange;
			if (value.RoundToIntegral(.NearestTiesToEven) != value)
				return BadRange;
			if (value.ToInt(mMaxWidth + 1, true) case .Ok(let number))
				ranges.Add(ConstantRange(number));
			else
				return BadRange;
		}
		switch (inst.mOpcode)
		{
		case .FNeg: return ConstantRange(APInt(ranges[0].BitWidth, 0)).Sub(ranges[0]);
		case .FAdd, .FSub, .FMul: return ranges[0].BinaryOp(inst.mOpcode, ranges[1]);
		case .FPToUI, .FPToSI: return ranges[0].CastOp(inst.mOpcode, mMaxWidth + 1);
		default: return ranges[0].UnionWith(ranges[1]);
		}
	}

	void WalkForwards()
	{
		// The end is taken first; what has to wait goes to the front.
		let work = scope List<Instruction>();
		for (let inst in mSeen.mItems)
		{
			if (mRanges[inst].IsEmptySet)
				work.Add(inst);
		}
		while (!work.IsEmpty)
		{
			let inst = work.PopBack();
			let range = Compute(inst);
			if (range.HasValue)
				See(inst, range.Value);
			else
				work.Insert(0, inst);
		}
	}

	bool ConvertSets(DataLayout layout, Context context)
	{
		bool changed = false;
		for (let set in mSets)
		{
			if (set.IsEmpty)
				continue;
			var range = ConstantRange(mMaxWidth + 1, false);
			IRType floatType = null;
			bool failed = false;
			for (let inst in set)
			{
				if (!mRanges.TryGetValue(inst, let own))
					continue;
				range = range.UnionWith(own);
				if (mRoots.Contains(inst))
					continue;
				if (floatType == null)
					floatType = inst.mType;
				for (let use in inst.Uses)
				{
					let user = use.mUser as Instruction;
					failed |= (user == null) || !mRanges.ContainsKey(user);
				}
				if (failed)
					break;
			}
			if (failed || range.IsFullSet || range.IsSignWrappedSet)
				continue;
			// With a bit for the sign.
			let width = range.MinSignedBits + 1;
			if (width > floatType.FloatKind.Precision - 1)
				continue;
			var type = layout.GetSmallestLegalIntType(context, width);
			if (type == null)
			{
				if (width > 64)
					continue;
				type = context.GetInt((width <= 32) ? 32 : 64);
			}
			for (let inst in set)
				Convert(inst, type);
			changed = true;
		}
		return changed;
	}

	Value Convert(Instruction inst, IRType type)
	{
		if (mConverted.TryGetValue(inst, let known))
			return known;
		let operands = scope List<Value>();
		for (int i < inst.NumOperands)
		{
			let operand = inst.GetOperand(i);
			if ((inst.mOpcode == .UIToFP) || (inst.mOpcode == .SIToFP))
				operands.Add(operand);
			else if (let source = operand as Instruction)
				operands.Add(Convert(source, type));
			else
				operands.Add(ConstantInt.Get(type, ((ConstantFP)operand).mValue.ToInt(type.PrimitiveSizeInBits, true).Get()));
		}
		let builder = scope FoldingBuilder(inst);
		Value result;
		switch (inst.mOpcode)
		{
		case .FPToUI: result = builder.CreateZExtOrTrunc(operands[0], inst.mType);
		case .FPToSI: result = builder.CreateSExtOrTrunc(operands[0], inst.mType);
		case .FCmp: result = builder.Compare(GetIntPredicate(((CmpInst)inst).mPredicate).Value, operands[0], operands[1], inst.Name);
		case .UIToFP: result = builder.CreateZExtOrTrunc(operands[0], type);
		case .SIToFP: result = builder.CreateSExtOrTrunc(operands[0], type);
		case .FNeg: result = builder.CreateNeg(operands[0], inst.Name);
		default:
			result = builder.Binary((inst.mOpcode == .FAdd) ? .Add : (inst.mOpcode == .FSub) ? .Sub : .Mul, operands[0], operands[1], inst.Name);
		}
		if (mRoots.Contains(inst))
			inst.ReplaceAllUsesWith(result);
		mConverted[inst] = result;
		mConvertedOrder.Add(inst);
		return result;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mMaxWidth = analyses.GetOption("float2int-max-integer-bw", 64);
		mRoots.Clear();
		mSeen.Clear();
		mRanges.Clear();
		mSetIndices.Clear();
		ClearAndDeleteItems!(mSets);
		mConverted.Clear();
		mConvertedOrder.Clear();
		FindRoots(func, analyses.Get<DominatorTree>(func));
		WalkBackwards();
		WalkForwards();
		if (!ConvertSets(func.DataLayout, func.mModule.mContext))
			return .All();
		for (int i = mConvertedOrder.Count - 1; i >= 0; i--)
			mConvertedOrder[i].EraseFromParent();
		return .CFG();
	}
}
