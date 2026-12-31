// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/AggressiveInstCombine/TruncInstCombine.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.AggressiveInstCombine;

/// Computes expressions that end in a trunc in a narrower type.
class TruncInstCombine
{
	class Info
	{
		/// Number of LSBs that are needed to generate a valid expression.
		public int mValidBitWidth;
		/// Minimum number of LSBs needed to generate the ValidBitWidth.
		public int mMinBitWidth;
		/// The reduced value generated to replace the old instruction.
		public Value mNewValue;
	}

	AssumptionCache mAssumptions;
	TargetLibraryInfo mLibrary;
	DataLayout mLayout;
	DominatorTree mTree;
	List<Instruction> mWorklist = new .() ~ delete _;
	Instruction mTrunc;
	/// The expression in post order, from the leaves
	List<Instruction> mOrder = new .() ~ delete _;
	Dictionary<Instruction, Info> mInfos = new .() ~ DeleteDictionaryAndValues!(_);

	public this(AssumptionCache assumptions, TargetLibraryInfo library, DataLayout layout, DominatorTree tree)
	{
		mAssumptions = assumptions;
		mLibrary = library;
		mLayout = layout;
		mTree = tree;
	}

	KnownBits KnownBitsOf(Value value) => ValueTracking.ComputeKnownBits(value, mLayout, mAssumptions, mTrunc, mTree);

	void Clear()
	{
		mOrder.Clear();
		for (let info in mInfos.Values)
			delete info;
		mInfos.Clear();
	}

	static bool IsLeaf(Opcode opcode) => (opcode == .Trunc) || (opcode == .ZExt) || (opcode == .SExt);

	/// The operands that have to be reduced along with the instruction. Fails for instructions that cannot be reduced.
	static bool GetRelevantOperands(Instruction inst, List<Value> operands)
	{
		switch (inst.mOpcode)
		{
		case .Trunc, .ZExt, .SExt:
		case .Add, .Sub, .Mul, .And, .Or, .Xor, .Shl, .LShr, .AShr, .UDiv, .URem, .InsertElement:
			operands.Add(inst.GetOperand(0));
			operands.Add(inst.GetOperand(1));
		case .ExtractElement:
			operands.Add(inst.GetOperand(0));
		case .Select:
			operands.Add(inst.GetOperand(1));
			operands.Add(inst.GetOperand(2));
		case .PHI:
			let phi = (PHINode)inst;
			for (int i < phi.NumIncoming)
				operands.Add(phi.GetIncomingValue(i));
		default: return false;
		}
		return true;
	}

	bool BuildExpression()
	{
		Clear();
		let worklist = scope List<Value>();
		let stack = scope List<Instruction>();
		let operands = scope List<Value>();
		worklist.Add(mTrunc.GetOperand(0));
		while (!worklist.IsEmpty)
		{
			let current = worklist.Back;
			if (current is Constant)
			{
				worklist.PopBack();
				continue;
			}
			let inst = current as Instruction;
			if (inst == null)
				return false;
			if (!stack.IsEmpty && (stack.Back == inst))
			{
				// All operands are there.
				worklist.PopBack();
				stack.PopBack();
				if (!mInfos.ContainsKey(inst))
				{
					mInfos[inst] = new .();
					mOrder.Add(inst);
				}
				continue;
			}
			if (mInfos.ContainsKey(inst))
			{
				worklist.PopBack();
				continue;
			}
			stack.Add(inst);
			operands.Clear();
			if (!GetRelevantOperands(inst, operands))
				return false;
			for (let operand in operands)
			{
				// Phi nodes may be a part of what they are computed from.
				if ((inst.mOpcode != .PHI) || !(operand is Instruction) || !stack.Contains((Instruction)operand))
					worklist.Add(operand);
			}
		}
		return true;
	}

	int GetMinBitWidth()
	{
		let source = mTrunc.GetOperand(0);
		let type = mTrunc.mType;
		let truncWidth = type.ScalarSizeInBits, oldWidth = source.mType.ScalarSizeInBits;
		if (source is Constant)
			return truncWidth;
		let worklist = scope List<Value>();
		let stack = scope List<Instruction>();
		let operands = scope List<Value>();
		worklist.Add(source);
		mInfos[(Instruction)source].mValidBitWidth = truncWidth;
		while (!worklist.IsEmpty)
		{
			let current = worklist.Back;
			if (current is Constant)
			{
				worklist.PopBack();
				continue;
			}
			// Must be an instruction, otherwise there would be no expression.
			let inst = (Instruction)current;
			let info = mInfos[inst];
			operands.Clear();
			GetRelevantOperands(inst, operands);
			if (!stack.IsEmpty && (stack.Back == inst))
			{
				worklist.PopBack();
				stack.PopBack();
				for (let operand in operands)
				{
					if (let used = operand as Instruction)
						info.mMinBitWidth = Math.Max(info.mMinBitWidth, mInfos[used].mMinBitWidth);
				}
				continue;
			}
			stack.Add(inst);
			let valid = info.mValidBitWidth;
			info.mMinBitWidth = Math.Max(info.mMinBitWidth, valid);
			for (let operand in operands)
			{
				if (let used = operand as Instruction)
				{
					// Anything visited with at least as many bits is done.
					let usedInfo = mInfos[used];
					if (usedInfo.mValidBitWidth >= valid)
						continue;
					usedInfo.mValidBitWidth = valid;
					worklist.Add(used);
				}
			}
		}
		var result = mInfos[(Instruction)source].mMinBitWidth;
		if (result > truncWidth)
		{
			// The trunc stays, so vectors gain nothing.
			if (type.IsVector)
				return oldWidth;
			return mLayout.GetSmallestLegalIntType(mTrunc.Context, result)?.ScalarSizeInBits ?? oldWidth;
		}
		// Do not go from a legal type to an illegal one. i1 is fine.
		let fromLegal = (result == 1) || mLayout.IsLegalInteger(oldWidth);
		let toLegal = (result == 1) || mLayout.IsLegalInteger(result);
		if (!type.IsVector && fromLegal && !toLegal)
			return oldWidth;
		return result;
	}

	/// Null if there is nothing to gain.
	IRType GetBestTruncatedType()
	{
		if (!BuildExpression())
			return null;
		// Values with other users cannot be reduced, except for extensions that come from the type wanted.
		int desiredWidth = 0;
		for (let inst in mOrder)
		{
			if (inst.HasOneUse)
				continue;
			let isExtension = (inst.mOpcode == .ZExt) || (inst.mOpcode == .SExt);
			for (let user in inst.Users)
			{
				let other = user as Instruction;
				if ((other == null) || (other == mTrunc) || mInfos.ContainsKey(other))
					continue;
				if (!isExtension)
					return null;
				let width = inst.GetOperand(0).mType.ScalarSizeInBits;
				if ((desiredWidth != 0) && (desiredWidth != width))
					return null;
				desiredWidth = width;
			}
		}
		let oldWidth = mTrunc.GetOperand(0).mType.ScalarSizeInBits;
		for (let inst in mOrder)
		{
			switch (inst.mOpcode)
			{
			case .Shl, .LShr, .AShr:
				// The amount must be less than the new width.
				let amount = KnownBitsOf(inst.GetOperand(1));
				int minWidth = (.)amount.MaxValue.UAddSat(APInt(oldWidth, 1)).LimitedValue((.)oldWidth);
				if (minWidth == oldWidth)
					return null;
				if (inst.mOpcode == .LShr)
					minWidth = Math.Max(minWidth, KnownBitsOf(inst.GetOperand(0)).MaxValue.ActiveBits);
				if (inst.mOpcode == .AShr)
				{
					let signBits = ValueTracking.ComputeNumSignBits(inst.GetOperand(0), mLayout, mAssumptions, mTrunc, mTree);
					minWidth = Math.Max(minWidth, oldWidth - signBits + 1);
				}
				if (minWidth >= oldWidth)
					return null;
				mInfos[inst].mMinBitWidth = minWidth;
			case .UDiv, .URem:
				int minWidth = 0;
				for (int i < 2)
				{
					minWidth = Math.Max(minWidth, KnownBitsOf(inst.GetOperand(i)).MaxValue.ActiveBits);
					if (minWidth >= oldWidth)
						return null;
				}
				mInfos[inst].mMinBitWidth = minWidth;
			default:
			}
		}
		let width = GetMinBitWidth();
		if ((width >= oldWidth) || ((desiredWidth != 0) && (desiredWidth != width)))
			return null;
		return mTrunc.Context.GetInt(width);
	}

	static IRType GetReducedType(Value value, IRType type) => value.mType.WithScalarType(type);

	Value GetReducedOperand(Value value, IRType scalarType)
	{
		if (let constant = value as Constant)
		{
			let builder = scope FoldingBuilder(mTrunc);
			return ConstantFolding.ConstantFoldConstant((Constant)builder.CreateTrunc(constant, GetReducedType(value, scalarType)), mLayout, mLibrary);
		}
		return mInfos[(Instruction)value].mNewValue;
	}

	void Reduce(IRType scalarType)
	{
		let phis = scope List<(PHINode mOld, PHINode mNew)>();
		for (let inst in mOrder)
		{
			let info = mInfos[inst];
			let builder = scope FoldingBuilder(inst);
			Value result = null;
			let opcode = inst.mOpcode;
			switch (opcode)
			{
			case .Trunc, .ZExt, .SExt:
				let type = GetReducedType(inst, scalarType);
				if (inst.GetOperand(0).mType == type)
				{
					info.mNewValue = inst.GetOperand(0);
					continue;
				}
				result = builder.CreateIntCast(inst.GetOperand(0), type, opcode == .SExt);
				// New truncs are to be looked at, and old ones will be gone.
				let index = mWorklist.IndexOf(inst);
				let cast = result as Instruction;
				let isTrunc = (cast != null) && (cast.mOpcode == .Trunc);
				if (index >= 0)
				{
					if (isTrunc)
						mWorklist[index] = cast;
					else
						mWorklist.RemoveAt(index);
				}
				else if (isTrunc)
					mWorklist.Add(cast);
			case .Add, .Sub, .Mul, .And, .Or, .Xor, .Shl, .LShr, .AShr, .UDiv, .URem:
				let a = GetReducedOperand(inst.GetOperand(0), scalarType);
				let b = GetReducedOperand(inst.GetOperand(1), scalarType);
				result = builder.CreateBinOp(opcode, a, b);
				if ((opcode == .LShr) || (opcode == .AShr) || (opcode == .UDiv))
				{
					if (let reduced = result as Instruction)
						reduced.SetIsExact(inst.IsExact);
				}
			case .ExtractElement:
				result = builder.CreateExtractElement(GetReducedOperand(inst.GetOperand(0), scalarType), inst.GetOperand(1));
			case .InsertElement:
				let vector = GetReducedOperand(inst.GetOperand(0), scalarType);
				result = builder.CreateInsertElement(vector, GetReducedOperand(inst.GetOperand(1), scalarType), inst.GetOperand(2));
			case .Select:
				let ifTrue = GetReducedOperand(inst.GetOperand(1), scalarType);
				result = builder.CreateSelect(inst.GetOperand(0), ifTrue, GetReducedOperand(inst.GetOperand(2), scalarType), "", inst);
			case .PHI:
				let phi = builder.CreatePHI(GetReducedType(inst, scalarType), inst.NumOperands);
				phis.Add(((PHINode)inst, phi));
				result = phi;
			default: Runtime.FatalError("Unhandled instruction");
			}
			info.mNewValue = result;
			if (let reduced = result as Instruction)
				reduced.TakeName(inst);
		}
		for (let pair in phis)
		{
			for (int i < pair.mOld.NumIncoming)
				pair.mNew.AddIncoming(GetReducedOperand(pair.mOld.GetIncomingValue(i), scalarType), pair.mOld.GetIncomingBlock(i));
		}
		Value result = GetReducedOperand(mTrunc.GetOperand(0), scalarType);
		if (result.mType != mTrunc.mType)
		{
			result = scope FoldingBuilder(mTrunc).CreateIntCast(result, mTrunc.mType, false);
			if (let reduced = result as Instruction)
				reduced.TakeName(mTrunc);
		}
		mTrunc.ReplaceAllUsesWith(result);
		mTrunc.EraseFromParent();
		// Phi nodes that use each other
		for (let pair in phis)
		{
			pair.mOld.ReplaceAllUsesWith(pair.mOld.Context.GetPoison(pair.mOld.mType));
			mOrder.Remove(pair.mOld);
			pair.mOld.EraseFromParent();
		}
		// Extensions may have other users.
		for (int i = mOrder.Count - 1; i >= 0; i--)
		{
			if (!mOrder[i].HasUses)
				mOrder[i].EraseFromParent();
		}
		Clear();
	}

	public bool Run(IRFunction func)
	{
		bool changed = false;
		for (let block in func.Blocks)
		{
			if (!mTree.IsReachable(block))
				continue;
			for (let inst in block.Instructions)
			{
				if (inst.mOpcode == .Trunc)
					mWorklist.Add(inst);
			}
		}
		while (!mWorklist.IsEmpty)
		{
			mTrunc = mWorklist.PopBack();
			if (let type = GetBestTruncatedType())
			{
				Reduce(type);
				changed = true;
			}
		}
		return changed;
	}
}
