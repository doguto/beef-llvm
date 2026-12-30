// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SimplifyCFG.cpp (replacing a switch by a lookup or a calculation)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

/// The values of a phi node for a range of cases, in a form that is fast to look up.
class SwitchReplacement
{
	public enum Kind
	{
		/// All are the same.
		SingleValue,
		/// index * factor + offset
		LinearMap,
		/// Packed into an integer to shift.
		BitMap,
		/// An array in memory.
		LookupTable
	}

	public Kind mKind;
	/// For the cases that the switch does not have. May be null.
	public Constant mDefault;
	Constant mSingleValue;
	APInt mBits;
	IRType mType;
	APInt mFactor;
	ConstantInt mOffset;
	bool mMayWrap;
	Constant mInitializer;

	/// The table starts at the value of first.
	public this(uint64 size, ConstantInt first, List<(ConstantInt key, Constant value)> values, Constant defaultValue, DataLayout layout)
	{
		mDefault = defaultValue;
		mSingleValue = values[0].value;
		mType = values[0].value.mType;
		let context = first.Context;
		let table = scope List<Constant>()..Resize((int)size);
		for (let item in values)
		{
			table[(int)(item.key.mValue - first.mValue).LimitedValue()] = item.value;
			if ((mSingleValue != null) && !(item.value is PoisonValue) && (item.value != mSingleValue))
				mSingleValue = (mSingleValue is PoisonValue) ? item.value : null;
		}
		if ((uint64)values.Count < size)
		{
			for (var entry in ref table)
			{
				if (entry == null)
					entry = defaultValue;
			}
			if ((defaultValue != mSingleValue) && !(defaultValue is PoisonValue))
				mSingleValue = null;
		}
		if (mSingleValue != null)
			mKind = .SingleValue;
		else if (mType.IsInteger && FindLinearMap(table, values[0].value as ConstantInt))
			mKind = .LinearMap;
		else if (FitsInRegister(layout, size, mType))
		{
			let width = mType.BitWidth;
			mBits = APInt.Zero((int)size * width);
			for (int i = table.Count - 1; i >= 0; i--)
			{
				mBits = mBits.Shl(width);
				if (!(table[i] is UndefValue))
					mBits = mBits | ((ConstantInt)table[i]).mValue.ZExt(mBits.Width);
			}
			mKind = .BitMap;
		}
		else
		{
			mInitializer = context.GetAggregate(context.GetArray(mType, size), table);
			mKind = .LookupTable;
		}
	}

	bool FindLinearMap(List<Constant> table, ConstantInt forPoison)
	{
		APInt previous = default, distance = default;
		bool isMonotonic = true;
		for (int i < table.Count)
		{
			let entry = (table[i] as ConstantInt) ?? ((table[i] is PoisonValue) ? forPoison : null);
			if (entry == null)
				return false;
			let value = entry.mValue;
			if (i > 0)
			{
				let step = value - previous;
				if (i == 1)
					distance = step;
				else if (step != distance)
					return false;
				isMonotonic &= step.IsStrictlyPositive ? value.SGt(previous) : value.SLe(previous);
			}
			previous = value;
		}
		// The first entry may be poison.
		mOffset = table[0] as ConstantInt;
		if (mOffset == null)
			mOffset = forPoison;
		mFactor = distance;
		mMayWrap = true;
		let last = (uint64)(table.Count - 1);
		if ((distance.Width >= 64) || ((last >> distance.Width) == 0))
			distance.SMulOv(APInt(distance.Width, last), out mMayWrap);
		mMayWrap |= !isMonotonic;
		return true;
	}

	public static bool FitsInRegister(DataLayout layout, uint64 size, IRType type) =>
		type.IsInteger && (size < uint32.MaxValue / (uint64)type.BitWidth) && FitsInLegalInteger(layout, size * (uint64)type.BitWidth);

	public static bool FitsInLegalInteger(DataLayout layout, uint64 width)
	{
		for (let legal in layout.mLegalIntWidths)
		{
			if (width <= (uint64)legal)
				return true;
		}
		return false;
	}

	/// The value for an index that is known to be in the table.
	public Value Build(FoldingBuilder builder, Value index, DataLayout layout, IRFunction func)
	{
		let context = builder.mContext;
		Value Resize(Value value, IRType type, StringView name) =>
			builder.Cast((value.mType.BitWidth < type.BitWidth) ? .ZExt : .Trunc, value, type, name);
		switch (mKind)
		{
		case .SingleValue:
			return mSingleValue;
		case .LinearMap:
			let flags = mMayWrap ? InstFlags.None : InstFlags.NSW;
			var result = (index.mType == mType) ? index : Resize(index, mType, "switch.idx.cast");
			if (!mFactor.IsOne)
				result = builder.Binary(.Mul, result, context.GetInt(mType, mFactor), "switch.idx.mult", flags);
			if (!mOffset.IsNullValue)
				result = builder.Binary(.Add, result, mOffset, "switch.offset", flags);
			return result;
		case .BitMap:
			let mapType = context.GetInt(mBits.Width);
			var amount = (index.mType == mapType) ? index : Resize(index, mapType, "switch.cast");
			amount = builder.Binary(.Mul, amount, context.GetInt(mapType, (uint64)mType.BitWidth), "switch.shiftamt", .NUW | .NSW);
			let shifted = builder.Binary(.LShr, context.GetInt(mapType, mBits), amount, "switch.downshift");
			return (mapType == mType) ? shifted : builder.Cast(.Trunc, shifted, mType, "switch.masked");
		case .LookupTable:
			let table = func.mModule.AddGlobal(scope $"switch.table.{func.Name}", mInitializer.mType, true, .Private, mInitializer);
			table.mUnnamedAddr = .Global;
			table.mAlign = layout.PreferredAlign(mType);
			let indexType = layout.GetIndexType(table.mType);
			var position = index;
			if (index.mType != indexType)
			{
				let oldWidth = index.mType.BitWidth;
				position = Resize(index, indexType, "");
				let cast = position as Instruction;
				if ((cast?.mOpcode == .ZExt) && ((oldWidth > 64) || (((mInitializer.mType.NumElements - 1) >> (oldWidth - 1)) == 0)))
					cast.mFlags |= .NonNeg;
			}
			let address = builder.GEP(mInitializer.mType, table, Value[2](context.GetInt(indexType, 0), position), "switch.gep", .InBounds);
			return builder.Load(mType, address, layout.ABIAlign(mType), "switch.load");
		}
	}
}

extension SimplifyCFG
{
	// What a switch makes of its value

	static bool HasUnreachableDefault(Instruction inst) => FirstReal(inst.SwitchDefault).mOpcode == .Unreachable;

	/// Whether the address of the constant is known when the program gets loaded.
	static bool IsAddressFixed(Constant constant)
	{
		let worklist = scope List<Constant>()..Add(constant);
		let visited = scope HashSet<Constant>()..Add(constant);
		while (!worklist.IsEmpty)
		{
			let current = worklist.PopBack();
			if (let global = current as GlobalValue)
			{
				if ((global.mThreadLocal != .None) || (global.mDLLStorage == .Import))
					return false;
			}
			let user = current as User;
			for (int i < (user?.NumOperands ?? 0))
			{
				if (let operand = user.GetOperand(i) as Constant)
				{
					if (visited.Add(operand))
						worklist.Add(operand);
				}
			}
		}
		return true;
	}

	bool IsValidTableConstant(Constant constant)
	{
		if (!IsAddressFixed(constant))
			return false;
		if (!((constant is ConstantFP) || (constant is ConstantInt) || (constant is ConstantPointerNull) || (constant is GlobalValue) ||
			(constant is UndefValue) || (constant is ConstantExpr)))
			return false;
		if (constant is ConstantExpr)
		{
			let stripped = constant.StripInBoundsConstantOffsets() as Constant;
			if ((stripped == null) || (stripped == constant) || !IsValidTableConstant(stripped))
				return false;
		}
		return mTarget.ShouldBuildLookupTablesForConstant(constant);
	}

	static Constant FindConstant(Value value, Dictionary<Value, Constant> known)
	{
		if (let constant = value as Constant)
			return constant;
		return known.TryGetValue(value, let constant) ? constant : null;
	}

	Constant FoldWithKnown(Instruction inst, Dictionary<Value, Constant> known)
	{
		if (inst.mOpcode == .Select)
		{
			let condition = FindConstant(inst.GetOperand(0), known);
			if (condition == null)
				return null;
			if (condition.IsAllOnesValue)
				return FindConstant(inst.GetOperand(1), known);
			return condition.IsNullValue ? FindConstant(inst.GetOperand(2), known) : null;
		}
		let operands = scope List<Constant>();
		for (int i < inst.NumOperands)
		{
			let operand = FindConstant(inst.GetOperand(i), known);
			if (operand == null)
				return null;
			operands.Add(operand);
		}
		return ConstantFolding.ConstantFoldInstOperands(inst, operands, mLayout);
	}

	/// Finds the constants that phi nodes get when the switch goes to dest, for a value unless that is null. All cases have
	/// to meet in one block, which gets set for the first of them.
	bool GetCaseResults(Instruction inst, ConstantInt value, BasicBlock dest, ref BasicBlock common, List<(PHINode phi, Constant value)> results)
	{
		var pred = inst.mParent, end = dest;
		let known = scope Dictionary<Value, Constant>();
		if (value != null)
			known[inst.GetOperand(0)] = value;
		for (let current in dest.Instructions)
		{
			if (current.IsTerminator)
			{
				if ((current.NumSuccessors != 1) || ((current.mOpcode != .Br) && (current.mOpcode != .Switch) && (current.mOpcode != .IndirectBr)))
					return false;
				pred = dest;
				end = current.GetSuccessor(0);
				break;
			}
			let constant = FoldWithKnown(current, known);
			if (constant == null)
				break;
			// Values that are used further on would get lost.
			for (let use in current.Uses)
			{
				let user = (Instruction)use.mUser;
				let phi = user as PHINode;
				if ((user.mParent != dest) && ((phi == null) || (phi.GetIncomingBlock(use) != dest)))
					return false;
			}
			known[current] = constant;
		}
		if (common == null)
			common = end;
		if (end != common)
			return false;
		for (let phi in common.Phis)
		{
			let index = phi.GetBlockIndex(pred);
			if (index < 0)
				continue;
			let constant = FindConstant(phi.GetIncomingValue(index), known);
			if ((constant == null) || !IsValidTableConstant(constant))
				return false;
			results.Add((phi, constant));
		}
		return !results.IsEmpty;
	}

	// Lookup tables

	/// At least 40 percent of the range are cases.
	static bool IsDense(uint64 numCases, uint64 range) => (range < uint64.MaxValue / 100) && (numCases * 100 >= range * 40);

	bool IsTypeLegalForTable(IRType type)
	{
		if (mTarget.IsTypeLegal(type))
			return true;
		if (!type.IsInteger)
			return false;
		let width = type.BitWidth;
		return (width >= 8) && ((width & (width - 1)) == 0) && SwitchReplacement.FitsInLegalInteger(mLayout, (uint64)width);
	}

	bool ShouldBuildTable(Instruction inst, uint64 size, List<IRType> types)
	{
		if ((uint64)inst.NumCases > size)
			return false;
		bool allFit = true, allLegal = true;
		for (let type in types)
		{
			allLegal &= IsTypeLegalForTable(type);
			allFit &= SwitchReplacement.FitsInRegister(mLayout, size, type);
		}
		return allFit || (allLegal && IsDense((uint64)inst.NumCases, size));
	}

	/// A comparison of the result with a constant may be the same as the check that the value is in the table.
	void ReuseTableCompare(Instruction user, BasicBlock phiBlock, Instruction rangeCheck, Constant defaultValue, List<(ConstantInt key, Constant value)> values)
	{
		let compare = user as CmpInst;
		if ((compare == null) || (compare.mOpcode != .ICmp) || (compare.mParent != phiBlock))
			return;
		let operand = compare.GetOperand(1) as Constant;
		if (operand == null)
			return;
		let inRange = rangeCheck.GetOperand(0);
		let context = user.Context;
		let isTrue = context.GetBool(true), isFalse = context.GetBool(false);
		let otherwise = ConstantFolding.ConstantFoldCompareInstOperands(compare.mPredicate, defaultValue, operand, mLayout);
		if ((otherwise != isTrue) && (otherwise != isFalse))
			return;
		for (let item in values)
		{
			let result = ConstantFolding.ConstantFoldCompareInstOperands(compare.mPredicate, item.value, operand, mLayout);
			if (result != ((otherwise == isTrue) ? isFalse : isTrue))
				return;
		}
		// The range check has to come first on all ways.
		let checkBlock = rangeCheck.mParent;
		for (let pred in phiBlock.GetPredecessors(.. scope .()))
		{
			if ((pred != checkBlock) && (pred.UniquePredecessor != checkBlock))
				return;
		}
		if (otherwise == isFalse)
		{
			compare.ReplaceAllUsesWith(inRange);
			return;
		}
		let inverted = new Instruction(.Xor, inRange.mType, inRange, isTrue);
		inverted.InsertBefore(rangeCheck);
		checkBlock.mFunc.mSymbols.SetName(inverted, "inverted.cmp");
		compare.ReplaceAllUsesWith(inverted);
	}

	/// Replaces a switch that only chooses constants by a table or a calculation.
	bool SwitchToLookupTable(Instruction inst)
	{
		if (inst.NumCases < 3)
			return false;
		let block = inst.mParent;
		let func = block.mFunc;
		let context = inst.Context;
		var min = inst.GetCaseValue(0), max = min;
		BasicBlock common = null;
		let phis = scope List<PHINode>();
		let types = scope List<IRType>();
		let results = scope Dictionary<PHINode, List<(ConstantInt key, Constant value)>>();
		defer { for (let list in results.Values) delete list; }
		for (int i < inst.NumCases)
		{
			let value = inst.GetCaseValue(i);
			if (value.mValue.SLt(min.mValue))
				min = value;
			if (value.mValue.SGt(max.mValue))
				max = value;
			let caseResults = scope List<(PHINode phi, Constant value)>();
			if (!GetCaseResults(inst, value, inst.GetCaseBlock(i), ref common, caseResults))
				return false;
			for (let result in caseResults)
			{
				if (results.TryAdd(result.phi, ?, let list))
				{
					*list = new .();
					phis.Add(result.phi);
					types.Add(result.phi.mType);
				}
				(*list).Add((value, result.value));
			}
		}
		let defaultList = scope List<(PHINode phi, Constant value)>();
		let hasDefaultResults = GetCaseResults(inst, null, inst.SwitchDefault, ref common, defaultList);
		let defaults = scope Dictionary<PHINode, Constant>();
		for (let result in defaultList)
			defaults[result.phi] = result.value;

		bool AllFit(uint64 size)
		{
			for (let type in types)
			{
				if (!SwitchReplacement.FitsInRegister(mLayout, size, type))
					return false;
			}
			return true;
		}
		// Without subtracting the smallest value, the table may get larger.
		let maxValue = max.mValue.LimitedValue();
		let startsAtZero = min.IsNullValue ||
			(!min.mValue.IsNegative && (maxValue != uint64.MaxValue) && hasDefaultResults && AllFit(maxValue + 1));
		let offset = startsAtZero ? (ConstantInt)context.GetInt(min.mType, 0) : min;
		var size = startsAtZero ? maxValue &+ 1 : (max.mValue - min.mValue).LimitedValue() &+ 1;
		let numResults = (uint64)results[phis[0]].Count;
		var canReachDefault = !HasUnreachableDefault(inst);
		// Without constant results for them, the holes must not be looked up.
		let hasHoles = numResults < size;
		let arePoison = hasHoles && !hasDefaultResults;
		let needsMask = arePoison && canReachDefault;
		if (needsMask && ((inst.NumCases < 4) || !SwitchReplacement.FitsInLegalInteger(mLayout, size)))
			return false;
		if (!ShouldBuildTable(inst, size, types))
			return false;
		Value index = inst.GetOperand(0);
		if (startsAtZero && hasDefaultResults)
		{
			// Maybe the table can cover all values that there are.
			let range = ValueTracking.ComputeConstantRange(index, false);
			let upper = range.Upper.LimitedValue();
			if (!range.IsUpperWrapped && AllFit(upper))
			{
				size = Math.Max(upper, size);
				canReachDefault = false;
			}
		}

		let replacements = scope List<SwitchReplacement>();
		defer { ClearAndDeleteItems!(replacements); }
		bool hasTables = false, hasBitMaps = false;
		for (let phi in phis)
		{
			let defaultValue = arePoison ? context.GetPoison(phi.mType) : defaults.TryGetValue(phi, let found) ? found : null;
			let replacement = new SwitchReplacement(size, offset, results[phi], defaultValue, mLayout);
			replacements.Add(replacement);
			hasTables |= replacement.mKind == .LookupTable;
			hasBitMaps |= replacement.mKind == .BitMap;
		}
		if (hasTables && (!mTarget.ShouldBuildLookupTables || (func.GetFnAttribute("no-jump-tables")?.mString == "true")))
			return false;
		if (!mOptions.mConvertSwitchToLookupTable && (hasTables || hasBitMaps || needsMask))
			return false;

		let builder = scope FoldingBuilder(inst);
		if (!startsAtZero)
		{
			bool mayWrap = true;
			if (!canReachDefault)
				max.mValue.SSubOv(min.mValue, out mayWrap);
			index = builder.Binary(.Sub, index, offset, "switch.tableidx", mayWrap ? .None : .NSW);
		}
		BasicBlock AddBlock(StringView name)
		{
			let result = new BasicBlock(context);
			func.Insert(result, common);
			func.mSymbols.SetName(result, name);
			return result;
		}
		let defaultDest = inst.SwitchDefault;
		var lookupBlock = AddBlock("switch.lookup");
		Instruction rangeCheck = null, lastBranch = null;
		let width = min.mType.BitWidth;
		let needsCheck = canReachDefault && !((width <= 63) ? (size == (1UL << width)) : (size == uint64.MaxValue));
		if (needsCheck)
		{
			let compare = builder.Compare(.IULT, index, context.GetInt(min.mType, size));
			lastBranch = rangeCheck = builder.CondBr(compare, lookupBlock, defaultDest);
		}
		else
			builder.Br(lookupBlock);

		let location = builder.mLocation;
		builder.SetInsertPoint(lookupBlock);
		builder.mLocation = location;
		if (needsMask)
		{
			// Check first whether there is an entry.
			let maskBlock = lookupBlock;
			func.mSymbols.SetName(maskBlock, "switch.hole_check");
			lookupBlock = AddBlock("switch.lookup");
			int maskWidth = 8;
			while ((uint64)maskWidth < size)
				maskWidth *= 2;
			var mask = APInt.Zero(maskWidth);
			for (let result in results[phis[0]])
				mask = mask | APInt.OneBit(maskWidth, (int)(result.key.mValue - offset.mValue).LimitedValue());
			let maskType = context.GetInt(maskWidth);
			let position = (index.mType == maskType) ? index : builder.Cast((width < maskWidth) ? .ZExt : .Trunc, index, maskType, "switch.maskindex");
			let shifted = builder.Binary(.LShr, context.GetInt(maskType, mask), position, "switch.shifted");
			let bit = builder.Cast(.Trunc, shifted, context.Int1Type, "switch.lobit");
			lastBranch = builder.CondBr(bit, lookupBlock, defaultDest);
			builder.SetInsertPoint(lookupBlock);
			builder.mLocation = location;
			AddPredecessor(defaultDest, maskBlock, block);
		}
		if (!needsCheck)
			// Some phi nodes with one input are still needed below.
			defaultDest.RemovePredecessor(block);
		for (let phi in phis)
		{
			let replacement = replacements[@phi.Index];
			let result = replacement.Build(builder, index, mLayout, func);
			if (!hasHoles && hasDefaultResults && (rangeCheck != null))
			{
				for (let use in phi.Uses)
					ReuseTableCompare((.)use.mUser, phi.mParent, rangeCheck, replacement.mDefault, results[phi]);
			}
			phi.AddIncoming(result, lookupBlock);
		}
		builder.Br(common);

		let weights = scope List<uint64>();
		let hasWeights = (lastBranch != null) && ProfData.Extract(inst, weights);
		uint64 lookupWeight = 0, defaultWeight = 0;
		for (int i < inst.NumSuccessors)
		{
			let weight = hasWeights ? weights[i] : 0;
			if (inst.GetSuccessor(i) == defaultDest)
			{
				defaultWeight += weight;
				continue;
			}
			inst.GetSuccessor(i).RemovePredecessor(block, true);
			lookupWeight += weight;
		}
		inst.EraseFromParent();
		if (hasWeights)
			ProfData.SetFitted(lastBranch, uint64[2](lookupWeight, defaultWeight));
		return true;
	}
}
