// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SimplifyCFG.cpp (switches)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

extension SimplifyCFG
{
	const int cMaxSwitchCasesPerResult = 16;

	bool SimplifySwitch(Instruction inst)
	{
		let block = inst.mParent;
		if (GetComparedValue(inst) != null)
		{
			let onlyPred = block.SinglePredecessor;
			if ((onlyPred != null) && SimplifyEqualityComparisonWithOnlyPredecessor(inst, onlyPred))
				return Again();
			let select = inst.GetOperand(0) as Instruction;
			if ((select?.mOpcode == .Select) && SimplifySwitchOnSelect(inst, select))
				return Again();
			if ((block.mFirst == inst) && FoldValueComparisonIntoPredecessors(inst))
				return Again();
		}
		if (mOptions.mConvertSwitchRangeToICmp && SwitchRangeToICmp(inst))
			return Again();
		if (RemoveDeadCases(inst) || SimplifySwitchOfCompareIntrinsic(inst) || SwitchToSelect(inst))
			return Again();
		// Hides that the phi node gets constants, so it is an option.
		if (mOptions.mForwardSwitchCondToPhi && ForwardConditionToPhis(inst))
			return Again();
		if ((mOptions.mConvertSwitchToArithmetic || mOptions.mConvertSwitchToLookupTable) && SwitchToLookupTable(inst))
			return Again();
		if (SimplifySwitchOfPowersOfTwo(inst) || ReduceSwitchRange(inst) || HoistCommonCodeFromSuccessors(inst, !mOptions.mHoistCommonInsts))
			return Again();
		if (MergeDuplicateArms(inst) || SimplifySwitchOfUMin(inst))
			return Again();
		return false;
	}

	/// Gives the switch a default destination that says that there are no other values.
	static void MakeDefaultUnreachable(Instruction inst, bool removeOldEdge = true)
	{
		let block = inst.mParent;
		let old = inst.SwitchDefault;
		if (removeOldEdge)
			old.RemovePredecessor(block, true);
		let context = inst.Context;
		let dest = new BasicBlock(context);
		block.mFunc.Insert(dest, old);
		block.mFunc.mSymbols.SetName(dest, scope $"{block.Name}.unreachabledefault");
		dest.Insert(new Instruction(.Unreachable, context.VoidType));
		inst.SetOperand(1, dest);
	}

	// Cases in a row

	struct CaseRange
	{
		public APInt mMin, mMax;
		public BasicBlock mDest, mOther;
		public int mNumCases, mNumOtherCases;
	}

	/// Whether the cases, or what is left without them, are consecutive.
	static bool FindRange(Value condition, List<ConstantInt> cases, int numOther, BasicBlock dest, BasicBlock other, out CaseRange range)
	{
		range = default;
		cases.Sort(scope (a, b) => (a == b) ? 0 : a.mValue.ULt(b.mValue) ? 1 : -1);
		let min = cases.Back.mValue, max = cases.Front.mValue;
		if ((max - min).LimitedValue() == (uint64)(cases.Count - 1))
		{
			range = .() { mMin = min, mMax = max, mDest = dest, mOther = other, mNumCases = cases.Count, mNumOtherCases = numOther };
			return true;
		}
		let possible = ValueTracking.ComputeConstantRange(condition, false);
		if ((max != possible.UnsignedMax) || (min != possible.UnsignedMin))
			return false;
		for (int i < cases.Count - 1)
		{
			let upper = cases[i].mValue, lower = cases[i + 1].mValue;
			if (upper == Plus(lower, 1))
				continue;
			// There may be only one gap.
			if (((max - upper) + (lower - min)).LimitedValue() != (uint64)(cases.Count - 2))
				return false;
			range = .() { mMin = Plus(lower, 1), mMax = Plus(upper, -1), mDest = other, mOther = dest, mNumCases = numOther, mNumOtherCases = cases.Count };
			return true;
		}
		return false;
	}

	/// A switch with two destinations, of which one takes consecutive values, becomes a comparison.
	bool SwitchRangeToICmp(Instruction inst)
	{
		let hasDefault = !HasUnreachableDefault(inst);
		let block = inst.mParent;
		BasicBlock destA = hasDefault ? inst.SwitchDefault : null, destB = null;
		let casesA = scope List<ConstantInt>(), casesB = scope List<ConstantInt>();
		for (int i < inst.NumCases)
		{
			let dest = inst.GetCaseBlock(i);
			if (destA == null)
				destA = dest;
			if (dest == destA)
			{
				casesA.Add(inst.GetCaseValue(i));
				continue;
			}
			if (destB == null)
				destB = dest;
			if (dest != destB)
				return false;
			casesB.Add(inst.GetCaseValue(i));
		}
		if (destB == null)
			return false;

		CaseRange range = default;
		bool found = true;
		if (!hasDefault && (casesA.Count == 1))
			range = .() { mMin = casesA[0].mValue, mMax = casesA[0].mValue, mDest = destA, mOther = destB, mNumCases = 1, mNumOtherCases = casesB.Count };
		else if (casesB.Count == 1)
			range = .() { mMin = casesB[0].mValue, mMax = casesB[0].mValue, mDest = destB, mOther = destA, mNumCases = 1, mNumOtherCases = casesA.Count };
		else
			found = !hasDefault && FindRange(inst.GetOperand(0), casesA, casesB.Count, destA, destB, out range);
		if (!found && !FindRange(inst.GetOperand(0), casesB, casesA.Count, destB, destA, out range))
			return false;

		let context = inst.Context;
		let builder = scope FoldingBuilder(inst);
		var value = inst.GetOperand(0);
		let type = value.mType;
		let count = Plus(range.mMax - range.mMin, 1);
		Instruction result;
		if (count.IsOne)
			result = builder.CondBr(builder.Compare(.IEQ, value, context.GetInt(type, range.mMin)), range.mDest, range.mOther);
		else if (count.IsZero && (range.mNumCases != 0))
			result = builder.Br(range.mDest);
		else
		{
			if (!range.mMin.IsZero)
				value = builder.Binary(.Add, value, context.GetInt(type, -range.mMin), scope $"{value.Name}.off");
			result = builder.CondBr(builder.Compare(.IULT, value, context.GetInt(type, count), "switch"), range.mDest, range.mOther);
		}
		if (result.IsConditional && ProfData.HasBranchWeights(inst))
		{
			let weights = scope List<uint64>();
			ProfData.Extract(inst, weights);
			if (weights.Count == inst.NumCases + 1)
			{
				uint64 trueWeight = 0, falseWeight = 0;
				for (int i < weights.Count)
				{
					if (inst.GetSuccessor(i) == range.mDest)
						trueWeight += weights[i];
					else
						falseWeight += weights[i];
				}
				while ((trueWeight > uint32.MaxValue) || (falseWeight > uint32.MaxValue))
				{
					trueWeight /= 2;
					falseWeight /= 2;
				}
				ProfData.SetFitted(result, uint64[2](trueWeight, falseWeight), false, true);
			}
		}
		// Only one edge is left to each of them.
		void RemoveEdges(BasicBlock dest, int numCases, int keep)
		{
			let count = numCases + ((dest == inst.SwitchDefault) ? 1 : 0) - keep;
			for (int i < count)
				dest.RemovePredecessor(block);
		}
		RemoveEdges(range.mDest, range.mNumCases, 1);
		RemoveEdges(range.mOther, range.mNumOtherCases, result.IsUnconditional ? 0 : 1);
		// The default may have more in it than the unreachable instruction.
		if (!hasDefault)
			MakeDefaultUnreachable(inst);
		inst.EraseFromParent();
		return true;
	}

	/// Removes cases for values that there cannot be, and the default if there is a case for each value.
	bool RemoveDeadCases(Instruction inst)
	{
		let condition = inst.GetOperand(0);
		let context = inst.Context;
		let known = ValueTracking.ComputeKnownBits(condition, mLayout, mAssumptions, inst);
		let values = scope HashSet<Constant>();
		let hasValues = ValueTracking.CollectPossibleValues(condition, values, 4);
		let maxBits = ValueTracking.ComputeMaxSignificantBits(condition, mLayout, mAssumptions, inst);
		let dead = scope HashSet<ConstantInt>();
		for (int i < inst.NumCases)
		{
			let value = inst.GetCaseValue(i);
			let bits = value.mValue;
			if (known.mZero.Intersects(bits) || !known.mOne.IsSubsetOf(bits) || (bits.SignificantBits > maxBits) || (hasValues && !values.Contains(value)))
				dead.Add(value);
			else if (hasValues)
				values.Remove(value);
		}
		if (dead.IsEmpty)
		{
			if (HasUnreachableDefault(inst))
				return false;
			if (hasValues)
			{
				bool isCovered = true;
				for (let value in values)
					isCovered &= value is UndefValue;
				if (isCovered)
				{
					MakeDefaultUnreachable(inst);
					return true;
				}
			}
			let numUnknown = known.BitWidth - (known.mZero | known.mOne).PopCount();
			if (numUnknown >= 64)
				return false;
			let numValues = 1UL << numUnknown;
			if ((uint64)inst.NumCases == numValues)
			{
				MakeDefaultUnreachable(inst);
				return true;
			}
			if ((uint64)inst.NumCases != numValues - 1)
				return false;
			// The default is for one value only, so make that a case.
			let width = condition.mType.BitWidth;
			if ((width > 64) || !SwitchReplacement.FitsInLegalInteger(mLayout, (uint64)width))
				return false;
			// The exclusive or of all values is zero for more than one unknown bit.
			uint64 missing = 0;
			for (int i < inst.NumCases)
				missing ^= inst.GetCaseValue(i).mValue.LimitedValue();
			let profile = scope SwitchProfile(inst);
			profile.AddCase((.)context.GetInt(condition.mType, missing), inst.SwitchDefault, profile.GetWeight(0));
			MakeDefaultUnreachable(inst, false);
			profile.SetWeight(0, 0);
			return true;
		}
		let profile = scope SwitchProfile(inst);
		let order = scope List<ConstantInt>();
		for (int i < inst.NumCases)
		{
			if (dead.Contains(inst.GetCaseValue(i)))
				order.Add(inst.GetCaseValue(i));
		}
		for (let value in order)
		{
			let index = inst.FindCaseValue(value);
			inst.GetCaseBlock(index).RemovePredecessor(inst.mParent, true);
			profile.RemoveCase(index);
		}
		return true;
	}

	/// Phi nodes that get the value of the case could get that of the switch instead, which is the same for several cases.
	static bool ForwardConditionToPhis(Instruction inst)
	{
		let block = inst.mParent;
		let condition = inst.GetOperand(0);
		bool changed = false;
		let phis = scope List<PHINode>();
		let positions = scope Dictionary<PHINode, List<int>>();
		defer { for (let list in positions.Values) delete list; }
		for (int i < inst.NumCases)
		{
			let value = inst.GetCaseValue(i);
			let dest = inst.GetCaseBlock(i);
			for (let phi in dest.Phis)
			{
				let index = phi.GetBlockIndex(block);
				if (phi.GetIncomingValue(index) != value)
					continue;
				int numEdges = 0;
				for (int j < phi.NumIncoming)
					numEdges += (phi.GetIncomingBlock(j) == block) ? 1 : 0;
				if (numEdges != 1)
					continue;
				phi.SetIncomingValue(index, condition);
				changed = true;
			}
			// An empty block may be in between.
			let end = dest.Terminator;
			if ((dest.FirstNonPhi != end) || (dest.SinglePredecessor == null) || !end.IsUnconditional)
				continue;
			for (let phi in end.GetSuccessor(0).Phis)
			{
				let index = phi.GetBlockIndex(dest);
				if (phi.GetIncomingValue(index) != value)
					continue;
				if (positions.TryAdd(phi, ?, let list))
				{
					*list = new .();
					phis.Add(phi);
				}
				(*list).Add(index);
				break;
			}
		}
		for (let phi in phis)
		{
			let list = positions[phi];
			bool isUsed = list.Count >= 2;
			for (int i < phi.NumIncoming)
				isUsed |= phi.GetIncomingValue(i) == condition;
			if (!isUsed)
				continue;
			for (let index in list)
				phi.SetIncomingValue(index, condition);
			changed = true;
		}
		return changed;
	}

	// Switches with few results

	/// Replaces a switch that chooses among up to three constants by selects.
	bool SwitchToSelect(Instruction inst)
	{
		PHINode phi = null;
		BasicBlock common = null;
		let results = scope List<(Constant value, List<ConstantInt> cases)>();
		defer { for (let result in results) delete result.cases; }
		for (int i < inst.NumCases)
		{
			let value = inst.GetCaseValue(i);
			let caseResults = scope List<(PHINode phi, Constant value)>();
			if (!GetCaseResults(inst, value, inst.GetCaseBlock(i), ref common, caseResults) || (caseResults.Count > 1))
				return false;
			List<ConstantInt> cases = null;
			for (let result in results)
			{
				if (result.value == caseResults[0].value)
					cases = result.cases;
			}
			if (cases == null)
				results.Add((caseResults[0].value, cases = new .()));
			cases.Add(value);
			if ((cases.Count > cMaxSwitchCasesPerResult) || (results.Count > 2))
				return false;
			if (phi == null)
				phi = caseResults[0].phi;
			else if (phi != caseResults[0].phi)
				return false;
		}
		let defaultResults = scope List<(PHINode phi, Constant value)>();
		GetCaseResults(inst, null, inst.SwitchDefault, ref common, defaultResults);
		let defaultValue = (defaultResults.Count == 1) ? defaultResults[0].value : null;
		if ((defaultValue == null) && !HasUnreachableDefault(inst))
			return false;

		let weights = scope List<uint64>();
		ProfData.Extract(ProfData.GetBranchWeightNode(inst), weights);
		let builder = scope FoldingBuilder(inst);
		let select = BuildSelects(builder, inst.GetOperand(0), results, defaultValue, weights);
		if (select == null)
			return false;
		let block = inst.mParent, dest = phi.mParent;
		builder.Br(dest);
		for (int i = phi.NumIncoming - 1; i >= 0; i--)
		{
			if (phi.GetIncomingBlock(i) == block)
				phi.RemoveIncoming(i);
		}
		phi.AddIncoming(select, block);
		for (int i < inst.NumSuccessors)
		{
			if (inst.GetSuccessor(i) != dest)
				inst.GetSuccessor(i).RemovePredecessor(block, true);
		}
		inst.EraseFromParent();
		return true;
	}

	Value BuildSelects(FoldingBuilder builder, Value condition, List<(Constant value, List<ConstantInt> cases)> results, Constant defaultValue, List<uint64> weights)
	{
		let context = builder.mContext;
		void SetWeights(Value value, uint64 ifTrue, uint64 ifFalse)
		{
			let select = value as Instruction;
			if ((select?.mOpcode == .Select) && !weights.IsEmpty)
				ProfData.Set(select, uint64[2]((uint32)ifTrue, (uint32)ifFalse), false, true);
		}
		uint64 Weight(int index) => weights.IsEmpty ? 0 : weights[index];

		if ((results.Count == 2) && (results[0].cases.Count == 1) && (results[1].cases.Count == 1))
		{
			Value other = results[1].value;
			if (defaultValue != null)
			{
				let isSecond = builder.Compare(.IEQ, condition, results[1].cases[0], "switch.selectcmp");
				other = builder.Select(isSecond, other, defaultValue, "switch.select");
				SetWeights(other, Weight(2), Weight(0) + Weight(1));
			}
			let isFirst = builder.Compare(.IEQ, condition, results[0].cases[0], "switch.selectcmp");
			let result = builder.Select(isFirst, results[0].value, other, "switch.select");
			SetWeights(result, Weight(1), Weight(0) + Weight(2));
			return result;
		}
		if ((results.Count != 1) || (defaultValue == null))
			return null;

		let cases = results[0].cases;
		Value Finish(Value isCase)
		{
			let result = builder.Select(isCase, results[0].value, defaultValue);
			uint64 total = 0;
			for (int i = 1; i < weights.Count; i++)
				total += weights[i];
			SetWeights(result, total, Weight(0));
			return result;
		}
		if ((cases.Count & (cases.Count - 1)) == 0)
		{
			int log = 0;
			while ((1 << log) < cases.Count)
				log++;
			let type = condition.mType;
			var min = cases[0].mValue, common = min;
			for (let value in cases)
			{
				if (value.mValue.SLt(min))
					min = value.mValue;
				common = common & value.mValue;
			}
			// The cases may be all values that have certain bits set.
			let known = ValueTracking.ComputeKnownBits(condition, mLayout);
			if (!common.IsZero && known.MaxValue.UGe(common) && (known.CountMaxActiveBits - common.PopCount() == log))
			{
				let mask = context.GetInt(type, common);
				return Finish(builder.Compare(.IEQ, builder.Binary(.And, condition, mask), mask));
			}
			// Or a power of two values from the first one on, or such values that differ in other bits only.
			var bits = APInt.Zero(min.Width);
			for (let value in cases)
				bits = bits | (value.mValue - min);
			if (bits.PopCount() == log)
			{
				let start = min.IsZero ? condition : builder.Binary(.Sub, condition, context.GetInt(type, min));
				let rest = builder.Binary(.And, start, context.GetInt(type, ~bits), "switch.and");
				return Finish(builder.Compare(.IEQ, rest, context.GetNull(type), "switch.selectcmp"));
			}
		}
		if (cases.Count == 2)
		{
			let first = builder.Compare(.IEQ, condition, cases[0], "switch.selectcmp.case1");
			let second = builder.Compare(.IEQ, condition, cases[1], "switch.selectcmp.case2");
			return Finish(builder.Binary(.Or, first, second, "switch.selectcmp"));
		}
		return null;
	}

	/// A switch on the result of llvm.scmp or llvm.ucmp with two destinations needs only one comparison.
	static bool SimplifySwitchOfCompareIntrinsic(Instruction inst)
	{
		let call = inst.GetOperand(0) as CallBase;
		if ((call == null) || !call.HasOneUse || !(IsIntrinsic(call, "llvm.scmp") || IsIntrinsic(call, "llvm.ucmp")))
			return false;
		let weights = scope List<uint64>();
		let hasWeights = ProfData.Extract(ProfData.GetBranchWeightNode(inst), weights);
		uint64 Weight(int index) => hasWeights ? weights[index] : 0;
		/// Only the values -1, 0 and 1 are good.
		int? GetValue(int index)
		{
			let value = inst.GetCaseValue(index).mValue;
			if (!value.IsSignedIntN(64))
				return null;
			let number = value.SExtValue;
			return ((number >= -1) && (number <= 1)) ? (int)number : null;
		}

		// Where the result goes, and where the two others go.
		int result = 0;
		BasicBlock dest = null, other = null, unreachable = null;
		uint64 destWeight = 0, otherWeight = 0;
		if (inst.NumCases == 2)
		{
			dest = inst.SwitchDefault;
			destWeight = Weight(0);
			for (int i < 2)
			{
				let value = GetValue(i);
				if ((value == null) || ((other != null) && (other != inst.GetCaseBlock(i))))
					return false;
				other = inst.GetCaseBlock(i);
				otherWeight += Weight(i + 1);
				// The sum of all is zero.
				result -= value.Value;
			}
		}
		else if ((inst.NumCases == 3) && HasUnreachableDefault(inst))
		{
			unreachable = inst.SwitchDefault;
			for (int i < 3)
			{
				let successor = inst.GetCaseBlock(i);
				if ((other == null) || (other == successor))
				{
					other = successor;
					otherWeight += Weight(i + 1);
				}
				else if (dest == null)
				{
					dest = successor;
					destWeight = Weight(i + 1);
				}
				else if (dest == successor)
				{
					Swap!(dest, other);
					Swap!(destWeight, otherWeight);
				}
				else
					return false;
			}
			for (int i < 3)
			{
				let value = GetValue(i);
				if (value == null)
					return false;
				if (inst.GetCaseBlock(i) == dest)
				{
					result = value.Value;
					break;
				}
			}
		}
		else
			return false;

		let isSigned = IsIntrinsic(call, "llvm.scmp");
		let predicate = (result == 0) ? CmpPredicate.IEQ : (result > 0) ? (isSigned ? CmpPredicate.ISGT : CmpPredicate.IUGT) :
			(isSigned ? CmpPredicate.ISLT : CmpPredicate.IULT);
		let builder = scope FoldingBuilder(inst);
		let branch = builder.CondBr(builder.Compare(predicate, call.GetOperand(0), call.GetOperand(1)), dest, other);
		if (hasWeights)
			ProfData.Set(branch, uint64[2]((uint32)destWeight, (uint32)otherWeight));
		branch.SetMetadata((.)MDKind.Unpredictable, inst.GetMetadata((.)MDKind.Unpredictable));
		let block = inst.mParent;
		other.RemovePredecessor(block, true);
		unreachable?.RemovePredecessor(block, true);
		inst.EraseFromParent();
		call.EraseFromParent();
		return true;
	}

	// Other values for the same cases

	/// Whether the condition has a type that code can work with directly.
	bool HasLegalCondition(Instruction inst)
	{
		let width = inst.GetOperand(0).mType.BitWidth;
		return (width <= 64) && SwitchReplacement.FitsInLegalInteger(mLayout, (uint64)width);
	}

	static void SetCaseValue(Instruction inst, int index, APInt value) => inst.SetOperand(index * 2 + 2, inst.Context.GetInt(inst.GetOperand(0).mType, value));

	/// Cases that are multiples of a power of two after subtracting the first may be dense when shifted.
	bool ReduceSwitchRange(Instruction inst)
	{
		if (!HasLegalCondition(inst) || (inst.NumCases < 4))
			return false;
		let values = scope List<int64>();
		for (int i < inst.NumCases)
			values.Add(inst.GetCaseValue(i).mValue.SExtValue);
		values.Sort();
		let first = values[0];
		bool AreDense(int shift)
		{
			let difference = (uint64)(values.Back &- first) >> shift;
			return (difference != uint64.MaxValue) && IsDense((uint64)values.Count, difference + 1);
		}
		if (AreDense(0))
			return false;
		uint64 bits = 0;
		for (let value in values)
			bits |= (uint64)(value &- first);
		int shift = 0;
		while (((bits >> shift) & 1) == 0)
			shift++;
		if (!AreDense(shift))
			return false;

		// Rotating brings values that are no multiples out of the range of cases.
		let context = inst.Context;
		let condition = inst.GetOperand(0);
		let type = condition.mType;
		let base_ = APInt(type.BitWidth, (uint64)first, true);
		let builder = scope FoldingBuilder(inst);
		let start = builder.Binary(.Sub, condition, context.GetInt(type, base_));
		let rotated = builder.CallIntrinsic("llvm.fshl", scope IRType[](type), scope Value[](start, start, context.GetInt(type, (uint64)(type.BitWidth - shift))));
		for (int i < inst.NumCases)
			SetCaseValue(inst, i, (inst.GetCaseValue(i).mValue - base_).LShr(shift));
		inst.SetOperand(0, rotated);
		return true;
	}

	/// Powers of two become dense when their trailing zeros are counted.
	bool SimplifySwitchOfPowersOfTwo(Instruction inst)
	{
		if (!HasLegalCondition(inst))
			return false;
		let context = inst.Context;
		let condition = inst.GetOperand(0);
		let type = condition.mType;
		Value[2] arguments = .(condition, context.GetBool(true));
		if ((mTarget.GetIntrinsicInstrCost("llvm.cttz", type, arguments, null, .SizeAndLatency) > 2) || (inst.NumCases < 4))
			return false;
		int min = int.MaxValue, max = 0;
		for (int i < inst.NumCases)
		{
			let value = inst.GetCaseValue(i).mValue;
			if (!value.IsPowerOf2)
				return false;
			min = Math.Min(min, value.LogBase2);
			max = Math.Max(max, value.LogBase2);
		}
		if (!IsDense((uint64)inst.NumCases, (uint64)(max - min + 1)))
			return false;

		let builder = scope FoldingBuilder(inst);
		if (!HasUnreachableDefault(inst))
		{
			// Other values need a check of their own.
			let count = builder.CallIntrinsic("llvm.ctpop", scope IRType[](type), scope Value[](condition));
			let isPower = builder.Compare(.IEQ, count, context.GetInt(type, 1));
			let block = inst.mParent, defaultDest = inst.SwitchDefault;
			let split = BasicBlockUtils.SplitBlock(block, inst);
			let old = block.Terminator;
			let branch = new Instruction(.Br, context.VoidType, isPower, split, defaultDest);
			branch.InsertBefore(old);
			let weights = scope List<uint64>();
			if (ProfData.Extract(inst, weights))
				SplitDefaultWeight(branch, inst, weights);
			branch.DebugLoc = inst.DebugLoc;
			old.EraseFromParent();
			AddPredecessor(defaultDest, block, split);
			builder.SetInsertPoint(inst);
		}
		for (int i < inst.NumCases)
			SetCaseValue(inst, i, APInt(type.BitWidth, (uint64)inst.GetCaseValue(i).mValue.LogBase2));
		inst.SetOperand(0, builder.CallIntrinsic("llvm.cttz", scope IRType[](type), arguments));
		return true;
	}

	/// Half of the values for the default are assumed to be found by the new branch.
	static void SplitDefaultWeight(Instruction branch, Instruction inst, List<uint64> weights)
	{
		uint64 total = 0;
		for (let weight in weights)
			total += weight;
		if (total == 0)
			return;
		let half = weights[0] / 2;
		let rest = total - half;
		ProfData.SetFitted(branch, uint64[2](rest, half));
		for (int i = 1; i < weights.Count; i++)
			weights[i] = (uint32)((double)rest * (double)weights[i] / (double)rest);
		weights[0] = half;
		ProfData.Set(inst, weights);
	}

	/// Cases above the limit of llvm.umin are dead, and the one for the limit is all that remains when there is no default.
	static bool SimplifySwitchOfUMin(Instruction inst)
	{
		Value value = null;
		ConstantInt limit = null;
		if (!Match(inst.GetOperand(0), m_UMin(m_Value(ref value), m_ConstantInt(ref limit))))
			return false;
		let profile = scope SwitchProfile(inst);
		bool changed = false;
		for (int i = 0; i < inst.NumCases;)
		{
			if (!inst.GetCaseValue(i).mValue.UGt(limit.mValue))
			{
				i++;
				continue;
			}
			inst.GetCaseBlock(i).RemovePredecessor(inst.mParent, true);
			profile.RemoveCase(i);
			changed = true;
		}
		let index = inst.FindCaseValue(limit);
		if ((index < 0) || !HasUnreachableDefault(inst))
			return changed;
		profile.ReplaceDefault(index);
		profile.RemoveCase(index);
		inst.SetOperand(0, value);
		return true;
	}

	// Equal destinations

	/// Empty blocks that lead to the same place with the same values for phi nodes can be one.
	static bool MergeDuplicateArms(Instruction inst)
	{
		let candidates = scope List<BasicBlock>();
		let seen = scope HashSet<BasicBlock>();
		for (int i < inst.NumSuccessors)
		{
			let block = inst.GetSuccessor(i);
			if (block.mFirst.IsUnconditional && seen.Add(block) && (block.UniquePredecessor == inst.mParent))
				candidates.Add(block);
		}
		if (candidates.Count < 2)
			return false;
		// Finding the position of a block in a phi node takes long when there are many.
		let positions = scope Dictionary<PHINode, Dictionary<BasicBlock, int>>();
		defer { for (let map in positions.Values) delete map; }
		void GetValues(BasicBlock block, List<Value> values)
		{
			for (let phi in block.Terminator.GetSuccessor(0).Phis)
			{
				if (positions.TryAdd(phi, ?, let map))
				{
					*map = new .();
					for (int i < phi.NumIncoming)
						(*map)[phi.GetIncomingBlock(i)] = i;
				}
				values.Add(phi.GetIncomingValue((*map)[block]));
			}
		}
		let buckets = scope Dictionary<int, List<BasicBlock>>();
		defer { for (let list in buckets.Values) delete list; }
		let replacements = scope Dictionary<BasicBlock, BasicBlock>();
		for (let block in candidates)
		{
			let values = scope List<Value>();
			GetValues(block, values);
			let successor = block.Terminator.GetSuccessor(0);
			int hash = (int)Internal.UnsafeCastToPtr(successor);
			for (let value in values)
				hash = (hash &* 31) ^ (int)Internal.UnsafeCastToPtr(value);
			if (buckets.TryAdd(hash, ?, let bucket))
				*bucket = new .();
			for (let other in *bucket)
			{
				if (other.Terminator.GetSuccessor(0) != successor)
					continue;
				let otherValues = scope List<Value>();
				GetValues(other, otherValues);
				bool isSame = true;
				for (int i < values.Count)
					isSame &= values[i] == otherValues[i];
				if (!isSame)
					continue;
				replacements[block] = other;
				break;
			}
			if (!replacements.ContainsKey(block))
				(*bucket).Add(block);
		}
		if (replacements.IsEmpty)
			return false;
		for (int i < inst.NumSuccessors)
		{
			if (replacements.TryGetValue(inst.GetSuccessor(i), let other))
				inst.SetSuccessor(i, other);
		}
		return true;
	}
}
