// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/{DropUnnecessaryAssumes,InferAlignment,AlignmentFromAssumptions}.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

/// drop-unnecessary-assumes: removes assumptions about values that nothing else depends on.
class DropUnnecessaryAssumesPass : FunctionPass
{
	const int cMaxUsers = 32;

	bool mDropDereferenceable;

	public this(bool dropDereferenceable = false) { mDropDereferenceable = dropDereferenceable; }

	/// Whether the values end up in nothing but assumptions
	static bool AreOnlyAssumed(List<Value> values)
	{
		let users = scope List<Instruction>();
		let known = scope HashSet<Instruction>();
		bool AddUsers(Value value)
		{
			for (let user in value.Users)
			{
				if (users.Count >= cMaxUsers)
					return false;
				let inst = (Instruction)user;
				if (known.Add(inst))
					users.Add(inst);
			}
			return true;
		}
		for (let value in values)
		{
			if ((!(value is Instruction) && !(value is Argument)) || !AddUsers(value))
				return false;
		}
		for (int i = 0; i < users.Count; i++)
		{
			let user = users[i];
			if (user.IntrinsicID == .Assume)
				continue;
			if (user.MayHaveSideEffects || user.IsTerminator || !AddUsers(user))
				return false;
		}
		return true;
	}

	bool IsBundleDead(CallBase assume, int index)
	{
		let bundle = assume.GetOperandBundleAt(index);
		if (bundle.mTag == "ignore")
			return true;
		if (bundle.mTag == "dereferenceable")
			return mDropDereferenceable;
		if (bundle.mCount == 0)
			return false;
		let affected = scope List<Value>();
		AssumptionCache.FindValuesAffectedByOperandBundle(assume, index, scope [&] (value) => { affected.Add(value); });
		return AreOnlyAssumed(affected);
	}

	bool DropBundles(CallBase assume, AssumptionCache assumptions)
	{
		let dead = scope List<Value>();
		let kept = scope List<int>();
		for (int i < assume.NumOperandBundles)
		{
			if (!IsBundleDead(assume, i))
			{
				kept.Add(i);
				continue;
			}
			let bundle = assume.GetOperandBundleAt(i);
			for (int j < bundle.mCount)
				dead.Add(assume.GetBundleInput(bundle, j));
		}
		if (kept.Count == assume.NumOperandBundles)
			return false;
		if (!kept.IsEmpty)
		{
			let copy = assume.CloneWithoutBundles();
			for (let index in kept)
			{
				let bundle = assume.GetOperandBundleAt(index);
				let inputs = scope:: List<Value>();
				for (int j < bundle.mCount)
					inputs.Add(assume.GetBundleInput(bundle, j));
				copy.AddBundle(bundle.mTag, inputs);
			}
			copy.InsertBefore(assume);
			assumptions.Register(copy);
		}
		assume.EraseFromParent();
		// One may be an operand of another.
		let values = scope WeakValueList();
		for (let value in dead)
		{
			if (value is Instruction)
				values.Add(value);
		}
		while (!values.IsEmpty)
		{
			if (let value = values.PopBack())
				Local.RecursivelyDeleteTriviallyDeadInstructions(value);
		}
		return true;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let assumptions = analyses.Get<AssumptionCache>(func);
		bool changed = false;
		// New ones are at the end of the list and visited as well.
		for (int i = 0; i < assumptions.Count; i++)
		{
			let assume = assumptions.GetCall(i);
			if (assume == null)
				continue;
			if (assume.NumOperandBundles > 0)
			{
				changed |= DropBundles(assume, assumptions);
				continue;
			}
			let condition = assume.GetOperand(0);
			let test = (condition as CallBase)?.IntrinsicID;
			if ((test == .TypeTest) || (test == .PublicTypeTest))
				continue;
			let affected = scope List<Value>();
			ValueTracking.FindValuesAffectedByCondition(condition, true, scope [&] (value) => { affected.Add(value); });
			if (!AreOnlyAssumed(affected))
				continue;
			assume.EraseFromParent();
			Local.RecursivelyDeleteTriviallyDeadInstructions(condition);
			changed = true;
		}
		return changed ? .CFG() : .All();
	}
}

/// infer-alignment: raises the alignment of accesses to what is known about the pointer or can be had by aligning the object.
class InferAlignmentPass : FunctionPass
{
	DataLayout mLayout;

	void TryToImprove(Instruction inst, delegate uint64(Value pointer, uint64 old, uint64 preferred) find)
	{
		if ((inst.mOpcode == .Load) || (inst.mOpcode == .Store))
		{
			let access = (MemoryInst)inst;
			access.mAlign = Math.Max(access.mAlign, find(access.Pointer, access.mAlign, mLayout.PreferredAlign(access.AccessType)));
		}
		Value pointer = null;
		APInt mask = default;
		if (Match(inst, m_And(m_PtrToIntOrAddr(m_Value(ref pointer)), m_APInt(ref mask))))
		{
			let align = find(pointer, 1, 1);
			if (mask.ActiveBits <= MathExtras.Log2(align))
			{
				inst.ReplaceAllUsesWith(Constant.NullValue(inst.mType));
				return;
			}
			if ((~mask).ActiveBits <= MathExtras.Log2(align))
			{
				inst.ReplaceAllUsesWith(inst.GetOperand(0));
				return;
			}
		}
		let call = inst as CallBase;
		if ((call?.IntrinsicID != .MaskedLoad) && (call?.IntrinsicID != .MaskedStore))
			return;
		let isLoad = call.IntrinsicID == .MaskedLoad;
		let index = isLoad ? 0 : 1;
		let old = call.GetParamAlign(index);
		let align = find(call.GetOperand(index), old, mLayout.PreferredAlign(isLoad ? call.mType : call.GetOperand(0).mType));
		if (align > old)
			call.SetParamAlign(index, align);
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mLayout = func.mModule.mDataLayout;
		let assumptions = analyses.Get<AssumptionCache>(func);
		let tree = analyses.Get<DominatorTree>(func);
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				TryToImprove(inst, scope (pointer, old, preferred) =>
					(preferred > old) ? Math.Max(old, Local.TryEnforceAlignment(pointer, preferred, mLayout)) : old);
			}
		}
		let best = scope Dictionary<Value, uint64>();
		for (let block in func.Blocks)
		{
			// The best alignment seen so far in this block
			best.Clear();
			for (let inst in block.Instructions)
			{
				TryToImprove(inst, scope [&] (pointer, old, preferred) =>
					{
						let known = ValueTracking.ComputeKnownBits(pointer, mLayout, assumptions, inst, tree);
						let zeros = Math.Min(known.CountMinTrailingZeros, 32);
						let fromBits = 1UL << Math.Min(known.BitWidth - 1, zeros);
						var offset = APInt(mLayout.IndexBits(pointer.mType.AddressSpace), 0);
						let object = pointer.StripAndAccumulateConstantOffsets(mLayout, ref offset, true);
						let distance = offset.LimitedValue();
						let align = MathExtras.CommonAlignment(old, distance);
						uint64 fromBase = old;
						if (!best.TryAdd(object, align))
						{
							if (best[object] > align)
								fromBase = MathExtras.CommonAlignment(best[object], distance);
							else
								best[object] = align;
						}
						return Math.Max(fromBits, fromBase);
					});
			}
		}
		// Upstream says so, although it may have replaced values.
		return .All();
	}
}

/// alignment-from-assumptions: applies align bundles of assumptions to accesses whose distance from the pointer is known.
class AlignmentFromAssumptionsPass : FunctionPass
{
	ScalarEvolution mEvolution;
	DominatorTree mTree;

	/// The alignment of something at this distance from an aligned address, or 0 if nothing is known
	uint64 GetAlignOfDifference(SCEV difference, SCEVConstant align)
	{
		let rest = mEvolution.GetURemExpr(difference, align) as SCEVConstant;
		if (rest == null)
			return 0;
		let units = rest.mValue.mValue.SExtValue;
		if (units == 0)
			return align.mValue.ZExtValue;
		let size = (uint64)Math.Abs(units);
		return MathExtras.IsPowerOf2(size) ? size : 0;
	}

	uint64 GetNewAlign(SCEV aligned, SCEVConstant align, SCEV offset, Value pointer)
	{
		var difference = mEvolution.GetMinusSCEV(mEvolution.GetSCEV(pointer), aligned);
		if (difference is SCEVCouldNotCompute)
			return 1;
		difference = mEvolution.GetNoopOrSignExtend(difference, offset.mType);
		difference = mEvolution.GetAddExpr(difference, offset);
		let direct = GetAlignOfDifference(difference, align);
		if (direct != 0)
			return direct;
		if (let recurrence = difference as SCEVAddRecExpr)
		{
			let start = GetAlignOfDifference(recurrence.mOperands[0], align);
			let step = GetAlignOfDifference(recurrence.GetStepRecurrence(mEvolution), align);
			if ((start != 0) && (step != 0))
				return Math.Min(start, step);
		}
		return 1;
	}

	bool Process(CallBase assume, int index)
	{
		let bundle = assume.GetOperandBundleAt(index);
		if (bundle.mTag != "align")
			return false;
		let int64Type = assume.Context.GetInt(64);
		let pointer = assume.GetBundleInput(bundle, 0).StripPointerCastsSameRepresentation();
		let align = mEvolution.GetTruncateOrZeroExtend(mEvolution.GetSCEV(assume.GetBundleInput(bundle, 1)), int64Type) as SCEVConstant;
		if ((align == null) || !align.mValue.mValue.IsPowerOf2)
			return false;
		SCEV offset = (bundle.mCount == 3) ? mEvolution.GetSCEV(assume.GetBundleInput(bundle, 2)) : mEvolution.GetZero(int64Type);
		offset = mEvolution.GetTruncateOrZeroExtend(offset, int64Type);
		if (pointer is ConstantData)
			return false;
		let aligned = mEvolution.GetSCEV(pointer);
		uint64 Find(Value address) => GetNewAlign(aligned, align, offset, address);

		let visited = scope HashSet<Instruction>();
		let work = scope List<Instruction>();
		for (let user in pointer.Users)
		{
			let inst = user as Instruction;
			if ((inst != null) && (inst != assume) && (inst.Func == assume.Func))
				work.Add(inst);
		}
		while (!work.IsEmpty)
		{
			let inst = work.PopBack();
			let isAccess = (inst.mOpcode == .Load) || (inst.mOpcode == .Store);
			let memory = InstCast.AsMemIntrinsic(inst);
			if (isAccess || (memory != null))
			{
				if (!ValueTracking.IsValidAssumeForContext(assume, inst, mTree))
					continue;
				if (isAccess)
				{
					let access = (MemoryInst)inst;
					access.mAlign = Math.Max(access.mAlign, Find(access.Pointer));
				}
				else
				{
					let destination = Find(memory.GetOperand(0));
					if (destination > Math.Max(memory.DestAlign, 1))
						memory.SetParamAlign(0, destination);
					if (memory.IsMemTransfer)
					{
						let source = Find(memory.GetOperand(1));
						if (source > Math.Max(memory.SourceAlign, 1))
							memory.SetParamAlign(1, source);
					}
				}
			}
			visited.Add(inst);
			if (!(inst is GetElementPtrInst) && !(inst is PHINode))
				continue;
			for (let use in inst.Uses)
			{
				let user = (Instruction)use.mUser;
				if (!inst.mType.IsPointer || ((user.mOpcode == .Store) && (use.OperandIndex != 1)))
					continue;
				if (!visited.Contains(user))
					work.Add(user);
			}
		}
		return true;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let assumptions = analyses.Get<AssumptionCache>(func);
		mEvolution = analyses.Get<ScalarEvolution>(func);
		mTree = analyses.Get<DominatorTree>(func);
		bool changed = false;
		for (int i < assumptions.Count)
		{
			let assume = assumptions.GetCall(i);
			for (int index < (assume?.NumOperandBundles ?? 0))
				changed |= Process(assume, index);
		}
		return changed ? PreservedAnalyses.CFG().Preserve<ScalarEvolution>() : .All();
	}
}
