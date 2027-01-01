// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: what scalars form a node, and with which operands
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.Transforms.Vectorize.SLPUtils;

namespace BeefLLVM.Transforms.Vectorize;

extension BoUpSLP
{
	const int cMaxPHINumOperands = 128;

	static int Combine(int a, int b) => ((a ^ (b &* 0x2545F4914F6CDD1D)) &* 0x100000001B3) &+ 0x1234567;
	static int HashOfObject(Object object) => (int)Internal.UnsafeCastToPtr(object);
	/// The kind of value in the sense of upstream's value IDs, which also tell opcodes.
	static int KindOf(Value value) => (value is Instruction) ? 1000000 + (int)OpcodeOf(value) : (value is ConstantExpr) ? 999999 : value.GetType().GetTypeId();

	/// Generates key/subkey pair for the given value to provide effective sorting of the values and better detection of the vectorizable values
	/// sequences. The keys/subkeys can be used for better sorting of the values themselves (keys) and in values subgroups (subkeys).
	public (int key, int subKey) GenerateKeySubkey(Value value, delegate int(int key, MemoryInst load) loadsSubkeyGenerator, bool allowAlternate)
	{
		int key = Combine(1, KindOf(value));
		int subKey = 0;
		let inst = value as Instruction;
		// Sort the loads by the distance between the pointers.
		if (IsOpcode(value, .Load))
		{
			key = Combine(Combine(HashOfObject(value.mType), (.)Opcode.Load), key);
			if (((MemoryInst)value).IsSimple)
				subKey = loadsSubkeyGenerator(key, (MemoryInst)value);
			else
				key = subKey = HashOfObject(value);
		}
		else if (IsVectorLikeInstWithConstOps(value))
		{
			// Sort extracts by the vector operands.
			if ((value is UndefValue) || (inst.mOpcode == .ExtractElement))
				key = 2;
			if (IsOpcode(value, .ExtractElement) && !IsUndefVector(inst.GetOperand(0)) && !(inst.GetOperand(1) is UndefValue))
				subKey = HashOfObject(inst.GetOperand(0));
		}
		else if (inst != null)
		{
			let opcode = (int)inst.mOpcode;
			subKey = Combine(7, opcode);
			// Sort other instructions just by the opcodes except for compares. For these also sort by the predicate kind.
			if ((inst.IsBinaryOp || inst.IsCast) && IsValidForAlternation(inst.mOpcode))
			{
				key = allowAlternate ? (inst.IsBinaryOp ? 1 : 0) : Combine(opcode, key);
				subKey = Combine(Combine(subKey, HashOfObject(inst.mType)), HashOfObject(inst.IsBinaryOp ? inst.mType : inst.GetOperand(0).mType));
				// For casts, look through the only operand to improve compile time.
				if (inst.IsCast)
				{
					let operand = GenerateKeySubkey(inst.GetOperand(0), loadsSubkeyGenerator, true);
					key = Combine(operand.key, key);
					subKey = Combine(operand.key, subKey);
				}
			}
			else if (let compare = inst as CmpInst)
			{
				var predicate = compare.mPredicate;
				if (compare.IsCommutative && (predicate.Inverse < predicate))
					predicate = predicate.Inverse;
				subKey = Combine(Combine(Combine(subKey, (.)predicate), (.)predicate.Swapped), HashOfObject(inst.GetOperand(0).mType));
			}
			else if (let call = inst as CallBase)
			{
				let id = VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary);
				if (VectorUtils.IsTriviallyVectorizable(id))
					subKey = Combine(subKey, (.)id);
				else if (SLPVectorVariants.HasMappings(call))
					subKey = Combine(subKey, HashOfObject(call.CalledFunction));
				else
				{
					key = Combine(HashOfObject(call), key);
					subKey = Combine(subKey, HashOfObject(call));
				}
				if (call.mBundles != null)
				{
					for (let bundle in call.mBundles)
						subKey = Combine(Combine(Combine(bundle.mBegin, bundle.mCount), bundle.mTag.GetHashCode()), subKey);
				}
			}
			else if (inst.mOpcode == .GetElementPtr)
				subKey = HashOfObject(((inst.NumOperands == 2) && (inst.GetOperand(1) is ConstantInt)) ? inst.GetOperand(0) : inst);
			// Do not try to vectorize instructions with potentially high cost.
			else if (inst.mOpcode.IsIntDivRem && !(inst.GetOperand(1) is ConstantInt))
				subKey = HashOfObject(inst);
			key = Combine(HashOfObject(inst.mParent), key);
		}
		return (key, subKey);
	}

	/// An operand of an alternate node that is supposed to be vectorized or free. Counts what a buildvector of it needs.
	bool IsAltOperandGathered(Span<Value> operand, Loop loop, HashSet<int> uniqueOpcodes, ref int nonInstCount, ref int undefCount, ref int extraShuffles)
	{
		if (AllConstant(operand) || (!IsSplat(operand) && AllSameBlock(operand) && AllSameType(operand) && GetSameOpcode(operand).IsValid))
			return false;
		let uniques = scope Dictionary<Value, int>();
		for (let value in operand)
		{
			if ((value is Constant) || IsOpcode(value, .ExtractElement) || IsVectorized(value) || ((loop != null) && loop.IsInvariant(value)))
			{
				if (value is UndefValue)
					undefCount++;
				continue;
			}
			let isNew = uniques.TryAdd(value, 0);
			// Found first duplicate - need to add shuffle.
			if (!isNew && (uniques[value] == 1))
				extraShuffles++;
			uniques[value]++;
			if (let inst = value as Instruction)
				uniqueOpcodes.Add((.)inst.mOpcode);
			else if (isNew)
				nonInstCount++;
		}
		for (let (value, count) in uniques)
		{
			if (!value.HasNUsesOrMore(count + 1))
				continue;
			bool isUsedInTree = false;
			for (let use in value.Uses)
				isUsedInTree |= IsVectorized(use.mUser) || uniques.ContainsKey(use.mUser);
			if (!isUsedInTree)
				return false;
		}
		return true;
	}

	/// Checks if the operands of an alternate node are worth it.
	bool AreAltOperandsProfitable(InstructionsState state, Span<Value> values)
	{
		let main = state.mMainOp;
		let type = main.mType;
		let opcodeMask = scope BitVector();
		GetAltInstrMask(values, type, state.AltOpcode, opcodeMask);
		// If this pattern is supported by the target then consider it profitable.
		if (mTarget.IsLegalAltInstr(GetWidenedType(type, values.Length), state.Opcode, state.AltOpcode, opcodeMask))
			return true;
		let numOperands = main.NumOperands;
		let operands = scope List<List<Value>>();
		defer { ClearAndDeleteItems!(operands); }
		for (int i < numOperands)
		{
			// Prepare the operand vector.
			let list = new List<Value>();
			operands.Add(list);
			for (let value in values)
				list.Add((value is PoisonValue) ? PoisonValue.Get(main.GetOperand(i).mType) : ((Instruction)value).GetOperand(i));
		}
		int undefCount = 0, extraShuffles = 0, nonInstCount = 0;
		if (numOperands == 2)
		{
			let first = operands[0], second = operands[1];
			// Try find best operands candidates.
			for (int i < values.Length - 1)
			{
				let best = FindBestRootPair(scope (Value first, Value second)[]((first[i], first[i + 1]), (first[i], second[i + 1]), (second[i], first[i + 1])));
				if (best == 1)
					Swap!(first[i + 1], second[i + 1]);
				else if (best == 2)
					Swap!(first[i], second[i]);
			}
			// Check that operands do not contain same values and create either perfect diamond match or shuffled match. Do not count same operands
			// twice.
			bool isRedundant = SameValues(first, second);
			if (!isRedundant && !AllConstant(first))
			{
				isRedundant = true;
				for (let value in first)
					isRedundant &= second.Contains(value);
				if (isRedundant)
					extraShuffles++;
			}
			if (isRedundant)
			{
				delete first;
				operands.RemoveAt(0);
			}
		}
		let loop = mLoops.GetLoop(main.mParent);
		let uniqueOpcodes = scope HashSet<int>();
		// Vectorize node, if:
		// 1. at least single operand is constant or splat.
		// 2. Operands have many loop invariants (the instructions are not loop invariants).
		// 3. At least single unique operands is supposed to vectorized.
		bool isAnyGathered = false;
		for (let operand in operands)
		{
			if (IsAltOperandGathered(operand, loop, uniqueOpcodes, ref nonInstCount, ref undefCount, ref extraShuffles))
			{
				isAnyGathered = true;
				break;
			}
		}
		if (!isAnyGathered)
			return true;
		// Do not vectorize node, if estimated number of vector instructions is more than estimated number of buildvector instructions. Number of
		// vector operands is number of vector instructions + number of vector instructions for operands (buildvectors). Number of buildvector
		// instructions is just number_of_operands * number_of_scalars.
		let numAltInsts = 3; // main + alt + shuffle.
		return (undefCount < (values.Length - 1) * numOperands) &&
			(uniqueOpcodes.Count + nonInstCount + extraShuffles + numAltInsts < numOperands * values.Length);
	}

	/// Builds the arguments types vector for the given call instruction with the given ID for the specified vector factor.
	void BuildIntrinsicArgTypes(CallBase call, IntrinsicID id, int vf, int minBitWidth, List<IRType> types)
	{
		for (int i < call.mNumArgs)
		{
			let type = call.GetOperand(i).mType;
			if ((id != .None) && VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i))
				types.Add(type);
			else
				types.Add(GetWidenedType(((id != .None) && (minBitWidth > 0)) ? type.mContext.GetInt(minBitWidth) : type, vf));
		}
	}

	/// Calculates the costs of vectorized intrinsic (if possible) and vectorized function (if possible) calls. Returns invalid cost for the
	/// corresponding calls, if they cannot be vectorized/will be scalarized.
	(InstructionCost intrinsic, InstructionCost library) GetVectorCallCosts(CallBase call, IRType vectorType, Span<IRType> types)
	{
		let func = SLPVectorVariants.GetVectorizedFunction(call, GetNumElements(vectorType));
		var libraryCost = InstructionCost.Invalid;
		// Calculate the cost of the vector library call. If the corresponding vector call is cheaper, return its cost.
		if (!call.IsNoBuiltin && (func != null))
			libraryCost = mTarget.GetCallInstrCost(null, vectorType, types, .RecipThroughput);
		let id = VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary);
		// A call of a function that is no intrinsic would be scalarized.
		if (id == .None)
			return (.Invalid, libraryCost);
		// Calculate the cost of the vector intrinsic call.
		let limit = libraryCost.IsValid ? libraryCost : 10000;
		var cost = mTarget.GetIntrinsicCostWithLimit(id, vectorType, types, call.mFlags, limit, .RecipThroughput);
		if (cost > limit)
			cost = .Invalid;
		return (cost, libraryCost);
	}

	/// How the scalars could be vectorized: with this state only. For loads and stores, gives their order and pointers.
	EntryState GetScalarsVectorizationState(InstructionsState state, Span<Value> values, bool isScatterUser, List<int32> order, List<Value> pointers)
	{
		let main = state.mMainOp;
		let opcode = state.IsAltShuffle ? Opcode.ShuffleVector : state.Opcode;
		switch (opcode)
		{
		case .PHI:
			// Too many operands - gather, most probably won't be vectorized.
			if (((PHINode)main).NumIncoming > cMaxPHINumOperands)
				return .NeedToGather;
			// Check for terminator values (e.g. invoke).
			for (let value in values)
			{
				let phi = value as PHINode;
				if (phi == null)
					continue;
				for (int i < phi.NumIncoming)
				{
					let inst = phi.GetIncomingValue(i) as Instruction;
					if ((inst != null) && inst.IsTerminator)
						return .NeedToGather;
				}
			}
			return .Vectorize;
		case .ExtractElement, .ExtractValue:
			if (opcode == .ExtractElement)
			{
				for (let value in values)
				{
					if (!IsOpcode(value, .ExtractElement) || IsVectorized(((Instruction)value).GetOperand(0)))
						return .NeedToGather;
				}
			}
			let canReuse = CanReuseExtract(values, order);
			// FIXME: Vectorizing is not supported yet for non-power-of-2 ops (and non-full registers).
			return (HasFullVectorsOrPowerOf2(main.mType, values.Length) && (canReuse || !order.IsEmpty)) ? .Vectorize : .NeedToGather;
		case .InsertElement:
			// Check that we have a buildvector and not a shuffle of 2 or more different vectors.
			let sources = scope HashSet<Value>();
			for (let value in values)
			{
				if (value is PoisonValue)
					return .NeedToGather;
				sources.Add(((Instruction)value).GetOperand(0));
			}
			int numOthers = 0;
			for (let value in values)
			{
				if (!sources.Contains(value))
					numOthers++;
				// The last insertelement can have multiple uses.
				else if (!value.HasOneUse)
					return .NeedToGather;
			}
			// Found 2nd source vector - cancel.
			return (numOthers >= 2) ? .NeedToGather : .Vectorize;
		case .Load:
			let loads = CanVectorizeLoads(values, main, order, pointers);
			switch (loads)
			{
			case .Vectorize:
				return .Vectorize;
			case .CompressVectorize, .ScatterVectorize:
				if (!mIsGraphTransformMode && !mTree.IsEmpty)
				{
					// Delay slow vectorized nodes for better vectorization attempts.
					mLoadEntriesToVectorize.Add(mTree.Count);
					return .NeedToGather;
				}
				return IsGatheredLoadsNode(values) ? .NeedToGather : ((loads == .CompressVectorize) ? .CompressVectorize : .ScatterVectorize);
			default:
				RegisterNonVectorizableLoads(values);
				return .NeedToGather;
			}
		case .ZExt, .SExt, .FPToUI, .FPToSI, .FPExt, .PtrToInt, .IntToPtr, .SIToFP, .UIToFP, .Trunc, .FPTrunc, .BitCast:
			let sourceType = main.GetOperand(0).mType;
			for (let value in values)
			{
				if (value is PoisonValue)
					continue;
				let type = ((Instruction)value).GetOperand(0).mType;
				if ((type != sourceType) || !IsValidElementType(type))
					return .NeedToGather;
			}
			return .Vectorize;
		case .ICmp, .FCmp:
			// Check that all of the compares have the same predicate.
			let predicate = ((CmpInst)main).mPredicate;
			for (let value in values)
			{
				if (value is PoisonValue)
					continue;
				let compare = (CmpInst)value;
				if (((compare.mPredicate != predicate) && (compare.mPredicate != predicate.Swapped)) || (compare.GetOperand(0).mType != main.GetOperand(0).mType))
					return .NeedToGather;
			}
			return .Vectorize;
		case .Select, .FNeg, .Add, .FAdd, .Sub, .FSub, .Mul, .FMul, .UDiv, .SDiv, .FDiv, .URem, .SRem, .FRem, .Shl, .LShr, .AShr, .And, .Or, .Xor,
			.Freeze:
			return HasUnsafeFPOperation(main, values, true) ? .NeedToGather : .Vectorize;
		case .GetElementPtr:
			return CanVectorizeGEPs((GetElementPtrInst)main, values, isScatterUser) ? .Vectorize : .NeedToGather;
		case .Store:
			// Check if the stores are consecutive or if we need to swizzle them.
			let type = main.GetOperand(0).mType;
			// Avoid types that are padded when being allocated as scalars, while being packed together in a vector (such as i1).
			if (mLayout.SizeInBits(type) != mLayout.AllocSize(type) * 8)
				return .NeedToGather;
			// Make sure all stores in the bundle are simple - we can't vectorize atomic or volatile stores.
			for (let value in values)
			{
				if (!((MemoryInst)value).IsSimple)
					return .NeedToGather;
				pointers.Add(((MemoryInst)value).Pointer);
			}
			// Check the order of pointer operands.
			if (PointerDistance.SortPtrAccesses(pointers, type, mLayout, mEvolution, order))
			{
				let (pointer0, pointerN) = EndsOf(pointers, order);
				// Check that the sorted pointer operands are consecutive.
				if (PointersDiff(type, pointer0, pointerN).Value == values.Length - 1)
					return .Vectorize;
			}
			return .NeedToGather;
		case .Call:
			return (!HasUnsafeFPOperation(main, values, false) && CanVectorizeCalls((CallBase)main, values)) ? .Vectorize : .NeedToGather;
		case .ShuffleVector:
			// Vectors as elements can support non alternate shuffle. If this is not an alternate sequence of opcode like add-sub then do not vectorize
			// this instruction.
			if (!state.IsAltShuffle)
				return (mOptions.mReVec && (GetShufflevectorNumGroups(values) != 0)) ? .Vectorize : .NeedToGather;
			return (mOptions.mSkipEarlyProfitabilityCheck || AreAltOperandsProfitable(state, values)) ? .Vectorize : .NeedToGather;
		default:
			return .NeedToGather;
		}
	}

	/// All loads are in the nodes that were built for gathered loads.
	bool IsGatheredLoadsNode(Span<Value> values)
	{
		if (!mGatheredLoadsEntriesFirst.HasValue)
			return false;
		for (let value in values)
		{
			bool isFound = value is PoisonValue;
			for (let entry in GetTreeEntries(value))
				isFound |= entry.mIdx >= mGatheredLoadsEntriesFirst.Value;
			if (!isFound)
				return false;
		}
		return true;
	}

	bool HasUnsafeFPOperation(Instruction main, Span<Value> values, bool onlyBinary)
	{
		if (!main.mType.IsFloatingPoint || !mTarget.IsFPVectorizationPotentiallyUnsafe)
			return false;
		for (let value in values)
		{
			let inst = value as Instruction;
			if ((inst != null) && (!onlyBinary || inst.IsBinaryOp) && !inst.IsFast)
				return true;
		}
		return false;
	}

	bool CanVectorizeGEPs(GetElementPtrInst main, Span<Value> values, bool isScatterUser)
	{
		// We don't combine GEPs with complicated (nested) indexing.
		for (let value in values)
		{
			if ((value is GetElementPtrInst) && (((GetElementPtrInst)value).NumOperands != 2))
				return false;
		}
		let indexType = main.GetOperand(1).mType;
		for (let value in values)
		{
			// We can't combine several GEPs into one vector if they operate on different types.
			if (let expression = value as ConstantExpr)
			{
				if ((expression.mOpcode == .GetElementPtr) && (expression.mSourceType != main.mSourceType))
					return false;
			}
			let gep = value as GetElementPtrInst;
			if (gep == null)
				continue;
			if (gep.mSourceType != main.mSourceType)
				return false;
			// We don't combine GEPs with non-constant indexes.
			let index = gep.GetOperand(1);
			if (!isScatterUser && !(index is ConstantInt))
				return false;
			if ((index.mType != indexType) && ((isScatterUser && !(index is ConstantInt)) ||
				((int)index.mType.ScalarType.BitWidth > mLayout.IndexBits(gep.mType.AddressSpace))))
				return false;
		}
		return true;
	}

	/// Check if the calls are all to the same vectorizable intrinsic or library function.
	bool CanVectorizeCalls(CallBase main, Span<Value> values)
	{
		let id = VectorUtils.GetVectorIntrinsicIDForCall(main, mLibrary);
		let vectorFunc = SLPVectorVariants.GetVectorizedFunction(main, values.Length);
		if ((vectorFunc == null) && !VectorUtils.IsTriviallyVectorizable(id))
			return false;
		for (let value in values)
		{
			let call = value as CallBase;
			if ((call == null) || (call.mOpcode != .Call) || (call.CalledFunction != main.CalledFunction) ||
				(VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary) != id) ||
				((vectorFunc != null) && (SLPVectorVariants.GetVectorizedFunction(call, values.Length) != vectorFunc)) || !main.HasIdenticalBundleSchema(call))
				return false;
			for (int i < main.mNumArgs)
			{
				// Some intrinsics have scalar arguments and should be same in order for them to be vectorized.
				if (VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i) && (main.GetOperand(i) != call.GetOperand(i)))
					return false;
			}
			// Verify that the bundle operands are identical between the two calls.
			if (main.mBundles != null)
			{
				for (let bundle in main.mBundles)
				{
					for (int i < bundle.mCount)
					{
						if (main.GetOperand(bundle.mBegin + i) != call.GetOperand(bundle.mBegin + i))
							return false;
					}
				}
			}
		}
		let types = scope List<IRType>();
		BuildIntrinsicArgTypes(main, id, values.Length, 0, types);
		let costs = GetVectorCallCosts(main, GetWidenedType(main.mType, values.Length), types);
		return costs.intrinsic.IsValid || costs.library.IsValid;
	}

	/// Allows to correctly handle operands of the phi nodes based on the main phi order of incoming basic blocks/values.
	void BuildPHIOperands(PHINode main, Span<Value> phis, List<List<Value>> operands)
	{
		let count = main.NumIncoming;
		let poison = PoisonValue.Get(main.mType);
		for (int i < count)
		{
			let list = new List<Value>();
			operands.Add(list);
			let isReachable = mDominators.IsReachable(main.GetIncomingBlock(i));
			for (int j < phis.Length)
				list.Add(isReachable ? null : poison);
		}
		if (count <= 4)
		{
			for (int i < count)
			{
				let block = main.GetIncomingBlock(i);
				if (!mDominators.IsReachable(block))
					continue;
				// Prepare the operand vector.
				for (int j < phis.Length)
				{
					let phi = phis[j] as PHINode;
					if (phi == null)
						operands[i][j] = phis[j];
					else
						operands[i][j] = (phi.GetIncomingBlock(i) == block) ? phi.GetIncomingValue(i) : phi.GetValueFor(block);
				}
			}
			return;
		}
		let first = scope Dictionary<BasicBlock, int>();
		for (int i < count)
		{
			let block = main.GetIncomingBlock(i);
			if (mDominators.IsReachable(block))
				first.TryAdd(block, i);
		}
		for (int j < phis.Length)
		{
			let phi = phis[j] as PHINode;
			if (phi == null)
			{
				for (int i < count)
					operands[i][j] = phis[j];
				continue;
			}
			for (int i < phi.NumIncoming)
			{
				let block = phi.GetIncomingBlock(i);
				if (block == main.GetIncomingBlock(i))
				{
					if (!(operands[i][j] is PoisonValue))
						operands[i][j] = phi.GetIncomingValue(i);
				}
				else if (first.TryGetValue(block, let index))
					operands[index][j] = phi.GetIncomingValue(i);
			}
		}
		// The same block several times has the same values.
		for (int i < count)
		{
			if (first.TryGetValue(main.GetIncomingBlock(i), let index) && (index != i))
				Assign(operands[i], operands[index]);
		}
	}

	/// Returns main/alternate instructions for the given values. Unlike GetSameOpcode supports non-compatible instructions for better
	/// SplitVectorize node support. These are the first main/alt instructions, if only poisons and instruction with only 2 opcodes exists, and
	/// null otherwise.
	public static (Instruction main, Instruction alt) GetMainAltOpsNoStateVL(Span<Value> values)
	{
		Instruction main = null, alt = null;
		for (let value in values)
		{
			if (value is PoisonValue)
				continue;
			let inst = value as Instruction;
			if (inst == null)
				return (null, null);
			if (main == null)
				main = inst;
			else if (main.mOpcode == inst.mOpcode)
			{
				if (inst.mParent != main.mParent)
					return (null, null);
			}
			else if (alt == null)
				alt = inst;
			else if ((alt.mOpcode != inst.mOpcode) || (inst.mParent != alt.mParent))
				return (null, null);
		}
		return (alt == null) ? (null, null) : (main, alt);
	}

	static bool IsInstructionOrPoison(Value value) => (value is Instruction) || (value is PoisonValue);

	/// Checks that every instruction appears once in the list and if not, packs them, building the mask of reuses and mutating the list. The list
	/// of unique scalars is extended by poison values to the whole register size. Returns false if the list could not be uniquified, in which case
	/// it is unchanged and the mask is empty.
	bool TryToFindDuplicates(List<Value> values, List<int32> reuses, InstructionsState state, EdgeInfo user, bool tryPad = false)
	{
		// Check that every instruction appears once in this bundle.
		let uniqueValues = scope List<Value>();
		let positions = scope Dictionary<Value, int32>();
		for (let value in values)
		{
			if (IsConstant(value))
			{
				// Constants are always considered distinct, even if the same constant appears multiple times.
				reuses.Add((value is PoisonValue) ? cPoison : (.)uniqueValues.Count);
				uniqueValues.Add(value);
				continue;
			}
			let isNew = positions.TryAdd(value, (.)uniqueValues.Count);
			reuses.Add(positions[value]);
			if (isNew)
				uniqueValues.Add(value);
		}
		// Easy case: the list has unique values and a "natural" size
		let count = uniqueValues.Count;
		let isFull = HasFullVectorsOrPowerOf2(GetValueType(uniqueValues[0]), count);
		if ((count == values.Count) && (mOptions.mVectorizeNonPowerOf2 || isFull))
		{
			reuses.Clear();
			return true;
		}
		// FIXME: Reshuffing scalars is not supported yet for non-power-of-2 ops.
		if (((user.mUserTE != null) && HasNonWholeRegisterOrNonPowerOf2Vec(user.mUserTE)) ||
			!HasFullVectorsOrPowerOf2(GetValueType(values[0]), values.Count))
		{
			reuses.Clear();
			return false;
		}
		bool isOneValue = positions.Count == 1;
		if (isOneValue)
		{
			for (let value in uniqueValues)
				isOneValue &= (value is UndefValue) || !IsConstant(value);
		}
		if ((count > 1) && isFull && !isOneValue)
		{
			Assign(values, uniqueValues);
			return true;
		}
		if (!tryPad || (positions.Count <= 1) || (count <= 1) || ((state.mMainOp is CallBase) && state.mMainOp.MayHaveSideEffects) || state.mMainOp.IsTerminator || state.mMainOp.IsEHPad ||
			(!state.AreInstructionsWithCopyableElements && !All(uniqueValues, => IsInstructionOrPoison)))
		{
			reuses.Clear();
			return false;
		}
		// Find the number of elements, which forms full vectors.
		let fullCount = Math.Min(GetFullVectorNumberOfElements(uniqueValues[0].mType, count), values.Count);
		if (fullCount == values.Count)
		{
			// We ended up with the same size after removing duplicates and upgrading the resulting vector size to a "nice size". Just keep the initial
			// list then.
			reuses.Clear();
			return true;
		}
		// Pad unique values with poison to grow the vector to a "nice" size
		while (uniqueValues.Count < fullCount)
			uniqueValues.Add(PoisonValue.Get(uniqueValues[0].mType));
		// Check that extended with poisons/copyable operations are still valid for vectorization (div/rem are not allowed).
		let main = state.mMainOp;
		if (!state.AreInstructionsWithCopyableElements ? !GetSameOpcode(uniqueValues).IsValid : (state.IsMulDivLikeOp && (main.mOpcode.IsIntDivRem ||
			(main.mOpcode == .FDiv) || (main.mOpcode == .FRem) || (main is CallBase))))
		{
			reuses.Clear();
			return false;
		}
		Assign(values, uniqueValues);
		return true;
	}

	/// All values are poison or scalars of the entry.
	static bool IsSubsetOf(Span<Value> values, TreeEntry entry)
	{
		for (let value in values)
		{
			if (!(value is PoisonValue) && !entry.mScalars.Contains(value))
				return false;
		}
		return true;
	}

	static int CountUnique(List<Value> values)
	{
		let set = scope HashSet<Value>();
		for (let value in values)
			set.Add(value);
		return set.Count;
	}

	static bool IsCompatibleForSplit(InstructionsState state)
	{
		let main = state.mMainOp, alt = state.mAltOp;
		return (main.IsBinaryOp && alt.IsBinaryOp && (state.IsShiftOp || state.IsBitwiseLogicOp || state.IsAddSubLikeOp || state.IsMulDivLikeOp)) ||
			(main.IsCast && alt.IsCast) || (main.IsUnaryOp && alt.IsUnaryOp);
	}

	/// Checks if the node can be split into the main and the alternate instructions, and gives these and their order.
	public bool CanBuildSplitNode(Span<Value> values, InstructionsState state, List<Value> op1, List<Value> op2, List<int32> order)
	{
		let count = values.Length;
		if ((count <= 4) || mTarget.PreferAlternateOpcodeVectorization || !mOptions.mSplitAlternateInstructions)
			return false;
		// Check if this is a duplicate of another split entry.
		for (let entry in GetSplitTreeEntries(state.mMainOp))
		{
			if (entry.IsSame(values) || IsSubsetOf(values, entry))
				return false;
		}
		FillMask(order, count, (.)count);
		let indices1 = scope BitVector(count);
		for (int i < count)
		{
			let inst = values[i] as Instruction;
			bool isFirst = inst == null;
			if (!isFirst)
				isFirst = (state.AltOpcode != state.Opcode) ? IsMainInstruction(inst, state.mMainOp, state.mAltOp) :
					!IsAlternateInstruction(inst, state.mMainOp, state.mAltOp);
			if (isFirst)
			{
				op1.Add(values[i]);
				indices1.Add(i);
			}
			else
				op2.Add(values[i]);
		}
		let type = GetValueType(values[0]);
		let vectorType = GetWidenedType(type, count);
		let opcode0 = state.Opcode, opcode1 = state.AltOpcode;
		let opcodeMask = scope BitVector();
		GetAltInstrMask(values, type, opcode1, opcodeMask);
		// Enable split node, only if all nodes do not form legal alternate instruction (like X86 addsub).
		if ((CountUnique(op1) <= 1) || (CountUnique(op2) <= 1) || mTarget.IsLegalAltInstr(vectorType, opcode0, opcode1, opcodeMask) ||
			!HasFullVectorsOrPowerOf2(op1[0].mType, op1.Count) || !HasFullVectorsOrPowerOf2(op2[0].mType, op2.Count))
			return false;
		// Enable split node, only if all nodes are power-of-2/full registers.
		int position1 = 0, position2 = op1.Count;
		for (int i < count)
			order[indices1[i] ? position1++ : position2++] = (.)i;
		if (IsIdentityOrder(order))
			order.Clear();
		let mask = scope List<int32>();
		if (!order.IsEmpty)
			InversePermutation(order, mask);
		let numParts = mTarget.GetNumberOfParts(vectorType);
		let type1 = GetWidenedType(type, op1.Count), type2 = GetWidenedType(type, op2.Count);
		// Check non-profitable single register ops, which better to be represented as alternate ops.
		if (numParts >= count)
			return false;
		let kind = TargetCostKind.RecipThroughput;
		let insertCost = ShuffleCost(.InsertSubvector, vectorType, default, kind, op1.Count, type2);
		let newShuffleCost = ShuffleCost(.PermuteTwoSrc, GetWidenedType(type, Math.Max(op1.Count, op2.Count)), mask, kind);
		if (!state.IsCmpOp && (numParts <= 1) && (mask.IsEmpty || (insertCost >= newShuffleCost)))
			return false;
		if (!IsCompatibleForSplit(state))
			return true;
		let originalMask = scope List<int32>();
		for (int i < count)
			originalMask.Add((values[i] is PoisonValue) ? cPoison : (.)(i + (indices1[i] ? 0 : count)));
		let originalCost = mTarget.GetArithmeticInstrCost(opcode0, vectorType, kind) + mTarget.GetArithmeticInstrCost(opcode1, vectorType, kind) +
			ShuffleCost(.PermuteTwoSrc, vectorType, originalMask, kind);
		let isStoreTree = !mTree.IsEmpty && mTree[0].HasOpcode(.Store);
		let newCost = mTarget.GetArithmeticInstrCost(opcode0, type1, kind) + mTarget.GetArithmeticInstrCost(opcode1, type2, kind) + insertCost +
			(isStoreTree ? newShuffleCost : 0);
		// If not profitable to split - exit.
		return newCost < originalCost;
	}
}
