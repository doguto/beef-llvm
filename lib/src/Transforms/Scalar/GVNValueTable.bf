// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of GVNPass::ValueTable and GVNPass::LeaderMap in llvm/lib/Transforms/Scalar/GVN.cpp. Numbers that depend on
// MemorySSA are left out: upstream 22.1.8 has the code, but nothing turns it on (setMemorySSA leaves IsMSSAEnabled false).
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Scalar;

/// Which values with a number are available where. Several may be, each in the blocks that its block dominates.
class GVNLeaders
{
	struct Node
	{
		public Value mValue;
		public BasicBlock mBlock;
		/// The next one with the same number, or -1.
		public int32 mNext;
	}

	List<Node> mNodes = new .() ~ delete _;
	Dictionary<uint32, int32> mHeads = new .() ~ delete _;

	public struct Enumerator : IEnumerator<(Value value, BasicBlock block)>
	{
		GVNLeaders mLeaders;
		int32 mIndex;

		public this(GVNLeaders leaders, int32 index)
		{
			mLeaders = leaders;
			mIndex = index;
		}

		public Self GetEnumerator() => this;

		public Result<(Value value, BasicBlock block)> GetNext() mut
		{
			if (mIndex == -1)
				return .Err;
			let node = mLeaders.mNodes[mIndex];
			mIndex = node.mNext;
			return .Ok((node.mValue, node.mBlock));
		}
	}

	public Enumerator Get(uint32 number) => .(this, mHeads.TryGetValue(number, let first) ? first : -1);

	public void Clear()
	{
		mNodes.Clear();
		mHeads.Clear();
	}

	/// The first one stays first, others go right behind it.
	public void Insert(uint32 number, Value value, BasicBlock block)
	{
		var node = Node() { mValue = value, mBlock = block, mNext = -1 };
		let index = (int32)mNodes.Count;
		if (mHeads.TryGetValue(number, let head))
		{
			node.mNext = mNodes[head].mNext;
			mNodes[head].mNext = index;
		}
		else
			mHeads[number] = index;
		mNodes.Add(node);
	}

	public void Erase(uint32 number, Instruction inst, BasicBlock block)
	{
		int32 previous = -1;
		int32 current = mHeads.TryGetValue(number, let head) ? head : -1;
		while ((current != -1) && ((mNodes[current].mValue != inst) || (mNodes[current].mBlock != block)))
		{
			previous = current;
			current = mNodes[current].mNext;
		}
		if (current == -1)
			return;
		let next = mNodes[current].mNext;
		if (previous != -1)
			mNodes[previous].mNext = next;
		else if (next != -1)
			mHeads[number] = next;
		else
			mHeads.Remove(number);
	}
}

/// Gives values a number, so that values with the same number are equal. 0 stands for none.
class GVNValueTable
{
	/// An operation on numbers.
	class Expression
	{
		/// The opcode, for comparisons with the predicate, see EncodeCompare.
		public int32 mOpcode;
		public bool mIsCommutative;
		/// The result type, or for GEPs that are not a sum of offsets, the source type.
		public IRType mType;
		/// Numbers of the operands, followed by constants such as indices.
		public List<uint32> mArgs = new .(4) ~ delete _;
		/// For calls: those of the function, the result and the parameters.
		public List<AttributeSet> mAttributes ~ delete _;

		public this(Opcode opcode, IRType type)
		{
			mOpcode = (.)opcode;
			mType = type;
		}

		public Expression Copy()
		{
			let copy = new Expression(default, mType) { mOpcode = mOpcode, mIsCommutative = mIsCommutative };
			copy.mArgs.AddRange(mArgs);
			if (mAttributes != null)
			{
				copy.mAttributes = new .();
				copy.mAttributes.AddRange(mAttributes);
			}
			return copy;
		}
	}

	/// Compares expressions by content.
	struct Key : IHashable
	{
		public Expression mExpr;

		public this(Expression expr) { mExpr = expr; }

		static AttributeSet GetSet(List<AttributeSet> sets, int index) => ((sets != null) && (index < sets.Count)) ? sets[index] : null;

		public static bool operator==(Self a, Self b)
		{
			let exprA = a.mExpr, exprB = b.mExpr;
			if ((exprA.mOpcode != exprB.mOpcode) || (exprA.mType != exprB.mType) || (exprA.mArgs.Count != exprB.mArgs.Count))
				return false;
			for (int i < exprA.mArgs.Count)
			{
				if (exprA.mArgs[i] != exprB.mArgs[i])
					return false;
			}
			// There must be attributes that hold for both.
			for (int i < Math.Max(exprA.mAttributes?.Count ?? 0, exprB.mAttributes?.Count ?? 0))
			{
				let setA = GetSet(exprA.mAttributes, i), setB = GetSet(exprB.mAttributes, i);
				if ((setA != setB) && !AttributeSet.Intersect(exprA.mType.mContext, setA, setB, ?))
					return false;
			}
			return true;
		}

		public int GetHashCode()
		{
			int hash = (int)Internal.UnsafeCastToPtr(mExpr.mType) >> 4;
			hash = hash &* 31 &+ mExpr.mOpcode;
			for (let arg in mExpr.mArgs)
				hash = (hash ^ (hash >> 27)) &* 0x9E3779B97F4A7C1 &+ arg;
			return hash;
		}
	}

	struct Translation : IHashable
	{
		public uint32 mNumber;
		public BasicBlock mPred;

		public this(uint32 number, BasicBlock pred)
		{
			mNumber = number;
			mPred = pred;
		}

		public static bool operator==(Self a, Self b) => (a.mNumber == b.mNumber) && (a.mPred == b.mPred);
		public int GetHashCode() => ((int)Internal.UnsafeCastToPtr(mPred) >> 4) * 37 + mNumber;
	}

	readonly AAResults mAA;
	readonly DominatorTree mTree;
	/// Null if not used.
	readonly MemoryDependence mDependence;
	readonly GVNLeaders mLeaders;

	Dictionary<Value, uint32> mNumbers = new .() ~ delete _;
	Dictionary<Key, uint32> mExprNumbers = new .() ~ delete _;
	List<Expression> mExpressions = new .() ~ DeleteContainerAndItems!(_);
	/// Index in mExpressions for each number. Like upstream, the first expression counts as none.
	List<int32> mExprIndices = new .() ~ delete _;
	Dictionary<uint32, PHINode> mPhis = new .() ~ delete _;
	Dictionary<Translation, uint32> mTranslations = new .() ~ delete _;
	uint32 mNext = 1;

	public this(AAResults aa, DominatorTree tree, MemoryDependence dependence, GVNLeaders leaders)
	{
		mAA = aa;
		mTree = tree;
		mDependence = dependence;
		mLeaders = leaders;
	}

	/// Numbers from here on are not in use.
	public uint32 NextNumber => mNext;

	public void Clear()
	{
		mNumbers.Clear();
		mExprNumbers.Clear();
		ClearAndDeleteItems!(mExpressions);
		mExprIndices.Clear();
		mPhis.Clear();
		mTranslations.Clear();
		mNext = 1;
	}

	/// 0 if the value has none.
	public uint32 Get(Value value) => mNumbers.TryGetValue(value, let number) ? number : 0;

	public void Add(Value value, uint32 number)
	{
		mNumbers.TryAdd(value, number);
		if (let phi = value as PHINode)
			mPhis[number] = phi;
	}

	/// Has to be called before a value is erased.
	public void Erase(Value value)
	{
		if (mNumbers.GetAndRemove(value) case .Ok(let pair))
		{
			if (value is PHINode)
				mPhis.Remove(pair.value);
		}
	}

	uint32 AddNew(Value value)
	{
		mNumbers[value] = mNext;
		return mNext++;
	}

	static int32 EncodeCompare(Opcode opcode, CmpPredicate predicate) => ((int32)opcode << 8) | (int32)predicate;

	static CmpPredicate SwapArgs(Expression expr, CmpPredicate predicate)
	{
		if (expr.mArgs[0] <= expr.mArgs[1])
			return predicate;
		Swap!(expr.mArgs[0], expr.mArgs[1]);
		return predicate.Swapped;
	}

	Expression CreateCompare(Opcode opcode, CmpPredicate predicate, Value a, Value b)
	{
		let expr = new Expression(opcode, a.mType.WithScalarType(a.Context.Int1Type)) { mIsCommutative = true };
		expr.mArgs.Add(GetOrAdd(a));
		expr.mArgs.Add(GetOrAdd(b));
		expr.mOpcode = EncodeCompare(opcode, SwapArgs(expr, predicate));
		return expr;
	}

	void AddOperands(Expression expr, Instruction inst)
	{
		for (int i < inst.NumOperands)
			expr.mArgs.Add(GetOrAdd(inst.GetOperand(i)));
	}

	Expression Create(Instruction inst)
	{
		if (let compare = inst as CmpInst)
			return CreateCompare(inst.mOpcode, compare.mPredicate, inst.GetOperand(0), inst.GetOperand(1));
		let expr = new Expression(inst.mOpcode, inst.mType);
		let call = inst as CallBase;
		if (InstCast.IsGCRelocateInst(inst))
		{
			expr.mArgs.Add(GetOrAdd(inst.GetOperand(0)));
			expr.mArgs.Add(GetOrAdd(call.GetRelocated(1)));
			expr.mArgs.Add(GetOrAdd(call.GetRelocated(2)));
		}
		else
			AddOperands(expr, inst);
		if (inst.IsCommutative)
		{
			if (expr.mArgs[0] > expr.mArgs[1])
				Swap!(expr.mArgs[0], expr.mArgs[1]);
			expr.mIsCommutative = true;
		}
		if (inst.mOpcode == .InsertValue)
			AddIndices(expr, (.)inst);
		else if (let shuffle = inst as ShuffleVectorInst)
		{
			for (let lane in shuffle.mMask)
				expr.mArgs.Add((.)lane);
		}
		else if (call != null)
		{
			expr.mAttributes = new .();
			expr.mAttributes.Add(call.mAttributes.mFn);
			expr.mAttributes.Add(call.mAttributes.mRet);
			expr.mAttributes.AddRange(call.mAttributes.mParams);
		}
		return expr;
	}

	static void AddIndices(Expression expr, ValueIndexInst inst)
	{
		for (let index in inst.mIndices)
			expr.mArgs.Add((.)index);
	}

	Expression CreateExtract(ValueIndexInst inst)
	{
		// The result of an operation with overflow is the same as that of the plain one.
		let overflow = inst.GetOperand(0) as CallBase;
		if ((overflow != null) && (inst.mIndices.Count == 1) && (inst.mIndices[0] == 0) && InstCast.IsWithOverflowInst(overflow))
		{
			let expr = new Expression(overflow.IntrinsicBinaryOp, inst.mType);
			expr.mArgs.Add(GetOrAdd(overflow.GetOperand(0)));
			expr.mArgs.Add(GetOrAdd(overflow.GetOperand(1)));
			return expr;
		}
		let expr = new Expression(inst.mOpcode, inst.mType);
		AddOperands(expr, inst);
		AddIndices(expr, inst);
		return expr;
	}

	Expression CreateGEP(GetElementPtrInst gep)
	{
		let layout = gep.Module.mDataLayout;
		let width = layout.IndexBits(gep.mType.ScalarType.AddressSpace);
		let context = gep.Context;
		let indexType = context.GetInt(width);
		let offsets = scope List<(Value index, APInt scale)>();
		var offset = APInt(width, 0);
		GEPOperator.Match(gep, let op);
		if (!op.CollectOffset(layout, offsets, ref offset))
		{
			let expr = new Expression(gep.mOpcode, gep.mSourceType);
			AddOperands(expr, gep);
			return expr;
		}
		// The pointer, then pairs of index and scale, then the constant offset if there is any.
		let expr = new Expression(gep.mOpcode, null);
		expr.mArgs.Add(GetOrAdd(op.Pointer));
		for (let term in offsets)
		{
			expr.mArgs.Add(GetOrAdd(term.index));
			expr.mArgs.Add(GetOrAdd(context.GetInt(indexType, term.scale)));
		}
		if (!offset.IsZero)
			expr.mArgs.Add(GetOrAdd(context.GetInt(indexType, offset)));
		return expr;
	}

	/// Takes ownership. isNew tells whether no equal expression had a number.
	uint32 Assign(Expression expr, out bool isNew)
	{
		isNew = false;
		if (mExprNumbers.TryGetValue(.(expr), let number))
		{
			delete expr;
			return number;
		}
		isNew = true;
		while (mExprIndices.Count <= mNext)
			mExprIndices.Add(0);
		mExprIndices[mNext] = (.)mExpressions.Count;
		mExpressions.Add(expr);
		mExprNumbers[.(expr)] = mNext;
		return mNext++;
	}

	uint32 AddCall(CallBase call)
	{
		// A coroutine may continue on another thread, and convergent calls depend on the control flow around them.
		if (call.Func.IsPresplitCoroutine || call.IsConvergent)
			return AddNew(call);
		let effects = mAA.GetEffects(call);
		if (effects.DoesNotAccessMemory)
			return mNumbers[call] = Assign(Create(call), ?);
		if (!effects.OnlyReadsMemory || (mDependence == null))
			return AddNew(call);

		let number = Assign(Create(call), let isNew);
		if (isNew)
			return mNumbers[call] = number;
		// There is an equal call. This one gives the same if it depends on it alone.
		CallBase same = null;
		let local = mDependence.GetDependency(call);
		if (local.IsDef)
			same = AsCall(local.mInst);
		else if (local.IsNonLocal)
		{
			for (let entry in mDependence.GetNonLocalCallDependency(call))
			{
				if (entry.mResult.IsNonLocal)
					continue;
				let other = (entry.mResult.IsDef && (same == null)) ? AsCall(entry.mResult.mInst) : null;
				if ((other == null) || !mTree.ProperlyDominates(entry.mBlock, call.mParent))
				{
					same = null;
					break;
				}
				same = other;
			}
		}
		if ((same == null) || (same.mNumArgs != call.mNumArgs))
			return AddNew(call);
		for (int i < call.mNumArgs)
		{
			if (GetOrAdd(call.GetOperand(i)) != GetOrAdd(same.GetOperand(i)))
				return AddNew(call);
		}
		return mNumbers[call] = GetOrAdd(same);
	}

	static CallBase AsCall(Instruction inst) => (inst.mOpcode == .Call) ? (CallBase)inst : null;

	/// The number of a value, a new one if there is no equal value yet.
	public uint32 GetOrAdd(Value value)
	{
		if (mNumbers.TryGetValue(value, let known))
			return known;
		let inst = value as Instruction;
		if (inst == null)
			return AddNew(value);
		Expression expr;
		switch (inst.mOpcode)
		{
		case .Call: return AddCall((.)inst);
		case .GetElementPtr: expr = CreateGEP((.)inst);
		case .ExtractValue: expr = CreateExtract((.)inst);
		case .PHI:
			mPhis[mNext] = (.)inst;
			return AddNew(value);
		case .FNeg, .ICmp, .FCmp, .Select, .Freeze, .ExtractElement, .InsertElement, .ShuffleVector, .InsertValue: expr = Create(inst);
		default:
			if (!inst.mOpcode.IsBinaryOp && !inst.mOpcode.IsCast)
				return AddNew(value);
			expr = Create(inst);
		}
		return mNumbers[value] = Assign(expr, ?);
	}

	public uint32 GetOrAddCompare(Opcode opcode, CmpPredicate predicate, Value a, Value b) => Assign(CreateCompare(opcode, predicate, a, b), ?);

	/// The number that a number in phiBlock has when coming from pred: phi nodes are replaced by their operands.
	public uint32 Translate(BasicBlock pred, BasicBlock phiBlock, uint32 number)
	{
		let key = Translation(number, pred);
		if (mTranslations.TryGetValue(key, let known))
			return known;
		let result = ComputeTranslation(pred, phiBlock, number);
		mTranslations.TryAdd(key, result);
		return result;
	}

	public void ForgetTranslation(uint32 number, BasicBlock block)
	{
		for (let pred in block.GetPredecessors(.. scope .()))
			mTranslations.Remove(Translation(number, pred));
	}

	/// Two calls with equal arguments give the same if nothing between them and the start of the function writes.
	bool AreCallsEqual(uint32 number, BasicBlock phiBlock)
	{
		CallBase call = null;
		for (let leader in mLeaders.Get(number))
		{
			call = leader.value as CallBase;
			if ((call != null) && (call.mOpcode != .Call))
				call = null;
			if ((call != null) && (call.mParent == phiBlock))
				break;
		}
		let effects = mAA.GetEffects(call);
		if (effects.DoesNotAccessMemory)
			return true;
		if ((mDependence == null) || !effects.OnlyReadsMemory || !mDependence.GetDependency(call).IsNonLocal)
			return false;
		for (let entry in mDependence.GetNonLocalCallDependency(call))
		{
			if (entry.mResult.IsNonFuncLocal)
				return true;
		}
		return false;
	}

	uint32 ComputeTranslation(BasicBlock pred, BasicBlock phiBlock, uint32 number)
	{
		if (mPhis.TryGetValue(number, let phi))
		{
			if (phi.mParent != phiBlock)
				return number;
			for (int i < phi.NumIncoming)
			{
				if (phi.GetIncomingBlock(i) != pred)
					continue;
				let incoming = Get(phi.GetIncomingValue(i));
				if (incoming != 0)
					return incoming;
			}
			return number;
		}
		// Values from other blocks do not depend on the phi nodes here. (Unless through a back edge, where the numbers
		// from the last iteration are not right either.)
		for (let leader in mLeaders.Get(number))
		{
			if (leader.block != phiBlock)
				return number;
		}
		if ((number >= mExprIndices.Count) || (mExprIndices[number] == 0))
			return number;

		let expr = mExpressions[mExprIndices[number]].Copy();
		defer delete expr;
		int numNumbers = expr.mArgs.Count;
		switch (expr.mOpcode)
		{
		case (.)Opcode.InsertValue, (.)Opcode.ShuffleVector: numNumbers = 2;
		case (.)Opcode.ExtractValue: numNumbers = 1;
		default:
		}
		for (int i < numNumbers)
			expr.mArgs[i] = Translate(pred, phiBlock, expr.mArgs[i]);
		if (expr.mIsCommutative && (expr.mArgs[0] > expr.mArgs[1]))
		{
			let opcode = (Opcode)(expr.mOpcode >> 8);
			if ((opcode == .ICmp) || (opcode == .FCmp))
				expr.mOpcode = EncodeCompare(opcode, SwapArgs(expr, (.)(expr.mOpcode & 0xFF)));
			else
				Swap!(expr.mArgs[0], expr.mArgs[1]);
		}
		if (!mExprNumbers.TryGetValue(.(expr), let result))
			return number;
		if ((expr.mOpcode == (.)Opcode.Call) && (result != number) && !AreCallsEqual(number, phiBlock))
			return number;
		return result;
	}
}
