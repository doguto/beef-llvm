// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/ScalarEvolutionExpander.cpp and
// llvm/include/llvm/Transforms/Utils/ScalarEvolutionExpander.h, without code for predicates.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.Analysis.SCEVPatternMatch;

namespace BeefLLVM.Transforms.Utils;

/// Makes instructions that compute an expression, reusing those that exist.
class SCEVExpander : SCEVVisitor<Value>, IValueHandle
{
	/// Where instructions go: in front of one, and of its debug records if mAtHead is set.
	struct Place
	{
		public Instruction mBefore;
		public bool mAtHead;

		public this(Instruction before, bool atHead = false)
		{
			mBefore = before;
			mAtHead = atHead;
		}

		public static Self operator implicit(Instruction before) => .(before);
	}

	/// The insertion point of the builder, which goes back there at the end of the scope.
	class SavedPoint
	{
		SCEVExpander mExpander;
		public BasicBlock mBlock;
		public Instruction mBefore;
		public bool mAtHead;
		MDNode mLocation;

		public this(SCEVExpander expander)
		{
			let builder = expander.mBuilder;
			mExpander = expander;
			mBlock = builder.mBlock;
			mBefore = builder.mBefore;
			mAtHead = builder.mAtHead;
			mLocation = builder.mLocation;
			expander.mSavedPoints.Add(this);
		}

		public ~this()
		{
			mExpander.mSavedPoints.PopBack();
			mExpander.mBuilder.SetInsertPoint(mBlock, mBefore, mAtHead);
			mExpander.mBuilder.mLocation = mLocation;
		}
	}

	/// An expression and the instruction it was expanded for.
	struct InsertedKey : IHashable
	{
		public SCEV mExpr;
		public Instruction mBefore;

		public this(SCEV expr, Instruction before)
		{
			mExpr = expr;
			mBefore = before;
		}

		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mExpr) * 31 + (int)Internal.UnsafeCastToPtr(mBefore);
	}

	/// Flags an instruction had before it was reused.
	struct PoisonFlags
	{
		const InstFlags cMask = .NUW | .NSW | .Exact | .Disjoint | .InBounds | .NUSW | .NonNeg | .SameSign;
		InstFlags mFlags;

		public this(Instruction inst) { mFlags = inst.mFlags & cMask; }

		public void Apply(Instruction inst) => inst.mFlags = (inst.mFlags & ~cMask) | mFlags;
	}

	ScalarEvolution mSE;
	DataLayout mLayout;
	SimplifyBuilder mBuilder ~ delete _;
	String mName ~ delete _;
	/// Make phi nodes for new uses outside of the loop.
	bool mPreserveLCSSA;
	/// Compute recurrences from a counter that starts at zero and is incremented by one, rather than literally.
	bool mCanonicalMode = true;
	/// Divide by at least one, since a division may be reached that was not before.
	bool mSafeUDivMode;
	Dictionary<InsertedKey, Value> mInsertedExpressions = new .() ~ delete _;
	/// The keys of a value in mInsertedExpressions.
	Dictionary<Value, List<InsertedKey>> mExpressionsOf = new .() ~ DeleteDictionaryAndValues!(_);
	/// New and reused instructions.
	SetVector<Instruction> mInserted = new .() ~ delete _;
	/// The same for what was made while there were loops in mPostIncLoops.
	SetVector<Instruction> mInsertedPostInc = new .() ~ delete _;
	HashSet<Instruction> mReused = new .() ~ delete _;
	Dictionary<Instruction, PoisonFlags> mOriginalFlags = new .() ~ delete _;
	Dictionary<SCEV, Loop> mRelevantLoops = new .() ~ delete _;
	/// These move along with instructions that move.
	List<SavedPoint> mSavedPoints = new .() ~ delete _;
	HashSet<Value> mWatched = new .() ~ delete _;
	/// Loops whose recurrences are expanded to the value after the increment.
	List<Loop> mPostIncLoops = new .() ~ delete _;
	/// Increments for new phi nodes of this loop go in front of an instruction rather than to the end of the latch.
	Loop mIncrementLoop;
	Instruction mIncrementPos;
	/// Phi nodes at the start of chains of increments, which are to be kept.
	HashSet<PHINode> mChainedPhis = new .() ~ delete _;
	/// New phi nodes for recurrences, oldest first.
	List<PHINode> mInsertedIVs = new .() ~ delete _;
	/// Reuse phi nodes only if they look like those made here.
	bool mLSRMode;

	public this(ScalarEvolution evolution, StringView name, bool preserveLCSSA = true)
	{
		mSE = evolution;
		mLayout = evolution.mLayout;
		mName = new .(name);
		mPreserveLCSSA = preserveLCSSA;
		mBuilder = new .(evolution.Context, mLayout);
		mBuilder.mOnInsert = new => Remember;
	}

	public ~this()
	{
		Clear();
	}

	/// Forgets what was made, so that new code does not refer to it.
	public void Clear()
	{
		for (let value in mWatched)
			value.Context.RemoveHandle(value, this);
		mWatched.Clear();
		mInsertedExpressions.Clear();
		for (let keys in mExpressionsOf.Values)
			delete keys;
		mExpressionsOf.Clear();
		mInserted.Clear();
		mInsertedPostInc.Clear();
		mReused.Clear();
		mOriginalFlags.Clear();
		mChainedPhis.Clear();
		mInsertedIVs.Clear();
	}

	public void EnableLSRMode() => mLSRMode = true;
	public void SetChainedPhi(PHINode phi)
	{
		mChainedPhis.Add(phi);
		Watch(phi);
	}

	public void SetIncrementPosition(Loop loop, Instruction before)
	{
		mIncrementLoop = loop;
		mIncrementPos = before;
	}

	/// Has recurrences of these loops expanded to the value after the increment. Not for canonical mode.
	public void SetPostInc(List<Loop> loops)
	{
		mPostIncLoops.Clear();
		mPostIncLoops.AddRange(loops);
	}

	public void ClearPostInc()
	{
		mPostIncLoops.Clear();
		mInsertedPostInc.Clear();
	}

	/// New phi nodes for recurrences, oldest first.
	public List<PHINode> InsertedIVs => mInsertedIVs;

	void Watch(Value value)
	{
		if (!(value is Constant) && mWatched.Add(value))
			value.Context.AddHandle(value, this);
	}

	public void OnValueChange(Value value, Value replacement)
	{
		if (mExpressionsOf.GetAndRemove(value) case .Ok(let found))
		{
			for (let key in found.value)
			{
				if (replacement != null)
					SetExpanded(key.mExpr, key.mBefore, replacement);
				else
					mInsertedExpressions.Remove(key);
			}
			delete found.value;
		}
		if (replacement != null)
			return;
		mWatched.Remove(value);
		value.Context.RemoveHandle(value, this);
		if (let inst = value as Instruction)
		{
			mInserted.Remove(inst);
			mInsertedPostInc.Remove(inst);
			mReused.Remove(inst);
			mOriginalFlags.Remove(inst);
			if (let phi = inst as PHINode)
			{
				mChainedPhis.Remove(phi);
				mInsertedIVs.Remove(phi);
			}
		}
	}

	void SetExpanded(SCEV expr, Instruction before, Value value)
	{
		let key = InsertedKey(expr, before);
		mInsertedExpressions[key] = value;
		if (value is Constant)
			return;
		if (mExpressionsOf.TryAdd(value, ?, var list))
			*list = new .();
		(*list).Add(key);
		Watch(value);
	}

	void Remember(Instruction inst)
	{
		(mPostIncLoops.IsEmpty ? mInserted : mInsertedPostInc).Add(inst);
		Watch(inst);
	}

	void RememberFlags(Instruction inst)
	{
		if (mOriginalFlags.TryAdd(inst, .(inst)))
			Watch(inst);
	}

	/// The first are oldest.
	public void GetAllInserted(List<Instruction> result)
	{
		for (let inst in mInserted.mItems)
		{
			if (!mReused.Contains(inst))
				result.Add(inst);
		}
		for (let inst in mInsertedPostInc.mItems)
		{
			if (!mReused.Contains(inst))
				result.Add(inst);
		}
	}

	/// Whether the instruction is new or was reused.
	public bool IsInserted(Instruction inst) => mInserted.Contains(inst) || mInsertedPostInc.Contains(inst);

	public void DisableCanonicalMode() => mCanonicalMode = false;

	public void SetInsertPoint(Place place) => mBuilder.SetInsertPoint(place.mBefore, place.mAtHead);

	/// The most deeply nested loop, or the later one of loops next to each other.
	Loop PickMostRelevant(Loop a, Loop b)
	{
		if (a == null)
			return b;
		if ((b == null) || b.Contains(a))
			return a;
		return (a.Contains(b) || mSE.mTree.Dominates(a.Header, b.Header)) ? b : a;
	}

	Loop GetRelevantLoop(SCEV s)
	{
		if ((s is SCEVConstant) || (s is SCEVVScale))
			return null;
		if (mRelevantLoops.TryGetValue(s, let known))
			return known;
		Loop loop = null;
		if (let unknown = s as SCEVUnknown)
		{
			if (let inst = unknown.mValue as Instruction)
				loop = mSE.mLI.GetLoop(inst.mParent);
		}
		else
		{
			if (let recurrence = s as SCEVAddRecExpr)
				loop = recurrence.mLoop;
			for (let operand in s.mOperands)
				loop = PickMostRelevant(loop, GetRelevantLoop(operand));
		}
		mRelevantLoops[s] = loop;
		return loop;
	}

	/// Whether a comes first: pointers, then those from outer loops, then those that are not subtracted.
	bool IsBefore((Loop loop, SCEV expr) a, (Loop loop, SCEV expr) b)
	{
		if (a.expr.mType.IsPointer != b.expr.mType.IsPointer)
			return a.expr.mType.IsPointer;
		if (a.loop != b.loop)
			return PickMostRelevant(a.loop, b.loop) != a.loop;
		return !a.expr.IsNonConstantNegative && b.expr.IsNonConstantNegative;
	}

	/// Operands in the order in which to combine them, constants last.
	void SortOperands(SCEV s, List<(Loop loop, SCEV expr)> result)
	{
		for (int i = s.mOperands.Length - 1; i >= 0; i--)
		{
			let item = (GetRelevantLoop(s.mOperands[i]), s.mOperands[i]);
			int at = result.Count;
			while ((at > 0) && IsBefore(item, result[at - 1]))
				at--;
			result.Insert(at, item);
		}
	}

	/// A cast at the place, which has to dominate the current one.
	Value ReuseOrCreateCast(Value value, IRType type, Opcode opcode, Place place)
	{
		if (!(value is Constant))
		{
			for (let use in value.Uses)
			{
				let cast = use.mUser as Instruction;
				if ((cast == null) || (cast.mType != type) || (cast.mOpcode != opcode))
					continue;
				if ((place.mBefore.mParent == cast.mParent) && (cast != mBuilder.mBefore) && ((place.mBefore == cast) || cast.ComesBefore(place.mBefore)))
					return cast;
			}
		}
		scope SavedPoint(this);
		SetInsertPoint(place);
		return mBuilder.Cast(opcode, value, type, value.Name);
	}

	/// A place behind inst and the instructions made here that is not behind mustDominate.
	Place FindInsertPointAfter(Instruction inst, Instruction mustDominate)
	{
		var place = Place((inst.mOpcode == .Invoke) ? inst.GetSuccessor(0).mFirst : inst.mNext);
		while (place.mBefore.mOpcode == .PHI)
			place = place.mBefore.mNext;
		switch (place.mBefore.mOpcode)
		{
		case .CleanupPad, .CatchPad, .LandingPad: place = place.mBefore.mNext;
		case .CatchSwitch: place = .(mustDominate.mParent.FirstInsertionPoint, true);
		default:
		}
		while (IsInserted(place.mBefore) && (place.mBefore != mustDominate))
			place = place.mBefore.mNext;
		return place;
	}

	Place GetPlaceForCastOf(Value value)
	{
		if (let arg = value as Argument)
		{
			var place = Place(arg.mFunc.mFirst.mFirst, true);
			while ((place.mBefore.mOpcode == .BitCast) && (place.mBefore.GetOperand(0) is Argument) && (place.mBefore.GetOperand(0) != arg))
				place = place.mBefore.mNext;
			return place;
		}
		if (let inst = value as Instruction)
			return FindInsertPointAfter(inst, mBuilder.mBefore);
		return .(mBuilder.mBlock.mFunc.mFirst.FirstInsertionPoint, true);
	}

	Value NoopCast(Value value, IRType type)
	{
		if (value.mType == type)
			return value;
		let opcode = type.IsPointer ? Opcode.IntToPtr : Opcode.PtrToInt;
		// There is no way back from an integer to such a pointer, but one that is based on null can be made.
		if ((opcode == .IntToPtr) && mLayout.IsNonIntegralPointerType(type))
			return mBuilder.PtrAdd(mBuilder.mContext.GetNull(type), value, "scevgep");
		if (let cast = value as User)
		{
			let inst = cast as Instruction;
			let expr = cast as ConstantExpr;
			if ((((inst != null) && ((inst.mOpcode == .PtrToInt) || (inst.mOpcode == .IntToPtr))) ||
				((expr != null) && ((expr.mOpcode == .PtrToInt) || (expr.mOpcode == .IntToPtr)))) && (cast.GetOperand(0).mType == type) &&
				(mSE.GetTypeSizeInBits(cast.mType) == mSE.GetTypeSizeInBits(type)))
				return cast.GetOperand(0);
		}
		if (let constant = value as Constant)
			return ConstantFold.GetCast(opcode, constant, type);
		return ReuseOrCreateCast(value, type, opcode, GetPlaceForCastOf(value));
	}

	/// The operation, from close by if there is one, and moved out of loops if that is safe.
	Value InsertBinop(Opcode opcode, Value a, Value b, SCEVFlags flags, bool isSafeToHoist)
	{
		if ((a is Constant) && (b is Constant))
		{
			let folded = ConstantFolding.ConstantFoldBinaryOpOperands(opcode, (Constant)a, (Constant)b, mLayout);
			if (folded != null)
				return folded;
		}
		InstFlags instFlags = .None;
		if (flags.HasFlag(.NUW))
			instFlags |= .NUW;
		if (flags.HasFlag(.NSW))
			instFlags |= .NSW;
		// Upstream means to compare the flags, but in effect does not reuse anything if either side has one.
		var inst = GetPreviousInstruction();
		for (int i = 0; (i < 6) && (inst != null); i++)
		{
			if ((inst.mOpcode == opcode) && (inst.GetOperand(0) == a) && (inst.GetOperand(1) == b) &&
				(!IsOverflowing(opcode) || (((inst.mFlags | instFlags) & (.NUW | .NSW)) == .None)) && !inst.mFlags.HasFlag(.Exact))
				return inst;
			inst = inst.mPrev;
		}
		let location = mBuilder.mBefore.DebugLoc;
		scope SavedPoint(this);
		if (isSafeToHoist)
			HoistInsertPoint(a, b);
		let result = new Instruction(opcode, a.mType, a, b) { mFlags = instFlags };
		mBuilder.Insert(result);
		result.DebugLoc = location;
		return result;
	}

	static bool IsOverflowing(Opcode opcode) => (opcode == .Add) || (opcode == .Sub) || (opcode == .Mul) || (opcode == .Shl);

	Instruction GetPreviousInstruction() => mBuilder.mBefore.mPrev;

	/// Leaves loops in which neither value changes.
	void HoistInsertPoint(Value a, Value b)
	{
		while (true)
		{
			let loop = mSE.mLI.GetLoop(mBuilder.mBlock);
			if ((loop == null) || !loop.IsInvariant(a) || !loop.IsInvariant(b))
				return;
			let preheader = loop.Preheader;
			if (preheader == null)
				return;
			SetInsertPoint(preheader.Terminator);
		}
	}

	Value AddToPointer(SCEV offset, Value pointer, SCEVFlags flags)
	{
		let index = Expand(offset);
		let instFlags = flags.HasFlag(.NUW) ? InstFlags.NUW : InstFlags.None;
		if ((pointer is Constant) && (index is Constant))
			return mBuilder.PtrAdd(pointer, index, default, instFlags);
		// Upstream means to compare the flags, but in effect does not reuse anything if either side has one.
		var inst = GetPreviousInstruction();
		for (int i = 0; (i < 6) && (inst != null); i++)
		{
			if (let gep = inst as GetElementPtrInst)
			{
				if ((gep.GetOperand(0) == pointer) && (gep.mSourceType == mBuilder.mContext.Int8Type) && (gep.GetOperand(1) == index))
				{
					RememberFlags(gep);
					gep.mFlags &= instFlags;
					return gep;
				}
			}
			inst = inst.mPrev;
		}
		scope SavedPoint(this);
		HoistInsertPoint(pointer, index);
		return mBuilder.PtrAdd(pointer, index, "scevgep", instFlags);
	}

	protected override Value VisitCouldNotCompute(SCEVCouldNotCompute s) => Runtime.FatalError("cannot expand an unknown expression");
	protected override Value VisitConstant(SCEVConstant s) => s.mValue;
	protected override Value VisitUnknown(SCEVUnknown s) => s.mValue;
	protected override Value VisitVScale(SCEVVScale s) => mBuilder.CreateVScale(s.mType);

	protected override Value VisitAddExpr(SCEVAddExpr s)
	{
		SCEV dividend = null, divisor = null;
		if (Match(s, m_scev_URem(m_SCEV(ref dividend), m_SCEV(ref divisor), mSE)))
		{
			let a = Expand(dividend);
			return InsertBinop(.URem, a, Expand(divisor), .AnyWrap, false);
		}

		let operands = SortOperands(s, .. scope .());
		Value sum = null;
		for (int i = 0; i < operands.Count;)
		{
			let (loop, expr) = operands[i];
			if (sum == null)
			{
				sum = Expand(expr);
				i++;
			}
			else if (sum.mType.IsPointer)
			{
				// One getelementptr for all that belongs to the loop.
				let offsets = scope List<SCEV>();
				for (; (i < operands.Count) && (operands[i].loop == loop); i++)
				{
					var offset = operands[i].expr;
					if (let unknown = offset as SCEVUnknown)
					{
						if (!(unknown.mValue is Instruction))
							offset = mSE.GetSCEV(unknown.mValue);
					}
					offsets.Add(offset);
				}
				sum = AddToPointer(mSE.GetAddExpr(offsets), sum, s.mFlags);
			}
			else if (expr.IsNonConstantNegative)
			{
				sum = InsertBinop(.Sub, sum, Expand(mSE.GetNegativeSCEV(expr)), .AnyWrap, true);
				i++;
			}
			else
			{
				var value = Expand(expr);
				if (sum is Constant)
					Swap!(sum, value);
				sum = InsertBinop(.Add, sum, value, s.mFlags, true);
				i++;
			}
		}
		return sum;
	}

	protected override Value VisitMulExpr(SCEVMulExpr s)
	{
		let operands = SortOperands(s, .. scope .());
		int i = 0;

		// The product of all operands like the next one.
		Value ExpandPower(ref int next)
		{
			let first = operands[next];
			int exponent = 0;
			while ((next < operands.Count) && (operands[next] == first))
			{
				exponent++;
				next++;
			}
			var power = Expand(first.expr);
			Value result = ((exponent & 1) != 0) ? power : null;
			for (int bit = 2; bit <= exponent; bit <<= 1)
			{
				power = InsertBinop(.Mul, power, power, .AnyWrap, true);
				if ((exponent & bit) != 0)
					result = (result != null) ? InsertBinop(.Mul, result, power, .AnyWrap, true) : power;
			}
			return result;
		}

		Value product = null;
		while (i < operands.Count)
		{
			if (product == null)
				product = ExpandPower(ref i);
			else if (operands[i].expr.IsAllOnesValue)
			{
				product = InsertBinop(.Sub, mBuilder.mContext.GetNull(s.mType), product, .AnyWrap, true);
				i++;
			}
			else
			{
				var factor = ExpandPower(ref i);
				if (product is Constant)
					Swap!(product, factor);
				let constant = factor as ConstantInt;
				if ((constant != null) && constant.mValue.IsPowerOf2)
				{
					var flags = s.mFlags;
					let shift = constant.mValue.LogBase2;
					if (shift == constant.mValue.Width - 1)
						flags &= ~.NSW;
					product = InsertBinop(.Shl, product, mBuilder.GetInt(s.mType, (uint64)shift), flags, true);
				}
				else
					product = InsertBinop(.Mul, product, factor, s.mFlags, true);
			}
		}
		return product;
	}

	protected override Value VisitUDivExpr(SCEVUDivExpr s)
	{
		let dividend = Expand(s.mOperands[0]);
		let divisorExpr = s.mOperands[1];
		if (let constant = divisorExpr as SCEVConstant)
		{
			if (constant.mValue.mValue.IsPowerOf2)
				return InsertBinop(.LShr, dividend, mBuilder.GetInt(constant.mType, (uint64)constant.mValue.mValue.LogBase2), .AnyWrap, true);
		}
		var divisor = Expand(divisorExpr);
		if (mSafeUDivMode)
		{
			let isNeverPoison = ScalarEvolution.IsGuaranteedNotToBePoison(divisorExpr);
			if (!isNeverPoison)
				divisor = mBuilder.CreateFreeze(divisor);
			// Frozen poison can be zero.
			if (!isNeverPoison || !mSE.IsKnownNonZero(divisorExpr))
				divisor = MinMax("llvm.umax", divisor, mBuilder.GetInt(divisor.mType, 1));
		}
		return InsertBinop(.UDiv, dividend, divisor, .AnyWrap, mSE.IsKnownNonZero(divisorExpr));
	}

	Value MinMax(StringView intrinsic, Value a, Value b, StringView name = default) =>
		mBuilder.CallIntrinsic(intrinsic, scope IRType[](a.mType), scope Value[](a, b), name);

	Value ExpandMinMax(SCEV s, StringView intrinsic, CmpPredicate predicate, StringView name, bool isSequential = false)
	{
		let wasSafe = mSafeUDivMode;
		mSafeUDivMode |= isSequential;
		var result = Expand(s.mOperands[s.mOperands.Length - 1]);
		if (isSequential)
			result = mBuilder.CreateFreeze(result);
		for (int i = s.mOperands.Length - 2; i >= 0; i--)
		{
			let mayBePoison = isSequential && (i != 0);
			mSafeUDivMode = mayBePoison || wasSafe;
			var value = Expand(s.mOperands[i]);
			if (mayBePoison)
				value = mBuilder.CreateFreeze(value);
			if (result.mType.IsInteger)
				result = MinMax(intrinsic, result, value, name);
			else
				result = mBuilder.Select(mBuilder.Compare(predicate, result, value), result, value, name);
		}
		mSafeUDivMode = wasSafe;
		return result;
	}

	protected override Value VisitSMaxExpr(SCEVSMaxExpr s) => ExpandMinMax(s, "llvm.smax", .ISGT, "smax");
	protected override Value VisitUMaxExpr(SCEVUMaxExpr s) => ExpandMinMax(s, "llvm.umax", .IUGT, "umax");
	protected override Value VisitSMinExpr(SCEVSMinExpr s) => ExpandMinMax(s, "llvm.smin", .ISLT, "smin");
	protected override Value VisitUMinExpr(SCEVUMinExpr s) => ExpandMinMax(s, "llvm.umin", .IULT, "umin");
	protected override Value VisitSequentialUMinExpr(SCEVSequentialUMinExpr s) => ExpandMinMax(s, "llvm.umin", .IULT, "umin", true);

	protected override Value VisitPtrToIntExpr(SCEVPtrToIntExpr s)
	{
		let value = Expand(s.mOperands[0]);
		return ReuseOrCreateCast(value, s.mType, .PtrToInt, GetPlaceForCastOf(value));
	}

	protected override Value VisitTruncateExpr(SCEVTruncateExpr s) => mBuilder.Cast(.Trunc, Expand(s.mOperands[0]), s.mType);
	protected override Value VisitSignExtendExpr(SCEVSignExtendExpr s) => mBuilder.Cast(.SExt, Expand(s.mOperands[0]), s.mType);
	protected override Value VisitZeroExtendExpr(SCEVZeroExtendExpr s)
	{
		let value = Expand(s.mOperands[0]);
		return mBuilder.Cast(.ZExt, value, s.mType, default, mSE.IsKnownNonNegative(s.mOperands[0]) ? .NonNeg : .None);
	}

	// Recurrences

	/// Whether the value is computed from the phi node in simple steps.
	bool IsSimpleIncrement(PHINode phi, Instruction increment)
	{
		var inst = increment;
		while (true)
		{
			if ((inst.NumOperands == 0) || (inst.mOpcode == .PHI) || (inst.mOpcode.IsCast && (inst.mOpcode != .BitCast)))
				return false;
			inst = inst.GetOperand(0) as Instruction;
			if ((inst == null) || inst.MayHaveSideEffects)
				return false;
			if (inst == phi)
				return true;
		}
	}

	/// Whether the requested recurrence is the lower part of the other one, or its start minus that if invert is set.
	bool CanBeCheaplyTransformed(SCEVAddRecExpr available, SCEVAddRecExpr requested, ref bool invert)
	{
		if (available.mType.IsPointer || requested.mType.IsPointer || (requested.mType.BitWidth > available.mType.BitWidth))
			return false;
		let truncated = mSE.GetTruncateOrNoop(available, requested.mType);
		if (!(truncated is SCEVAddRecExpr))
			return false;
		if (truncated == requested)
		{
			invert = false;
			return true;
		}
		// {R,+,-1} is R - {0,+,1}.
		if (mSE.GetMinusSCEV(requested.mOperands[0], requested) == truncated)
		{
			invert = true;
			return true;
		}
		return false;
	}

	/// Whether adding the step once more cannot wrap.
	bool IsIncrementWithoutWrap(SCEVAddRecExpr recurrence, bool signed)
	{
		if (!recurrence.mType.IsInteger)
			return false;
		let wide = mBuilder.mContext.GetInt(recurrence.mType.BitWidth * 2);
		SCEV Extend(SCEV s) => signed ? mSE.GetSignExtendExpr(s, wide) : mSE.GetZeroExtendExpr(s, wide);
		let step = recurrence.GetStepRecurrence(mSE);
		let extendedFirst = mSE.GetAddExpr(Extend(step), Extend(recurrence));
		return Extend(mSE.GetAddExpr(recurrence, step)) == extendedFirst;
	}

	/// The value after an increment of phi. (expandIVInc)
	Value CreateIncrement(PHINode phi, Value step, bool subtract) => phi.mType.IsPointer ? mBuilder.PtrAdd(phi, step, "scevgep") :
		mBuilder.Binary(subtract ? .Sub : .Add, phi, step, scope $"{mName}.iv.next");

	/// A phi node with the start value and the step of the recurrence, which has no value after the increment. If truncatedType is
	/// set, the phi node has to be truncated to it, and if invert is set, subtracted from the start value afterwards.
	/// (getAddRecExprPHILiterally)
	PHINode GetPhiLiterally(SCEVAddRecExpr recurrence, out IRType truncatedType, out bool invert)
	{
		truncatedType = null;
		invert = false;
		let loop = recurrence.mLoop;
		if (let latch = loop.Latch)
		{
			PHINode found = null;
			Instruction foundIncrement = null;
			// Other recurrences only do for loops behind this one.
			let allowOther = (mIncrementLoop != null) && mSE.mTree.ProperlyDominates(latch, mIncrementLoop.Header);
			for (let phi in loop.Header.Phis)
			{
				if (!mSE.IsSCEVable(phi.mType) || (phi.NumIncoming != loop.Header.GetPredecessors(.. scope .()).Count))
					continue;
				let known = mSE.GetSCEV(phi) as SCEVAddRecExpr;
				if ((known == null) || ((known != recurrence) && !allowOther))
					continue;
				let increment = phi.GetValueFor(latch) as Instruction;
				if ((increment == null) || !(mLSRMode ? IsExpandedAddRec(phi, increment, loop) : IsSimpleIncrement(phi, increment)))
					continue;
				if (known == recurrence)
				{
					foundIncrement = increment;
					truncatedType = null;
					invert = false;
					found = phi;
					break;
				}
				if (((truncatedType == null) || invert) && CanBeCheaplyTransformed(known, recurrence, ref invert))
				{
					found = phi;
					foundIncrement = increment;
					truncatedType = recurrence.mType;
				}
			}
			if (found != null)
			{
				mInserted.Add(found);
				Watch(found);
				Remember(foundIncrement);
				mReused.Add(found);
				mReused.Add(foundIncrement);
				return found;
			}
		}

		scope SavedPoint(this);
		// The step may be a recurrence of this loop too. Its value after the increment could not be in front of the header.
		let postIncLoops = scope List<Loop>()..AddRange(mPostIncLoops);
		mPostIncLoops.Clear();

		let start = Expand(recurrence.mOperands[0], loop.Preheader.Terminator);
		// The step has to be there before the phi node, which must not be looked at while it is incomplete.
		var step = recurrence.GetStepRecurrence(mSE);
		let subtract = !recurrence.mType.IsPointer && step.IsNonConstantNegative;
		if (subtract)
			step = mSE.GetNegativeSCEV(step);
		let stepValue = Expand(step, .(loop.Header.FirstInsertionPoint, true));
		InstFlags flags = .None;
		if (!subtract && IsIncrementWithoutWrap(recurrence, false))
			flags |= .NUW;
		if (!subtract && IsIncrementWithoutWrap(recurrence, true))
			flags |= .NSW;

		let header = loop.Header;
		SetInsertPoint(.(header.mFirst, true));
		let phi = mBuilder.Phi(recurrence.mType, scope $"{mName}.iv");
		for (let pred in header.GetPredecessors(.. scope .()))
		{
			if (!loop.Contains(pred))
			{
				phi.AddIncoming(start, pred);
				continue;
			}
			SetInsertPoint((loop == mIncrementLoop) ? mIncrementPos : pred.Terminator);
			let increment = CreateIncrement(phi, stepValue, subtract);
			if (let inst = increment as Instruction)
			{
				if (IsOverflowing(inst.mOpcode))
					inst.mFlags |= flags;
			}
			phi.AddIncoming(increment, pred);
		}

		mPostIncLoops.AddRange(postIncLoops);
		mInserted.Add(phi);
		Watch(phi);
		mInsertedIVs.Add(phi);
		return phi;
	}

	/// The value of a phi node for the recurrence, or of its increment for loops in mPostIncLoops. (expandAddRecExprLiterally)
	Value ExpandLiterally(SCEVAddRecExpr recurrence)
	{
		let loop = recurrence.mLoop;
		let isPostInc = mPostIncLoops.Contains(loop);
		var normalized = recurrence;
		if (isPostInc)
			normalized = (SCEVAddRecExpr)mSE.NormalizeForPostIncUse(recurrence, scope List<Loop>()..Add(loop), false);

		let phi = GetPhiLiterally(normalized, let truncatedType, let invert);
		Value result = phi;
		if (isPostInc)
		{
			result = phi.GetValueFor(loop.Latch);
			// The use may be the first for which poison matters.
			if (let inst = result as Instruction)
			{
				if (IsOverflowing(inst.mOpcode))
				{
					if (!recurrence.HasFlag(.NUW))
						inst.SetHasNoUnsignedWrap(false);
					if (!recurrence.HasFlag(.NSW))
						inst.SetHasNoSignedWrap(false);
				}
				// A use behind the loop that the latch does not dominate needs its own increment.
				if (!mSE.mTree.Dominates(inst, mBuilder.mBefore))
				{
					var step = normalized.GetStepRecurrence(mSE);
					let subtract = !recurrence.mType.IsPointer && step.IsNonConstantNegative;
					if (subtract)
						step = mSE.GetNegativeSCEV(step);
					Value stepValue;
					{
						scope SavedPoint(this);
						stepValue = Expand(step, .(loop.Header.FirstInsertionPoint, true));
					}
					result = CreateIncrement(phi, stepValue, subtract);
				}
			}
		}
		if (truncatedType != null)
		{
			if (truncatedType != result.mType)
				result = mBuilder.Cast(.Trunc, result, truncatedType);
			if (invert)
				result = mBuilder.Binary(.Sub, Expand(normalized.mOperands[0]), result);
		}
		return result;
	}

	/// Behind the loop its last value may be known already, up to a simple offset.
	Value ReuseExitPhi(SCEVAddRecExpr s)
	{
		let exit = s.mLoop.ExitBlock;
		if ((exit == null) || (exit.SinglePredecessor == null) || !mSE.mTree.Dominates(exit, mBuilder.mBlock))
			return null;
		for (let phi in exit.Phis)
		{
			if (!mSE.IsSCEVable(phi.mType))
				continue;
			var value = mSE.GetSCEV(phi);
			if (!(value is SCEVAddRecExpr))
				continue;
			if (s.mType.IsInteger && phi.mType.IsPointer)
			{
				value = mSE.GetPtrToIntExpr(value, s.mType);
				if (value is SCEVCouldNotCompute)
					continue;
			}
			else if (s.mType != phi.mType)
				continue;

			let difference = mSE.GetMinusSCEV(s, value);
			var rest = difference;
			if ((rest is SCEVAddExpr) && (rest.mOperands.Length == 2) && (rest.mOperands[0] is SCEVConstant))
				rest = rest.mOperands[1];
			if ((rest is SCEVMulExpr) && (rest.mOperands.Length == 2) && rest.mOperands[0].IsAllOnesValue)
				rest = rest.mOperands[1];
			if (rest is SCEVPtrToIntExpr)
				rest = rest.mOperands[0];
			if (!(rest is SCEVConstant) && !(rest is SCEVUnknown))
				continue;

			let offset = Expand(difference);
			var baseValue = FixupLCSSA(phi);
			if (phi.mType.IsPointer)
			{
				if (s.mType.IsPointer)
					return mBuilder.PtrAdd(baseValue, offset);
				baseValue = mBuilder.Cast(.PtrToInt, baseValue, offset.mType);
			}
			return mBuilder.Binary(.Add, baseValue, offset);
		}
		return null;
	}

	protected override Value VisitAddRecExpr(SCEVAddRecExpr s)
	{
		// Nested recurrences might need a counter wider than any legal type.
		if (!mCanonicalMode || (s.mOperands.Length > 2))
			return ExpandLiterally(s);

		let type = mSE.GetEffectiveSCEVType(s.mType);
		let bits = mSE.GetTypeSizeInBits(type);
		let loop = s.mLoop;
		var counter = loop.CanonicalInductionVariable;
		if ((counter != null) && (mSE.GetTypeSizeInBits(counter.mType) < bits))
			counter = null;
		if ((counter != null) && (mSE.GetTypeSizeInBits(counter.mType) > bits) && !s.mType.IsPointer)
		{
			let operands = scope List<SCEV>();
			for (let operand in s.mOperands)
				operands.Add(mSE.GetAnyExtendExpr(operand, counter.mType));
			let value = Expand(mSE.GetAddRecExpr(operands, loop, s.mFlags & .NW));
			return Expand(mSE.GetTruncateExpr(mSE.GetUnknown(value), type), FindInsertPointAfter((Instruction)value, mBuilder.mBefore));
		}
		if (let value = ReuseExitPhi(s))
			return value;

		if (!s.mOperands[0].IsZero)
		{
			if (s.mType.IsPointer)
			{
				let start = Expand(mSE.GetPointerBase(s));
				return AddToPointer(mSE.RemovePointerBase(s), start, s.mFlags & .NUW);
			}
			let operands = scope List<SCEV>();
			operands.AddRange(s.mOperands);
			operands[0] = mSE.GetConstant(type, 0);
			let rest = mSE.GetAddRecExpr(operands, loop, s.mFlags & .NW);
			// As values, so that they do not fold into one recurrence again.
			let start = mSE.GetUnknown(Expand(s.mOperands[0]));
			return Expand(mSE.GetAddExpr(start, mSE.GetUnknown(Expand(rest))));
		}

		if (counter == null)
			counter = CreateCounter(loop, type);
		if (s.mOperands[1].IsOne)
			return counter;
		return Expand(mSE.GetTruncateOrNoop(mSE.GetMulExpr(mSE.GetUnknown(counter), mSE.GetNoopOrAnyExtend(s.mOperands[1], counter.mType)), type));
	}

	/// 0, 1, 2 and so on.
	PHINode CreateCounter(Loop loop, IRType type)
	{
		let header = loop.Header;
		let counter = new PHINode(type);
		header.Insert(counter, header.mFirst, true);
		counter.SetName("indvar");
		Remember(counter);
		for (let pred in header.GetPredecessors(.. scope .()))
		{
			let known = counter.GetValueFor(pred);
			if (known != null)
				counter.AddIncoming(known, pred);
			else if (loop.Contains(pred))
			{
				let next = new Instruction(.Add, type, counter, mBuilder.GetInt(type, 1));
				next.InsertBefore(pred.Terminator);
				next.SetName("indvar.next");
				next.DebugLoc = pred.Terminator.DebugLoc;
				Remember(next);
				counter.AddIncoming(next, pred);
			}
			else
				counter.AddIncoming(mBuilder.GetInt(type, 0), pred);
		}
		return counter;
	}

	// Interface

	/// The value in front of an instruction.
	public Value Expand(SCEV s, Place place)
	{
		SetInsertPoint(place);
		return Expand(s);
	}

	/// The value with the given type, which may be a pointer for an integer or the reverse.
	public Value ExpandCodeFor(SCEV s, IRType type, Place place)
	{
		SetInsertPoint(place);
		return ExpandCodeFor(s, type);
	}

	/// The same at the current place, which may have moved along with an instruction.
	public Value ExpandCodeFor(SCEV s, IRType type)
	{
		let value = Expand(s);
		return ((type != null) && (type != value.mType)) ? NoopCast(value, type) : value;
	}

	/// Whether the expression has no division that would have to stay behind a check for zero.
	static bool IsSafeToHoist(SCEV s) => !SCEVTraversal.Contains(s, scope (expr) =>
		{
			let division = expr as SCEVUDivExpr;
			if (division == null)
				return false;
			let divisor = division.mOperands[1] as SCEVConstant;
			return (divisor == null) || divisor.IsZero;
		});

	/// The value of the expression at the current place. It is computed as far outside of loops as possible.
	Value Expand(SCEV s)
	{
		var place = Place(mBuilder.mBefore, mBuilder.mAtHead);
		if (IsSafeToHoist(s))
		{
			for (var loop = mSE.mLI.GetLoop(mBuilder.mBlock); ; loop = (Loop)loop.Parent)
			{
				if (mSE.IsLoopInvariant(s, loop))
				{
					if (loop == null)
						break;
					let preheader = loop.Preheader;
					place = (preheader != null) ? .(preheader.Terminator) : .(loop.Header.FirstInsertionPoint, true);
					continue;
				}
				// Behind the phi nodes it dominates every use in the loop.
				if ((loop != null) && mSE.HasComputableLoopEvolution(s, loop) && !mPostIncLoops.Contains(loop))
					place = .(loop.Header.FirstInsertionPoint, true);
				while ((place.mBefore != mBuilder.mBefore) && IsInserted(place.mBefore))
					place = place.mBefore.mNext;
				break;
			}
		}
		if (mInsertedExpressions.TryGetValue(.(s, place.mBefore), let known))
			return known;

		scope SavedPoint(this);
		SetInsertPoint(place);
		let toDrop = scope List<Instruction>();
		var value = FindExisting(s, place.mBefore, toDrop);
		if (value == null)
			value = FixupLCSSA(Visit(s));
		else
		{
			for (let inst in toDrop)
			{
				RememberFlags(inst);
				inst.DropPoisonGeneratingAnnotations();
				RestoreProvenFlags(inst);
				if (inst.mOpcode.CanBeNonNeg)
				{
					let source = inst.GetOperand(0);
					if (ValueTracking.IsImpliedByDomCondition(.(.ISGE), source, mBuilder.mContext.GetNull(source.mType), inst, mLayout) == true)
						inst.mFlags |= .NonNeg;
				}
			}
		}
		SetExpanded(s, place.mBefore, value);
		return value;
	}

	void RestoreProvenFlags(Instruction inst)
	{
		if (!IsOverflowing(inst.mOpcode))
			return;
		if (let flags = mSE.GetStrengthenedNoWrapFlagsFromBinOp(inst))
		{
			inst.SetHasNoUnsignedWrap(flags.HasFlag(.NUW));
			inst.SetHasNoSignedWrap(flags.HasFlag(.NSW));
		}
	}

	/// An instruction with the value that can be used in front of another one. toDrop gets those whose flags promise too much.
	Value FindExisting(SCEV s, Instruction before, List<Instruction> toDrop)
	{
		if ((!mCanonicalMode && mSE.ContainsAddRecurrence(s)) || (s is SCEVConstant) || (s is SCEVUnknown))
			return null;
		for (let value in mSE.GetSCEVValues(s))
		{
			let inst = value as Instruction;
			if ((inst == null) || (inst.mType != s.mType) || !mSE.mTree.Dominates(inst, before))
				continue;
			let loop = mSE.mLI.GetLoop(inst.mParent);
			if ((loop != null) && !loop.Contains(before.mParent))
				continue;
			if (mSE.CanReuseInstruction(s, inst, toDrop))
				return inst;
			toDrop.Clear();
		}
		return null;
	}

	/// The value for a use at the current place, which may be outside of the loop that computes it.
	Value FixupLCSSA(Value value)
	{
		let inst = value as Instruction;
		if (!mPreserveLCSSA || (inst == null))
			return value;
		let defLoop = mSE.mLI.GetLoop(inst.mParent);
		let useLoop = mSE.mLI.GetLoop(mBuilder.mBlock);
		if ((defLoop == null) || (useLoop == defLoop) || defLoop.Contains(useLoop))
			return value;

		// A use for the time being, to have it replaced.
		let context = inst.Context;
		let user = inst.mType.IsInteger ? new Instruction(.IntToPtr, context.GetPointer(), inst) : new Instruction(.PtrToInt, context.Int32Type, inst);
		mBuilder.mBlock.Insert(user, mBuilder.mBefore, mBuilder.mAtHead);
		let inserted = scope List<PHINode>();
		let unused = scope List<PHINode>();
		let lcssa = scope LCSSA(mSE.mTree, mSE.mLI) { mEvolution = mSE, mInserted = inserted, mUnused = unused };
		lcssa.FormFor(scope List<Instruction>()..Add(inst));
		for (let phi in inserted)
			Remember(phi);
		for (let phi in unused)
		{
			if (!phi.HasUses)
				phi.EraseFromParent();
		}
		let result = user.GetOperand(0);
		user.EraseFromParent();
		return result;
	}

	/// Erases what was made but is not needed, except for root.
	public void EraseDead(Value root)
	{
		let work = scope List<Value>();
		for (let inst in GetAllInserted(.. scope .()))
			work.Add(inst);
		let erased = scope HashSet<Value>();
		while (!work.IsEmpty)
		{
			let value = work.PopBack();
			if (erased.Contains(value))
				continue;
			let inst = value as Instruction;
			if ((inst == null) || (inst == root) || !IsInserted(inst) || !Local.IsTriviallyDead(inst))
				continue;
			for (int i < inst.NumOperands)
				work.Add(inst.GetOperand(i));
			erased.Add(inst);
			inst.EraseFromParent();
		}
	}

	/// Takes everything back that was made.
	public void Undo()
	{
		for (let (inst, flags) in mOriginalFlags)
			flags.Apply(inst);
		let inserted = GetAllInserted(.. scope .());
		Clear();
		for (int i = inserted.Count - 1; i >= 0; i--)
		{
			let inst = inserted[i];
			if (inst.HasUses)
				inst.ReplaceAllUsesWith(inst.Context.GetPoison(inst.mType));
			inst.EraseFromParent();
		}
	}

	// Checks

	/// Whether the computation cannot trap and has a place.
	public bool IsSafeToExpand(SCEV s) => !SCEVTraversal.Contains(s, scope [&] (expr) =>
		{
			if (let division = expr as SCEVUDivExpr)
				return !mSE.IsKnownNonZero(division.mOperands[1]);
			if (let recurrence = expr as SCEVAddRecExpr)
				return (recurrence.mLoop.Preheader == null) && (!mCanonicalMode || !recurrence.IsAffine);
			return false;
		});

	/// Whether the operands are known in front of the instruction as well.
	public bool IsSafeToExpandAt(SCEV s, Instruction before)
	{
		if (!IsSafeToExpand(s))
			return false;
		if (mSE.ProperlyDominates(s, before.mParent))
			return true;
		if (!mSE.Dominates(s, before.mParent))
			return false;
		if (before.IsTerminator)
			return true;
		if (let unknown = s as SCEVUnknown)
		{
			for (int i < before.NumOperands)
			{
				if (before.GetOperand(i) == unknown.mValue)
					return true;
			}
		}
		return false;
	}
}
