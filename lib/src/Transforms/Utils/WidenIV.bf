// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SimplifyIndVar.cpp (WidenIV)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Utils;

/// An induction variable and the type it should get.
class WideIVInfo
{
	public PHINode mNarrow;
	/// The widest legal integer it is extended to, or null.
	public IRType mWideType;
	public bool mIsSigned;
}

/// Replaces an induction variable by a wider one, so that its uses need no extension.
class InductionWidener
{
	enum ExtendKind { Zero, Sign, Unknown }

	/// A use of the narrow variable, and the wide value of what it uses.
	struct NarrowUse : this(Instruction def, Instruction user, Instruction wideDef, bool neverNegative);

	struct DefUse : this(Instruction def, Instruction user), IHashable
	{
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(def) / 16 * 31 + (int)Internal.UnsafeCastToPtr(user) / 16;
	}

	/// An operation to look at as if it were an addition, subtraction or multiplication.
	struct Operation : this(Opcode opcode, Value a, Value b, InstFlags flags);

	PHINode mOriginal;
	IRType mWideType;
	LoopInfo mLoops;
	Loop mLoop;
	ScalarEvolution mSE;
	DominatorTree mTree;
	WeakValueList mDead;
	bool mHasGuards;
	bool mUsePostIncrementRanges;

	PHINode mWidePhi;
	Instruction mWideInc;
	SCEV mWideIncExpr;
	HashSet<Instruction> mWidened = new .() ~ delete _;
	Dictionary<Instruction, ExtendKind> mExtendKinds = new .() ~ delete _;
	/// Ranges of incremented values that hold for a user because of conditions in front of it.
	Dictionary<DefUse, ConstantRange> mPostIncRanges = new .() ~ delete _;
	List<NarrowUse> mUses = new .() ~ delete _;

	public this(WideIVInfo info, LoopInfo loops, ScalarEvolution evolution, DominatorTree tree, WeakValueList dead, bool hasGuards, bool usePostIncrementRanges)
	{
		mOriginal = info.mNarrow;
		mWideType = info.mWideType;
		mLoops = loops;
		mLoop = loops.GetLoop(mOriginal.mParent);
		mSE = evolution;
		mTree = tree;
		mDead = dead;
		mHasGuards = hasGuards;
		mUsePostIncrementRanges = usePostIncrementRanges;
		mExtendKinds[mOriginal] = info.mIsSigned ? .Sign : .Zero;
	}

	SCEV Extend(SCEV s, bool signed) => signed ? mSE.GetSignExtendExpr(s, mWideType) : mSE.GetZeroExtendExpr(s, mWideType);

	bool IsSigned(Instruction def) => mExtendKinds[def] == .Sign;

	SCEVAddRecExpr AsRecurrence(SCEV s)
	{
		let recurrence = s as SCEVAddRecExpr;
		return ((recurrence != null) && (recurrence.mLoop == mLoop)) ? recurrence : null;
	}

	/// Where to compute the operand of a user, or null if a phi node only gets it from unreachable blocks.
	Instruction GetInsertPointFor(Instruction user, Instruction def)
	{
		let phi = user as PHINode;
		if (phi == null)
			return user;
		BasicBlock block = null;
		for (int i < phi.NumIncoming)
		{
			let incoming = phi.GetIncomingBlock(i);
			if ((phi.GetIncomingValue(i) == def) && mTree.IsReachable(incoming))
				block = (block == null) ? incoming : mTree.FindNearestCommonDominator(block, incoming);
		}
		if (block == null)
			return null;
		let loop = mLoops.GetLoop(def.mParent);
		for (var node = mTree.GetNode(block); node != null; node = node.mIDom)
		{
			if (mLoops.GetLoop(node.mBlock) == loop)
				return node.mBlock.Terminator;
		}
		Runtime.FatalError("definition does not dominate its use");
	}

	/// In front of the outermost loop in which the value does not change.
	Value CreateExtend(Value value, bool signed, Instruction user)
	{
		let builder = scope FoldingBuilder(user);
		for (var loop = mLoops.GetLoop(user.mParent); (loop != null) && (loop.Preheader != null) && loop.IsInvariant(value); loop = (Loop)loop.Parent)
		{
			builder.SetInsertPoint(loop.Preheader.Terminator);
			builder.mLocation = loop.Preheader.Terminator.DebugLoc;
		}
		return signed ? builder.CreateSExt(value, mWideType) : builder.CreateZExt(value, mWideType);
	}

	/// The user with wide operands.
	Instruction CreateWide(NarrowUse use, bool signed)
	{
		let user = use.user;
		let a = (user.GetOperand(0) == use.def) ? use.wideDef : CreateExtend(user.GetOperand(0), signed, user);
		let b = (user.GetOperand(1) == use.def) ? use.wideDef : CreateExtend(user.GetOperand(1), signed, user);
		let result = scope FoldingBuilder(user).Insert(Instruction.CreateBinary(user.mOpcode, a, b), user.Name);
		// The name is only taken for a moment, but upstream's numbering of others depends on that.
		result.SetName("");
		result.CopyIRFlags(user);
		return result;
	}

	/// The wide user, or null if it is not known to compute the recurrence.
	Instruction CloneUser(NarrowUse use, SCEVAddRecExpr recurrence)
	{
		let user = use.user;
		var signed = IsSigned(use.def);
		switch (user.mOpcode)
		{
		case .And, .Or, .Xor, .Shl, .LShr, .AShr: return CreateWide(use, signed);
		case .Add, .Mul, .UDiv, .Sub:
			let isFirst = user.GetOperand(0) == use.def;
			bool IsCorrect(bool signed)
			{
				let wide = mSE.GetSCEV(use.wideDef);
				let other = Extend(mSE.GetSCEV(user.GetOperand(isFirst ? 1 : 0)), signed);
				return Compute(user.mOpcode, isFirst ? wide : other, isFirst ? other : wide) == recurrence;
			}
			if (!IsCorrect(signed))
			{
				signed = !signed;
				if (!IsCorrect(signed))
					return null;
			}
			return CreateWide(use, signed);
		default: return null;
		}
	}

	SCEV Compute(Opcode opcode, SCEV a, SCEV b)
	{
		switch (opcode)
		{
		case .Add: return mSE.GetAddExpr(a, b);
		case .Sub: return mSE.GetMinusSCEV(a, b);
		case .Mul: return mSE.GetMulExpr(a, b);
		case .UDiv: return mSE.GetUDivExpr(a, b);
		default: Runtime.FatalError("unexpected operation");
		}
	}

	static Operation? MatchOperation(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Add, .Sub, .Mul: return Operation(inst.mOpcode, inst.GetOperand(0), inst.GetOperand(1), inst.NoWrapKind);
		case .Or: return inst.IsDisjoint ? Operation(.Add, inst.GetOperand(0), inst.GetOperand(1), .NUW | .NSW) : null;
		case .Shl:
			let amount = inst.GetOperand(1) as ConstantInt;
			if (amount == null)
				return null;
			let bits = amount.mType.BitWidth;
			if (!amount.mValue.ULt((uint64)bits))
				return null;
			var flags = inst.mFlags & .NUW;
			// Without nuw the sign bit may change when the sign bit of the factor is set.
			if (inst.HasNoSignedWrap && (inst.HasNoUnsignedWrap || amount.mValue.ULt((uint64)(bits - 1))))
				flags |= .NSW;
			return Operation(.Mul, inst.GetOperand(0), ConstantInt.Get(inst.mType, APInt.OneBit(bits, (int)amount.mValue.ZExtValue)), flags);
		default: return null;
		}
	}

	/// The recurrence of the user if extending its operands is the same as extending the result.
	SCEVAddRecExpr GetExtendedOperandRecurrence(NarrowUse use, out ExtendKind kind)
	{
		kind = .Unknown;
		let found = MatchOperation(use.user);
		if (!found.HasValue)
			return null;
		let operation = found.Value;
		let otherIsSecond = operation.a == use.def;
		var extend = mExtendKinds[use.def];
		if (!((extend == .Sign) && operation.flags.HasFlag(.NSW)) && !((extend == .Zero) && operation.flags.HasFlag(.NUW)))
		{
			if (!use.neverNegative)
				return null;
			if (operation.flags.HasFlag(.NSW))
				extend = .Sign;
			else if (operation.flags.HasFlag(.NUW))
				extend = .Zero;
			else
				return null;
		}
		let other = Extend(mSE.GetSCEV(otherIsSecond ? operation.b : operation.a), extend == .Sign);
		// Without the flags of the operation, which may only hold where it is executed.
		let wide = mSE.GetSCEV(use.wideDef);
		let recurrence = AsRecurrence(Compute(operation.opcode, otherIsSecond ? wide : other, otherIsSecond ? other : wide));
		if (recurrence != null)
			kind = extend;
		return recurrence;
	}

	/// The recurrence of the extended user.
	SCEVAddRecExpr GetWideRecurrence(NarrowUse use, out ExtendKind kind)
	{
		kind = .Unknown;
		if (!mSE.IsSCEVable(use.user.mType))
			return null;
		let narrow = mSE.GetSCEV(use.user);
		if (mSE.GetTypeSizeInBits(narrow.mType) >= mSE.GetTypeSizeInBits(mWideType))
			return null;
		SCEVAddRecExpr recurrence;
		if (use.neverNegative)
		{
			let extended = Extend(narrow, true);
			kind = (extended is SCEVAddRecExpr) ? .Sign : .Zero;
			recurrence = AsRecurrence((kind == .Sign) ? extended : Extend(narrow, false));
		}
		else
		{
			kind = mExtendKinds[use.def];
			recurrence = AsRecurrence(Extend(narrow, kind == .Sign));
		}
		if (recurrence == null)
			kind = .Unknown;
		return recurrence;
	}

	/// Leaves a use as it is, but with the lower bits of the wide variable.
	void TruncateUse(NarrowUse use)
	{
		let before = GetInsertPointFor(use.user, use.def);
		if (before == null)
			return;
		let kind = mExtendKinds[use.def];
		let trunc = scope FoldingBuilder(before).CreateTrunc(use.wideDef, use.def.mType, default, use.neverNegative || (kind == .Zero),
			use.neverNegative || (kind == .Sign));
		use.user.ReplaceUsesOfWith(use.def, trunc);
	}

	bool WidenCompare(NarrowUse use)
	{
		let compare = AsICmpInst(use.user);
		if (compare == null)
			return false;
		let signed = IsSigned(use.def);
		var preferSigned = compare.HasSameSign ? signed : compare.mPredicate.IsSigned;
		if (!use.neverNegative && (signed != preferSigned))
			return false;
		let other = compare.GetOperand((compare.GetOperand(0) == use.def) ? 1 : 0);
		compare.ReplaceUsesOfWith(use.def, use.wideDef);
		if (mSE.GetTypeSizeInBits(other.mType) < mSE.GetTypeSizeInBits(mWideType))
		{
			// This may get rid of an extension.
			if (use.neverNegative && IsSExtInst(other) && !compare.mPredicate.IsSigned)
				preferSigned = true;
			compare.ReplaceUsesOfWith(other, CreateExtend(other, preferSigned, compare));
		}
		return true;
	}

	/// Widens an operation whose other operand is arbitrary if its result is only extended or compared.
	bool WidenWithVariantUse(NarrowUse use)
	{
		let user = use.user;
		if ((user.mOpcode != .Add) && (user.mOpcode != .Sub) && (user.mOpcode != .Mul))
			return false;
		let kind = mExtendKinds[use.def];
		let canExtend = (kind == .Sign) ? user.HasNoSignedWrap : user.HasNoUnsignedWrap;

		let extensions = scope List<Instruction>();
		let exitPhis = scope List<PHINode>();
		let compares = scope List<CmpInst>();
		for (let item in user.Users)
		{
			let next = (Instruction)item;
			if (next == use.def)
				continue;
			if (!mLoop.Contains(next.mParent))
			{
				let phi = (PHINode)next;
				if (phi.NumIncoming != 1)
					return false;
				exitPhis.Add(phi);
				continue;
			}
			if (let compare = AsICmpInst(next))
			{
				if ((kind == .Zero) ? compare.mPredicate.IsSigned : compare.mPredicate.IsUnsigned)
					return false;
				compares.Add(compare);
				continue;
			}
			if ((next.mOpcode != ((kind == .Sign) ? Opcode.SExt : Opcode.ZExt)) || (next.mType != mWideType))
				return false;
			extensions.Add(next);
		}
		if (extensions.IsEmpty)
		{
			mDead.Add(user);
			return true;
		}

		var signedOther = kind == .Sign;
		if (!canExtend)
		{
			// Adding a negative constant is a subtraction that may be known not to wrap.
			if ((user.mOpcode != .Add) || (kind != .Zero) || (user.GetOperand(0) != use.def) || (user.GetOperand(1) == use.def))
				return false;
			let a = mSE.GetSCEV(user.GetOperand(0)), b = mSE.GetSCEV(user.GetOperand(1));
			if (!mSE.IsKnownNegative(b) ||
				!mSE.IsKnownPredicateAt(.IUGE, a, mSE.GetNegativeSCEV(b), InductionUserSimplifier.FindCommonDominator(extensions, mTree)))
				return false;
			signedOther = true;
		}
		if (AsRecurrence(mSE.GetSCEV(use.wideDef)) == null)
			return false;

		let wide = CreateWide(use, signedOther);
		mExtendKinds[user] = kind;
		for (let cast in extensions)
		{
			cast.ReplaceAllUsesWith(wide);
			mDead.Add(cast);
		}
		let builder = scope FoldingBuilder(user);
		for (let phi in exitPhis)
		{
			builder.SetInsertPoint(phi);
			builder.mLocation = phi.DebugLoc;
			let widePhi = builder.Phi(wide.mType, scope $"{phi.Name}.wide");
			widePhi.AddIncoming(wide, phi.mParent.SinglePredecessor);
			let start = phi.mParent.FirstInsertionPoint;
			builder.SetInsertPoint(start, true);
			builder.mLocation = start.DebugLoc;
			phi.ReplaceAllUsesWith(builder.CreateTrunc(widePhi, phi.mType));
			mDead.Add(phi);
		}
		for (let compare in compares)
		{
			builder.SetInsertPoint(compare);
			builder.mLocation = compare.DebugLoc;
			Value GetWide(Value value) => (value == user) ? wide :
				((kind == .Zero) ? builder.CreateZExt(value, wide.mType) : builder.CreateSExt(value, wide.mType));
			let a = GetWide(compare.GetOperand(0));
			let b = GetWide(compare.GetOperand(1));
			compare.ReplaceAllUsesWith(builder.CreateICmp(compare.mPredicate, a, b, scope $"{compare.Name}.wide"));
			mDead.Add(compare);
		}
		return true;
	}

	/// Widens a user that evaluates to a recurrence, or returns null.
	Instruction WidenRecurrence(NarrowUse use, SCEVExpander expander)
	{
		var recurrence = GetExtendedOperandRecurrence(use, var kind);
		if (recurrence == null)
			recurrence = GetWideRecurrence(use, out kind);
		if (recurrence == null)
			return null;

		Instruction wide = null;
		if ((mWideInc != null) && (recurrence == mWideIncExpr))
		{
			let recomputeFlags = !SCEVExpander.CanReuseFlagsFromOriginalIncrement(mOriginal, mWidePhi, use.user, mWideInc) ||
				(use.user.HasNoUnsignedWrap != mWideInc.HasNoUnsignedWrap) || (use.user.HasNoSignedWrap != mWideInc.HasNoSignedWrap);
			if (expander.HoistIncrement(mWideInc, use.user, recomputeFlags))
				wide = mWideInc;
		}
		if (wide == null)
			wide = CloneUser(use, recurrence);
		if (wide == null)
			return null;
		if (recurrence != mSE.GetSCEV(wide))
		{
			mDead.Add(wide);
			return null;
		}
		Local.ReplaceAllDbgUsesWith(use.user, wide, wide, mTree);
		mExtendKinds[use.user] = kind;
		return wide;
	}

	/// Returns the wide user if there is one whose own users should be widened.
	Instruction WidenUse(NarrowUse use, SCEVExpander expander)
	{
		let user = use.user;
		let canSignExtend = use.neverNegative || (mExtendKinds[use.def] == .Sign);
		let canZeroExtend = use.neverNegative || (mExtendKinds[use.def] == .Zero);
		if (let phi = user as PHINode)
		{
			if (mLoops.GetLoop(phi.mParent) != mLoop)
			{
				if (phi.NumIncoming != 1)
					TruncateUse(use);
				else if (phi.mParent.Terminator.mOpcode != .CatchSwitch)
				{
					let wide = new PHINode(use.wideDef.mType);
					wide.InsertBefore(phi);
					wide.SetName(scope $"{phi.Name}.wide");
					wide.AddIncoming(use.wideDef, phi.GetIncomingBlock(0));
					let start = phi.mParent.FirstInsertionPoint;
					let builder = scope FoldingBuilder(start);
					builder.SetInsertPoint(start, true);
					phi.ReplaceAllUsesWith(builder.CreateTrunc(wide, use.def.mType, default, canZeroExtend, canSignExtend));
					mDead.Add(phi);
				}
				return null;
			}
		}

		let isSignExtension = (user.mOpcode == .SExt) || ((user.mOpcode == .ZExt) && user.HasNonNeg);
		if ((isSignExtension && canSignExtend) || ((user.mOpcode == .ZExt) && canZeroExtend))
		{
			Value replacement = use.wideDef;
			if (user.mType != mWideType)
			{
				if (mSE.GetTypeSizeInBits(user.mType) < mSE.GetTypeSizeInBits(mWideType))
					replacement = scope FoldingBuilder(user).CreateTrunc(use.wideDef, user.mType, default, canZeroExtend, canSignExtend);
				else
				{
					// The wide variable may be widened again later.
					user.ReplaceUsesOfWith(use.def, use.wideDef);
					replacement = user;
				}
			}
			if (replacement != user)
			{
				user.ReplaceAllUsesWith(replacement);
				mDead.Add(user);
			}
			return null;
		}

		if (let wide = WidenRecurrence(use, expander))
			return wide;
		if (!WidenCompare(use) && !WidenWithVariantUse(use))
			TruncateUse(use);
		return null;
	}

	void PushUsers(Instruction def, Instruction wide)
	{
		let narrow = mSE.GetSCEV(def);
		let isNonNegative = mSE.IsKnownPredicate(.ISGE, narrow, mSE.GetZero(narrow.mType));
		for (let item in def.Users)
		{
			let user = (Instruction)item;
			if (!mWidened.Add(user))
				continue;
			bool isUseNonNegative = false;
			if (!isNonNegative && mPostIncRanges.TryGetValue(.(def, user), let range))
				isUseNonNegative = !range.SignedMin.IsNegative;
			mUses.Add(.(def, user, wide, isNonNegative || isUseNonNegative));
		}
	}

	/// Returns the new phi node, or null if there is none. The old one has no uses then, except for its own cycle.
	public PHINode Create(SCEVExpander expander)
	{
		if (!(mSE.GetSCEV(mOriginal) is SCEVAddRecExpr))
			return null;
		let recurrence = AsRecurrence(Extend(mSE.GetSCEV(mOriginal), IsSigned(mOriginal)));
		if (recurrence == null)
			return null;
		if (mUsePostIncrementRanges)
			CalculatePostIncRanges();

		let expanded = expander.ExpandCodeFor(recurrence, mWideType, mLoop.Header.FirstInsertionPoint);
		mWidePhi = expanded as PHINode;
		if (mWidePhi == null)
		{
			if (!expanded.HasUses && (expanded is Instruction) && expander.IsInserted((Instruction)expanded))
				mDead.Add(expanded);
			return null;
		}

		if (let latch = mLoop.Latch)
		{
			mWideInc = mWidePhi.GetValueFor(latch) as Instruction;
			if (mWideInc != null)
			{
				mWideIncExpr = mSE.GetSCEV(mWideInc);
				let original = (Instruction)mOriginal.GetValueFor(latch);
				mWideInc.DebugLoc = original.DebugLoc;
				// The wide one cannot wrap where the narrow one does not.
				if (SCEVExpander.CanReuseFlagsFromOriginalIncrement(mOriginal, mWidePhi, original, mWideInc) && IsOverflowingBinaryOperator(original))
					mWideInc.mFlags |= original.NoWrapKind;
			}
		}

		mWidened.Add(mOriginal);
		PushUsers(mOriginal, mWidePhi);
		while (!mUses.IsEmpty)
		{
			let use = mUses.PopBack();
			if (let wide = WidenUse(use, expander))
				PushUsers(use.user, wide);
			if (!use.def.HasUses)
				mDead.Add(use.def);
		}
		Local.ReplaceAllDbgUsesWith(mOriginal, mWidePhi, mWidePhi, mTree);
		return mWidePhi;
	}

	/// Looks for conditions in the loop that bound def = x +nsw c for its user.
	void CalculatePostIncRange(Instruction def, Instruction user)
	{
		if ((def.mOpcode != .Add) || !def.HasNoSignedWrap)
			return;
		let x = def.GetOperand(0);
		let constant = def.GetOperand(1) as ConstantInt;
		if ((constant == null) || constant.mValue.IsNegative)
			return;

		void UpdateFrom(Value condition, bool isTrue)
		{
			let compare = AsICmpInst(condition);
			if ((compare == null) || (compare.GetOperand(0) != x))
				return;
			let predicate = isTrue ? compare.mPredicate : compare.mPredicate.Inverse;
			let bounds = mSE.GetSignedRange(mSE.GetSCEV(compare.GetOperand(1)));
			let range = ConstantRange.MakeAllowedICmpRegion(predicate, bounds).AddWithNoWrap(ConstantRange(constant.mValue), .NSW);
			let key = DefUse(def, user);
			mPostIncRanges[key] = mPostIncRanges.TryGetValue(key, let known) ? range.IntersectWith(known) : range;
		}

		void UpdateFromGuards(Instruction last)
		{
			if (!mHasGuards)
				return;
			for (var inst = last; inst != null; inst = inst.mPrev)
			{
				if (IsGuard(inst))
					UpdateFrom(inst.GetOperand(0), true);
			}
		}

		UpdateFromGuards(user);
		let block = user.mParent;
		if (!mTree.IsReachable(block))
			return;
		for (var node = mTree.GetNode(block).mIDom; mLoop.Contains(node.mBlock); node = node.mIDom)
		{
			let branch = node.mBlock.Terminator;
			UpdateFromGuards(branch);
			if (!branch.IsConditional)
				continue;
			let ifTrue = branch.GetSuccessor(0), ifFalse = branch.GetSuccessor(1);
			if (ifTrue == ifFalse)
				continue;
			if (mTree.EdgeDominates(node.mBlock, ifTrue, block))
				UpdateFrom(branch.GetOperand(0), true);
			if (mTree.EdgeDominates(node.mBlock, ifFalse, block))
				UpdateFrom(branch.GetOperand(0), false);
		}
	}

	void CalculatePostIncRanges()
	{
		let visited = scope HashSet<Instruction>();
		let work = scope List<Instruction>();
		work.Add(mOriginal);
		visited.Add(mOriginal);
		while (!work.IsEmpty)
		{
			let def = work.PopBack();
			for (let item in def.Users)
			{
				let user = (Instruction)item;
				if (!mLoop.Contains(user.mParent) || !visited.Add(user))
					continue;
				work.Add(user);
				CalculatePostIncRange(def, user);
			}
		}
	}
}
