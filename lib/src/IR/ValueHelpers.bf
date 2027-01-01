// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of further parts of llvm/lib/IR/{Constants,Instruction,Instructions,Type,Function}.cpp and llvm/include/llvm/IR/Operator.h
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

/// Element count of a vector; a multiple of vscale for scalable ones.
struct ElementCount : IHashable
{
	public uint64 mCount;
	public bool mScalable;

	public this(uint64 count, bool isScalable)
	{
		mCount = count;
		mScalable = isScalable;
	}

	public static Self GetFixed(uint64 count) => .(count, false);
	public static Self GetScalable(uint64 count) => .(count, true);
	public uint64 KnownMinValue => mCount;
	public uint64 FixedValue => mCount;
	public bool IsScalable => mScalable;
	/// Also for every vscale.
	public bool IsKnownEven => mCount % 2 == 0;
	public bool IsScalar => !mScalable && (mCount == 1);
	public int GetHashCode() => (int)mCount * 2 + (mScalable ? 1 : 0);
	/// Known minimum.
	public static operator uint64(Self self) => self.mCount;
	public static operator int(Self self) => (int)self.mCount;
	public bool IsFixed => !mScalable;
	public static bool operator==(Self a, Self b) => (a.mCount == b.mCount) && (a.mScalable == b.mScalable);
	public static bool operator!=(Self a, Self b) => !(a == b);
}

/// A size in bits or bytes; a multiple of vscale for scalable types. Converts to a number for sizes known to be fixed.
struct TypeSize
{
	public uint64 mSize;
	public bool mScalable;

	public this(uint64 size, bool isScalable = false)
	{
		mSize = size;
		mScalable = isScalable;
	}

	public bool IsScalable => mScalable;
	public bool IsFixed => !mScalable;
	public bool IsZero => mSize == 0;
	public uint64 FixedValue => mSize;
	public uint64 KnownMinValue => mSize;
	public static operator Self(uint64 size) => .(size);
	public static operator uint64(Self self) => self.mSize;
	public static explicit operator int(Self self) => (int)self.mSize;
	public static bool operator<(Self a, Self b) => a.mSize < b.mSize;
	public static bool operator>(Self a, Self b) => a.mSize > b.mSize;
	public static bool operator<=(Self a, Self b) => a.mSize <= b.mSize;
	public static bool operator>=(Self a, Self b) => a.mSize >= b.mSize;
	public static bool operator==(Self a, Self b) => (a.mSize == b.mSize) && ((a.mScalable == b.mScalable) || (a.mSize == 0));
	public static bool operator!=(Self a, Self b) => !(a == b);
	/// a <= b for every vscale.
	public static bool IsKnownLE(Self a, Self b) => (!a.mScalable || b.mScalable) && (a.mSize <= b.mSize);
	public static bool IsKnownLT(Self a, Self b) => (!a.mScalable || b.mScalable) && (a.mSize < b.mSize);
	public static bool IsKnownGE(Self a, Self b) => IsKnownLE(b, a);
	public static bool IsKnownGT(Self a, Self b) => IsKnownLT(b, a);
}

extension DataLayout
{
	public TypeSize TypeSizeInBits(IRType type) => .(SizeInBits(type), type.IsScalable);
	public TypeSize TypeStoreSize(IRType type) => .(StoreSize(type), type.IsScalable);
	public TypeSize TypeStoreSizeInBits(IRType type) => .(StoreSize(type) * 8, type.IsScalable);
	public TypeSize TypeAllocSize(IRType type) => .(AllocSize(type), type.IsScalable);
	public TypeSize TypeAllocSizeInBits(IRType type) => .(AllocSize(type) * 8, type.IsScalable);
	public bool TypeSizeEqualsStoreSize(IRType type) => SizeInBits(type) == StoreSize(type) * 8;
	public bool IsNonIntegralPointerType(IRType type) => type.IsPointer && IsNonIntegral(type.AddressSpace);
	public int64 GetIndexedOffsetInType(IRType type, Span<Value> indices)
	{
		var offset = APInt(64, 0);
		GEPOperator.AccumulateConstantOffset(type, indices, this, ref offset);
		return offset.SExtValue;
	}
}

extension IRType
{
	public bool IsFixedVector => mKind == .FixedVector;
	public int MinNumElements => (int)NumElements;
	// Null when the type is of another kind.
	public IRType AsVector => IsVector ? this : null;
	public IRType AsFixedVector => IsFixedVector ? this : null;
	public IRType AsScalableVector => IsScalableVector ? this : null;
	public IRType AsStruct => IsStruct ? this : null;
	public IRType AsArray => IsArray ? this : null;
	public IRType AsInteger => IsInteger ? this : null;
	public IRType AsPointer => IsPointer ? this : null;
	public IRType AsTargetExt => IsTargetExt ? this : null;
	public bool IsIntOrIntVectorOf(int width) => ScalarType.IsIntegerOf(width);
	/// 0 for pointers, whose size depends on the data layout.
	public int ScalarSizeInBits => ScalarType.PrimitiveSizeInBits;
	public ElementCount ElementCount => .(mNumber, IsScalableVector);
	/// Has infinities, NaNs and denormals in the usual form.
	public bool IsIEEELikeFPTy => (mKind == .Half) || (mKind == .BFloat) || (mKind == .Float) || (mKind == .Double) || (mKind == .FP128);
	/// All values are of the form that IEEE 754 describes, or its extensions.
	public bool IsIEEE => IsFloatingPoint && (mKind != .PPCFP128);
	public bool IsMultiUnitFP => mKind == .PPCFP128;
	/// Bits of precision, or -1 when it is not a fixed number.
	public int FPMantissaWidth => (ScalarType.mKind == .PPCFP128) ? -1 : ScalarType.FloatKind.Precision;
	public IRType WithNewType(IRType scalar) => WithScalarType(scalar);
	public IRType WithNewBitWidth(int width) => WithScalarType(mContext.GetInt(width));
	public IRType ExtendedType => WithNewBitWidth(ScalarSizeInBits * 2);

	public static IRType Vector(IRType element, ElementCount count) => element.mContext.GetVector(element, count.mCount, count.mScalable);
	public static IRType Vector(IRType element, uint64 count, bool isScalable = false) => element.mContext.GetVector(element, count, isScalable);
	public static IRType Vector(IRType element, IRType like) => element.mContext.GetVector(element, like.mNumber, like.IsScalableVector);
	/// Integers of the same size in place of the elements.
	public static IRType IntegerVector(IRType vector) => vector.WithScalarType(vector.mContext.GetInt(vector.ScalarSizeInBits));
}

/// Lists the operands of a user.
struct OperandEnumerator : IEnumerator<Value>, IEnumerable<Value>
{
	User mUser;
	int mIndex;
	int mEnd;

	public this(User user, int start, int end)
	{
		mUser = user;
		mIndex = start;
		mEnd = end;
	}

	public Self GetEnumerator() => this;

	public Result<Value> GetNext() mut
	{
		if (mIndex >= mEnd)
			return .Err;
		return mUser.GetOperand(mIndex++);
	}
}

/// Lists the operand slots of a user.
struct OperandUseEnumerator : IEnumerator<Use*>, IEnumerable<Use*>
{
	Use* mNext;
	Use* mEnd;
	int mStep;

	public this(Use* start, Use* end, int step = 1)
	{
		mStep = step;
		mNext = start;
		mEnd = end;
	}

	public Self GetEnumerator() => this;

	public Result<Use*> GetNext() mut
	{
		if (mNext == mEnd)
			return .Err;
		let use = mNext;
		mNext += mStep;
		return use;
	}
}

/// Lists the users of a value, once per use. The current use may be changed or removed during the walk.
struct UserEnumerator : IEnumerator<User>, IEnumerable<User>
{
	Use* mNext;

	public this(Use* first) { mNext = first; }

	public Self GetEnumerator() => this;

	public Result<User> GetNext() mut
	{
		if (mNext == null)
			return .Err;
		let user = mNext.mUser;
		mNext = mNext.mNext;
		return user;
	}
}

/// Enumerators that work as a list to walk, for GetEnumerator without further state.
struct PhiEnumerator : IEnumerator<PHINode>, IEnumerable<PHINode>
{
	Instruction mNext;

	public this(Instruction first) { mNext = first; }

	public Self GetEnumerator() => this;

	public Result<PHINode> GetNext() mut
	{
		if ((mNext == null) || (mNext.mOpcode != .PHI))
			return .Err;
		let current = (PHINode)mNext;
		mNext = mNext.mNext;
		return current;
	}
}

extension Value
{
	public UserEnumerator Users => .(mUseList);
	/// All uses belong to one user.
	public bool HasOneUser
	{
		get
		{
			if (mUseList == null)
				return false;
			for (let user in Users)
			{
				if (user != mUseList.mUser)
					return false;
			}
			return true;
		}
	}

	public bool HasNUses(int count)
	{
		var use = mUseList;
		for (int i = 0; i < count; i++)
		{
			if (use == null)
				return false;
			use = use.mNext;
		}
		return use == null;
	}

	public bool HasNUsesOrMore(int count)
	{
		var use = mUseList;
		for (int i = 0; i < count; i++)
		{
			if (use == null)
				return false;
			use = use.mNext;
		}
		return true;
	}

	public User UniqueUser => HasOneUser ? mUseList.mUser : null;
	/// The use that is the only one.
	public Use* SingleUse => HasOneUse ? mUseList : null;

	/// Number of the intrinsic called, or None.
	public IntrinsicID IntrinsicID
	{
		get
		{
			let inst = this as Instruction;
			return (inst != null) ? inst.IntrinsicID : .None;
		}
	}

	public bool IsUsedInBasicBlock(BasicBlock block)
	{
		for (let user in Users)
		{
			let inst = user as Instruction;
			if ((inst != null) && (inst.mParent == block))
				return true;
		}
		return false;
	}

	public bool IsSwiftError
	{
		get
		{
			if (let argument = this as Argument)
				return argument.mFunc.mAttributes.HasParam(argument.mIndex, .SwiftError);
			let alloca = this as AllocaInst;
			return (alloca != null) && alloca.mSwiftError;
		}
	}
}

extension User
{
	public OperandEnumerator Operands => .(this, 0, NumOperands);
	public OperandUseEnumerator OperandUses => .(mOperands, mOperands + NumOperands, (this is PHINode) ? 2 : 1);
	public OperandEnumerator OperandsFrom(int start) => .(this, start, NumOperands);

	/// Flags of an instruction or constant expression.
	public InstFlags OperatorFlags
	{
		get
		{
			if (let inst = this as Instruction)
				return inst.mFlags;
			if (let expr = this as ConstantExpr)
				return expr.mFlags;
			return .None;
		}
	}

	/// The opcode of an instruction or constant expression, or an impossible one.

	public bool HasNoSignedWrap => OperatorFlags.HasFlag(.NSW);
	public bool HasNoUnsignedWrap => OperatorFlags.HasFlag(.NUW);
	/// nuw, nsw or both.
	public InstFlags NoWrapKind => OperatorFlags & (.NUW | .NSW);
	public bool IsExact => OperatorFlags.HasFlag(.Exact);
	public bool IsDisjoint => OperatorFlags.HasFlag(.Disjoint);
	public bool HasNonNeg => OperatorFlags.HasFlag(.NonNeg);
	public bool HasSameSign => OperatorFlags.HasFlag(.SameSign);
	public FastMathFlags FastMathFlags => .(OperatorFlags);
	public bool HasNoNaNs => OperatorFlags.HasFlag(.NoNaNs);
	public bool HasNoInfs => OperatorFlags.HasFlag(.NoInfs);
	public bool HasNoSignedZeros => OperatorFlags.HasFlag(.NoSignedZeros);
	public bool HasAllowReassoc => OperatorFlags.HasFlag(.Reassoc);
	public bool HasAllowReciprocal => OperatorFlags.HasFlag(.AllowReciprocal);
	public bool HasAllowContract => OperatorFlags.HasFlag(.AllowContract);
	public bool HasApproxFunc => OperatorFlags.HasFlag(.ApproxFunc);
	public bool IsFast => (OperatorFlags & .FastMath) == .FastMath;

	// getelementptr instructions and constant expressions

	public IRType GEPSourceType => (this is GetElementPtrInst) ? ((GetElementPtrInst)this).mSourceType : ((ConstantExpr)this).mSourceType;
	public GEPNoWrapFlags GEPFlags => .(OperatorFlags);
	public bool IsInBounds => OperatorFlags.HasFlag(.InBounds);
	public OperandEnumerator Indices => .(this, 1, NumOperands);

	public IRType GEPResultElementType
	{
		get
		{
			let operands = scope List<Value>();
			for (let operand in Operands)
				operands.Add(operand);
			return GetElementPtrInst.GetIndexedType(GEPSourceType, operands);
		}
	}

	public bool HasAllConstantIndices
	{
		get
		{
			for (let index in Indices)
			{
				if (!(index is ConstantInt))
					return false;
			}
			return true;
		}
	}

	public bool HasAllZeroIndices
	{
		get
		{
			for (let index in Indices)
			{
				let number = index as ConstantInt;
				if ((number == null) || !number.mValue.IsZero)
					return false;
			}
			return true;
		}
	}

	/// Adds the distance from the base pointer when all indices are constant.
	public bool AccumulateConstantOffset(DataLayout layout, ref APInt offset)
	{
		GEPOperator gep;
		return GEPOperator.Match(this, out gep) && gep.AccumulateConstantOffset(layout, ref offset);
	}

	/// Flags whose violation gives poison. nnan and ninf count as such.
	public bool HasPoisonGeneratingFlags
	{
		get
		{
			let flags = OperatorFlags;
			return (flags & (.NUW | .NSW | .Exact | .Disjoint | .NonNeg | .SameSign | .InBounds | .NUSW | .NoNaNs | .NoInfs)) != 0;
		}
	}

	public bool HasPoisonGeneratingAnnotations
	{
		get
		{
			let inst = this as Instruction;
			return HasPoisonGeneratingFlags || ((inst != null) && (inst.HasPoisonGeneratingReturnAttributes || inst.HasPoisonGeneratingMetadata));
		}
	}

	public void SwapOperands(int a, int b) => mOperands[a].Swap(ref mOperands[b]);
}

extension Instruction
{
	/// Number of the intrinsic called, or None. Hides the slower property of Value.
	public new IntrinsicID IntrinsicID
	{
		get
		{
			if (mOpcode > .Call)
				return .None;
			let call = this as CallBase;
			if (call == null)
				return .None;
			let func = call.Callee as IRFunction;
			return ((func?.mIntrinsic != null) && (func.mValueType == call.mFunctionType)) ? func.mIntrinsic.mID : .None;
		}
	}

	public DataLayout DataLayout => Module.mDataLayout;

	[Inline]
	void SetFlag(InstFlags flag, bool value) { mFlags = value ? (mFlags | flag) : (mFlags & ~flag); }

	public void SetHasNoSignedWrap(bool value = true) => SetFlag(.NSW, value);
	public void SetHasNoUnsignedWrap(bool value = true) => SetFlag(.NUW, value);
	public void SetIsExact(bool value = true) => SetFlag(.Exact, value);
	public void SetIsDisjoint(bool value = true) => SetFlag(.Disjoint, value);
	public void SetNonNeg(bool value = true) => SetFlag(.NonNeg, value);
	public void SetSameSign(bool value = true) => SetFlag(.SameSign, value);
	public void SetHasNoNaNs(bool value = true) => SetFlag(.NoNaNs, value);
	public void SetHasNoInfs(bool value = true) => SetFlag(.NoInfs, value);
	public void SetHasNoSignedZeros(bool value = true) => SetFlag(.NoSignedZeros, value);
	public void SetHasAllowReassoc(bool value = true) => SetFlag(.Reassoc, value);
	public void SetNoWrapFlags(GEPNoWrapFlags flags) { mFlags = (mFlags & ~(.InBounds | .NUSW | .NUW)) | flags.mFlags; }
	public void SetIsInBounds(bool value = true) { SetNoWrapFlags(value ? (GEPFlags | .InBounds()) : GEPFlags.WithoutInBounds()); }
	/// Adds flags to those the instruction has.
	public void SetFastMathFlags(FastMathFlags flags) { mFlags |= flags.mFlags; }
	/// Replaces the flags.
	public void CopyFastMathFlags(FastMathFlags flags) { mFlags = (mFlags & ~.FastMath) | flags.mFlags; }
	public void CopyFastMathFlags(User from) => CopyFastMathFlags(from.FastMathFlags);

	/// Takes over the flags of an operation that this one can have too. Those of getelementptr are added.
	public void CopyIRFlags(Value from, bool includeWrapFlags = true)
	{
		let user = from as User;
		let source = user?.OperatorOpcode;
		if (!source.HasValue)
			return;
		let other = source.Value;
		let flags = user.OperatorFlags;
		if ((mOpcode.CanWrap && other.CanWrap) && ((mOpcode == .Trunc) == (other == .Trunc)) && (includeWrapFlags || (mOpcode == .Trunc)))
			mFlags = (mFlags & ~(.NUW | .NSW)) | (flags & (.NUW | .NSW));
		if (mOpcode.CanBeExact && other.CanBeExact)
			SetIsExact(flags.HasFlag(.Exact));
		if ((mOpcode == .Or) && (other == .Or))
			SetIsDisjoint(flags.HasFlag(.Disjoint));
		if (IsFPMathOperator && user.IsFPMathOperation)
			CopyFastMathFlags(FastMathFlags(flags));
		if ((mOpcode == .GetElementPtr) && (from is Instruction) && (other == .GetElementPtr))
			SetNoWrapFlags(GEPFlags | GEPNoWrapFlags(flags));
		if (mOpcode.CanBeNonNeg && other.CanBeNonNeg)
			SetNonNeg(flags.HasFlag(.NonNeg));
		if ((mOpcode == .ICmp) && (other == .ICmp))
			SetSameSign(flags.HasFlag(.SameSign));
	}

	/// Keeps only the flags that the other operation has too, where it can have them.
	public void AndIRFlags(Value from)
	{
		let user = from as User;
		let source = user?.OperatorOpcode;
		if (!source.HasValue)
			return;
		let other = source.Value;
		let flags = user.OperatorFlags;
		var checkedFlags = InstFlags.None;
		if ((mOpcode.CanWrap && other.CanWrap) && ((mOpcode == .Trunc) == (other == .Trunc)))
			checkedFlags |= .NUW | .NSW;
		if (mOpcode.CanBeExact && other.CanBeExact)
			checkedFlags |= .Exact;
		if ((mOpcode == .Or) && (other == .Or))
			checkedFlags |= .Disjoint;
		if (IsFPMathOperator && user.IsFPMathOperation)
			checkedFlags |= .FastMath;
		if ((mOpcode == .GetElementPtr) && (other == .GetElementPtr))
			checkedFlags |= .InBounds | .NUSW | .NUW;
		if (mOpcode.CanBeNonNeg && other.CanBeNonNeg)
			checkedFlags |= .NonNeg;
		if ((mOpcode == .ICmp) && (other == .ICmp))
			checkedFlags |= .SameSign;
		mFlags &= flags | ~checkedFlags;
	}

	public void DropPoisonGeneratingFlags()
	{
		mFlags &= ~(.NUW | .NSW | .Exact | .Disjoint | .InBounds | .NUSW | .NonNeg | .SameSign | .NoNaNs | .NoInfs);
	}

	public bool HasMetadata => (mMetadata != null) && !mMetadata.IsEmpty;
	public bool HasMetadataOf(int kind) => GetMetadata(kind) != null;
	public bool HasMetadataOtherThanDebugLoc
	{
		get
		{
			if (mMetadata == null)
				return false;
			for (let attachment in mMetadata)
			{
				if (attachment.mKind != (.)MDKind.Dbg)
					return true;
			}
			return false;
		}
	}

	public bool HasPoisonGeneratingMetadata => HasMetadataOf((.)MDKind.Range) || HasMetadataOf((.)MDKind.NonNull) || HasMetadataOf((.)MDKind.Align);

	public void DropPoisonGeneratingMetadata()
	{
		SetMetadata((.)MDKind.Range, null);
		SetMetadata((.)MDKind.NonNull, null);
		SetMetadata((.)MDKind.Align, null);
	}

	public bool HasPoisonGeneratingReturnAttributes
	{
		get
		{
			let call = this as CallBase;
			return (call != null) && (call.mAttributes.HasRet(.Range) || call.mAttributes.HasRet(.Alignment) || call.mAttributes.HasRet(.NonNull));
		}
	}

	public void DropPoisonGeneratingReturnAttributes()
	{
		if (let call = this as CallBase)
			call.RemoveRetAttrs(.Range, .Alignment, .NonNull);
	}

	public void DropPoisonGeneratingAnnotations()
	{
		DropPoisonGeneratingFlags();
		DropPoisonGeneratingReturnAttributes();
		DropPoisonGeneratingMetadata();
	}

	public bool IsAtomic
	{
		get
		{
			switch (mOpcode)
			{
			case .AtomicCmpXchg, .AtomicRMW, .Fence: return true;
			case .Load, .Store: return ((MemoryInst)this).mOrdering != .NotAtomic;
			default: return false;
			}
		}
	}

	public static bool IsCommutativeOpcode(Opcode opcode) => opcode.IsCommutative;
	public static bool IsAssociativeOpcode(Opcode opcode) => (opcode == .And) || (opcode == .Or) || (opcode == .Xor) || (opcode == .Add) || (opcode == .Mul);

	/// The first two operands may change places.
	public bool IsCommutative
	{
		get
		{
			switch (IntrinsicID)
			{
			case .None: return mOpcode.IsCommutative;
			case .Maxnum, .Minnum, .Maximum, .Minimum, .Maximumnum, .Minimumnum, .Smax, .Smin, .Umax, .Umin, .SaddSat, .UaddSat, .SaddWithOverflow,
				.UaddWithOverflow, .SmulWithOverflow, .UmulWithOverflow, .SmulFix, .UmulFix, .SmulFixSat, .UmulFixSat, .Fma, .Fmuladd: return true;
			default: return false;
			}
		}
	}

	public bool IsAssociative
	{
		get
		{
			switch (IntrinsicID)
			{
			case .None:
			case .Smax, .Smin, .Umax, .Umin: return true;
			default: return false;
			}
			if (IsAssociativeOpcode(mOpcode))
				return true;
			if (mOpcode == .FMul)
				return HasAllowReassoc;
			return (mOpcode == .FAdd) && HasAllowReassoc && HasNoSignedZeros;
		}
	}

	/// A use in a phi node counts for the block it comes from.
	public bool IsUsedOutsideOfBlock(BasicBlock block)
	{
		for (let use in Uses)
		{
			let user = (Instruction)use.mUser;
			if (let phi = user as PHINode)
			{
				if (phi.GetIncomingBlock(use) != block)
					return true;
			}
			else if (user.mParent != block)
				return true;
		}
		return false;
	}

	public bool IsUnaryOp => mOpcode == .FNeg;
	public bool IsBinaryOp => mOpcode.IsBinaryOp;
	public bool IsCast => mOpcode.IsCast;
	public bool IsShift => mOpcode.IsShift;
	public bool IsLogicalShift => (mOpcode == .Shl) || (mOpcode == .LShr);
	public bool IsArithmeticShift => mOpcode == .AShr;
	public bool IsIntDivRem => mOpcode.IsIntDivRem;
	public bool IsFPDivRem => (mOpcode == .FDiv) || (mOpcode == .FRem);
	public bool IsBitwiseLogicOp => (mOpcode == .And) || (mOpcode == .Or) || (mOpcode == .Xor);

	public bool IsLifetimeStartOrEnd => (IntrinsicID == .LifetimeStart) || (IntrinsicID == .LifetimeEnd);
	public bool IsDebugOrPseudoInst => IntrinsicID == .Pseudoprobe;

	/// Neither volatile nor ordered. Loads and stores only.
	public bool IsSimple => IsSimpleAccess;

	// Branches

	public bool IsConditional => (mOpcode == .Br) && (NumOperands == 3);
	public bool IsUnconditional => (mOpcode == .Br) && (NumOperands == 1);

	/// Exchanges the weights of a branch or select.
	public void SwapProfMetadata()
	{
		let prof = GetMetadata((.)MDKind.Prof);
		if ((prof == null) || (prof.mOperands.Count < 3) || ((prof.mOperands[0] as MDString)?.mString != "branch_weights"))
			return;
		// An origin may stand between the name and the weights.
		let start = prof.mOperands.Count - 2;
		if ((start != 1) && !((start == 2) && (prof.mOperands[1] is MDString)))
			return;
		let operands = scope List<Metadata>(prof.mOperands);
		Swap!(operands[start], operands[start + 1]);
		SetMetadata((.)MDKind.Prof, Context.GetTuple(params operands));
	}

	// Switches

	public BasicBlock SwitchDefault => (BasicBlock)GetOperand(1);
	public int NumCases => NumOperands / 2 - 1;
	public ConstantInt GetCaseValue(int index) => (ConstantInt)GetOperand(index * 2 + 2);
	public void SetCaseValue(int index, ConstantInt value) => SetOperand(index * 2 + 2, value);
	public BasicBlock GetCaseBlock(int index) => (BasicBlock)GetOperand(index * 2 + 3);

	/// Makes room for this many cases at once, which matters for the order of uses only.
	public void ReserveCases(int count) => ReserveOperands(count * 2 + 2);

	public void AddCase(ConstantInt value, BasicBlock block)
	{
		if (NumOperands == OperandCapacity)
		{
			// Upstream copies the condition and the blocks to a larger array here, which makes their uses the latest ones.
			ReserveCases(NumCases * 3 + 4);
			for (int i = 0; i < NumOperands; i += (i == 0) ? 1 : 2)
			{
				let old = GetOperand(i);
				SetOperand(i, null);
				SetOperand(i, old);
			}
		}
		AddOperand(value);
		AddOperand(block);
	}

	/// Moves the last case into the place of the removed one.
	public void RemoveCase(int index)
	{
		let last = NumOperands - 2;
		if (index * 2 + 2 != last)
		{
			SetOperand(index * 2 + 2, GetOperand(last));
			SetOperand(index * 2 + 3, GetOperand(last + 1));
		}
		RemoveOperand(last + 1);
		RemoveOperand(last);
	}

	/// The case for a value, or -1 for the default.
	public int FindCaseValue(ConstantInt value)
	{
		for (int i < NumCases)
		{
			if (GetCaseValue(i) == value)
				return i;
		}
		return -1;
	}

	/// The value of the only case that leads to a block, or null.
	public ConstantInt FindCaseDest(BasicBlock block)
	{
		if (block == SwitchDefault)
			return null;
		ConstantInt found = null;
		for (int i < NumCases)
		{
			if (GetCaseBlock(i) != block)
				continue;
			if (found != null)
				return null;
			found = GetCaseValue(i);
		}
		return found;
	}

	// New instructions that no block holds yet

	public static Instruction CreateBinary(Opcode opcode, Value a, Value b, StringView name = "") => Named(new Instruction(opcode, a.mType, a, b), name);
	public static Instruction CreateCast(Opcode opcode, Value value, IRType type, StringView name = "") => Named(new Instruction(opcode, type, value), name);
	public static Instruction CreateSelect(Value condition, Value ifTrue, Value ifFalse, StringView name = "") =>
		Named(new Instruction(.Select, ifTrue.mType, condition, ifTrue, ifFalse), name);
	public static Instruction CreateExtractElement(Value vector, Value index, StringView name = "") =>
		Named(new Instruction(.ExtractElement, vector.mType.ElementType, vector, index), name);
	public static Instruction CreateInsertElement(Value vector, Value element, Value index, StringView name = "") =>
		Named(new Instruction(.InsertElement, vector.mType, vector, element, index), name);
	public static Instruction CreateFreeze(Value value, StringView name = "") => Named(new Instruction(.Freeze, value.mType, value), name);
	public static Instruction CreateFNeg(Value value, StringView name = "") => Named(new Instruction(.FNeg, value.mType, value), name);
	public static Instruction CreateNeg(Value value, StringView name = "") => CreateBinary(.Sub, Constant.NullValue(value.mType), value, name);
	public static Instruction CreateNSWNeg(Value value, StringView name = "") => CreateNeg(value, name)..SetHasNoSignedWrap();
	public static Instruction CreateNot(Value value, StringView name = "") => CreateBinary(.Xor, value, Constant.AllOnesValue(value.mType), name);

	/// The function's symbol table takes the name when the instruction is inserted, see BasicBlock.Insert.
	static Instruction Named(Instruction inst, StringView name)
	{
		if (!name.IsEmpty)
			inst.mName = new .(name);
		return inst;
	}
}

extension User
{
	/// As Instruction.IsFPMathOperator, but also for constant expressions.
	public bool IsFPMathOperation
	{
		get
		{
			let inst = this as Instruction;
			return (inst != null) && inst.IsFPMathOperator;
		}
	}
}

extension PHINode
{
	/// Incoming values, in order.
	public PhiValueEnumerator IncomingValues => .(this);
	public PhiUseEnumerator IncomingUses => .(this);
	public PhiBlockEnumerator IncomingBlocks => .(this);

	public BasicBlock GetIncomingBlock(Use* use) => GetIncomingBlock(use.OperandIndex / 2);

	/// The first entry for a block, or -1.
	public int GetBlockIndex(BasicBlock block)
	{
		for (int i < NumIncoming)
		{
			if (GetIncomingBlock(i) == block)
				return i;
		}
		return -1;
	}

	/// All entries are the same value or undef.
	public bool HasConstantOrUndefValue
	{
		get
		{
			Value common = null;
			for (let value in IncomingValues)
			{
				if ((value != this) && !(value is UndefValue))
				{
					if ((common != null) && (common != value))
						return false;
					common = value;
				}
			}
			return true;
		}
	}
}

struct PhiBlockEnumerator : IEnumerator<BasicBlock>, IEnumerable<BasicBlock>
{
	PHINode mPhi;
	int mIndex;

	public this(PHINode phi)
	{
		mPhi = phi;
		mIndex = 0;
	}

	public Self GetEnumerator() => this;

	public Result<BasicBlock> GetNext() mut
	{
		if (mIndex >= mPhi.NumIncoming)
			return .Err;
		return mPhi.GetIncomingBlock(mIndex++);
	}
}

struct PhiUseEnumerator : IEnumerator<Use*>, IEnumerable<Use*>
{
	PHINode mPhi;
	int mIndex;

	public this(PHINode phi)
	{
		mPhi = phi;
		mIndex = 0;
	}

	public Self GetEnumerator() => this;

	public Result<Use*> GetNext() mut
	{
		if (mIndex >= mPhi.NumOperands)
			return .Err;
		let use = &mPhi.mOperands[mIndex];
		mIndex += 2;
		return use;
	}
}

struct PhiValueEnumerator : IEnumerator<Value>, IEnumerable<Value>
{
	PHINode mPhi;
	int mIndex;

	public this(PHINode phi)
	{
		mPhi = phi;
		mIndex = 0;
	}

	public Self GetEnumerator() => this;

	public Result<Value> GetNext() mut
	{
		if (mIndex >= mPhi.NumIncoming)
			return .Err;
		return mPhi.GetIncomingValue(mIndex++);
	}
}

extension BasicBlock
{
	public PhiEnumerator Phis => .(mFirst);
	public Module Module => mFunc?.mModule;
	public DataLayout DataLayout => mFunc.mModule.mDataLayout;

	/// The block that all edges into this one come from, or null.
	public BasicBlock UniquePredecessor
	{
		get
		{
			BasicBlock found = null;
			for (let use in Uses)
			{
				let inst = use.mUser as Instruction;
				if ((inst == null) || !inst.IsTerminator || (inst.mParent == null))
					continue;
				if ((found != null) && (found != inst.mParent))
					return null;
				found = inst.mParent;
			}
			return found;
		}
	}

	/// The only successor when there is exactly one edge out of the block, or null.
	public BasicBlock SingleSuccessor
	{
		get
		{
			let inst = Terminator;
			return ((inst != null) && (inst.NumSuccessors == 1)) ? inst.GetSuccessor(0) : null;
		}
	}

	/// The block that all edges out of this one lead to, or null.
	public BasicBlock UniqueSuccessor
	{
		get
		{
			let successors = scope List<BasicBlock>();
			GetSuccessors(successors);
			for (let block in successors)
			{
				if (block != successors[0])
					return null;
			}
			return successors.IsEmpty ? null : successors[0];
		}
	}

	/// The edges into the block number count or more.
	public bool HasNPredecessorsOrMore(int count)
	{
		var left = count;
		for (let use in Uses)
		{
			let inst = use.mUser as Instruction;
			if ((inst != null) && inst.IsTerminator && (inst.mParent != null) && (--left <= 0))
				return true;
		}
		return left <= 0;
	}

	public bool HasPredecessors => HasNPredecessorsOrMore(1);
	public bool HasAddressTaken
	{
		get
		{
			for (let use in Uses)
			{
				if (use.mUser is BlockAddress)
					return true;
			}
			return false;
		}
	}

	public LandingPadInst LandingPad => FirstNonPhi as LandingPadInst;
	public bool IsLandingPad => FirstNonPhi is LandingPadInst;
	public bool IsEHPad => (FirstNonPhi != null) && FirstNonPhi.IsEHPad;
}

extension MemoryInst
{
	/// Neither volatile nor stronger than unordered.
	public bool IsUnordered => (mOrdering <= .Unordered) && !IsVolatile;
	public Value ValueOperand => GetOperand(0);
}

extension CallBase
{
	public OperandEnumerator Args => .(this, 0, mNumArgs);
	public OperandUseEnumerator ArgUses => .(mOperands, mOperands + mNumArgs);
	public bool IsIndirectCall => !(Callee is Constant) && !(Callee is InlineAsm);
	public bool IsInlineAsm => Callee is InlineAsm;

	/// An attribute of an argument, from the call or the function called.
	public IRAttribute GetParamAttr(int index, AttrKind kind) =>
		mAttributes.GetParam(index)?.Get(kind) ?? CalledFunction?.mAttributes.GetParam(index)?.Get(kind);

	public bool HasRetAttr(AttrKind kind) => mAttributes.HasRet(kind) || ((CalledFunction != null) && CalledFunction.mAttributes.HasRet(kind));
	public IRAttribute GetFnAttr(AttrKind kind) => mAttributes.mFn?.Get(kind) ?? (Callee as IRFunction)?.mAttributes.mFn?.Get(kind);
	public IRAttribute GetFnAttr(StringView key) => mAttributes.mFn?.Get(key) ?? (Callee as IRFunction)?.mAttributes.mFn?.Get(key);
	public bool HasFnAttr(StringView key) => GetFnAttr(key) != null;

	public bool OnlyReadsMemory() => (MemoryEffects & 0xAAA) == 0;
	public bool OnlyWritesMemory() => (MemoryEffects & 0x555) == 0;
	public bool DoesNotAccessMemory => (MemoryEffects & 0xFFF) == 0;
	public bool DoesNotThrow => HasFnAttr(.NoUnwind);
	public bool DoesNotReturn => HasFnAttr(.NoReturn);
	public bool IsConvergent => HasFnAttr(.Convergent);
	public bool CannotDuplicate => HasFnAttr(.NoDuplicate);
	public bool CannotMerge => HasFnAttr(.NoMerge);
	public bool IsStrictFP => HasFnAttr(.StrictFP);
	/// The call may not be treated as one to the library function of that name.
	public bool IsNoBuiltin => HasFnAttr(.NoBuiltin) && !HasFnAttr(.Builtin);
	public bool ReturnDoesNotAlias => HasRetAttr(.NoAlias);
	public bool IsMustTailCall => mTailKind == .MustTail;
	public bool IsTailCall => (mTailKind == .Tail) || (mTailKind == .MustTail);
	public bool IsNoTailCall => mTailKind == .NoTail;
	public bool HasOperandBundles => (mBundles != null) && !mBundles.IsEmpty;

	public Value ReturnedArgOperand => ReturnedArgument;

	public uint64 RetAlign => GetRetAttr(.Alignment)?.mInt ?? 0;
	public uint64 RetDereferenceableBytes => Math.Max(mAttributes.mRet?.Get(.Dereferenceable)?.mInt ?? 0,
		CalledFunction?.mAttributes.mRet?.Get(.Dereferenceable)?.mInt ?? 0);
	public uint64 GetParamDereferenceableBytes(int index) => GetParamAttr(index, .Dereferenceable)?.mInt ?? 0;

	/// Classes the result cannot have.
	public FPClassTest RetNoFPClass => (.)((mAttributes.mRet?.Get(.NoFPClass)?.mInt ?? 0) | (CalledFunction?.mAttributes.mRet?.Get(.NoFPClass)?.mInt ?? 0));
	public FPClassTest GetParamNoFPClass(int index) =>
		(.)((mAttributes.GetParam(index)?.Get(.NoFPClass)?.mInt ?? 0) | (CalledFunction?.mAttributes.GetParam(index)?.Get(.NoFPClass)?.mInt ?? 0));

	/// The bundle with a tag, or -1.
	public int FindBundle(StringView tag)
	{
		if (mBundles != null)
		{
			for (let bundle in mBundles)
			{
				if (bundle.mTag == tag)
					return @bundle.Index;
			}
		}
		return -1;
	}

	AttributeSet Change(AttributeSet set, AttrKind kind, IRAttribute replacement)
	{
		let builder = scope AttrBuilder();
		builder.AddAll(set);
		builder.Remove(kind);
		if (replacement != null)
			builder.Add(replacement);
		return builder.IsEmpty ? null : builder.Build(Context);
	}

	public void AddParamAttr(int index, AttrKind kind, uint64 value = 0) => mAttributes.SetParam(index, Change(mAttributes.GetParam(index), kind, new .(kind, value)));
	public void AddRetAttr(AttrKind kind, uint64 value = 0) { mAttributes.mRet = Change(mAttributes.mRet, kind, new .(kind, value)); }
	public void AddRangeRetAttr(ConstantRange range) { mAttributes.mRet = Change(mAttributes.mRet, .Range, .MakeRange(mType.ScalarType, range)); }
	public void AddFnAttr(AttrKind kind, uint64 value = 0) { mAttributes.mFn = Change(mAttributes.mFn, kind, new .(kind, value)); }
	public void AddFnAttr(StringView key, StringView value)
	{
		let builder = scope AttrBuilder();
		builder.AddAll(mAttributes.mFn);
		builder.Add(new .(key, value));
		mAttributes.mFn = builder.Build(Context);
	}

	public void RemoveParamAttr(int index, AttrKind kind)
	{
		if (mAttributes.HasParam(index, kind))
			mAttributes.SetParam(index, Change(mAttributes.GetParam(index), kind, null));
	}

	public void RemoveFnAttr(AttrKind kind)
	{
		if (mAttributes.HasFn(kind))
			mAttributes.mFn = Change(mAttributes.mFn, kind, null);
	}

	public void RemoveFnAttr(StringView key)
	{
		let builder = scope AttrBuilder();
		for (let attribute in mAttributes.mFn.mAttrs)
		{
			if ((attribute.mKind != .String) || (attribute.mKey != key))
				builder.AddCopy(attribute);
		}
		mAttributes.mFn = builder.IsEmpty ? null : builder.Build(Context);
	}

	public void RemoveRetAttrs(params Span<AttrKind> kinds)
	{
		for (let kind in kinds)
		{
			if (mAttributes.HasRet(kind))
				mAttributes.mRet = Change(mAttributes.mRet, kind, null);
		}
	}
}

extension IRFunction
{
	public void RemoveFnAttr(StringView key)
	{
		if (mAttributes.mFn == null)
			return;
		let builder = scope AttrBuilder();
		for (let attribute in mAttributes.mFn.mAttrs)
		{
			if ((attribute.mKind != .String) || (attribute.mKey != key))
				builder.AddCopy(attribute);
		}
		mAttributes.mFn = builder.IsEmpty ? null : builder.Build(mModule.mContext);
	}

	public bool HasFnAttribute(AttrKind kind) => mAttributes.HasFn(kind);
	public bool HasFnAttribute(StringView key) => GetFnAttribute(key) != null;
	public IRAttribute GetFnAttribute(AttrKind kind) => mAttributes.mFn?.Get(kind);
	public IRAttribute GetFnAttribute(StringView key) => mAttributes.mFn?.Get(key);
	public bool HasRetAttribute(AttrKind kind) => mAttributes.HasRet(kind);
	public bool IsSpeculatable => HasFnAttribute(.Speculatable);
	public bool HasNoSync => HasFnAttribute(.NoSync);
	public FPClassTest RetNoFPClass => (.)(mAttributes.mRet?.Get(.NoFPClass)?.mInt ?? 0);
	public bool HasMinSize => HasFnAttribute(.MinSize);
	public bool HasOptSize => HasFnAttribute(.OptimizeForSize) || HasMinSize;
	public new IntrinsicID IntrinsicID => (mIntrinsic != null) ? mIntrinsic.mID : .None;

	/// How operations in this function treat denormals of a format.
	public DenormalMode GetDenormalMode(FloatKind kind)
	{
		if (kind == .Single)
		{
			if (let attr = GetFnAttribute("denormal-fp-math-f32"))
			{
				let mode = DenormalMode.Parse(attr.mString);
				if (mode.IsValid)
					return mode;
			}
		}
		return DenormalMode.Parse(GetFnAttribute("denormal-fp-math")?.mString ?? "");
	}

	/// Address zero may hold an object.
	public static bool IsNullPointerDefined(IRFunction func, int addressSpace = 0) =>
		((func != null) && func.HasFnAttribute(.NullPointerIsValid)) || (addressSpace != 0);
}

extension GlobalVariable
{
	/// The initializer is what the program sees when it starts.
	public bool HasDefinitiveInitializer => (Initializer != null) && !IsInterposable && !mExternallyInitialized;
	public bool HasUniqueInitializer => HasDefinitiveInitializer && IsStrongDefinitionForLinker;
	public bool HasInitializer => Initializer != null;
	public bool IsConstant => mIsConstant;
}

extension Constant
{
	public static Constant NullValue(IRType type) => type.mContext.GetNull(type);
	public static Constant AllOnesValue(IRType type) => type.mContext.GetAllOnes(type);
	/// A scalar or splat; pointers get an inttoptr.
	public static Constant IntegerValue(IRType type, APInt value)
	{
		let scalar = type.ScalarType;
		let context = type.mContext;
		Constant result = context.GetInt(context.GetInt(value.Width), value);
		if (scalar.IsPointer)
			result = ConstantFold.GetCast(.IntToPtr, result, scalar);
		else if (scalar.IsFloatingPoint)
			result = ConstantFold.GetCast(.BitCast, result, scalar);
		return ConstantFold.GetScalarOrSplat(type, result);
	}

	/// Element of an aggregate, or null. The upstream name of GetElement.
	public Constant GetAggregateElement(int index)
	{
		if (index < 0)
			return null;
		if (this is ConstantSplat)
			return (index < (int)mType.NumElements) ? ((ConstantSplat)this).Element : null;
		if ((mType.IsVector || mType.IsArray) && ((uint64)index >= mType.NumElements))
			return null;
		return GetElement(index);
	}

	public Constant GetAggregateElement(Constant index)
	{
		let number = index as ConstantInt;
		if ((number == null) || (number.mValue.ActiveBits > 62))
			return null;
		return GetAggregateElement((int)number.ZExtValue);
	}

	/// The value that every lane of a vector has, or null. Lanes with poison may be passed over.
	public Constant GetSplatValue(bool allowPoison = false)
	{
		if (let aggregate = this as ConstantAggregate)
		{
			var element = (Constant)aggregate.GetOperand(0);
			for (int i = 1; i < aggregate.NumOperands; i++)
			{
				let other = (Constant)aggregate.GetOperand(i);
				if (other == element)
					continue;
				if (!allowPoison)
					return null;
				if (other is PoisonValue)
					continue;
				if (element is PoisonValue)
					element = other;
				if (other != element)
					return null;
			}
			return element;
		}
		if ((this is UndefValue) && !(this is PoisonValue))
			return null;
		return SplatValue;
	}

	/// The number itself or the one in all lanes.
	public APInt UniqueInteger => ((this as ConstantInt) ?? (ConstantInt)GetSplatValue()).mValue;

	/// Null, or zero of either sign.
	public bool IsZeroValue
	{
		get
		{
			if (let fp = this as ConstantFP)
				return fp.mValue.IsZero;
			if (mType.IsVector)
			{
				if (let splat = GetSplatValue() as ConstantFP)
					return splat.mValue.IsZero;
			}
			return IsNullValue;
		}
	}

	public bool IsNegativeZeroValue
	{
		get
		{
			if (let fp = this as ConstantFP)
				return fp.mValue.IsNegZero;
			if (mType.IsVector)
			{
				if (let splat = GetSplatValue() as ConstantFP)
					return splat.mValue.IsNegZero;
			}
			return !mType.IsFPOrFPVector && IsNullValue;
		}
	}

	/// Tests the bits of a number, or of all lanes when they are the same.
	bool TestSplatBits(function bool(APInt) test)
	{
		if (let number = this as ConstantInt)
			return test(number.mValue);
		if (let fp = this as ConstantFP)
			return test(fp.mValue.mBits);
		if (mType.IsVector)
		{
			if (let splat = GetSplatValue())
				return !splat.mType.IsVector && splat.TestSplatBits(test);
		}
		return false;
	}

	public bool IsOneValue => TestSplatBits((bits) => bits.IsOne);
	public bool IsAllOnesValue => TestSplatBits((bits) => bits.IsAllOnes);
	public bool IsMinSignedValue => TestSplatBits((bits) => bits.IsSignedMin);
	public bool IsMaxSignedValue => TestSplatBits((bits) => bits.IsSignedMax);

	/// Every lane is known and passes a test.
	bool TestLanes(function bool(Constant) test)
	{
		if ((this is ConstantInt) || (this is ConstantFP))
			return test(this);
		if (mType.IsFixedVector)
		{
			for (int i < (int)mType.NumElements)
			{
				let element = GetAggregateElement(i);
				if ((element == null) || !test(element))
					return false;
			}
			return true;
		}
		if (mType.IsVector)
		{
			if (let splat = GetSplatValue())
				return test(splat);
		}
		return false;
	}

	public bool IsNotMinSignedValue => TestLanes((element) => ((element is ConstantInt) || (element is ConstantFP)) && !element.IsMinSignedValue);
	public bool IsNotOneValue => TestLanes((element) => ((element is ConstantInt) || (element is ConstantFP)) && !element.IsOneValue);
	public bool IsNaN => TestLanes((element) => (element is ConstantFP) && ((ConstantFP)element).mValue.IsNaN);
	public bool IsFiniteNonZeroFP => TestLanes((element) => (element is ConstantFP) && ((ConstantFP)element).mValue.IsFinite && !((ConstantFP)element).mValue.IsZero);
	public bool IsNormalFP => TestLanes((element) => (element is ConstantFP) && ((ConstantFP)element).mValue.IsNormal);
	public bool HasExactInverseFP => TestLanes((element) => (element is ConstantFP) && ((ConstantFP)element).mValue.GetExactInverse(let inverse));

	/// The constant is a vector and it or a lane passes a test.
	bool AnyLane(function bool(Constant) test)
	{
		if (!mType.IsVector)
			return false;
		if (test(this))
			return true;
		if ((this is ConstantAggregateZero) || mType.IsScalableVector)
			return false;
		for (int i < (int)mType.NumElements)
		{
			let element = GetAggregateElement(i);
			if ((element != null) && test(element))
				return true;
		}
		return false;
	}

	public bool ContainsUndefOrPoisonElement => AnyLane((element) => element is UndefValue);
	public bool ContainsPoisonElement => AnyLane((element) => element is PoisonValue);
	public bool ContainsUndefElement => AnyLane((element) => (element is UndefValue) && !(element is PoisonValue));
	/// A splat of an expression over a scalable vector is an expression itself in LLVM.
	public bool ContainsConstantExpression => !(this is ConstantExpr) &&
		(mType.IsScalableVector ? (SplatValue is ConstantExpr) : AnyLane((element) => element is ConstantExpr));

	/// Lanes are the same bits, or undefined in one of the two.
	public bool IsElementWiseEqual(Value other)
	{
		if (this == other)
			return true;
		if (!mType.IsVector || !(other is Constant) || (mType != other.mType) || !(mType.ElementType.IsInteger || mType.ElementType.IsFloatingPoint))
			return false;
		let type = IRType.IntegerVector(mType);
		let same = ConstantFold.FoldCompare(.IEQ, ConstantFold.GetCast(.BitCast, this, type), ConstantFold.GetCast(.BitCast, (Constant)other, type));
		return (same != null) && ((same is PoisonValue) || PatternMatch.m_One().Match(same));
	}

	/// Exchanges undefined scalars or lanes for a value.
	public static Constant ReplaceUndefsWith(Constant constant, Constant replacement)
	{
		if (constant is UndefValue)
			return replacement;
		if (!constant.mType.IsFixedVector)
			return constant;
		let elements = scope List<Constant>();
		for (int i < (int)constant.mType.NumElements)
		{
			let element = constant.GetAggregateElement(i);
			if (element == null)
				return constant;
			elements.Add((element is UndefValue) ? replacement : element);
		}
		return constant.Context.GetAggregate(constant.mType, elements);
	}

	/// Lanes that are undefined in other become undefined.
	public static Constant MergeUndefsWith(Constant constant, Constant other)
	{
		if (constant is UndefValue)
			return constant;
		if (other is UndefValue)
			return constant.Context.GetUndef(constant.mType);
		if (!constant.mType.IsFixedVector)
			return constant;
		let elements = scope List<Constant>();
		bool changed = false;
		for (int i < (int)constant.mType.NumElements)
		{
			var element = constant.GetAggregateElement(i);
			if (element == null)
				return constant;
			let otherElement = other.GetAggregateElement(i);
			if (!(element is UndefValue) && (otherElement is UndefValue))
			{
				element = constant.Context.GetUndef(element.mType);
				changed = true;
			}
			elements.Add(element);
		}
		return changed ? constant.Context.GetAggregate(constant.mType, elements) : constant;
	}
}

extension ConstantInt
{
	/// Scalars or splats, truncated to the width of the type.
	public static Constant Get(IRType type, uint64 value, bool isSigned = false) => ConstantFold.GetScalarOrSplat(type, type.mContext.GetInt(type.ScalarType, value, isSigned));
	public static Constant Get(IRType type, int64 value, bool isSigned = false) => Get(type, (uint64)value, isSigned);
	public static Constant Get(IRType type, APInt value) => ConstantFold.GetScalarOrSplat(type, type.mContext.GetInt(type.ScalarType, value));
	public static ConstantInt Get(Context context, APInt value) => (ConstantInt)context.GetInt(context.GetInt(value.Width), value);
	public static Constant GetSigned(IRType type, int64 value) => Get(type, (uint64)value, true);
	public static Constant True(IRType type) => Get(type, 1);
	public static Constant False(IRType type) => Get(type, 0);
	public static ConstantInt True(Context context) => (ConstantInt)context.GetBool(true);
	public static ConstantInt False(Context context) => (ConstantInt)context.GetBool(false);
	public static Constant Bool(IRType type, bool value) => Get(type, value ? 1 : 0);
	public static ConstantInt Bool(Context context, bool value) => (ConstantInt)context.GetBool(value);
	public bool EqualsInt(uint64 value) => mValue.IsValue(value);
	public bool IsMaxValue(bool isSigned) => isSigned ? mValue.IsSignedMax : mValue.IsAllOnes;
	public bool IsMinValue(bool isSigned) => isSigned ? mValue.IsSignedMin : mValue.IsZero;
	public bool UGe(uint64 value) => mValue.UGe(value);
}

extension ConstantFP
{
	public static Constant Get(IRType type, APFloat value) => ConstantFold.GetScalarOrSplat(type, type.mContext.GetFP(type.ScalarType, value));
	public static Constant Get(IRType type, double value) => Get(type, APFloat.FromValue(type.ScalarType.FloatKind, value));
	public static Constant Zero(IRType type, bool isNegative = false) => Get(type, APFloat.Zero(type.ScalarType.FloatKind, isNegative));
	public static Constant Infinity(IRType type, bool isNegative = false) => Get(type, APFloat.Infinity(type.ScalarType.FloatKind, isNegative));
	public static Constant NaN(IRType type, bool isNegative = false) => Get(type, APFloat.QuietNaN(type.ScalarType.FloatKind, isNegative));
	public bool IsExactlyValue(double value) => mValue.IsExactlyValue(value);
	public bool IsExactlyValue(APFloat value) => mValue == value;
}

extension UndefValue
{
	public static UndefValue Get(IRType type) => (UndefValue)type.mContext.GetUndef(type);
}

extension PoisonValue
{
	public static new PoisonValue Get(IRType type) => (PoisonValue)type.mContext.GetPoison(type);
}

extension ConstantExpr
{
	public static Constant Get(Opcode opcode, Constant a, Constant b, InstFlags flags = .None) => ConstantFold.GetBinary(opcode, a, b, flags);
	public static Constant Add(Constant a, Constant b, bool nuw = false, bool nsw = false) => Get(.Add, a, b, WrapFlags(nuw, nsw));
	public static Constant Sub(Constant a, Constant b, bool nuw = false, bool nsw = false) => Get(.Sub, a, b, WrapFlags(nuw, nsw));
	public static Constant Xor(Constant a, Constant b) => Get(.Xor, a, b);
	public static Constant Neg(Constant value, bool nsw = false) => Sub(Constant.NullValue(value.mType), value, false, nsw);
	public static Constant Not(Constant value) => Xor(value, Constant.AllOnesValue(value.mType));
	static InstFlags WrapFlags(bool nuw, bool nsw) => (nuw ? .NUW : .None) | (nsw ? .NSW : .None);

	public static Constant Cast(Opcode opcode, Constant value, IRType type) => ConstantFold.GetCast(opcode, value, type);
	public static Constant Trunc(Constant value, IRType type) => Cast(.Trunc, value, type);
	public static Constant BitCast(Constant value, IRType type) => Cast(.BitCast, value, type);
	public static Constant PtrToInt(Constant value, IRType type) => Cast(.PtrToInt, value, type);
	public static Constant PtrToAddr(Constant value, IRType type) => Cast(.PtrToAddr, value, type);
	public static Constant IntToPtr(Constant value, IRType type) => Cast(.IntToPtr, value, type);
	public static Constant AddrSpaceCast(Constant value, IRType type) => Cast(.AddrSpaceCast, value, type);
	public static Constant PointerBitCastOrAddrSpaceCast(Constant value, IRType type) =>
		Cast((value.mType.AddressSpace != type.AddressSpace) ? .AddrSpaceCast : .BitCast, value, type);
	public static Constant ExtractElement(Constant vector, Constant index) => ConstantFold.GetExtractElement(vector, index);
	public static Constant InsertElement(Constant vector, Constant element, Constant index) => ConstantFold.GetInsertElement(vector, element, index);
	public static Constant ShuffleVector(Constant a, Constant b, Span<int32> mask) => ConstantFold.GetShuffleVector(a, b, mask);

	/// Which operations constant expressions have, as opposed to those that only fold.
	public static bool IsDesirableBinOp(Opcode opcode) => (opcode == .Add) || (opcode == .Sub) || (opcode == .Xor);
	public static bool IsDesirableCastOp(Opcode opcode)
	{
		switch (opcode)
		{
		case .Trunc, .PtrToAddr, .PtrToInt, .IntToPtr, .BitCast, .AddrSpaceCast: return true;
		default: return false;
		}
	}

	/// Indexing scalable types is not supported.
	public static bool IsSupportedGetElementPtr(IRType sourceType) => sourceType.IsSized && !sourceType.IsScalable;

	/// The constant that leaves the other operand as it is, or null. Non-commutative operations have one only on the right.
	public static Constant BinOpIdentity(Opcode opcode, IRType type, bool allowRHSConstant = false, bool nsz = false)
	{
		switch (opcode)
		{
		case .Add, .Or, .Xor: return Constant.NullValue(type);
		case .Mul: return ConstantInt.Get(type, 1);
		case .And: return Constant.AllOnesValue(type);
		case .FAdd: return ConstantFP.Zero(type, !nsz);
		case .FMul: return ConstantFP.Get(type, 1.0);
		default:
		}
		if (!allowRHSConstant)
			return null;
		switch (opcode)
		{
		case .Sub, .Shl, .LShr, .AShr: return Constant.NullValue(type);
		case .FSub: return ConstantFP.Zero(type);
		case .SDiv, .UDiv: return ConstantInt.Get(type, 1);
		case .FDiv: return ConstantFP.Get(type, 1.0);
		default: return null;
		}
	}

	public static Constant IntrinsicIdentity(IntrinsicID id, IRType type)
	{
		switch (id)
		{
		case .Umax: return Constant.NullValue(type);
		case .Umin: return Constant.AllOnesValue(type);
		case .Smax: return Constant.IntegerValue(type, APInt.SignedMin(type.ScalarSizeInBits));
		case .Smin: return Constant.IntegerValue(type, APInt.SignedMax(type.ScalarSizeInBits));
		default: return null;
		}
	}

	/// The constant that decides the result alone, or null.
	public static Constant BinOpAbsorber(Opcode opcode, IRType type, bool allowLHSConstant = false)
	{
		switch (opcode)
		{
		case .Or: return Constant.AllOnesValue(type);
		case .And, .Mul: return Constant.NullValue(type);
		default:
		}
		if (!allowLHSConstant)
			return null;
		switch (opcode)
		{
		case .Shl, .LShr, .AShr, .SDiv, .UDiv, .SRem, .URem: return Constant.NullValue(type);
		default: return null;
		}
	}
}

extension Module
{
	/// The value of a module flag, or null if there is none or it is not a constant.
	/// Symbols of the module may be replaced when it is loaded unless they are known to be local to it.
	public bool HasSemanticInterposition
	{
		get
		{
			let flag = GetModuleFlag("SemanticInterposition") as ConstantInt;
			return (flag != null) && !flag.IsNullValue;
		}
	}

	/// Whether the module wants debug information as CodeView.
	public bool HasCodeViewFlag => ((GetModuleFlag("CodeView") as ConstantInt)?.ZExtValue ?? 0) != 0;
	public Value GetModuleFlag(StringView name) => (GetModuleFlagMetadata(name) as ValueAsMetadata)?.Value;

	/// What a module flag holds, or null.
	public Metadata GetModuleFlagMetadata(StringView name)
	{
		for (let named in mNamedMetadata)
		{
			if (named.mName != "llvm.module.flags")
				continue;
			for (let flag in named.mOperands)
			{
				if ((flag.mOperands.Count >= 3) && (let key = flag.mOperands[1] as MDString) && (key.mString == name))
					return flag.mOperands[2];
			}
		}
		return null;
	}
}

extension BasicBlock
{
	/// How often this header of an irreducible loop was executed when profiling, if that is known.
	public uint64? IrrLoopHeaderWeight
	{
		get
		{
			let node = Terminator?.GetMetadata((.)MDKind.IrrLoop);
			if ((node == null) || (((MDString)node.mOperands[0]).mString != "loop_header_weight"))
				return null;
			return ((ConstantInt)((ValueAsMetadata)node.mOperands[1]).Value).mValue.ZExtValue;
		}
	}
}

extension Argument
{
	public IRAttribute GetAttribute(AttrKind kind) => mFunc.mAttributes.GetParam(mIndex)?.Get(kind);
	public bool HasAttribute(AttrKind kind) => mFunc.mAttributes.HasParam(mIndex, kind);

	public ConstantRange? Range
	{
		get
		{
			let attr = GetAttribute(.Range);
			if (attr == null)
				return null;
			return ConstantRange(attr.mBounds[0], attr.mBounds[1]);
		}
	}

	public bool HasByValAttr => HasAttribute(.ByVal);
	public bool HasPassPointeeByValueCopyAttr => HasAttribute(.ByVal) || HasAttribute(.InAlloca) || HasAttribute(.Preallocated);
	/// The type that an argument points to where the call copies it, or null.
	public IRType PassPointeeByValueCopyType => (GetAttribute(.ByVal) ?? GetAttribute(.InAlloca) ?? GetAttribute(.Preallocated))?.mType;
	public bool HasNoAliasAttr => HasAttribute(.NoAlias);
	public bool HasReturnedAttr => HasAttribute(.Returned);
	public bool HasStructRetAttr => HasAttribute(.StructRet);
	public bool OnlyReadsMemory => HasAttribute(.ReadOnly) || HasAttribute(.ReadNone);

	/// Never null, by an attribute or because it is dereferenceable.
	public bool HasNonNullAttr(bool allowUndefOrPoison = true)
	{
		if (!mType.IsPointer)
			return false;
		if (HasAttribute(.NonNull) && (allowUndefOrPoison || HasAttribute(.NoUndef)))
			return true;
		return (DereferenceableBytes > 0) && !IRFunction.IsNullPointerDefined(mFunc, mType.AddressSpace);
	}

	public uint64 DereferenceableBytes => GetAttribute(.Dereferenceable)?.mInt ?? 0;
	public uint64 DereferenceableOrNullBytes => GetAttribute(.DereferenceableOrNull)?.mInt ?? 0;
	public uint64 ParamAlign => GetAttribute(.Alignment)?.mInt ?? 0;
	public FPClassTest NoFPClass => (.)(GetAttribute(.NoFPClass)?.mInt ?? 0);
}

extension Constant
{
	/// An element of a vector or array of integers.
	public APInt GetElementAsAPInt(int index) => ((ConstantInt)GetAggregateElement(index)).mValue;
	public uint64 GetElementAsInteger(int index) => GetElementAsAPInt(index).ZExtValue;
	public APFloat GetElementAsAPFloat(int index) => ((ConstantFP)GetAggregateElement(index)).mValue;
}

extension ConstantPtrAuth
{
	public Constant Pointer => (Constant)GetOperand(0);
}

extension GlobalValue
{
	MDNode GetGlobalMetadata(int kind)
	{
		if (let object = this as GlobalObject)
		{
			if (object.mMetadata != null)
			{
				for (let entry in object.mMetadata)
				{
					if (entry.mKind == kind)
						return entry.mNode;
				}
			}
		}
		return null;
	}

	/// The numbers that an address with !absolute_symbol can be.
	public ConstantRange? AbsoluteSymbolRange
	{
		get
		{
			let node = GetGlobalMetadata((int)MDKind.AbsoluteSymbol);
			return (node != null) ? ConstantRange.GetConstantRangeFromMetadata(node) : null;
		}
	}

	/// The address is a number that the linker knows, with a range in !absolute_symbol.
	public bool IsAbsoluteSymbolRef => (this is GlobalVariable || this is IRFunction) && (GetGlobalMetadata((int)MDKind.AbsoluteSymbol) != null);
}

extension Value
{
	/// The opcode of an instruction or constant expression, or an invalid one.
	public Opcode AnyOpcode => OperatorOpcode.GetValueOrDefault((.)-1);
}

extension BasicBlock
{
	public Instruction FirstNonPHI
	{
		get
		{
			var inst = mFirst;
			while ((inst != null) && (inst.mOpcode == .PHI))
				inst = inst.mNext;
			return inst;
		}
	}
}

/// Reads constants from metadata.
static class MDConst
{
	public static ConstantInt Extract(Metadata metadata) => (ConstantInt)((ValueAsMetadata)metadata).Value;
	public static ConstantInt DynExtract(Metadata metadata) => (metadata as ValueAsMetadata)?.Value as ConstantInt;
}

/// An edge of the control flow graph.
struct BasicBlockEdge : IHashable
{
	public BasicBlock mStart, mEnd;

	public this(BasicBlock start, BasicBlock end)
	{
		mStart = start;
		mEnd = end;
	}

	public int GetHashCode() => ((int)Internal.UnsafeCastToPtr(mStart) >> 4) &* 31 &+ ((int)Internal.UnsafeCastToPtr(mEnd) >> 4);

	/// There is no other edge between the two blocks.
	public bool IsSingleEdge
	{
		get
		{
			int count = 0;
			let terminator = mStart.Terminator;
			for (int i < terminator.NumOperands)
			{
				if (terminator.GetOperand(i) == mEnd)
					count++;
			}
			return count == 1;
		}
	}
}

extension BasicBlock
{
	/// The block must be in a function.
	public void SetName(StringView name) => mFunc.mSymbols.SetName(this, name);
}

extension DominatorTree
{
	public bool Dominates(BasicBlockEdge edge, BasicBlock block) => EdgeDominates(edge.mStart, edge.mEnd, block);
	public bool Dominates(BasicBlockEdge edge, Use* use) => EdgeDominates(edge.mStart, edge.mEnd, use);
}

namespace System
{
	extension Span<T>
	{
		public int Count => Length;
		public T Front => this[0];
		public T Back => this[Length - 1];
		public Self DropFront(int count = 1) => .(mPtr + count, mLength - count);
		public Self DropBack(int count = 1) => .(mPtr, mLength - count);
		public bool SequenceEqual(Self other)
		{
			if (mLength != other.mLength)
				return false;
			for (int i < mLength)
			{
				if (this[i] != other[i])
					return false;
			}
			return true;
		}
	}
}

namespace System.Collections
{
	extension List<T>
	{
		public int Length => Count;

		public void AppendRange<TRange>(TRange range) where TRange : concrete, IEnumerable<T>
		{
			for (let value in range)
				Add(value);
		}

		public void AddRepeated(int count, T value)
		{
			for (int i < count)
				Add(value);
		}
	}
}
