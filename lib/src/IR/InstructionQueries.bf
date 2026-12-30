// Port of further parts of llvm/lib/IR/{Instruction,Instructions,Metadata}.cpp: effects, copies and comparison
using System;
using System.Collections;

namespace BeefLLVM.IR;

extension Instruction
{
	/// Control continues behind the instruction, or an exception leaves it. Volatile stores and unknown calls may stop.
	public bool WillReturn
	{
		get
		{
			if (mOpcode == .Store)
				return !IsVolatile;
			if (let call = this as CallBase)
				return call.HasFnAttr(.WillReturn);
			return true;
		}
	}

	public bool MayThrow
	{
		get
		{
			switch (mOpcode)
			{
			case .Call: return !((CallBase)this).HasFnAttr(.NoUnwind);
			case .CleanupRet: return NumSuccessors == 0;
			case .CatchSwitch: return !((CatchSwitchInst)this).mHasUnwindDest;
			case .Resume: return true;
			case .Invoke:
				// The landing pad stops the exception unless it lets some pass.
				let pad = GetSuccessor(1).FirstNonPhi as LandingPadInst;
				if ((pad == null) || pad.mCleanup)
					return false;
				for (int i < pad.NumOperands)
				{
					let clause = pad.GetOperand(i);
					if (!clause.mType.IsArray && ((Constant)clause).IsNullValue)
						return false;
					if (clause.mType.IsArray && (clause.mType.NumElements == 0))
						return false;
				}
				return true;
			default: return false;
			}
		}
	}

	public bool MayHaveSideEffects => MayWriteMemory || MayThrow || !WillReturn;
	public bool MayReadOrWriteMemory => MayReadMemory || MayWriteMemory;

	/// Neither volatile nor atomic. Loads and stores only.
	public bool IsSimpleAccess => !IsVolatile && !((MemoryInst)this).IsAtomic;

	/// Copies attachments of the kinds listed, or all of them when there is no list.
	public void CopyMetadata(Instruction from, params Span<MDKind> kinds)
	{
		if (from.mMetadata == null)
			return;
		for (let attachment in from.mMetadata)
		{
			bool wanted = kinds.IsEmpty;
			for (let kind in kinds)
				wanted |= attachment.mKind == (.)kind;
			if (wanted)
				SetMetadata(attachment.mKind, attachment.mNode);
		}
	}

	/// Keeps the source location and DIAssignID in any case.
	public void DropMetadataExcept(params Span<MDKind> kinds)
	{
		if (mMetadata == null)
			return;
		for (let attachment in mMetadata)
		{
			bool wanted = (attachment.mKind == (.)MDKind.Dbg) || (attachment.mKind == (.)MDKind.DIAssignID);
			for (let kind in kinds)
				wanted |= attachment.mKind == (.)kind;
			if (!wanted)
				@attachment.Remove();
		}
	}

	/// Drops what makes the instruction undefined rather than poison when it does not hold, as needed before running it
	/// in places where it did not run.
	public void DropUBImplyingMetadata(params Span<MDKind> keep)
	{
		let kinds = scope List<MDKind>();
		kinds.Add(.Annotation);
		kinds.Add(.Range);
		kinds.Add(.NonNull);
		kinds.Add(.Align);
		kinds.Add(.Prof);
		kinds.AddRange(keep);
		DropMetadataExcept(params kinds);
		if (let call = this as CallBase)
			call.DropUBImplyingAttributes();
	}

	/// Exchanges the successors of a conditional branch, with their weights.
	public void SwapSuccessors()
	{
		let ifTrue = GetOperand(1), ifFalse = GetOperand(2);
		SetOperand(1, ifFalse);
		SetOperand(2, ifTrue);
		let weights = GetMetadata((.)MDKind.Prof);
		if ((weights == null) || weights.mOperands.IsEmpty || ((weights.mOperands[0] as MDString)?.mString != "branch_weights"))
			return;
		let operands = scope List<Metadata>(weights.mOperands.GetEnumerator());
		// The origin of the weights may follow the name.
		let first = (operands[1] is MDString) ? 2 : 1;
		if (operands.Count != first + 2)
			return;
		Swap!(operands[first], operands[first + 1]);
		SetMetadata((.)MDKind.Prof, Context.GetTuple(params operands));
	}

	/// A copy without parent, name and debug records.
	public Instruction Clone()
	{
		let operands = scope List<Value>();
		for (int i < NumOperands)
			operands.Add(GetOperand(i));
		Instruction copy;
		switch (mOpcode)
		{
		case .ICmp, .FCmp: copy = new CmpInst(((CmpInst)this).mPredicate, mType, operands[0], operands[1]);
		case .Alloca:
			let alloca = (AllocaInst)this;
			copy = new AllocaInst(mType, alloca.mAllocatedType, operands[0], alloca.mAlign) { mInAlloca = alloca.mInAlloca, mSwiftError = alloca.mSwiftError };
		case .Load, .Store, .Fence, .AtomicCmpXchg, .AtomicRMW:
			let access = (MemoryInst)this;
			let result = new MemoryInst(mOpcode, mType, params operands);
			result.mAlign = access.mAlign;
			result.mOrdering = access.mOrdering;
			result.mFailureOrdering = access.mFailureOrdering;
			if (access.mSyncScope != null)
				result.mSyncScope = new .(access.mSyncScope);
			result.mWeak = access.mWeak;
			result.mOperation = access.mOperation;
			copy = result;
		case .GetElementPtr: copy = new GetElementPtrInst(mType, ((GetElementPtrInst)this).mSourceType, params operands);
		case .ExtractValue, .InsertValue: copy = new ValueIndexInst(mOpcode, mType, ((ValueIndexInst)this).mIndices, params operands);
		case .ShuffleVector: copy = new ShuffleVectorInst(mType, operands[0], operands[1], ((ShuffleVectorInst)this).mMask);
		case .PHI:
			copy = new PHINode(mType);
			copy.AddOperands(operands);
		case .LandingPad:
			copy = new LandingPadInst(mType) { mCleanup = ((LandingPadInst)this).mCleanup };
			copy.AddOperands(operands);
		case .CatchSwitch:
			copy = new CatchSwitchInst(mType, operands[0]) { mHasUnwindDest = ((CatchSwitchInst)this).mHasUnwindDest };
			copy.AddOperands(operands.GetRange(1));
		case .Call, .Invoke, .CallBr: copy = ((CallBase)this).CloneCall(operands);
		default: copy = new Instruction(mOpcode, mType, params operands);
		}
		copy.mFlags = mFlags;
		copy.CopyMetadata(this);
		return copy;
	}

	static bool AreEqual<T>(List<T> a, List<T> b) where bool : operator T != T
	{
		if (a.Count != b.Count)
			return false;
		for (int i < a.Count)
		{
			if (a[i] != b[i])
				return false;
		}
		return true;
	}

	/// Whether the parts besides opcode, type and operands are equal. With intersectAttributes, it is enough if there are
	/// attributes that hold for both calls.
	public bool HasSameState(Instruction other, bool ignoreAlignment = false, bool intersectAttributes = false)
	{
		switch (mOpcode)
		{
		case .Alloca:
			let a = (AllocaInst)this, b = (AllocaInst)other;
			return (a.mAllocatedType == b.mAllocatedType) && (ignoreAlignment || (a.mAlign == b.mAlign));
		case .Load, .Store, .Fence, .AtomicCmpXchg, .AtomicRMW:
			let a = (MemoryInst)this, b = (MemoryInst)other;
			return (IsVolatile == other.IsVolatile) && (ignoreAlignment || (a.mAlign == b.mAlign)) && (a.mOrdering == b.mOrdering)
				&& (a.mFailureOrdering == b.mFailureOrdering) && (a.mWeak == b.mWeak) && (a.mOperation == b.mOperation)
				&& ((a.mSyncScope == b.mSyncScope) || ((a.mSyncScope != null) && (b.mSyncScope != null) && a.mSyncScope.Equals(b.mSyncScope)));
		case .ICmp, .FCmp: return ((CmpInst)this).mPredicate == ((CmpInst)other).mPredicate;
		case .Call, .Invoke, .CallBr: return ((CallBase)this).HasSameCallState((CallBase)other, intersectAttributes);
		case .ExtractValue, .InsertValue: return AreEqual(((ValueIndexInst)this).mIndices, ((ValueIndexInst)other).mIndices);
		case .ShuffleVector: return AreEqual(((ShuffleVectorInst)this).mMask, ((ShuffleVectorInst)other).mMask);
		case .GetElementPtr: return ((GetElementPtrInst)this).mSourceType == ((GetElementPtrInst)other).mSourceType;
		default: return true;
		}
	}

	/// Computes the same value as other, apart from flags that make it poison.
	public bool IsIdenticalWhenDefined(Instruction other, bool intersectAttributes = false)
	{
		if ((mOpcode != other.mOpcode) || (NumOperands != other.NumOperands) || (mType != other.mType))
			return false;
		for (int i < NumOperands)
		{
			if (GetOperand(i) != other.GetOperand(i))
				return false;
		}
		return HasSameState(other, false, intersectAttributes);
	}

	public bool IsIdenticalTo(Instruction other) => IsIdenticalWhenDefined(other) && (mFlags == other.mFlags);
}

extension Value
{
	/// Whether the memory that the pointer refers to may be freed while the function runs.
	public bool CanBeFreed
	{
		get
		{
			if (this is Constant)
				return false;
			IRFunction func = null;
			if (let argument = this as Argument)
			{
				func = argument.mFunc;
				let index = func.mArgs.IndexOf(argument);
				for (let kind in AttrKind[?](.ByVal, .ByRef, .StructRet, .InAlloca, .Preallocated))
				{
					if (func.mAttributes.HasParam(index, kind))
						return false;
				}
				// Memory that existed before the call can neither be freed here nor by another thread that is told to.
				let effects = func.mAttributes.mFn?.Get(.Memory);
				let onlyReads = (effects != null) && ((effects.mInt & 0xAAA) == 0);
				if (func.HasFnAttribute(.NoSync) && (func.HasFnAttribute(.NoFree) || onlyReads))
					return false;
			}
			if (let inst = this as Instruction)
			{
				func = inst.Func;
				if ((inst.mOpcode == .IntToPtr) && (inst.GetMetadata(Context.GetMDKind("nofree")) != null))
					return false;
			}
			// A collector only frees at safepoints, which statepoints make explicit.
			if ((func?.mGC == null) || (func.mGC != "statepoint-example") || (mType.AddressSpace != 1))
				return true;
			for (let other in func.mModule.mFunctions)
			{
				if (other.Name.StartsWith("llvm.experimental.gc.statepoint"))
					return true;
			}
			return false;
		}
	}
}

extension BasicBlock
{
	/// Moves all instructions and debug records in front of before and its records.
	public void SpliceBefore(Instruction before)
	{
		if (mTrailingRecords != null)
			before.AbsorbDbgRecords(mTrailingRecords, true);
		while (mFirst != null)
			mFirst.MoveTo(before.mParent, before, true, true);
	}
}

extension CallBase
{
	/// Replaces the bundle that says which funclet the call is in. Null for none.
	public void SetFunclet(Instruction pad)
	{
		for (int i < (mBundles?.Count ?? 0))
		{
			let bundle = mBundles[i];
			if (bundle.mTag != "funclet")
				continue;
			for (int j < bundle.mCount)
				RemoveOperand(bundle.mBegin);
			delete bundle.mTag;
			mBundles.RemoveAt(i);
			for (int j = i; j < mBundles.Count; j++)
				mBundles[j].mBegin -= bundle.mCount;
			break;
		}
		if (pad != null)
			AddBundle("funclet", scope Value[](pad));
	}

	public BasicBlock NormalDest => (BasicBlock)GetOperand(NumOperands - 3);
	public BasicBlock UnwindDest => (BasicBlock)GetOperand(NumOperands - 2);

	/// An intrinsic with its volatile flag set.
	public bool IsVolatileIntrinsic
	{
		get
		{
			if (CalledFunction?.mIntrinsic == null)
				return false;
			if (IsMemSet || IsMemTransfer)
				return IsVolatileMemIntrinsic;
			switch (IntrinsicBase)
			{
			case "llvm.matrix.column.major.load": return !((Constant)GetOperand(2)).IsNullValue;
			case "llvm.matrix.column.major.store": return !((Constant)GetOperand(3)).IsNullValue;
			default: return false;
			}
		}
	}
}

extension AllocaInst
{
	/// Allocated once, when the function starts.
	public bool IsStatic => (GetOperand(0) is ConstantInt) && mParent.IsEntry && !mInAlloca;
}

extension CallBase
{
	public CallBase CloneCall(List<Value> operands, Opcode? opcode = null)
	{
		let copy = new CallBase(opcode ?? mOpcode, mFunctionType, operands.Back, operands.GetRange(0, mNumArgs));
		copy.InsertOperands(mNumArgs, operands.GetRange(mNumArgs, operands.Count - 1 - mNumArgs));
		copy.mCallingConv = mCallingConv;
		copy.mTailKind = mTailKind;
		copy.mAttributes.CopyFrom(mAttributes);
		if (mBundles != null)
		{
			copy.mBundles = new .();
			for (let bundle in mBundles)
				copy.mBundles.Add(.() { mTag = new .(bundle.mTag), mBegin = bundle.mBegin, mCount = bundle.mCount });
		}
		return copy;
	}

	public bool HasSameCallState(CallBase other, bool intersectAttributes = false)
	{
		if ((mCallingConv != other.mCallingConv) || ((mTailKind == .Tail) || (mTailKind == .MustTail)) != ((other.mTailKind == .Tail) || (other.mTailKind == .MustTail)))
			return false;
		if (mNumArgs != other.mNumArgs)
			return false;
		bool Matches(AttributeSet a, AttributeSet b) =>
			(a == b) || (intersectAttributes && AttributeSet.Intersect(Context, a, b, ?));
		if (!Matches(mAttributes.mFn, other.mAttributes.mFn) || !Matches(mAttributes.mRet, other.mAttributes.mRet))
			return false;
		for (int i < mNumArgs)
		{
			if (!Matches(mAttributes.GetParam(i), other.mAttributes.GetParam(i)))
				return false;
		}
		let count = mBundles?.Count ?? 0;
		if (count != (other.mBundles?.Count ?? 0))
			return false;
		for (int i < count)
		{
			if ((mBundles[i].mCount != other.mBundles[i].mCount) || !mBundles[i].mTag.Equals(other.mBundles[i].mTag))
				return false;
		}
		return true;
	}

	/// Drops noundef and the like from arguments and result.
	public void DropUBImplyingAttributes()
	{
		AttributeSet Without(AttributeSet set)
		{
			if (set == null)
				return null;
			let builder = scope AttrBuilder();
			builder.AddAll(set);
			for (let kind in AttrKind[?](.NoUndef, .Dereferenceable, .DereferenceableOrNull))
				builder.Remove(kind);
			return builder.Build(Context);
		}
		mAttributes.mRet = Without(mAttributes.mRet);
		for (var param in ref mAttributes.mParams)
			param = Without(param);
	}
}
