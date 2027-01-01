// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/{Instruction,Instructions,InstrTypes}.h and llvm/lib/IR/{Instruction,Instructions}.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

/// An instruction. Opcodes that carry more than operands and flags have a subclass below; the operand order of
/// the others is the order they are written in IR.
///
/// Br: destination, or condition, true and false destination. Switch: condition, default, then value and
/// destination pairs. Resume, Ret: the value if any. CatchRet: pad, destination. CleanupRet: pad, unwind
/// destination if any. CleanupPad, CatchPad: parent pad, then arguments.
class Instruction : User
{
	public readonly Opcode mOpcode;
	public InstFlags mFlags;
	public BasicBlock mParent;
	public Instruction mPrev;
	public Instruction mNext;
	public List<MDAttachment> mMetadata ~ delete _;
	public List<DbgRecord> mDbgRecords ~ DeleteContainerAndItems!(_);

	public this(Opcode opcode, IRType type, params Span<Value> operands) : base(type)
	{
		mOpcode = opcode;
		AddOperands(operands);
		// Upstream keeps the block for true last. This gives a block that is both destinations the same order of uses.
		if ((opcode == .Br) && (operands.Length == 3))
			SetOperand(1, operands[1]);
	}

	public bool IsTerminator => mOpcode.IsTerminator;
	/// A terminator that defines a value or handles exceptions, so that nothing may be placed behind or moved across it.
	public bool IsSpecialTerminator
	{
		get
		{
			switch (mOpcode)
			{
			case .CatchSwitch, .CatchRet, .CleanupRet, .Invoke, .Resume, .CallBr: return true;
			default: return false;
			}
		}
	}

	public bool IsEHPad => (mOpcode == .LandingPad) || (mOpcode == .CatchPad) || (mOpcode == .CleanupPad) || (mOpcode == .CatchSwitch);

	public IRFunction Func => mParent?.mFunc;
	public Module Module => Func?.mModule;

	/// Carries fast-math flags.
	public bool IsFPMathOperator
	{
		get
		{
			switch (mOpcode)
			{
			case .FNeg, .FAdd, .FSub, .FMul, .FDiv, .FRem, .FCmp, .FPTrunc, .FPExt: return true;
			case .PHI, .Select, .Call:
				var type = mType;
				while (type.IsArray)
					type = type.ElementType;
				if (type.IsStruct && type.mLiteral && !type.mContained.IsEmpty)
				{
					// Homogeneous results such as {float, float} count as well.
					let first = type.mContained[0];
					for (let field in type.mContained)
					{
						if (field != first)
							return false;
					}
					type = first;
				}
				return type.IsFPOrFPVector;
			default: return false;
			}
		}
	}

	public bool IsVolatile => mFlags.HasFlag(.Volatile);

	public void InsertBefore(Instruction next)
	{
		next.mParent.Insert(this, next);
	}

	public void InsertAfter(Instruction prev)
	{
		prev.mParent.Insert(this, prev.mNext, true);
	}

	/// Moves the instruction in front of next. Its debug records stay behind unless keepRecords is set. With atHead,
	/// it also goes in front of the records attached to next.
	public void MoveBefore(Instruction next, bool keepRecords = false, bool atHead = false)
	{
		if ((next == this) || ((next == mNext) && !atHead && (next.mDbgRecords == null) && (mDbgRecords == null)))
			return;
		MoveTo(next.mParent, next, keepRecords, atHead);
	}

	public void MoveAfter(Instruction prev, bool keepRecords = false) => MoveTo(prev.mParent, prev.mNext, keepRecords, true);

	/// Null for next means the end of the block.
	public void MoveTo(BasicBlock block, Instruction next, bool keepRecords = false, bool atHead = false)
	{
		List<DbgRecord> records = null;
		if (keepRecords)
			Swap!(records, mDbgRecords);
		// Only the records stay behind if the instruction is there already.
		let position = (next == this) ? mNext : next;
		mParent.Unlink(this);
		block.Insert(this, position, keepRecords || atHead);
		if (keepRecords)
			mDbgRecords = records;
	}

	// Debug records

	public bool HasDbgRecords => (mDbgRecords != null) && !mDbgRecords.IsEmpty;

	/// Takes ownership of a new record. Records later in the list are closer to the instruction.
	public void AddDbgRecord(DbgRecord record, bool atHead = false)
	{
		if (mDbgRecords == null)
			mDbgRecords = new .();
		mDbgRecords.Insert(atHead ? 0 : mDbgRecords.Count, record);
		record.Track(this);
	}

	/// Takes over all records of a list, which stays empty.
	public void AbsorbDbgRecords(List<DbgRecord> records, bool atHead)
	{
		if ((records == null) || records.IsEmpty)
			return;
		if (mDbgRecords == null)
			mDbgRecords = new .();
		mDbgRecords.Insert(atHead ? 0 : mDbgRecords.Count, records);
		for (let record in records)
			record.mInst = this;
		records.Clear();
	}

	public void DropDbgRecords()
	{
		if (mDbgRecords == null)
			return;
		for (let record in mDbgRecords)
			record.Untrack();
		ClearAndDeleteItems!(mDbgRecords);
	}

	/// The !dbg location, or null.
	public MDNode DebugLoc
	{
		get => GetMetadata((.)MDKind.Dbg);
		set => SetMetadata((.)MDKind.Dbg, value);
	}

	/// Position in the block, while the block says that it is valid.
	public int32 mOrder;

	/// Whether this one is in front of other in the block they share.
	public bool ComesBefore(Instruction other)
	{
		Debug.Assert(mParent == other.mParent);
		if (!mParent.mOrderValid)
			mParent.RenumberInstructions();
		return mOrder < other.mOrder;
	}

	public void RemoveFromParent()
	{
		mParent.mFunc?.mSymbols.Release(this);
		mParent.Unlink(this);
	}

	/// Removes and frees the instruction. It must have no users left.
	public void EraseFromParent()
	{
		Debug.Assert(!HasUses);
		if (mIsWatched)
			Context.NotifyWatchers(this);
		DropAllReferences();
		if (mHasMetadata)
			Context.ReplaceValueMetadata(this, null);
		if (mParent != null)
		{
			mParent.mFunc?.mSymbols.Remove(this);
			mParent.Unlink(this);
		}
		delete this;
	}

	public int NumSuccessors => IsTerminator ? CountSuccessors() : 0;

	int CountSuccessors()
	{
		int count = 0;
		for (int i < NumOperands)
		{
			if (GetOperand(i) is BasicBlock)
				count++;
		}
		return count;
	}

	/// Successors in operand order. A block listed twice counts twice.
	public BasicBlock GetSuccessor(int index)
	{
		return (BasicBlock)GetOperand(SuccessorOperand(index));
	}

	public void SetSuccessor(int index, BasicBlock block)
	{
		SetOperand(SuccessorOperand(index), block);
	}

	int SuccessorOperand(int index)
	{
		var left = index;
		// The unwind destination of a catchswitch is its last operand but its first successor.
		if (let catchSwitch = this as CatchSwitchInst)
		{
			if (catchSwitch.mHasUnwindDest && (left-- == 0))
				return NumOperands - 1;
		}
		for (int i < NumOperands)
		{
			if ((GetOperand(i) is BasicBlock) && (left-- == 0))
				return i;
		}
		Runtime.FatalError("successor index out of range");
	}

	public MDNode GetMetadata(int kind)
	{
		if (mMetadata != null)
		{
			for (let attachment in mMetadata)
			{
				if (attachment.mKind == kind)
					return attachment.mNode;
			}
		}
		return null;
	}

	/// Null removes the attachment.
	public void SetMetadata(int kind, MDNode node)
	{
		if (node == null)
		{
			if (mMetadata != null)
				mMetadata.RemoveAll(scope (attachment) => attachment.mKind == kind);
			return;
		}
		if (mMetadata == null)
			mMetadata = new .();
		for (var attachment in ref mMetadata)
		{
			if (attachment.mKind == kind)
			{
				attachment.mNode = node;
				return;
			}
		}
		mMetadata.Add(.() { mKind = kind, mNode = node });
	}

	public bool MayWriteMemory
	{
		get
		{
			switch (mOpcode)
			{
			case .Store, .Fence, .AtomicCmpXchg, .AtomicRMW, .VAArg, .CatchPad, .CatchRet: return true;
			case .Load: return IsVolatile || (((MemoryInst)this).mOrdering > .Unordered);
			case .Call, .Invoke, .CallBr: return (((CallBase)this).MemoryEffects & 0xAAA) != 0;
			default: return false;
			}
		}
	}

	public bool MayReadMemory
	{
		get
		{
			switch (mOpcode)
			{
			case .Load, .VAArg, .Fence, .AtomicCmpXchg, .AtomicRMW, .CatchPad, .CatchRet: return true;
			case .Store: return IsVolatile || (((MemoryInst)this).mOrdering > .Unordered);
			case .Call, .Invoke, .CallBr: return (((CallBase)this).MemoryEffects & 0x555) != 0;
			default: return false;
			}
		}
	}
}

/// icmp and fcmp.
class CmpInst : Instruction
{
	public CmpPredicate mPredicate;

	public this(CmpPredicate predicate, IRType type, Value lhs, Value rhs) : base(predicate.IsInt ? .ICmp : .FCmp, type, lhs, rhs)
	{
		mPredicate = predicate;
	}
}

class AllocaInst : Instruction
{
	public IRType mAllocatedType;
	public uint64 mAlign;
	public bool mInAlloca;
	public bool mSwiftError;

	/// Operand 0 is the element count.
	public this(IRType pointerType, IRType allocatedType, Value count, uint64 align) : base(.Alloca, pointerType, count)
	{
		mAllocatedType = allocatedType;
		mAlign = align;
	}

	public bool IsArrayAllocation
	{
		get
		{
			if (let count = GetOperand(0) as ConstantInt)
				return !count.mValue.IsOne;
			return true;
		}
	}

	/// Bytes the alloca covers, a multiple of vscale for scalable types. Fails when the count is not constant.
	public bool GetAllocationSize(DataLayout layout, out uint64 size)
	{
		size = layout.AllocSize(mAllocatedType);
		if (!IsArrayAllocation)
			return true;
		let count = GetOperand(0) as ConstantInt;
		if ((count == null) || (count.mValue.ActiveBits > 64))
			return false;
		let total = APInt(64, size).UMulOv(APInt(64, count.ZExtValue), let overflow);
		size = total.ZExtValue;
		return !overflow;
	}
}

/// load (pointer), store (value, pointer), fence, cmpxchg (pointer, expected, new) and atomicrmw (pointer, value).
class MemoryInst : Instruction
{
	/// In bytes.
	public uint64 mAlign;
	public AtomicOrdering mOrdering;
	/// cmpxchg only: ordering when the comparison fails.
	public AtomicOrdering mFailureOrdering;
	/// Null for the system-wide scope.
	public String mSyncScope ~ delete _;
	public bool mWeak;
	public RMWOperation mOperation;

	public this(Opcode opcode, IRType type, params Span<Value> operands) : base(opcode, type, params operands)
	{
	}

	public bool IsAtomic => mOrdering != .NotAtomic;
	public Value Pointer => GetOperand((mOpcode == .Store) ? 1 : 0);
	public IRType AccessType => (mOpcode == .Load) ? mType : GetOperand((mOpcode == .Store) ? 0 : 1).mType;
}

/// Operand 0 is the base pointer, the rest are indices.
class GetElementPtrInst : Instruction
{
	public IRType mSourceType;

	public this(IRType type, IRType sourceType, params Span<Value> operands) : base(.GetElementPtr, type, params operands)
	{
		mSourceType = sourceType;
	}

	public bool HasAllZeroIndices
	{
		get
		{
			for (int i = 1; i < NumOperands; i++)
			{
				let index = GetOperand(i) as ConstantInt;
				if ((index == null) || !index.mValue.IsZero)
					return false;
			}
			return true;
		}
	}

	/// Type that indexing sourceType reaches, or null when the indices do not fit it.
	public static IRType GetIndexedType(IRType sourceType, Span<Value> operands) => IndexedType(sourceType, operands, 2);

	/// The same for indices without the pointer.
	public static IRType GetTypeAtIndices(IRType sourceType, Span<Value> indices) => IndexedType(sourceType, indices, 1);

	static IRType IndexedType(IRType sourceType, Span<Value> indices, int start)
	{
		var type = sourceType;
		for (int i = start; i < indices.Length; i++)
		{
			if (type.IsStruct)
			{
				var index = indices[i];
				if (index.mType.IsScalableVector)
					return null;
				if (index.mType.IsVector && (index is Constant))
					index = ((Constant)index).SplatValue;
				let constant = index as ConstantInt;
				if ((constant == null) || !constant.mType.IsIntegerOf(32))
					return null;
				type = type.GetTypeAtIndex(constant.mValue.LimitedValue());
			}
			else
				type = type.GetTypeAtIndex(0);
			if (type == null)
				return null;
		}
		return type;
	}
}

/// extractvalue and insertvalue.
class ValueIndexInst : Instruction
{
	public List<uint32> mIndices = new .() ~ delete _;

	public this(Opcode opcode, IRType type, Span<uint32> indices, params Span<Value> operands) : base(opcode, type, params operands)
	{
		mIndices.AddRange(indices);
	}

	public static IRType GetIndexedType(IRType aggregate, Span<uint32> indices)
	{
		var type = aggregate;
		for (let index in indices)
		{
			if (!type.IsAggregate || (type.IsArray && (index >= type.NumElements)))
				return null;
			type = type.GetTypeAtIndex(index);
			if (type == null)
				return null;
		}
		return type;
	}
}

class ShuffleVectorInst : Instruction
{
	public const int32 cPoison = -1;
	/// Source lane for each result lane, counting through both inputs; cPoison for none.
	public List<int32> mMask = new .() ~ delete _;

	public this(IRType type, Value a, Value b, Span<int32> mask) : base(.ShuffleVector, type, a, b)
	{
		mMask.AddRange(mask);
	}
}

/// Operands alternate between incoming values and their blocks.
class PHINode : Instruction
{
	/// The number of entries that upstream has room for, or 0 if it is not known.
	int32 mReserved;

	/// Reserved is the number that upstream passes, for order of uses only.
	public this(IRType type, int reserved = 0) : base(.PHI, type)
	{
		mReserved = (int32)reserved;
	}

	public int NumIncoming => NumOperands / 2;
	public Value GetIncomingValue(int index) => GetOperand(index * 2);
	public BasicBlock GetIncomingBlock(int index) => (BasicBlock)GetOperand(index * 2 + 1);
	public void SetIncomingValue(int index, Value value) => SetOperand(index * 2, value);
	public void SetIncomingBlock(int index, BasicBlock block) => SetOperand(index * 2 + 1, block);

	public void AddIncoming(Value value, BasicBlock block)
	{
		let count = NumIncoming;
		if ((mReserved != 0) && (count >= mReserved))
		{
			// Upstream copies the entries to a larger array here, which makes their values' uses the latest ones. Passes that
			// go through uses depend on the order.
			mReserved = (int32)Math.Max(count + count / 2, 2);
			for (int i < count)
			{
				let old = GetIncomingValue(i);
				SetIncomingValue(i, null);
				SetIncomingValue(i, old);
			}
		}
		AddOperand(value);
		AddOperand(block);
	}

	/// The last entry takes the place of the removed one.
	public void RemoveIncoming(int index)
	{
		let last = NumIncoming - 1;
		if (index != last)
		{
			SetIncomingValue(index, GetIncomingValue(last));
			SetIncomingBlock(index, GetIncomingBlock(last));
		}
		RemoveOperand(last * 2 + 1);
		RemoveOperand(last * 2);
	}

	/// The entries behind the removed one move up.
	public void RemoveIncomingInOrder(int index)
	{
		let last = NumIncoming - 1;
		for (int i = index; i < last; i++)
		{
			SetIncomingValue(i, GetIncomingValue(i + 1));
			SetIncomingBlock(i, GetIncomingBlock(i + 1));
		}
		RemoveOperand(last * 2 + 1);
		RemoveOperand(last * 2);
	}

	/// The value arriving from block, or null.
	public Value GetValueFor(BasicBlock block)
	{
		for (int i < NumIncoming)
		{
			if (GetIncomingBlock(i) == block)
				return GetIncomingValue(i);
		}
		return null;
	}

	/// The only value this node can take, ignoring itself, or null.
	public Value ConstantValue
	{
		get
		{
			Value common = null;
			for (int i < NumIncoming)
			{
				let value = GetIncomingValue(i);
				if ((value == this) || (value == common))
					continue;
				if (common != null)
					return null;
				common = value;
			}
			return common;
		}
	}

	/// Replaces a node that can only take one value, or none, and erases it.
	public bool FoldIfConstant()
	{
		var value = ConstantValue;
		if (value == null)
		{
			for (int i < NumIncoming)
			{
				if (GetIncomingValue(i) != this)
					return false;
			}
			value = Context.GetPoison(mType);
		}
		ReplaceAllUsesWith(value);
		EraseFromParent();
		return true;
	}
}

/// Clauses are operands; those of array type are filters, others catches.
class LandingPadInst : Instruction
{
	public bool mCleanup;

	public this(IRType type) : base(.LandingPad, type)
	{
	}
}

/// Operands: parent pad, handlers, then the unwind destination when mHasUnwindDest.
class CatchSwitchInst : Instruction
{
	public bool mHasUnwindDest;

	public this(IRType type, Value parent) : base(.CatchSwitch, type, parent)
	{
	}

	public int NumHandlers => NumOperands - 1 - (mHasUnwindDest ? 1 : 0);
}

enum TailCallKind
{
	None,
	Tail,
	MustTail,
	NoTail
}

struct OperandBundle
{
	public String mTag;
	public int mBegin;
	public int mCount;
}

/// call, invoke and callbr. Operands: arguments, bundle operands, destinations, callee.
class CallBase : Instruction
{
	public IRType mFunctionType;
	public int mNumArgs;
	public uint32 mCallingConv;
	public TailCallKind mTailKind;
	public AttributeList mAttributes = new .() ~ delete _;
	public List<OperandBundle> mBundles ~ { if (_ != null) { for (let bundle in _) delete bundle.mTag; delete _; } };

	public this(Opcode opcode, IRType functionType, Value callee, Span<Value> args) : base(opcode, functionType.ReturnType)
	{
		mFunctionType = functionType;
		mNumArgs = args.Length;
		AddOperands(args);
		AddOperand(callee);
	}

	/// Inserts operands at an index at or after the arguments.
	void InsertOperands(int index, Span<Value> values)
	{
		let tail = scope List<Value>();
		for (int i = index; i < NumOperands; i++)
			tail.Add(GetOperand(i));
		while (NumOperands > index)
			RemoveOperand(NumOperands - 1);
		AddOperands(values);
		AddOperands(tail);
	}

	/// Sets the destinations of an invoke or callbr, which must not have any yet.
	public void AddDestinations(params Span<Value> blocks) => InsertOperands(NumOperands - 1, blocks);

	public void AddBundle(StringView tag, Span<Value> inputs)
	{
		if (mBundles == null)
			mBundles = new .();
		let index = NumOperands - 1 - NumSuccessors;
		mBundles.Add(.() { mTag = new .(tag), mBegin = index, mCount = inputs.Length });
		InsertOperands(index, inputs);
	}

	public Value Callee => GetOperand(NumOperands - 1);
	/// The function called directly, or null.
	public IRFunction CalledFunction
	{
		get
		{
			let func = Callee as IRFunction;
			return ((func != null) && (func.mValueType == mFunctionType)) ? func : null;
		}
	}

	public StringView IntrinsicName => ((CalledFunction != null) && CalledFunction.IsIntrinsic) ? CalledFunction.Name : "";

	/// The intrinsic's name without the suffix for overloaded types, or an empty string for other calls.
	public StringView IntrinsicBase
	{
		get
		{
			let intrinsic = CalledFunction?.mIntrinsic;
			return (intrinsic != null) ? intrinsic.mName : "";
		}
	}

	public bool IsLifetimeMarker => (IntrinsicBase == "llvm.lifetime.start") || (IntrinsicBase == "llvm.lifetime.end");

	/// Only hints at facts about its operands, so uses here do not matter.
	public bool IsDroppable
	{
		get
		{
			switch (IntrinsicBase)
			{
			case "llvm.assume", "llvm.pseudoprobe", "llvm.experimental.noalias.scope.decl": return true;
			default: return false;
			}
		}
	}

	/// Makes a droppable call independent of an operand.
	public void DropUse(Use* use)
	{
		if (IntrinsicBase != "llvm.assume")
			Runtime.FatalError("unknown droppable use");
		let index = use.OperandIndex;
		if (index == 0)
		{
			use.Set(Context.GetBool(true));
			return;
		}
		use.Set(Context.GetPoison(use.mValue.mType));
		for (let bundle in mBundles)
		{
			if ((index >= bundle.mBegin) && (index < bundle.mBegin + bundle.mCount))
				bundle.mTag.Set("ignore");
		}
	}

	/// The attributes of the callee count even when the call has another function type.
	public bool HasFnAttr(AttrKind kind)
	{
		let func = Callee as IRFunction;
		return mAttributes.HasFn(kind) || ((func != null) && func.mAttributes.HasFn(kind));
	}

	/// Encoded as described at IRAttribute.cMemoryLocations.
	public uint64 MemoryEffects
	{
		get
		{
			uint64 effects = IRAttribute.UniformMemory(3);
			let own = mAttributes.mFn?.Get(.Memory);
			if (own != null)
				effects &= own.mInt;
			if (let callee = Callee as IRFunction)
			{
				let attr = callee.mAttributes.mFn?.Get(.Memory);
				var calleeEffects = (attr != null) ? attr.mInt : IRAttribute.UniformMemory(3);
				if (HasReadingBundles)
					calleeEffects |= IRAttribute.UniformMemory(1);
				if (HasClobberingBundles)
					calleeEffects |= IRAttribute.UniformMemory(2);
				// Volatile accesses touch inaccessible memory, too.
				if (IsVolatileIntrinsic)
					calleeEffects |= 3 << 2;
				effects &= calleeEffects;
			}
			return effects;
		}
	}
}

/// Inline assembly used as a callee.
class InlineAsm : Value
{
	public IRType mFunctionType;
	public String mAsm ~ delete _;
	public String mConstraints ~ delete _;
	public bool mSideEffect, mAlignStack, mIntelDialect, mCanThrow;

	public this(IRType pointerType) : base(pointerType)
	{
	}
}
