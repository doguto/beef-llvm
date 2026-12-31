// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of further parts of llvm/include/llvm/IR/{InstrTypes,Instructions}.h and llvm/lib/IR/Instructions.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

/// Constructors that do not insert the instruction, under upstream's names.
extension Instruction
{
	static Instruction Flagged(Opcode opcode, Value a, Value b, StringView name, InstFlags flags)
	{
		let inst = CreateBinary(opcode, a, b, name);
		inst.mFlags = flags;
		return inst;
	}

	public static Instruction CreateAdd(Value a, Value b, StringView name = "") => CreateBinary(.Add, a, b, name);
	public static Instruction CreateSub(Value a, Value b, StringView name = "") => CreateBinary(.Sub, a, b, name);
	public static Instruction CreateMul(Value a, Value b, StringView name = "") => CreateBinary(.Mul, a, b, name);
	public static Instruction CreateUDiv(Value a, Value b, StringView name = "") => CreateBinary(.UDiv, a, b, name);
	public static Instruction CreateSDiv(Value a, Value b, StringView name = "") => CreateBinary(.SDiv, a, b, name);
	public static Instruction CreateURem(Value a, Value b, StringView name = "") => CreateBinary(.URem, a, b, name);
	public static Instruction CreateSRem(Value a, Value b, StringView name = "") => CreateBinary(.SRem, a, b, name);
	public static Instruction CreateShl(Value a, Value b, StringView name = "") => CreateBinary(.Shl, a, b, name);
	public static Instruction CreateLShr(Value a, Value b, StringView name = "") => CreateBinary(.LShr, a, b, name);
	public static Instruction CreateAShr(Value a, Value b, StringView name = "") => CreateBinary(.AShr, a, b, name);
	public static Instruction CreateAnd(Value a, Value b, StringView name = "") => CreateBinary(.And, a, b, name);
	public static Instruction CreateOr(Value a, Value b, StringView name = "") => CreateBinary(.Or, a, b, name);
	public static Instruction CreateXor(Value a, Value b, StringView name = "") => CreateBinary(.Xor, a, b, name);
	public static Instruction CreateFAdd(Value a, Value b, StringView name = "") => CreateBinary(.FAdd, a, b, name);
	public static Instruction CreateFSub(Value a, Value b, StringView name = "") => CreateBinary(.FSub, a, b, name);
	public static Instruction CreateFMul(Value a, Value b, StringView name = "") => CreateBinary(.FMul, a, b, name);
	public static Instruction CreateFDiv(Value a, Value b, StringView name = "") => CreateBinary(.FDiv, a, b, name);

	public static Instruction CreateNSW(Opcode opcode, Value a, Value b, StringView name = "") => Flagged(opcode, a, b, name, .NSW);
	public static Instruction CreateNUW(Opcode opcode, Value a, Value b, StringView name = "") => Flagged(opcode, a, b, name, .NUW);
	public static Instruction CreateExact(Opcode opcode, Value a, Value b, StringView name = "") => Flagged(opcode, a, b, name, .Exact);
	public static Instruction CreateNSWAdd(Value a, Value b, StringView name = "") => Flagged(.Add, a, b, name, .NSW);
	public static Instruction CreateNUWAdd(Value a, Value b, StringView name = "") => Flagged(.Add, a, b, name, .NUW);
	public static Instruction CreateNSWSub(Value a, Value b, StringView name = "") => Flagged(.Sub, a, b, name, .NSW);
	public static Instruction CreateNUWSub(Value a, Value b, StringView name = "") => Flagged(.Sub, a, b, name, .NUW);
	public static Instruction CreateNSWMul(Value a, Value b, StringView name = "") => Flagged(.Mul, a, b, name, .NSW);
	public static Instruction CreateNUWMul(Value a, Value b, StringView name = "") => Flagged(.Mul, a, b, name, .NUW);
	public static Instruction CreateNSWShl(Value a, Value b, StringView name = "") => Flagged(.Shl, a, b, name, .NSW);
	public static Instruction CreateNUWShl(Value a, Value b, StringView name = "") => Flagged(.Shl, a, b, name, .NUW);
	public static Instruction CreateExactLShr(Value a, Value b, StringView name = "") => Flagged(.LShr, a, b, name, .Exact);
	public static Instruction CreateExactAShr(Value a, Value b, StringView name = "") => Flagged(.AShr, a, b, name, .Exact);
	public static Instruction CreateDisjointOr(Value a, Value b, StringView name = "") => Flagged(.Or, a, b, name, .Disjoint);

	/// Takes the flags that the opcode can have from another instruction.
	public static Instruction CreateWithCopiedFlags(Opcode opcode, Value a, Value b, Value from, StringView name = "")
	{
		let inst = CreateBinary(opcode, a, b, name);
		inst.CopyIRFlags(from);
		return inst;
	}

	/// Sets the name; the function makes it unique.
	public void SetName(StringView name)
	{
		if (mParent?.mFunc != null)
			mParent.mFunc.mSymbols.SetName(this, name);
		else
		{
			delete mName;
			mName = name.IsEmpty ? null : new .(name);
		}
	}

	/// A no-op on the target.
	public bool IsNoopCast(DataLayout layout) => IsNoopCast(mOpcode, GetOperand(0).mType, mType, layout);

	static InstFlags FlagsOf(FMFSource source) => source.Get(.None);

	public static Instruction CreateBinaryFMF(Opcode opcode, Value a, Value b, FMFSource source, StringView name = "") => Flagged(opcode, a, b, name, FlagsOf(source));
	public static Instruction CreateFAddFMF(Value a, Value b, FMFSource source, StringView name = "") => Flagged(.FAdd, a, b, name, FlagsOf(source));
	public static Instruction CreateFSubFMF(Value a, Value b, FMFSource source, StringView name = "") => Flagged(.FSub, a, b, name, FlagsOf(source));
	public static Instruction CreateFMulFMF(Value a, Value b, FMFSource source, StringView name = "") => Flagged(.FMul, a, b, name, FlagsOf(source));
	public static Instruction CreateFDivFMF(Value a, Value b, FMFSource source, StringView name = "") => Flagged(.FDiv, a, b, name, FlagsOf(source));

	public static Instruction CreateFNegFMF(Value value, FMFSource source, StringView name = "")
	{
		let inst = CreateFNeg(value, name);
		inst.mFlags = FlagsOf(source);
		return inst;
	}

	public static Instruction CreateIntegerCast(Value value, IRType type, bool isSigned, StringView name = "")
	{
		let from = value.mType.ScalarSizeInBits, to = type.ScalarSizeInBits;
		return CreateCast((from == to) ? .BitCast : (from > to) ? .Trunc : isSigned ? .SExt : .ZExt, value, type, name);
	}

	public static Instruction CreateFPCast(Value value, IRType type, StringView name = "")
	{
		let from = value.mType.ScalarSizeInBits, to = type.ScalarSizeInBits;
		return CreateCast((from == to) ? .BitCast : (from > to) ? .FPTrunc : .FPExt, value, type, name);
	}

	public static Instruction CreateZExtOrBitCast(Value value, IRType type, StringView name = "") =>
		CreateCast((value.mType.ScalarSizeInBits == type.ScalarSizeInBits) ? .BitCast : .ZExt, value, type, name);
	public static Instruction CreateSExtOrBitCast(Value value, IRType type, StringView name = "") =>
		CreateCast((value.mType.ScalarSizeInBits == type.ScalarSizeInBits) ? .BitCast : .SExt, value, type, name);
	public static Instruction CreateTruncOrBitCast(Value value, IRType type, StringView name = "") =>
		CreateCast((value.mType.ScalarSizeInBits == type.ScalarSizeInBits) ? .BitCast : .Trunc, value, type, name);

	public static Instruction CreatePointerCast(Value value, IRType type, StringView name = "")
	{
		if (type.IsIntOrIntVector)
			return CreateCast(.PtrToInt, value, type, name);
		return CreatePointerBitCastOrAddrSpaceCast(value, type, name);
	}

	public static Instruction CreatePointerBitCastOrAddrSpaceCast(Value value, IRType type, StringView name = "") =>
		CreateCast((value.mType.AddressSpace == type.AddressSpace) ? .BitCast : .AddrSpaceCast, value, type, name);

	public static Instruction CreateBitOrPointerCast(Value value, IRType type, StringView name = "")
	{
		if (value.mType.IsPtrOrPtrVector && type.IsIntOrIntVector)
			return CreateCast(.PtrToInt, value, type, name);
		if (value.mType.IsIntOrIntVector && type.IsPtrOrPtrVector)
			return CreateCast(.IntToPtr, value, type, name);
		return CreateCast(.BitCast, value, type, name);
	}

	/// Copies branch weights and !unpredictable from another instruction.
	public static Instruction CreateSelect(Value condition, Value ifTrue, Value ifFalse, StringView name, Instruction before, Instruction metadataFrom)
	{
		let inst = CreateSelect(condition, ifTrue, ifFalse, name);
		if (metadataFrom != null)
		{
			for (let kind in MDKind[?](.Prof, .Unpredictable))
				inst.SetMetadata((.)kind, metadataFrom.GetMetadata((.)kind));
		}
		if (before != null)
			inst.InsertBefore(before);
		return inst;
	}

	public static Instruction CreateBr(BasicBlock target) => new Instruction(.Br, target.Context.VoidType, target);
	public static Instruction CreateUnreachable(Context context) => new Instruction(.Unreachable, context.VoidType);
}

extension CmpInst
{
	public static CmpInst Create(CmpPredicate predicate, Value a, Value b, StringView name = "") => Create(SameSignPredicate(predicate), a, b, name);
	public static CmpInst Create(SameSignPredicate predicate, Value a, Value b, StringView name)
	{
		let inst = Create(predicate, a, b);
		if (!name.IsEmpty)
			inst.mName = new .(name);
		return inst;
	}

	public static CmpInst CreateWithCopiedFlags(CmpPredicate predicate, Value a, Value b, Instruction from, StringView name = "") =>
		Create(predicate, a, b, name)..CopyIRFlags(from);
}

extension PHINode
{
	public static PHINode Create(IRType type, StringView name = "")
	{
		let phi = new PHINode(type);
		if (!name.IsEmpty)
			phi.mName = new .(name);
		return phi;
	}
}

extension MemoryInst
{
	public static MemoryInst CreateLoad(IRType type, Value pointer, StringView name, bool isVolatile, uint64 align)
	{
		let load = new MemoryInst(.Load, type, pointer) { mAlign = align, mFlags = isVolatile ? .Volatile : .None };
		if (!name.IsEmpty)
			load.mName = new .(name);
		return load;
	}

	public static MemoryInst CreateStore(Value value, Value pointer, bool isVolatile, uint64 align) =>
		new MemoryInst(.Store, value.Context.VoidType, value, pointer) { mAlign = align, mFlags = isVolatile ? .Volatile : .None };

	public void CopyAtomicity(MemoryInst from)
	{
		mOrdering = from.mOrdering;
		mSyncScope = (from.mSyncScope != null) ? new .(from.mSyncScope) : null;
	}

	public void SetVolatile(bool value)
	{
		mFlags = value ? (mFlags | .Volatile) : (mFlags & ~.Volatile);
	}

	public void SetSyncScope(StringView scopeName)
	{
		DeleteAndNullify!(mSyncScope);
		if (!scopeName.IsEmpty)
			mSyncScope = new .(scopeName);
	}

	public void SetAtomic(AtomicOrdering ordering, StringView scopeName = "")
	{
		mOrdering = ordering;
		SetSyncScope(scopeName);
	}

	/// Empty for the system-wide scope.
	public StringView SyncScope => (mSyncScope != null) ? mSyncScope : "";
}

extension GetElementPtrInst
{
	public static GetElementPtrInst Create(IRType sourceType, Value pointer, Span<Value> indices, StringView name = "") =>
		Create(sourceType, pointer, indices, GEPNoWrapFlags.None(), name);

	public static GetElementPtrInst Create(IRType sourceType, Value pointer, Span<Value> indices, GEPNoWrapFlags flags, StringView name = "")
	{
		let operands = scope List<Value>();
		operands.Add(pointer);
		operands.AddRange(indices);
		let inst = new GetElementPtrInst(pointer.Context.GetGEPType(pointer, operands), sourceType, params operands);
		inst.mFlags = flags.mFlags;
		if (!name.IsEmpty)
			inst.mName = new .(name);
		return inst;
	}

	public static GetElementPtrInst CreateInBounds(IRType sourceType, Value pointer, Span<Value> indices, StringView name = "") =>
		Create(sourceType, pointer, indices, GEPNoWrapFlags.InBounds(), name);
}

extension ShuffleVectorInst
{
	/// Null for b means poison.
	public static ShuffleVectorInst Create(Value a, Value b, Span<int32> mask, StringView name = "")
	{
		let type = a.Context.GetVector(a.mType.ElementType, (uint64)mask.Length, a.mType.IsScalableVector);
		let inst = new ShuffleVectorInst(type, a, b ?? a.Context.GetPoison(a.mType), mask);
		if (!name.IsEmpty)
			inst.mName = new .(name);
		return inst;
	}

	public static ShuffleVectorInst Create(Value a, Span<int32> mask, StringView name = "") => Create(a, null, mask, name);

	public void SetMask(Span<int32> mask)
	{
		let copy = scope List<int32>()..AddRange(mask);
		mMask.Clear();
		mMask.AddRange(copy);
	}
}

extension ValueIndexInst
{
	public static ValueIndexInst CreateExtract(Value aggregate, Span<uint32> indices, StringView name = "")
	{
		let inst = new ValueIndexInst(.ExtractValue, GetIndexedType(aggregate.mType, indices), indices, aggregate);
		if (!name.IsEmpty)
			inst.mName = new .(name);
		return inst;
	}
	public static ValueIndexInst CreateExtract(Value aggregate, uint32 index, StringView name = "") => CreateExtract(aggregate, scope uint32[](index), name);

	public static ValueIndexInst CreateInsert(Value aggregate, Value element, Span<uint32> indices, StringView name = "")
	{
		let inst = new ValueIndexInst(.InsertValue, aggregate.mType, indices, aggregate, element);
		if (!name.IsEmpty)
			inst.mName = new .(name);
		return inst;
	}
	public static ValueIndexInst CreateInsert(Value aggregate, Value element, uint32 index, StringView name = "") =>
		CreateInsert(aggregate, element, scope uint32[](index), name);
}

extension CallBase
{
	public static CallBase Create(IRFunction func, Span<Value> args, StringView name = "") => Create(func.mValueType, func, args, name);
	public static CallBase Create(IRType type, Value callee, Span<Value> args, StringView name = "")
	{
		let inst = new CallBase(.Call, type, callee, args);
		if (!name.IsEmpty)
			inst.mName = new .(name);
		return inst;
	}

	/// Calls a function, whose type also becomes that of the call.
	/// Calls something else of the same function type.
	public void SetCalledOperand(Value callee) => SetOperand(NumOperands - 1, callee);

	public void SetCallee(IRFunction func)
	{
		mFunctionType = func.mValueType;
		SetOperand(NumOperands - 1, func);
	}

	public uint64 DestAlign => mAttributes.GetParam(0)?.Get(.Alignment)?.mInt ?? 0;
	public uint64 SourceAlign => mAttributes.GetParam(1)?.Get(.Alignment)?.mInt ?? 0;
}

/// Puts the insertion point and the source location of a builder back when it goes out of scope.
class InsertPointGuard
{
	FoldingBuilder mBuilder;
	BasicBlock mBlock;
	Instruction mBefore;
	bool mAtHead;
	MDNode mLocation;

	public this(FoldingBuilder builder)
	{
		mBuilder = builder;
		mBlock = builder.mBlock;
		mBefore = builder.mBefore;
		mAtHead = builder.mAtHead;
		mLocation = builder.mLocation;
	}

	public ~this()
	{
		mBuilder.mBlock = mBlock;
		mBuilder.mBefore = mBefore;
		mBuilder.mAtHead = mAtHead;
		mBuilder.mLocation = mLocation;
	}
}

/// Puts the fast-math flags of a builder back when it goes out of scope.
/// Puts back which call the operand bundles of new calls come from.
class OperandBundlesGuard
{
	FoldingBuilder mBuilder;
	CallBase mSource;

	public this(FoldingBuilder builder)
	{
		mBuilder = builder;
		mSource = builder.mBundleSource;
	}

	public ~this() { mBuilder.mBundleSource = mSource; }
}

class FastMathFlagGuard
{
	FoldingBuilder mBuilder;
	InstFlags mFlags;

	public this(FoldingBuilder builder)
	{
		mBuilder = builder;
		mFlags = builder.mFastMath;
	}

	public ~this() { mBuilder.mFastMath = mFlags; }
}

extension Value
{
	/// Takes over the name of another value, which loses it.
	public void TakeName(Value from)
	{
		let inst = this as Instruction;
		if ((this is GlobalValue) && (from is GlobalValue))
		{
			let name = scope String(from.Name);
			let symbols = ((GlobalValue)this).mModule.mSymbols;
			symbols.SetName(from, "");
			symbols.SetName(this, name);
			return;
		}
		if (this is Constant)
		{
			// Constants have no name.
			let source = from as Instruction;
			if ((source != null) && (source.mParent == null))
				DeleteAndNullify!(source.mName);
			else if (let table = (source?.Func ?? (from as Argument)?.mFunc)?.mSymbols)
				table.SetName(from, "");
			return;
		}
		if ((inst == null) || (inst.mParent != null))
		{
			BeefLLVM.Transforms.Utils.Local.TakeName(this, from);
			return;
		}
		// The name becomes unique when the instruction gets into a function.
		delete mName;
		mName = from.HasName ? new .(from.Name) : null;
		if (mName == null)
			return;
		if (let source = from as Instruction)
		{
			if (source.mParent == null)
				DeleteAndNullify!(source.mName);
			else
				source.Func.mSymbols.Remove(source);
		}
		else if (let source = from as Argument)
			source.mFunc.mSymbols.Remove(source);
	}

	public void ReplaceUsesWithIf(Value value, delegate bool(Use*) condition)
	{
		for (Use* use = mUseList; use != null;)
		{
			let next = use.mNext;
			if (condition(use))
				use.Set(value);
			use = next;
		}
	}

	/// The user of the use that was added last.
	public Instruction UserBack => (Instruction)mUseList.mUser;

	/// The value on entry from pred when this is a phi node of the block.
	public Value DoPHITranslation(BasicBlock block, BasicBlock pred)
	{
		let phi = this as PHINode;
		return ((phi != null) && (phi.mParent == block)) ? phi.GetValueFor(pred) : this;
	}
}

/// The place in front of an instruction, before or behind the debug records attached to it.
struct InsertPt
{
	public Instruction mInst;
	public bool mAtHead;

	public this(Instruction inst, bool atHead = false)
	{
		mInst = inst;
		mAtHead = atHead;
	}

	public static implicit operator Instruction(Self point) => point.mInst;
}

extension FoldingBuilder
{
	public void SetInsertPoint(InsertPt point) => SetInsertPoint(point.mInst.mParent, point.mInst, point.mAtHead);
	public void SetInsertPoint(BasicBlock block, InsertPt point) => SetInsertPoint(block, point.mInst, point.mAtHead);
}

extension Instruction
{
	/// The place where the result becomes available. Null when there is none, as at the end of a catchswitch block.
	public InsertPt InsertionPointAfterDef
	{
		get
		{
			switch (mOpcode)
			{
			case .PHI: return mParent.FirstInsertionPt;
			case .Invoke: return GetSuccessor(0).FirstInsertionPt;
			// Several successors see the value, and no place dominates all of them.
			case .CallBr: return .(null);
			default: return .(mNext, true);
			}
		}
	}
}

extension BasicBlock
{
	/// In front of debug records. Without a place for instructions, as in blocks that end in a catchswitch, null.
	public InsertPt FirstInsertionPt => .(FirstInsertionPoint, true);
	/// The start of the block, in front of debug records.
	public InsertPt Begin => .(mFirst, true);
	public bool HasInsertionPt => FirstInsertionPoint != null;
}

extension FMFSource
{
	public static implicit operator Self(FastMathFlags flags) => .(flags.mFlags);
}

extension Opcode
{
	public bool IsBitwiseLogicOp => (this == .And) || (this == .Or) || (this == .Xor);
}
