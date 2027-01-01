// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AtomicExpandPass.cpp and the parts of llvm/lib/Transforms/Utils/LowerAtomic.cpp that it needs
// (for targets with cmpxchg; not load-linked/store-conditional loops, masked intrinsics or operations on a part of a word)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.TargetParser;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.CodeGen;

/// How AtomicExpand should rewrite an atomic operation.
enum AtomicExpansionKind
{
	/// Don't expand the instruction.
	case None;
	/// Cast the atomic instruction to another type, e.g. from floating-point to integer type.
	case CastToInteger;
	/// Expand into a loop of load-linked and store-conditional, or into only a load-linked.
	case LLSC, LLOnly;
	/// Expand the instruction into a loop with cmpxchg.
	case CmpXChg;
	case MaskedIntrinsic;
	/// Use a target-specific intrinsic for special bit operations.
	case BitTestIntrinsic;
	/// Use a target-specific intrinsic for special compare operations.
	case CmpArithIntrinsic;
	/// Generic expansion in terms of other atomic operations.
	case Expand;
	/// Custom target-specific expansion.
	case CustomExpand;
	/// Rewrite to a non-atomic form.
	case NotAtomic;
}

extension TargetLoweringBase
{
	public virtual AtomicExpansionKind ShouldExpandAtomicLoadInIR(MemoryInst load) => .None;
	public virtual AtomicExpansionKind ShouldCastAtomicLoadInIR(MemoryInst load) => load.mType.IsFloatingPoint ? .CastToInteger : .None;
	public virtual AtomicExpansionKind ShouldExpandAtomicStoreInIR(MemoryInst store) => .None;
	public virtual AtomicExpansionKind ShouldCastAtomicStoreInIR(MemoryInst store) => store.AccessType.IsFloatingPoint ? .CastToInteger : .None;
	public virtual AtomicExpansionKind ShouldExpandAtomicCmpXchgInIR(MemoryInst cmpxchg) => .None;
	public virtual AtomicExpansionKind ShouldExpandAtomicRMWInIR(MemoryInst rmw) => rmw.mOperation.IsFloat ? .CmpXChg : .None;
	public virtual AtomicExpansionKind ShouldCastAtomicRMWIInIR(MemoryInst rmw) =>
		((rmw.mOperation == .Xchg) && (rmw.mType.IsFloatingPoint || rmw.mType.IsPointer)) ? .CastToInteger : .None;

	/// On some platforms, an AtomicRMW that never actually modifies the value (such as fetch_add of 0) can be turned into a
	/// fence followed by an atomic load. Returns the load, or null if the target doesn't.
	public virtual MemoryInst LowerIdempotentRMWIntoFencedLoad(MemoryInst rmw) => null;

	public virtual void EmitBitTestAtomicRMWIntrinsic(MemoryInst rmw) => Runtime.FatalError("Bit test atomicrmw expansion unimplemented on this target");
	public virtual void EmitCmpArithAtomicRMWIntrinsic(MemoryInst rmw) =>
		Runtime.FatalError("Compare arith atomicrmw expansion unimplemented on this target");
}

/// Replaces the atomic operations that the target has no instructions for: by library calls, by loops around cmpxchg, or by other operations.
class AtomicExpand
{
	TargetLowering mTLI;
	DataLayout mLayout;

	/// Preserves the source location of an instruction and the metadata that stays valid, and simplifies what it creates.
	class Builder : FoldingBuilder
	{
		MDNode mSections, mMMRA;
		bool mStrictFP;

		public this(Instruction inst) : base(inst)
		{
			mSections = inst.GetMetadata((.)MDKind.PCSections);
			mMMRA = inst.GetMetadata((.)MDKind.MMRA);
			mStrictFP = inst.Func.HasFnAttribute(.StrictFP);
			mOnInsert = new => Annotate;
		}

		void Annotate(Instruction inst)
		{
			if (mSections != null)
				inst.SetMetadata((.)MDKind.PCSections, mSections);
			switch (inst.mOpcode)
			{
			case .Load, .Store, .AtomicCmpXchg, .AtomicRMW, .Fence, .Call, .Invoke, .CallBr:
				if (mMMRA != null)
					inst.SetMetadata((.)MDKind.MMRA, mMMRA);
			default:
			}
		}

		public Value Simplified(Value value)
		{
			let inst = value as Instruction;
			if (inst == null)
				return value;
			let simpler = InstructionSimplify.Simplify(inst, .(Module.mDataLayout, inst));
			if (simpler == null)
				return value;
			inst.EraseFromParent();
			return simpler;
		}

		public MemoryInst CmpXchg(Value pointer, Value compare, Value newValue, uint64 align, AtomicOrdering ordering, AtomicOrdering failureOrdering, String syncScope)
		{
			let type = mContext.GetStruct(scope IRType[](newValue.mType, mContext.Int1Type));
			let inst = new MemoryInst(.AtomicCmpXchg, type, pointer, compare, newValue);
			SetAtomic(inst, ordering, syncScope);
			inst.mFailureOrdering = failureOrdering;
			inst.mAlign = align;
			return Insert(inst);
		}

		public MemoryInst AtomicRMW(RMWOperation operation, Value pointer, Value value, uint64 align, AtomicOrdering ordering, String syncScope)
		{
			let inst = new MemoryInst(.AtomicRMW, value.mType, pointer, value) { mOperation = operation, mAlign = align };
			SetAtomic(inst, ordering, syncScope);
			return Insert(inst);
		}

		/// In functions that may look at floating-point exceptions this has to be a constrained operation.
		public Value FloatOperation(Opcode opcode, StringView intrinsic, StringView constrained, bool isRounded, Value a, Value b, StringView name = default)
		{
			if (!mStrictFP)
				return intrinsic.IsEmpty ? Simplified(Binary(opcode, a, b, name)) : CallIntrinsic(intrinsic, scope IRType[](a.mType), scope Value[](a, b), name);
			let args = scope List<Value>();
			args.Add(a);
			args.Add(b);
			if (isRounded)
				args.Add(mContext.GetMetadataValue(mContext.GetMDString("round.dynamic")));
			args.Add(mContext.GetMetadataValue(mContext.GetMDString("fpexcept.strict")));
			let call = CallIntrinsic(constrained, scope IRType[](a.mType), args, name);
			let attributes = scope AttrBuilder();
			attributes.AddAll(call.mAttributes.mFn);
			attributes.Add(new IRAttribute(.StrictFP));
			call.mAttributes.mFn = attributes.Build(mContext);
			return call;
		}
	}

	static void SetAtomic(MemoryInst inst, AtomicOrdering ordering, String syncScope)
	{
		inst.mOrdering = ordering;
		if (syncScope != null)
			inst.mSyncScope = new String(syncScope);
	}

	public static AtomicOrdering GetStrongestFailureOrdering(AtomicOrdering success)
	{
		switch (success)
		{
		case .AcquireRelease, .Acquire: return .Acquire;
		case .SequentiallyConsistent: return .SequentiallyConsistent;
		default: return .Monotonic;
		}
	}

	int GetAtomicOpSize(MemoryInst inst) => (.)mLayout.StoreSize(inst.AccessType);

	static void CopyMetadataForAtomic(Instruction dest, Instruction source)
	{
		for (let kind in MDKind[?](.Dbg, .TBAA, .TBAAStruct, .AliasScope, .NoAlias, .NoAliasAddrSpace, .AccessGroup, .MMRA))
		{
			let node = source.GetMetadata((.)kind);
			if (node != null)
				dest.SetMetadata((.)kind, node);
		}
		for (let name in StringView[?]("amdgpu.no.remote.memory", "amdgpu.no.fine.grained.memory"))
		{
			let node = source.GetMetadata(source.Context.GetMDKind(name));
			if (node != null)
				dest.SetMetadata(source.Context.GetMDKind(name), node);
		}
	}

	/// Determine if a particular atomic operation has a supported size,
	/// and is of appropriate alignment, to be passed through for target
	/// lowering. (Versus turning into a __atomic libcall)
	bool AtomicSizeSupported(MemoryInst inst)
	{
		let size = GetAtomicOpSize(inst);
		return (inst.mAlign >= (uint64)size) && (size <= mTLI.mMaxAtomicSizeInBits / 8);
	}

	public static bool Run(IRFunction func, TargetLowering lowering)
	{
		let expand = scope AtomicExpand();
		expand.mTLI = lowering;
		expand.mLayout = func.mModule.mDataLayout;
		bool changed = false;
		// New blocks come behind the current one and are visited as well.
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			Instruction next;
			for (var inst = block.mLast; inst != null; inst = next)
			{
				next = inst.mPrev;
				if (let memory = inst as MemoryInst)
					changed |= expand.ProcessAtomicInstr(memory);
			}
		}
		return changed;
	}

	bool ProcessAtomicInstr(MemoryInst inst)
	{
		bool madeChange = false;
		switch (inst.mOpcode)
		{
		case .Load:
			var load = inst;
			if (!load.IsAtomic)
				return false;
			if (!AtomicSizeSupported(load))
			{
				ExpandAtomicLoadToLibcall(load);
				return true;
			}
			if (mTLI.ShouldCastAtomicLoadInIR(load) == .CastToInteger)
			{
				load = ConvertAtomicLoadToIntegerType(load);
				madeChange = true;
			}
			return TryExpandAtomicLoad(load) || madeChange;
		case .Store:
			var store = inst;
			if (!store.IsAtomic)
				return false;
			if (!AtomicSizeSupported(store))
			{
				ExpandAtomicStoreToLibcall(store);
				return true;
			}
			if (mTLI.ShouldCastAtomicStoreInIR(store) == .CastToInteger)
			{
				store = ConvertAtomicStoreToIntegerType(store);
				madeChange = true;
			}
			return TryExpandAtomicStore(store) || madeChange;
		case .AtomicRMW:
			var rmw = inst;
			if (!AtomicSizeSupported(rmw))
			{
				ExpandAtomicRMWToLibcall(rmw);
				return true;
			}
			if (mTLI.ShouldCastAtomicRMWIInIR(rmw) == .CastToInteger)
			{
				rmw = ConvertAtomicXchgToIntegerType(rmw);
				madeChange = true;
			}
			// There are two different ways of expanding RMW instructions:
			// - into a load if it is idempotent
			// - into a Cmpxchg/LL-SC loop otherwise
			// we try them in that order.
			if (IsIdempotentRMW(rmw) && SimplifyIdempotentRMW(rmw))
				return true;
			return TryExpandAtomicRMW(rmw) || madeChange;
		case .AtomicCmpXchg:
			var cmpxchg = inst;
			if (!AtomicSizeSupported(cmpxchg))
			{
				ExpandAtomicCASToLibcall(cmpxchg);
				return true;
			}
			// TODO: when we're ready to make the change at the IR level, we can
			// extend convertCmpXchgToInteger for floating point too.
			if (cmpxchg.AccessType.IsPointer)
			{
				cmpxchg = ConvertCmpXchgToIntegerType(cmpxchg);
				madeChange = true;
			}
			return TryExpandAtomicCmpXchg(cmpxchg) || madeChange;
		default: return false;
		}
	}

	/// Get the iX type with the same bitwidth as T.
	IRType GetCorrespondingIntegerType(IRType type) => type.mContext.GetInt((.)mTLI.GetMemValueType(mLayout, type).StoreSizeInBits);

	/// Convert an atomic load of a non-integral type to an integer load of the
	/// equivalent bitwidth.  See the function comment on
	/// convertAtomicStoreToIntegerType for background.
	MemoryInst ConvertAtomicLoadToIntegerType(MemoryInst load)
	{
		let builder = scope Builder(load);
		let newLoad = builder.Load(GetCorrespondingIntegerType(load.mType), load.Pointer, load.mAlign, default, load.IsVolatile);
		SetAtomic(newLoad, load.mOrdering, load.mSyncScope);
		load.ReplaceAllUsesWith(builder.Cast(.BitCast, newLoad, load.mType));
		load.EraseFromParent();
		return newLoad;
	}

	MemoryInst ConvertAtomicXchgToIntegerType(MemoryInst rmw)
	{
		let type = GetCorrespondingIntegerType(rmw.mType);
		let builder = scope Builder(rmw);
		let isPointer = rmw.mType.IsPointer;
		let value = builder.Cast(isPointer ? .PtrToInt : .BitCast, rmw.GetOperand(1), type);
		let newRMW = builder.AtomicRMW(.Xchg, rmw.Pointer, value, rmw.mAlign, rmw.mOrdering, rmw.mSyncScope);
		newRMW.mFlags |= rmw.mFlags & .Volatile;
		CopyMetadataForAtomic(newRMW, rmw);
		rmw.ReplaceAllUsesWith(builder.Cast(isPointer ? .IntToPtr : .BitCast, newRMW, rmw.mType));
		rmw.EraseFromParent();
		return newRMW;
	}

	bool TryExpandAtomicLoad(MemoryInst load)
	{
		switch (mTLI.ShouldExpandAtomicLoadInIR(load))
		{
		case .None: return false;
		case .CmpXChg:
			ExpandAtomicLoadToCmpXchg(load);
			return true;
		case .NotAtomic:
			MakeNotAtomic(load);
			return true;
		default: Runtime.FatalError("expansion of an atomic load that is not ported");
		}
	}

	static void MakeNotAtomic(MemoryInst inst)
	{
		inst.mOrdering = .NotAtomic;
		DeleteAndNullify!(inst.mSyncScope);
	}

	bool TryExpandAtomicStore(MemoryInst store)
	{
		switch (mTLI.ShouldExpandAtomicStoreInIR(store))
		{
		case .None: return false;
		case .Expand:
			ExpandAtomicStoreToXChg(store);
			return true;
		case .NotAtomic:
			MakeNotAtomic(store);
			return true;
		default: Runtime.FatalError("expansion of an atomic store that is not ported");
		}
	}

	void ExpandAtomicLoadToCmpXchg(MemoryInst load)
	{
		let builder = scope Builder(load);
		let order = (load.mOrdering == .Unordered) ? AtomicOrdering.Monotonic : load.mOrdering;
		let dummy = Constant.NullValue(load.mType);
		// Upstream loses the synchronization scope as well.
		let pair = builder.CmpXchg(load.Pointer, dummy, dummy, load.mAlign, order, GetStrongestFailureOrdering(order), null);
		load.ReplaceAllUsesWith(builder.ExtractValue(pair, scope uint32[](0), "loaded"));
		load.EraseFromParent();
	}

	/// Convert an atomic store of a non-integral type to an integer store of the
	/// equivalent bitwidth.  We used to not support floating point or vector
	/// atomics in the IR at all.  The backends learned to deal with the bitcast
	/// idiom because that was the only way of expressing the notion of a atomic
	/// float or vector store.  The long term plan is to teach each backend to
	/// instruction select from the original atomic store, but as a migration
	/// mechanism, we convert back to the old format which the backends understand.
	/// Each backend will need individual work to recognize the new format.
	MemoryInst ConvertAtomicStoreToIntegerType(MemoryInst store)
	{
		let builder = scope Builder(store);
		let value = builder.Cast(.BitCast, store.GetOperand(0), GetCorrespondingIntegerType(store.AccessType));
		let newStore = builder.Store(value, store.Pointer, store.mAlign, store.IsVolatile);
		SetAtomic(newStore, store.mOrdering, store.mSyncScope);
		store.EraseFromParent();
		return newStore;
	}

	void ExpandAtomicStoreToXChg(MemoryInst store)
	{
		// This function is only called on atomic stores that are too large to be
		// atomic if implemented as a native store. So we replace them by an
		// atomic swap, that can be implemented for example as a ldrex/strex on ARM
		// or lock cmpxchg8/16b on X86, as these are atomic for larger sizes.
		// It is the responsibility of the target to only signal expansion via
		// shouldExpandAtomicRMW in cases where this is required and possible.
		let builder = scope Builder(store);
		let ordering = (store.mOrdering == .Unordered) ? AtomicOrdering.Monotonic : store.mOrdering;
		let rmw = builder.AtomicRMW(.Xchg, store.Pointer, store.GetOperand(0), store.mAlign, ordering, null);
		store.EraseFromParent();
		// Now we have an appropriate swap instruction, lower it as usual.
		TryExpandAtomicRMW(rmw);
	}

	void CreateCmpXchg(Builder builder, Value pointer, Value loaded, Value newValue, uint64 align, AtomicOrdering ordering, String syncScope, bool asLibcall,
		Instruction metadataSource, out Value success, out Value newLoaded)
	{
		var loaded, newValue;
		let originalType = newValue.mType;
		// This code can go away when cmpxchg supports FP and vector types.
		let needBitcast = !asLibcall && (originalType.IsFloatingPoint || originalType.IsVector);
		if (needBitcast)
		{
			let intType = builder.mContext.GetInt((.)originalType.PrimitiveSizeInBits);
			newValue = builder.Cast(.BitCast, newValue, intType);
			loaded = builder.Cast(.BitCast, loaded, intType);
		}
		let pair = builder.CmpXchg(pointer, loaded, newValue, align, ordering, GetStrongestFailureOrdering(ordering), syncScope);
		CopyMetadataForAtomic(pair, metadataSource);
		success = builder.ExtractValue(pair, scope uint32[](1), "success");
		newLoaded = builder.ExtractValue(pair, scope uint32[](0), "newloaded");
		if (needBitcast)
			newLoaded = builder.Cast(.BitCast, newLoaded, originalType);
		if (asLibcall)
			ExpandAtomicCASToLibcall(pair);
	}

	bool TryExpandAtomicRMW(MemoryInst rmw)
	{
		switch (mTLI.ShouldExpandAtomicRMWInIR(rmw))
		{
		case .None: return false;
		case .CmpXChg:
			CheckNotPartOfWord(rmw);
			ExpandAtomicRMWToCmpXchg(rmw, false);
			return true;
		case .BitTestIntrinsic:
			mTLI.EmitBitTestAtomicRMWIntrinsic(rmw);
			return true;
		case .CmpArithIntrinsic:
			mTLI.EmitCmpArithAtomicRMWIntrinsic(rmw);
			return true;
		case .NotAtomic:
			LowerAtomicRMWInst(rmw);
			return true;
		default: Runtime.FatalError("expansion of an atomicrmw that is not ported");
		}
	}

	void CheckNotPartOfWord(MemoryInst inst)
	{
		if (GetAtomicOpSize(inst) < mTLI.mMinCmpXchgSizeInBits / 8)
			Runtime.FatalError("atomic operation on a part of the smallest unit of cmpxchg is not ported");
	}

	static Value BuildAtomicRMWValue(RMWOperation operation, Builder builder, Value loaded, Value value)
	{
		Value Binary(Opcode opcode, Value a, Value b, StringView name = default) => builder.Simplified(builder.Binary(opcode, a, b, name));
		Value Compare(CmpPredicate predicate, Value a, Value b) => builder.Simplified(builder.Compare(predicate, a, b));
		Value Select(Value condition, Value a, Value b) => builder.Simplified(builder.Select(condition, a, b, "new"));
		Constant Number(uint64 number) => builder.mContext.GetInt(loaded.mType, number);

		switch (operation)
		{
		case .Xchg: return value;
		case .Add: return Binary(.Add, loaded, value, "new");
		case .Sub: return Binary(.Sub, loaded, value, "new");
		case .And: return Binary(.And, loaded, value, "new");
		case .Nand: return Binary(.Xor, Binary(.And, loaded, value), Constant.AllOnesValue(loaded.mType), "new");
		case .Or: return Binary(.Or, loaded, value, "new");
		case .Xor: return Binary(.Xor, loaded, value, "new");
		case .Max: return Select(Compare(.ISGT, loaded, value), loaded, value);
		case .Min: return Select(Compare(.ISLE, loaded, value), loaded, value);
		case .UMax: return Select(Compare(.IUGT, loaded, value), loaded, value);
		case .UMin: return Select(Compare(.IULE, loaded, value), loaded, value);
		case .FAdd: return builder.FloatOperation(.FAdd, "", "llvm.experimental.constrained.fadd", true, loaded, value, "new");
		case .FSub: return builder.FloatOperation(.FSub, "", "llvm.experimental.constrained.fsub", true, loaded, value, "new");
		case .FMax: return builder.FloatOperation(.FAdd, "llvm.maxnum", "llvm.experimental.constrained.maxnum", false, loaded, value);
		case .FMin: return builder.FloatOperation(.FAdd, "llvm.minnum", "llvm.experimental.constrained.minnum", false, loaded, value);
		case .FMaximum: return builder.CallIntrinsic("llvm.maximum", scope IRType[](loaded.mType), scope Value[](loaded, value));
		case .FMinimum: return builder.CallIntrinsic("llvm.minimum", scope IRType[](loaded.mType), scope Value[](loaded, value));
		case .UIncWrap:
			let inc = Binary(.Add, loaded, Number(1));
			return Select(Compare(.IUGE, loaded, value), Number(0), inc);
		case .UDecWrap:
			let dec = Binary(.Sub, loaded, Number(1));
			let isZero = Compare(.IEQ, loaded, Number(0));
			let isAbove = Compare(.IUGT, loaded, value);
			return Select(Binary(.Or, isZero, isAbove), value, dec);
		case .USubCond:
			let isEnough = Compare(.IUGE, loaded, value);
			return Select(isEnough, Binary(.Sub, loaded, value), loaded);
		case .USubSat: return builder.CallIntrinsic("llvm.usub.sat", scope IRType[](loaded.mType), scope Value[](loaded, value), "new");
		}
	}

	void LowerAtomicRMWInst(MemoryInst rmw)
	{
		let builder = scope Builder(rmw);
		let value = rmw.GetOperand(1);
		let align = mLayout.ABIAlign(value.mType);
		let original = builder.Load(value.mType, rmw.Pointer, align);
		builder.Store(BuildAtomicRMWValue(rmw.mOperation, builder, original, value), rmw.Pointer, align);
		rmw.ReplaceAllUsesWith(original);
		rmw.EraseFromParent();
	}

	MemoryInst ConvertCmpXchgToIntegerType(MemoryInst inst)
	{
		let type = GetCorrespondingIntegerType(inst.AccessType);
		let builder = scope Builder(inst);
		let compare = builder.Cast(.PtrToInt, inst.GetOperand(1), type);
		let newValue = builder.Cast(.PtrToInt, inst.GetOperand(2), type);
		let result = builder.CmpXchg(inst.Pointer, compare, newValue, inst.mAlign, inst.mOrdering, inst.mFailureOrdering, inst.mSyncScope);
		result.mFlags |= inst.mFlags & .Volatile;
		result.mWeak = inst.mWeak;
		let oldInt = builder.ExtractValue(result, scope uint32[](0));
		let success = builder.ExtractValue(result, scope uint32[](1));
		let old = builder.Cast(.IntToPtr, oldInt, inst.AccessType);
		Value pair = builder.mContext.GetPoison(inst.mType);
		pair = builder.InsertValue(pair, old, scope uint32[](0));
		pair = builder.InsertValue(pair, success, scope uint32[](1));
		inst.ReplaceAllUsesWith(pair);
		inst.EraseFromParent();
		return result;
	}

	static bool IsIdempotentRMW(MemoryInst rmw)
	{
		// TODO: Add floating point support.
		let c = rmw.GetOperand(1) as ConstantInt;
		if (c == null)
			return false;
		switch (rmw.mOperation)
		{
		case .Add, .Sub, .Or, .Xor: return c.mValue.IsZero;
		case .And: return c.mValue.IsAllOnes;
		case .Min: return c.mValue.IsSignedMax;
		case .Max: return c.mValue.IsSignedMin;
		case .UMin: return c.mValue.IsAllOnes;
		case .UMax: return c.mValue.IsZero;
		default: return false;
		}
	}

	bool SimplifyIdempotentRMW(MemoryInst rmw)
	{
		let load = mTLI.LowerIdempotentRMWIntoFencedLoad(rmw);
		if (load == null)
			return false;
		TryExpandAtomicLoad(load);
		return true;
	}

	Value InsertRMWCmpXchgLoop(Builder builder, MemoryInst rmw, bool asLibcall)
	{
		// Given: atomicrmw some_op iN* %addr, iN %incr ordering
		//
		// The standard expansion we produce is:
		//     [...]
		//     %init_loaded = load atomic iN* %addr
		//     br label %loop
		// loop:
		//     %loaded = phi iN [ %init_loaded, %entry ], [ %new_loaded, %loop ]
		//     %new = some_op iN %loaded, %incr
		//     %pair = cmpxchg iN* %addr, iN %loaded, iN %new
		//     %new_loaded = extractvalue { iN, i1 } %pair, 0
		//     %success = extractvalue { iN, i1 } %pair, 1
		//     br i1 %success, label %atomicrmw.end, label %loop
		// atomicrmw.end:
		//     [...]
		let block = rmw.mParent, func = rmw.Func;
		let location = rmw.DebugLoc;
		let exit = BasicBlockUtils.SplitBasicBlock(rmw, "atomicrmw.end");
		let loop = new BasicBlock(builder.mContext);
		func.Insert(loop, exit);
		loop.SetName("atomicrmw.start");
		// The split added a branch to the wrong place.
		block.mLast.EraseFromParent();
		builder.SetInsertPoint(block);
		builder.mLocation = location;
		let initLoaded = builder.Load(rmw.mType, rmw.Pointer, rmw.mAlign);
		builder.Br(loop);

		// Start the main loop block now that we've taken care of the preliminaries.
		builder.SetInsertPoint(loop);
		let loaded = builder.Phi(rmw.mType, "loaded");
		loaded.AddIncoming(initLoaded, block);
		let newValue = BuildAtomicRMWValue(rmw.mOperation, builder, loaded, rmw.GetOperand(1));
		CreateCmpXchg(builder, rmw.Pointer, loaded, newValue, rmw.mAlign, (rmw.mOrdering == .Unordered) ? .Monotonic : rmw.mOrdering, rmw.mSyncScope, asLibcall, rmw,
			let success, let newLoaded);
		loaded.AddIncoming(newLoaded, loop);
		let branch = builder.CondBr(success, exit, loop);
		// Atomic RMW expands to a cmpxchg loop, Since precise branch weights
		// cannot be easily determined here, we mark the branch as "unknown" (50/50)
		// to prevent misleading optimizations.
		ProfData.SetUnknownIfProfiled(branch, "atomic-expand");
		return newLoaded;
	}

	bool TryExpandAtomicCmpXchg(MemoryInst cmpxchg)
	{
		switch (mTLI.ShouldExpandAtomicCmpXchgInIR(cmpxchg))
		{
		case .None:
			CheckNotPartOfWord(cmpxchg);
			return false;
		default: Runtime.FatalError("expansion of a cmpxchg that is not ported");
		}
	}

	void ExpandAtomicRMWToCmpXchg(MemoryInst rmw, bool asLibcall)
	{
		let builder = scope Builder(rmw);
		rmw.ReplaceAllUsesWith(InsertRMWCmpXchgLoop(builder, rmw, asLibcall));
		rmw.EraseFromParent();
	}

	// Library calls.

	/// In order to use one of the sized library calls such as
	/// __atomic_fetch_add_4, the alignment must be sufficient, the size
	/// must be one of the potentially-specialized sizes, and the value
	/// type must actually exist in C on the target (otherwise, the
	/// function wouldn't actually be defined.)
	bool CanUseSizedAtomicCall(int size, uint64 align)
	{
		int largestLegal = 0;
		for (let bits in mLayout.mLegalIntWidths)
			largestLegal = Math.Max(largestLegal, bits);
		let largestSize = (largestLegal >= 64) ? 16 : 8;
		return (align >= (uint64)size) && ((size == 1) || (size == 2) || (size == 4) || (size == 8) || (size == 16)) && (size <= largestSize);
	}

	void ExpandAtomicLoadToLibcall(MemoryInst load)
	{
		if (!ExpandAtomicOpToLibcall(load, null, null, "ATOMIC_LOAD", .ATOMIC_LOAD))
			CodeGenError.Fatal("unsupported atomic load");
	}

	void ExpandAtomicStoreToLibcall(MemoryInst store)
	{
		if (!ExpandAtomicOpToLibcall(store, store.GetOperand(0), null, "ATOMIC_STORE", .ATOMIC_STORE))
			CodeGenError.Fatal("unsupported atomic store");
	}

	void ExpandAtomicCASToLibcall(MemoryInst cmpxchg)
	{
		if (!ExpandAtomicOpToLibcall(cmpxchg, cmpxchg.GetOperand(2), cmpxchg.GetOperand(1), "ATOMIC_COMPARE_EXCHANGE", .ATOMIC_COMPARE_EXCHANGE))
			CodeGenError.Fatal("unsupported cmpxchg");
	}

	void ExpandAtomicRMWToLibcall(MemoryInst rmw)
	{
		StringView sized;
		RTLIB generic = .UNKNOWN_LIBCALL;
		switch (rmw.mOperation)
		{
		case .Xchg:
			sized = "ATOMIC_EXCHANGE";
			generic = .ATOMIC_EXCHANGE;
		case .Add: sized = "ATOMIC_FETCH_ADD";
		case .Sub: sized = "ATOMIC_FETCH_SUB";
		case .And: sized = "ATOMIC_FETCH_AND";
		case .Or: sized = "ATOMIC_FETCH_OR";
		case .Xor: sized = "ATOMIC_FETCH_XOR";
		case .Nand: sized = "ATOMIC_FETCH_NAND";
		// No atomic libcalls are available for these.
		default: sized = "";
		}
		// The expansion failed: either there were no libcalls at all for
		// the operation (min/max), or there were only size-specialized
		// libcalls (add/sub/etc) and we needed a generic. So, expand to a
		// CAS libcall, via a CAS loop, instead.
		if (sized.IsEmpty || !ExpandAtomicOpToLibcall(rmw, rmw.GetOperand(1), null, sized, generic))
			ExpandAtomicRMWToCmpXchg(rmw, true);
	}

	/// As the memory orders of C number them.
	static uint64 ToCABI(AtomicOrdering ordering)
	{
		switch (ordering)
		{
		case .Acquire: return 2;
		case .Release: return 3;
		case .AcquireRelease: return 4;
		case .SequentiallyConsistent: return 5;
		default: return 0;
		}
	}

	/// A helper routine for the above expandAtomic*ToLibcall functions. sized is the name of the functions for one size
	/// without that size. False if there is no function.
	bool ExpandAtomicOpToLibcall(MemoryInst inst, Value value, Value expected, StringView sized, RTLIB generic)
	{
		let context = inst.Context;
		let module = inst.Module;
		let size = GetAtomicOpSize(inst);
		let useSized = CanUseSizedAtomicCall(size, inst.mAlign);
		let call = useSized ? RTLIB.Sized(sized, (.)size) : generic;
		// Can't use sized function, and there's no generic for this operation, or
		// this target does not implement the requested atomic libcall so give up.
		if (!mTLI.HasLibcall(call))
			return false;

		let builder = scope FoldingBuilder(inst);
		let allocaBuilder = scope FoldingBuilder(inst.Func.mFirst.mFirst);
		IRType sizedType = context.GetInt((.)size * 8);
		let triple = Triple(module.mTargetTriple);
		if (triple.IsWindows && triple.IsX86_64 && (size == 16))
		{
			// x86_64 Windows passes i128 as an XMM vector; on return, it is in
			// XMM0, and as a parameter, it is passed indirectly. The generic lowering
			// rules handles this correctly if we pass it as a v2i64 rather than
			// i128. This is what Clang does in the frontend for such types as well
			// (see WinX86_64ABIInfo::classify in Clang).
			sizedType = context.GetVector(context.GetInt(64), 2);
		}
		let allocaAlign = mLayout.PreferredAlign(sizedType);
		let pointerType = context.GetPointer(0);
		let hasResult = !inst.mType.IsVoid;

		// Build up the function call. There's two kinds. First, the sized
		// variants.  These calls are going to be one of the following (with
		// N=1,2,4,8,16):
		//  iN    __atomic_load_N(iN *ptr, int ordering)
		//  void  __atomic_store_N(iN *ptr, iN val, int ordering)
		//  iN    __atomic_{exchange|fetch_*}_N(iN *ptr, iN val, int ordering)
		//  bool  __atomic_compare_exchange_N(iN *ptr, iN *expected, iN desired,
		//                                    int success_order, int failure_order)
		//
		// Note that these functions can be used for non-integer atomic
		// operations, the values just need to be bitcast to integers on the
		// way in and out.
		//
		// And, then, the generic variants. They look like the following:
		//  void  __atomic_load(size_t size, void *ptr, void *ret, int ordering)
		//  void  __atomic_store(size_t size, void *ptr, void *val, int ordering)
		//  void  __atomic_exchange(size_t size, void *ptr, void *val, void *ret,
		//                          int ordering)
		//  bool  __atomic_compare_exchange(size_t size, void *ptr, void *expected,
		//                                  void *desired, int success_order,
		//                                  int failure_order)
		let args = scope List<Value>();

		AllocaInst NewSlot(IRType type)
		{
			let slot = allocaBuilder.Insert(new AllocaInst(context.GetPointer((.)mLayout.mAllocaAddressSpace), type, allocaBuilder.GetInt32(1), allocaAlign));
			builder.CallIntrinsic("llvm.lifetime.start", scope IRType[](slot.mType), scope Value[](slot));
			return slot;
		}

		void EndSlot(AllocaInst slot)
		{
			builder.CallIntrinsic("llvm.lifetime.end", scope IRType[](slot.mType), scope Value[](slot));
		}

		Value BitOrPointerCast(Value source, IRType type)
		{
			if (source.mType == type)
				return source;
			if (source.mType.IsPointer && type.IsInteger)
				return builder.Cast(.PtrToInt, source, type);
			if (source.mType.IsInteger && type.IsPointer)
				return builder.Cast(.IntToPtr, source, type);
			return builder.Cast(.BitCast, source, type);
		}

		// 'size' argument.
		if (!useSized)
			args.Add(context.GetInt(mLayout.GetIntPtrType(pointerType), (.)size));
		// 'ptr' argument.
		// note: This assumes all address spaces share a common libfunc
		// implementation and that addresses are convertable.  For systems without
		// that property, we'd need to extend this mechanism to support AS-specific
		// families of atomic intrinsics.
		args.Add(builder.Cast(.AddrSpaceCast, inst.Pointer, pointerType));

		// 'expected' argument, if present.
		AllocaInst expectedSlot = null, valueSlot = null, resultSlot = null;
		if (expected != null)
		{
			expectedSlot = NewSlot(expected.mType);
			builder.Store(expected, expectedSlot, allocaAlign);
			args.Add(expectedSlot);
		}
		// 'val' argument ('desired' for cas), if present.
		if (value != null)
		{
			if (useSized)
				args.Add(BitOrPointerCast(value, sizedType));
			else
			{
				valueSlot = NewSlot(value.mType);
				builder.Store(value, valueSlot, allocaAlign);
				args.Add(valueSlot);
			}
		}
		// 'ret' argument.
		if ((expected == null) && hasResult && !useSized)
		{
			resultSlot = NewSlot(inst.mType);
			args.Add(resultSlot);
		}
		// 'ordering' ('success_order' for cas) argument.
		args.Add(builder.GetInt32(ToCABI(inst.mOrdering)));
		// 'failure_order' argument, if present.
		if (expected != null)
			args.Add(builder.GetInt32(ToCABI(inst.mFailureOrdering)));

		// Now, the return type.
		let attributes = scope AttributeList();
		IRType resultType = context.VoidType;
		if (expected != null)
		{
			resultType = context.Int1Type;
			attributes.mRet = scope AttrBuilder()..Add(new IRAttribute(.ZExt)).Build(context);
		}
		else if (hasResult && useSized)
			resultType = sizedType;

		// Done with setting up arguments and return types, create the call:
		let argTypes = scope List<IRType>();
		for (let arg in args)
			argTypes.Add(arg.mType);
		let functionType = context.GetFunction(resultType, argTypes, false);
		let name = mTLI.GetLibcallName(call);
		var callee = module.GetNamed(name);
		if (callee == null)
		{
			let func = module.AddFunction(name, functionType);
			func.mAttributes.CopyFrom(attributes);
			callee = func;
		}
		let result = builder.Insert(new CallBase(.Call, functionType, callee, args));
		result.mAttributes.CopyFrom(attributes);

		// And then, extract the results...
		if (valueSlot != null)
			EndSlot(valueSlot);
		if (expected != null)
		{
			// The final result from the CAS is {load of 'expected' alloca, bool result
			// from call}
			let old = builder.Load(expected.mType, expectedSlot, allocaAlign);
			EndSlot(expectedSlot);
			Value pair = context.GetPoison(inst.mType);
			pair = builder.InsertValue(pair, old, scope uint32[](0));
			pair = builder.InsertValue(pair, result, scope uint32[](1));
			inst.ReplaceAllUsesWith(pair);
		}
		else if (hasResult)
		{
			Value final;
			if (useSized)
				final = BitOrPointerCast(result, inst.mType);
			else
			{
				final = builder.Load(inst.mType, resultSlot, allocaAlign);
				EndSlot(resultSlot);
			}
			inst.ReplaceAllUsesWith(final);
		}
		inst.EraseFromParent();
		return true;
	}
}
