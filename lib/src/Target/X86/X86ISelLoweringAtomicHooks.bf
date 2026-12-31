// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (how AtomicExpand rewrites atomic operations)
using System;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	enum BitTestKind
	{
		case UndefBit, ConstantBit, NotConstantBit, ShiftBit, NotShiftBit;
	}

	static Instruction UserBack(Value value) => value.mUseList.mUser as Instruction;

	/// Makes the builder copy !pcsections.
	static FoldingBuilder SectionsBuilder(Instruction source, FoldingBuilder builder)
	{
		let sections = source.GetMetadata((.)MDKind.PCSections);
		if (sections != null)
			builder.mOnInsert = new (inst) => inst.SetMetadata((.)MDKind.PCSections, sections);
		return builder;
	}

	/// Returns true if the operand type is exactly twice the native width, and
	/// the corresponding cmpxchg8b or cmpxchg16b instruction is available.
	/// Used to know whether to use cmpxchg8/16b when expanding atomic operations
	/// (otherwise we leave them alone to become __sync_fetch_and_... calls).
	bool NeedsCmpXchgNb(IRType memType)
	{
		int opWidth = memType.PrimitiveSizeInBits;
		if (opWidth == 64)
			return mSubtarget.CanUseCMPXCHG8B && !mSubtarget.Is64Bit;
		if (opWidth == 128)
			return mSubtarget.CanUseCMPXCHG16B;
		return false;
	}

	public override AtomicExpansionKind ShouldExpandAtomicStoreInIR(MemoryInst si)
	{
		let memType = si.AccessType;
		if (!si.Func.HasFnAttribute(.NoImplicitFloat) && !mSubtarget.UseSoftFloat)
		{
			if ((memType.PrimitiveSizeInBits == 64) && !mSubtarget.Is64Bit && (mSubtarget.HasSSE1 || mSubtarget.HasX87))
				return .None;
			if ((memType.PrimitiveSizeInBits == 128) && mSubtarget.Is64Bit && mSubtarget.HasAVX)
				return .None;
		}
		return NeedsCmpXchgNb(memType) ? AtomicExpansionKind.Expand : AtomicExpansionKind.None;
	}

	/// Note: this turns large loads into lock cmpxchg8b/16b.
	public override AtomicExpansionKind ShouldExpandAtomicLoadInIR(MemoryInst li)
	{
		let memType = li.mType;
		if (!li.Func.HasFnAttribute(.NoImplicitFloat) && !mSubtarget.UseSoftFloat)
		{
			// If this a 64 bit atomic load on a 32-bit target and SSE2 is enabled, we
			// can use movq to do the load. If we have X87 we can load into an 80-bit
			// X87 register and store it to a stack temporary.
			if ((memType.PrimitiveSizeInBits == 64) && !mSubtarget.Is64Bit && (mSubtarget.HasSSE1 || mSubtarget.HasX87))
				return .None;
			// If this is a 128-bit load with AVX, 128-bit SSE loads/stores are atomic.
			if ((memType.PrimitiveSizeInBits == 128) && mSubtarget.Is64Bit && mSubtarget.HasAVX)
				return .None;
		}
		return NeedsCmpXchgNb(memType) ? AtomicExpansionKind.CmpXChg : AtomicExpansionKind.None;
	}

	static (Value, BitTestKind) FindSingleBitChange(Value v)
	{
		var v;
		BitTestKind btk = .UndefBit;
		if (let c = v as ConstantInt)
		{
			// Check if V is a power of 2 or NOT power of 2.
			if (c.mValue.IsPowerOf2)
				btk = BitTestKind.ConstantBit;
			else if ((~c.mValue).IsPowerOf2)
				btk = BitTestKind.NotConstantBit;
			return (v, btk);
		}
		// Check if V is some power of 2 pattern known to be non-zero
		if (var i = v as Instruction)
		{
			var not = false;
			// Check if we have a NOT
			Value peekI = null;
			if (Match(i, m_Not(m_Value(ref peekI))) || Match(i, m_Sub(m_AllOnes(), m_Value(ref peekI))))
			{
				not = true;
				i = peekI as Instruction;
				// If I is constant, it will fold and we can evaluate later. If its an
				// argument or something of that nature, we can't analyze.
				if (i == null)
					return (null, BitTestKind.UndefBit);
			}
			// We can only use 1 << X without more sophisticated analysis. C << X where
			// C is a power of 2 but not 1 can result in zero which cannot be translated
			// to bittest. Likewise any C >> X (either arith or logical) can be zero.
			if (i.mOpcode == .Shl)
			{
				// Todo(1): The cmpxchg case is pretty costly so matching `BLSI(X)`, `X &
				// -X` and some other provable power of 2 patterns that we can use CTZ on
				// may be profitable.
				// Todo(2): It may be possible in some cases to prove that Shl(C, X) is
				// non-zero even where C != 1. Likewise LShr(C, X) and AShr(C, X) may also
				// be provably a non-zero power of 2.
				// Todo(3): ROTL and ROTR patterns on a power of 2 C should also be
				// transformable to bittest.
				let shiftVal = i.GetOperand(0) as ConstantInt;
				if (shiftVal == null)
					return (null, BitTestKind.UndefBit);
				if (shiftVal.mValue.IsOne)
					btk = not ? BitTestKind.NotShiftBit : BitTestKind.ShiftBit;
				if (btk == BitTestKind.UndefBit)
					return (null, BitTestKind.UndefBit);
				var bitV = i.GetOperand(1);
				// Read past a shiftmask instruction to find count
				Value andOp = null;
				uint64 shiftMask = (uint64)(i.mType.PrimitiveSizeInBits - 1);
				if (Match(bitV, m_c_And(m_Value(ref andOp), m_SpecificInt(shiftMask))))
					bitV = andOp;
				return (bitV, btk);
			}
		}
		return (null, BitTestKind.UndefBit);
	}

	AtomicExpansionKind ShouldExpandLogicAtomicRMWInIR(MemoryInst ai)
	{
		// If the atomicrmw's result isn't actually used, we can just add a "lock"
		// prefix to a normal instruction for these operations.
		if (!ai.HasUses)
			return .None;
		if (ai.mOperation == RMWOperation.Xor)
		{
			// A ^ SignBit -> A + SignBit. This allows us to use `xadd` which is
			// preferable to both `cmpxchg` and `btc`.
			if (Match(ai.GetOperand(1), m_SignMask()))
				return .None;
		}
		// If the atomicrmw's result is used by a single bit AND, we may use
		// bts/btr/btc instruction for these operations.
		// Note: InstCombinePass can cause a de-optimization here. It replaces the
		// SETCC(And(AtomicRMW(P, power_of_2), power_of_2)) with LShr and Xor
		// (depending on CC). This pattern can only use bts/btr/btc but we don't
		// detect it.
		let i = UserBack(ai);
		let bitChange = FindSingleBitChange(ai.GetOperand(1));
		if ((bitChange.1 == BitTestKind.UndefBit) || !ai.HasOneUse || (i.mOpcode != .And) || (ai.mType.PrimitiveSizeInBits == 8) ||
			(ai.mParent != i.mParent))
			return .CmpXChg;
		int otherIdx = (i.GetOperand(0) == ai) ? 1 : 0;
		// This is a redundant AND, it should get cleaned up elsewhere.
		if (ai == i.GetOperand(otherIdx))
			return .CmpXChg;
		// The following instruction must be a AND single bit.
		if ((bitChange.1 == BitTestKind.ConstantBit) || (bitChange.1 == BitTestKind.NotConstantBit))
		{
			let c1 = (ConstantInt)ai.GetOperand(1);
			let c2 = i.GetOperand(otherIdx) as ConstantInt;
			if ((c2 == null) || !c2.mValue.IsPowerOf2)
				return .CmpXChg;
			if (ai.mOperation == RMWOperation.And)
				return (~c1.mValue == c2.mValue) ? AtomicExpansionKind.BitTestIntrinsic : AtomicExpansionKind.CmpXChg;
			return (c1.mValue == c2.mValue) ? AtomicExpansionKind.BitTestIntrinsic : AtomicExpansionKind.CmpXChg;
		}
		let bitTested = FindSingleBitChange(i.GetOperand(otherIdx));
		if ((bitTested.1 != BitTestKind.ShiftBit) && (bitTested.1 != BitTestKind.NotShiftBit))
			return .CmpXChg;
		// If shift amounts are not the same we can't use BitTestIntrinsic.
		if (bitChange.0 != bitTested.0)
			return .CmpXChg;
		// If atomic AND need to be masking all be one bit and testing the one bit
		// unset in the mask.
		if (ai.mOperation == RMWOperation.And)
		{
			return ((bitChange.1 == BitTestKind.NotShiftBit) && (bitTested.1 == BitTestKind.ShiftBit)) ?
				.BitTestIntrinsic : AtomicExpansionKind.CmpXChg;
		}
		// If atomic XOR/OR need to be setting and testing the same bit.
		return ((bitChange.1 == BitTestKind.ShiftBit) && (bitTested.1 == BitTestKind.ShiftBit)) ?
			.BitTestIntrinsic : AtomicExpansionKind.CmpXChg;
	}

	public override void EmitBitTestAtomicRMWIntrinsic(MemoryInst ai)
	{
		let builder = SectionsBuilder(ai, scope .(ai));
		StringView iidC, iidI;
		switch (ai.mOperation)
		{
		case .Or:
			iidC = "llvm.x86.atomic.bts";
			iidI = "llvm.x86.atomic.bts.rm";
		case .Xor:
			iidC = "llvm.x86.atomic.btc";
			iidI = "llvm.x86.atomic.btc.rm";
		case .And:
			iidC = "llvm.x86.atomic.btr";
			iidI = "llvm.x86.atomic.btr.rm";
		default: Runtime.FatalError("Unknown atomic operation");
		}
		let i = UserBack(ai);
		let addr = builder.PointerCast(ai.Pointer, ai.Context.GetPointer(0));
		Value result;
		let bitTested = FindSingleBitChange(ai.GetOperand(1));
		if ((bitTested.1 == .ConstantBit) || (bitTested.1 == .NotConstantBit))
		{
			let c = (ConstantInt)i.GetOperand((i.GetOperand(0) == ai) ? 1 : 0);
			let imm = c.mValue.CountTrailingZeros();
			result = builder.CallIntrinsic(iidC, scope IRType[](ai.mType), scope Value[](addr, ai.Context.GetInt(ai.Context.Int8Type, (.)imm)));
		}
		else
		{
			let si = bitTested.0;
			// BT{S|R|C} on memory operand don't modulo bit position so we need to
			// mask it.
			let shiftBits = (int)si.mType.PrimitiveSizeInBits;
			let bitPos = builder.Binary(.And, si, (uint64)shiftBits - 1);
			// Todo(1): In many cases it may be provable that SI is less than
			// ShiftBits in which case this mask is unnecessary
			// Todo(2): In the fairly idiomatic case of P[X / sizeof_bits(X)] OP 1
			// << (X % sizeof_bits(X)) we can drop the shift mask and AGEN in
			// favor of just a raw BT{S|R|C}.
			result = builder.CallIntrinsic(iidI, scope IRType[](ai.mType), scope Value[](addr, bitPos));
			result = builder.Cast((ai.mType.PrimitiveSizeInBits < 8) ? .Trunc : .ZExt, result, ai.mType);
			// If the result is only used for zero/non-zero status then we don't need to
			// shift value back. Otherwise do so.
			for (var use = i.mUseList; use != null; use = use.mNext)
			{
				if (let compare = use.mUser as CmpInst)
				{
					if ((compare.mPredicate == .IEQ) || (compare.mPredicate == .INE))
					{
						let constant = (compare.GetOperand(0) as ConstantInt) ?? (compare.GetOperand(1) as ConstantInt);
						if ((constant != null) && constant.mValue.IsZero)
							continue;
					}
				}
				result = builder.Binary(.Shl, result, bitPos);
				break;
			}
		}
		i.ReplaceAllUsesWith(result);
		i.EraseFromParent();
		ai.EraseFromParent();
	}

	static bool ShouldExpandCmpArithRMWInIR(MemoryInst ai)
	{
		if (!ai.HasOneUse)
			return false;
		let op = ai.GetOperand(1);
		SameSignPredicate pred = .();
		let i = UserBack(ai);
		let opc = ai.mOperation;
		if (opc == RMWOperation.Add)
		{
			if (Match(i, m_c_ICmp(ref pred, m_Sub(m_ZeroInt(), m_Specific(op)), m_Value())))
				return (pred.mPredicate == .IEQ) || (pred.mPredicate == .INE);
			if (Match(i, m_OneUse(m_c_Add(m_Specific(op), m_Value()))))
			{
				if (Match(UserBack(i), m_SpecificICmp(.(.ISLT), m_Value(), m_ZeroInt())))
					return true;
				if (Match(UserBack(i), m_SpecificICmp(.(.ISGT), m_Value(), m_AllOnes())))
					return true;
			}
			return false;
		}
		if (opc == RMWOperation.Sub)
		{
			if (Match(i, m_c_ICmp(ref pred, m_Specific(op), m_Value())))
				return (pred.mPredicate == .IEQ) || (pred.mPredicate == .INE);
			if (Match(i, m_OneUse(m_Sub(m_Value(), m_Specific(op)))))
			{
				if (Match(UserBack(i), m_SpecificICmp(.(.ISLT), m_Value(), m_ZeroInt())))
					return true;
				if (Match(UserBack(i), m_SpecificICmp(.(.ISGT), m_Value(), m_AllOnes())))
					return true;
			}
			return false;
		}
		if (((opc == RMWOperation.Or) && Match(i, m_OneUse(m_c_Or(m_Specific(op), m_Value())))) || ((opc == RMWOperation.And) &&
			Match(i, m_OneUse(m_c_And(m_Specific(op), m_Value())))))
		{
			if (Match(UserBack(i), m_ICmp(ref pred, m_Value(), m_ZeroInt())))
				return (pred.mPredicate == .IEQ) || (pred.mPredicate == .INE) || (pred.mPredicate == .ISLT);
			if (Match(UserBack(i), m_SpecificICmp(.(.ISGT), m_Value(), m_AllOnes())))
				return true;
			return false;
		}
		if (opc == RMWOperation.Xor)
		{
			if (Match(i, m_c_ICmp(ref pred, m_Specific(op), m_Value())))
				return (pred.mPredicate == .IEQ) || (pred.mPredicate == .INE);
			if (Match(i, m_OneUse(m_c_Xor(m_Specific(op), m_Value()))))
			{
				if (Match(UserBack(i), m_SpecificICmp(.(.ISLT), m_Value(), m_ZeroInt())))
					return true;
				if (Match(UserBack(i), m_SpecificICmp(.(.ISGT), m_Value(), m_AllOnes())))
					return true;
			}
			return false;
		}
		return false;
	}

	public override void EmitCmpArithAtomicRMWIntrinsic(MemoryInst ai)
	{
		let builder = SectionsBuilder(ai, scope .(ai));
		Instruction tempI = null;
		var ici = UserBack(ai) as CmpInst;
		if (ici == null)
		{
			tempI = UserBack(ai);
			ici = (CmpInst)UserBack(tempI);
		}
		int cc;
		switch (ici.mPredicate)
		{
		case .IEQ: cc = X86.COND_E;
		case .INE: cc = X86.COND_NE;
		case .ISLT: cc = X86.COND_S;
		case .ISGT: cc = X86.COND_NS;
		default: Runtime.FatalError("Not supported Pred");
		}
		StringView iid;
		switch (ai.mOperation)
		{
		case .Add: iid = "llvm.x86.atomic.add.cc";
		case .Sub: iid = "llvm.x86.atomic.sub.cc";
		case .Or: iid = "llvm.x86.atomic.or.cc";
		case .And: iid = "llvm.x86.atomic.and.cc";
		case .Xor: iid = "llvm.x86.atomic.xor.cc";
		default: Runtime.FatalError("Unknown atomic operation");
		}
		let addr = builder.PointerCast(ai.Pointer, ai.Context.GetPointer(0));
		let call = builder.CallIntrinsic(iid, scope IRType[](ai.mType), scope Value[](addr, ai.GetOperand(1), builder.GetInt32((.)cc)));
		ici.ReplaceAllUsesWith(builder.Cast(.Trunc, call, ai.Context.Int1Type));
		ici.EraseFromParent();
		tempI?.EraseFromParent();
		ai.EraseFromParent();
	}

	public override AtomicExpansionKind ShouldExpandAtomicRMWInIR(MemoryInst ai)
	{
		int nativeWidth = mSubtarget.Is64Bit ? 64 : 32;
		let memType = ai.mType;
		// If the operand is too big, we must see if cmpxchg8/16b is available
		// and default to library calls otherwise.
		if (memType.PrimitiveSizeInBits > nativeWidth)
			return NeedsCmpXchgNb(memType) ? AtomicExpansionKind.CmpXChg : AtomicExpansionKind.None;
		let op = ai.mOperation;
		switch (op)
		{
		case RMWOperation.Xchg:
			return .None;
		case RMWOperation.Add, RMWOperation.Sub:
			if (ShouldExpandCmpArithRMWInIR(ai))
				return .CmpArithIntrinsic;
			// It's better to use xadd, xsub or xchg for these in other cases.
			return .None;
		case RMWOperation.Or, RMWOperation.And, RMWOperation.Xor:
			if (ShouldExpandCmpArithRMWInIR(ai))
				return .CmpArithIntrinsic;
			return ShouldExpandLogicAtomicRMWInIR(ai);
		default:
			return .CmpXChg;
		}
	}

	public override MemoryInst LowerIdempotentRMWIntoFencedLoad(MemoryInst ai)
	{
		int nativeWidth = mSubtarget.Is64Bit ? 64 : 32;
		let memType = ai.mType;
		// Accesses larger than the native width are turned into cmpxchg/libcalls, so
		// there is no benefit in turning such RMWs into loads, and it is actually
		// harmful as it introduces a mfence.
		if (memType.PrimitiveSizeInBits > nativeWidth)
			return null;
		// If this is a canonical idempotent atomicrmw w/no uses, we have a better
		// lowering available in lowerAtomicArith.
		// TODO: push more cases through this path.
		if (let c = ai.GetOperand(1) as ConstantInt)
		{
			if ((ai.mOperation == RMWOperation.Or) && c.mValue.IsZero && !ai.HasUses)
				return null;
		}
		let builder = SectionsBuilder(ai, scope .(ai));
		// We must restrict the ordering to avoid generating loads with Release or
		// ReleaseAcquire orderings.
		// Before the load we need a fence. Here is an example lifted from
		// http://www.hpl.hp.com/techreports/2012/HPL-2012-68.pdf showing why a fence
		// is required:
		// Thread 0:
		//   x.store(1, relaxed);
		//   r1 = y.fetch_add(0, release);
		// Thread 1:
		//   y.fetch_add(42, acquire);
		//   r2 = x.load(relaxed);
		// r1 = r2 = 0 is impossible, but becomes possible if the idempotent rmw is
		// lowered to just a load without a fence. A mfence flushes the store buffer,
		// making the optimization clearly correct.
		// FIXME: it is required if isReleaseOrStronger(Order) but it is not clear
		// otherwise, we might be able to be more aggressive on relaxed idempotent
		// rmw. In practice, they do not look useful, so we don't try to be
		// especially clever.
		// Use `fence seq_cst` over `llvm.x64.sse2.mfence` here to get the correct
		// lowering for SSID == SyncScope::SingleThread and avoidMFence || !hasMFence
		let fence = new MemoryInst(.Fence, ai.Context.VoidType) { mOrdering = .SequentiallyConsistent };
		if (ai.mSyncScope != null)
			fence.mSyncScope = new String(ai.mSyncScope);
		builder.Insert(fence);
		// Finally we can emit the atomic load.
		let loaded = builder.Load(ai.mType, ai.Pointer, ai.mAlign);
		loaded.mOrdering = AtomicExpand.GetStrongestFailureOrdering(ai.mOrdering);
		if (ai.mSyncScope != null)
			loaded.mSyncScope = new String(ai.mSyncScope);
		ai.ReplaceAllUsesWith(loaded);
		ai.EraseFromParent();
		return loaded;
	}


}
