// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/CallingConvLower.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Where a part of an argument or a result is.
struct CCValAssign
{
	/// What was done with the value for the place.
	public enum LocInfo : uint8
	{
		case Full, SExt, ZExt, AExt;
		/// In the upper bits of the register.
		case SExtUpper, ZExtUpper, AExtUpper;
		case BCvt, Trunc, VExt, FPExt;
		/// The place holds the address.
		case Indirect;
	}

	enum Kind : uint8
	{
		case Register, Memory, Pending;
	}

	Kind mKind;
	int64 mData;
	/// Which argument.
	public int mIndex;
	public MVT mValVT, mLocVT;
	public LocInfo mInfo;
	/// The target has to do more than the place says.
	public bool mIsCustom;

	public static Self Reg(int index, MVT valVT, MCRegister register, MVT locVT, LocInfo info, bool isCustom = false) =>
		.() { mData = register, mIndex = index, mValVT = valVT, mLocVT = locVT, mInfo = info, mIsCustom = isCustom };
	public static Self Mem(int index, MVT valVT, int64 offset, MVT locVT, LocInfo info, bool isCustom = false) =>
		.() { mKind = .Memory, mData = offset, mIndex = index, mValVT = valVT, mLocVT = locVT, mInfo = info, mIsCustom = isCustom };
	/// For a target that decides only after it has seen all parts.
	public static Self Pending(int index, MVT valVT, MVT locVT, LocInfo info) =>
		.() { mKind = .Pending, mIndex = index, mValVT = valVT, mLocVT = locVT, mInfo = info };

	public void ConvertToReg(MCRegister register) mut
	{
		mKind = .Register;
		mData = register;
	}

	public void ConvertToMem(int64 offset) mut
	{
		mKind = .Memory;
		mData = offset;
	}

	public bool IsReg => mKind == .Register;
	public bool IsMem => mKind == .Memory;
	public MCRegister Register => (.)mData;
	public int64 Offset => mData;
	public bool IsExtended => (mInfo == .AExt) || (mInfo == .SExt) || (mInfo == .ZExt);
}

/// A register that a function with variable arguments passes on in a tail call.
struct ForwardedRegister
{
	public Register mVirtual;
	public MCRegister mPhysical;
	public MVT mType;
}

/// Finds a place for a value and adds it to state. Returns whether it failed.
function bool CCAssignFn(int index, MVT valVT, MVT locVT, CCValAssign.LocInfo info, ArgFlags flags, IRType origType, CCState state);

/// Which registers and how much of the stack arguments have taken so far.
class CCState
{
	public readonly uint32 mCallingConv;
	public bool mIsVarArg;
	public readonly MachineFunction mMF;
	public readonly TargetLowering mTLI;
	public readonly List<CCValAssign> mLocs;
	bool mIsAnalyzingForwarded;
	public uint64 mStackSize;
	uint64 mMaxStackArgAlign = 1;
	readonly BitVector mUsed = new .() ~ delete _;
	public List<CCValAssign> mPendingLocs = new .() ~ delete _;

	public this(uint32 convention, bool isVarArg, MachineFunction func, TargetLowering lowering, List<CCValAssign> locs)
	{
		mCallingConv = convention;
		mIsVarArg = isVarArg;
		mMF = func;
		mTLI = lowering;
		mLocs = locs;
		mUsed.Resize(func.mRegisterInfo.NumRegisters);
	}

	public void AddLoc(CCValAssign loc) => mLocs.Add(loc);
	/// The stack size as a multiple of the largest alignment of an argument.
	public uint64 AlignedCallFrameSize => MathExtras.AlignTo(mStackSize, mMaxStackArgAlign);

	// Registers

	void Mark(MCRegister register, bool isUsed)
	{
		// Registers that share a part, which is what the parts of the parts say.
		let info = mMF.mRegisterInfo;
		mUsed[register] = isUsed;
		for (let part in info.GetSubRegs(register))
		{
			mUsed[part.mRegister] = isUsed;
			for (let whole in info.GetSuperRegs(part.mRegister))
				mUsed[whole] = isUsed;
		}
		for (let whole in info.GetSuperRegs(register))
			mUsed[whole] = isUsed;
	}

	public bool IsAllocated(MCRegister register) => mUsed[register];

	/// Whether a register is taken without holding a value, as in the convention of Windows.
	public bool IsShadowAllocated(MCRegister register)
	{
		if (!IsAllocated(register))
			return false;
		for (let loc in mLocs)
		{
			if (loc.IsReg && mMF.mRegisterInfo.RegsOverlap(loc.Register, register))
				return false;
		}
		return true;
	}

	public int GetFirstUnallocated(Span<MCRegister> registers)
	{
		for (int i < registers.Length)
		{
			if (!IsAllocated(registers[i]))
				return i;
		}
		return registers.Length;
	}

	/// Returns 0 if it is taken.
	public MCRegister AllocateReg(MCRegister register)
	{
		if (IsAllocated(register))
			return 0;
		Mark(register, true);
		return register;
	}

	/// The first count registers in a row that are free, or none.
	public Span<MCRegister> AllocateRegBlock(Span<MCRegister> registers, int count)
	{
		for (int start = 0; start + count <= registers.Length; start++)
		{
			let block = registers.Slice(start, count);
			if (GetFirstAllocated(block) != count)
				continue;
			for (let register in block)
				Mark(register, true);
			return block;
		}
		return default;
	}

	int GetFirstAllocated(Span<MCRegister> registers)
	{
		int index = 0;
		while ((index < registers.Length) && !IsAllocated(registers[index]))
			index++;
		return index;
	}

	/// The first free one, or 0. It also takes the register at the same place in shadows.
	public MCRegister AllocateReg(Span<MCRegister> registers, Span<MCRegister> shadows = default)
	{
		let index = GetFirstUnallocated(registers);
		if (index == registers.Length)
			return 0;
		Mark(registers[index], true);
		if (!shadows.IsEmpty)
			Mark(shadows[index], true);
		return registers[index];
	}

	public void DeallocateReg(MCRegister register) => Mark(register, false);

	// The stack

	public int64 AllocateStack(uint64 size, uint64 alignment, Span<MCRegister> shadows = default)
	{
		for (let register in shadows)
			Mark(register, true);
		let offset = MathExtras.AlignTo(mStackSize, alignment);
		mStackSize = offset + size;
		mMaxStackArgAlign = Math.Max(alignment, mMaxStackArgAlign);
		EnsureMaxAlign(alignment);
		return (.)offset;
	}

	void EnsureMaxAlign(uint64 alignment)
	{
		if (!mIsAnalyzingForwarded)
			mMF.mFrame.EnsureMaxAlign(alignment);
	}

	/// Copies an argument itself to the stack.
	public void HandleByVal(int index, MVT valVT, MVT locVT, CCValAssign.LocInfo info, uint64 minSize, uint64 minAlign, ArgFlags flags)
	{
		let alignment = Math.Max(flags.NonZeroByValAlign, minAlign);
		EnsureMaxAlign(alignment);
		let size = MathExtras.AlignTo(Math.Max((uint64)flags.mByValSize, minSize), minAlign);
		AddLoc(.Mem(index, valVT, AllocateStack(size, alignment), locVT, info));
	}

	// Whole signatures

	public void AnalyzeFormalArguments(List<InputArg> ins, CCAssignFn assign)
	{
		for (let arg in ins)
		{
			if (assign(@arg.Index, arg.mVT, arg.mVT, .Full, arg.mFlags, arg.mOrigType, this))
				CodeGenError.Fatal(scope $"unable to allocate function argument #{@arg.Index}");
		}
	}

	// With vectorcall, homogeneous vector aggregates get what is left after all other arguments. These follow the function for the first pass.

	public void AnalyzeFormalArgumentsSecondPass(List<InputArg> ins, CCAssignFn assign)
	{
		let firstPass = mLocs.Count;
		let marked = scope List<InputArg>(ins);
		for (var arg in ref marked)
			arg.mFlags.mIsSecArgPass = true;
		AnalyzeFormalArguments(marked, assign);
		MergeLocs(firstPass);
	}

	public void AnalyzeCallOperandsSecondPass(List<OutputArg> outs, CCAssignFn assign)
	{
		let firstPass = mLocs.Count;
		let marked = scope List<OutputArg>(outs);
		for (var arg in ref marked)
			arg.mFlags.mIsSecArgPass = true;
		AnalyzeCallOperands(marked, assign);
		MergeLocs(firstPass);
	}

	/// Sorts the locations by the original position of the arguments. Both parts are sorted already.
	void MergeLocs(int firstPass)
	{
		let all = scope List<CCValAssign>(mLocs);
		mLocs.Clear();
		int first = 0;
		int second = firstPass;
		while ((first < firstPass) || (second < all.Count))
		{
			if ((second >= all.Count) || ((first < firstPass) && (all[first].mIndex <= all[second].mIndex)))
				mLocs.Add(all[first++]);
			else
				mLocs.Add(all[second++]);
		}
	}

	public bool CheckReturn(List<OutputArg> outs, CCAssignFn assign)
	{
		for (let arg in outs)
		{
			if (assign(@arg.Index, arg.mVT, arg.mVT, .Full, arg.mFlags, arg.mOrigType, this))
				return false;
		}
		return true;
	}

	public void AnalyzeReturn(List<OutputArg> outs, CCAssignFn assign)
	{
		for (let arg in outs)
		{
			if (assign(@arg.Index, arg.mVT, arg.mVT, .Full, arg.mFlags, arg.mOrigType, this))
				CodeGenError.Fatal(scope $"unable to allocate function return #{@arg.Index}");
		}
	}

	public void AnalyzeCallOperands(List<OutputArg> outs, CCAssignFn assign)
	{
		for (let arg in outs)
		{
			if (assign(@arg.Index, arg.mVT, arg.mVT, .Full, arg.mFlags, arg.mOrigType, this))
				CodeGenError.Fatal(scope $"call operand #{@arg.Index} has unhandled type");
		}
	}

	public void AnalyzeCallResult(List<InputArg> ins, CCAssignFn assign)
	{
		for (let arg in ins)
		{
			if (assign(@arg.Index, arg.mVT, arg.mVT, .Full, arg.mFlags, arg.mOrigType, this))
				CodeGenError.Fatal(scope $"call result #{@arg.Index} has unhandled type");
		}
	}

	/// The registers that are still free for arguments of a type.
	public void GetRemainingRegParmsForType(List<MCRegister> registers, MVT type, CCAssignFn assign)
	{
		let stackSize = mStackSize, maxAlign = mMaxStackArgAlign;
		let count = mLocs.Count;
		ArgFlags flags = default;
		flags.mIsInReg = type.IsVector || (type.IsInteger && ((mCallingConv == CallingConv.cX86VectorCall) || (mCallingConv == CallingConv.cX86FastCall)));
		let origType = EVT(type).GetType(mMF.mSource.mModule.mContext);
		while (true)
		{
			if (assign(0, type, type, .Full, flags, origType, this))
				CodeGenError.Fatal("a call has an unhandled type while the remaining registers are computed");
			if (!mLocs.Back.IsReg)
				break;
		}
		for (int i = count; i < mLocs.Count; i++)
		{
			if (mLocs[i].IsReg)
				registers.Add(mLocs[i].Register);
		}
		mStackSize = stackSize;
		mMaxStackArgAlign = maxAlign;
		mLocs.Count = count;
	}

	public void AnalyzeMustTailForwardedRegisters(List<ForwardedRegister> forwards, Span<MVT> types, CCAssignFn assign)
	{
		let isVarArg = mIsVarArg;
		mIsVarArg = false;
		mIsAnalyzingForwarded = true;
		for (let type in types)
		{
			let registers = scope List<MCRegister>();
			GetRemainingRegParmsForType(registers, type, assign);
			for (let register in registers)
				forwards.Add(.() { mVirtual = mMF.mRegInfo.GetOrAddLiveIn(register, mTLI.GetRegClassFor(type)), mPhysical = register, mType = type });
		}
		mIsVarArg = isVarArg;
		mIsAnalyzingForwarded = false;
	}

	/// Whether two conventions return values in the same places.
	public static bool ResultsCompatible(uint32 callee, uint32 caller, MachineFunction func, TargetLowering lowering, List<InputArg> ins, CCAssignFn calleeAssign, CCAssignFn callerAssign)
	{
		if (callee == caller)
			return true;
		let first = scope List<CCValAssign>(), second = scope List<CCValAssign>();
		scope CCState(callee, false, func, lowering, first).AnalyzeCallResult(ins, calleeAssign);
		scope CCState(caller, false, func, lowering, second).AnalyzeCallResult(ins, callerAssign);
		if (first.Count != second.Count)
			return false;
		for (int i < first.Count)
		{
			let a = first[i], b = second[i];
			if ((a.mInfo != b.mInfo) || (a.IsReg != b.IsReg) || (a.IsReg ? (a.Register != b.Register) : (a.Offset != b.Offset)))
				return false;
		}
		return true;
	}
}
