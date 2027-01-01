// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/GISel/X86CallLowering.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// Arguments, results and calls of x86 for GlobalISel.
class X86CallLowering : CallLowering
{
	class OutgoingValueAssigner : ValueAssigner
	{
		static MCRegister[8] sXMMArgRegs = .(X86.XMM0, X86.XMM1, X86.XMM2, X86.XMM3, X86.XMM4, X86.XMM5, X86.XMM6, X86.XMM7);
		readonly CCAssignFn mAssign;
		public uint64 mStackSize;
		public int mNumXMMRegs;

		public this(CCAssignFn assign)
		{
			mAssign = assign;
		}

		public override bool AssignArg(int index, MVT valVT, MVT locVT, CCValAssign.LocInfo info, CallArgInfo arg, ArgFlags flags, CCState state)
		{
			let failed = mAssign(index, valVT, locVT, info, flags, arg.mType, state);
			mStackSize = state.mStackSize;
			if (flags.mIsVarArg)
				mNumXMMRegs = state.GetFirstUnallocated(sXMMArgRegs);
			// The third float of a result is returned on the x87 stack. There is no generic code for the way from an SSE register to there:
			// upstream copies from one to the other, which returns garbage.
			if (!failed && !state.mLocs.IsEmpty && ((valVT == .f32) || (valVT == .f64)))
			{
				let loc = state.mLocs.Back;
				let subtarget = ((X86CodeGenSubtarget)state.mMF.mSubtarget).mFeatures;
				if (loc.IsReg && ((loc.Register == X86.FP0) || (loc.Register == X86.FP1)) && ((valVT == .f32) ? subtarget.HasSSE1 : subtarget.HasSSE2))
					return true;
			}
			return failed;
		}
	}

	class OutgoingValueHandler : ValueHandler
	{
		/// The call or the return, which uses the registers.
		readonly MachineInstr mInst;

		public this(MachineIRBuilder builder, MachineInstr inst) : base(builder, false)
		{
			mInst = inst;
		}

		public override Register GetStackAddress(uint64 size, int64 offset, out MachinePointerInfo pointer, ArgFlags flags)
		{
			let bits = mBuilder.DataLayout.PointerBits();
			let p0 = LLT.Pointer(0, bits);
			let stack = mBuilder.BuildCopy(p0, Register(X86RegisterInfo.Of(mBuilder.mFunc).mStackPointer));
			let offsetReg = mBuilder.BuildConstant(LLT.Scalar(bits), offset);
			let address = mBuilder.BuildPtrAdd(p0, stack, offsetReg);
			pointer = .Stack(mBuilder.mFunc, offset);
			return address[0].Reg;
		}

		public override void AssignValueToReg(Register value, Register physical, CCValAssign loc)
		{
			mInst.Use(physical, .Implicit);
			mBuilder.BuildCopy(physical, ExtendRegister(value, loc));
		}

		public override void AssignValueToAddress(Register value, Register address, LLT memoryType, MachinePointerInfo pointer, CCValAssign loc)
		{
			let func = mBuilder.mFunc;
			let extended = ExtendRegister(value, loc);
			mBuilder.BuildStore(extended, address, func.CreateMemOperand(pointer, .Store, memoryType, GISel.InferAlignFromPtrInfo(func, pointer)));
		}
	}

	/// For the arguments of the function.
	class FormalArgHandler : IncomingValueHandler
	{
		public this(MachineIRBuilder builder) : base(builder)
		{
		}

		public override Register GetStackAddress(uint64 size, int64 offset, out MachinePointerInfo pointer, ArgFlags flags)
		{
			let func = mBuilder.mFunc;
			// The function may write to an argument that is passed by value, but not to others.
			let index = func.mFrame.CreateFixedObject((.)size, offset, !flags.mIsByVal);
			pointer = .FixedStack(func, index);
			return mBuilder.BuildFrameIndex(LLT.Pointer(0, mBuilder.DataLayout.PointerBits()), index)[0].Reg;
		}

		public override void AssignValueToAddress(Register value, Register address, LLT memoryType, MachinePointerInfo pointer, CCValAssign loc)
		{
			let func = mBuilder.mFunc;
			mBuilder.BuildLoad(value, address, func.CreateMemOperand(pointer, .Load | .Invariant, memoryType, GISel.InferAlignFromPtrInfo(func, pointer)));
		}

		protected virtual void MarkPhysRegUsed(Register physical)
		{
			mRegInfo.AddLiveIn(physical.Physical);
			mBuilder.mBlock.AddLiveIn(physical.Physical);
		}

		public override void AssignValueToReg(Register value, Register physical, CCValAssign loc)
		{
			MarkPhysRegUsed(physical);
			base.AssignValueToReg(value, physical, loc);
		}
	}

	/// For the result of a call.
	class CallReturnHandler : FormalArgHandler
	{
		readonly MachineInstr mCall;

		public this(MachineIRBuilder builder, MachineInstr call) : base(builder)
		{
			mCall = call;
		}

		protected override void MarkPhysRegUsed(Register physical) => mCall.Def(physical, .Implicit);
	}

	readonly X86Subtarget mSubtarget;

	public this(X86Subtarget subtarget, X86TargetLowering lowering) : base(lowering)
	{
		mSubtarget = subtarget;
	}

	protected override bool CanLowerReturn(MachineFunction func, uint32 convention, Span<ReturnPart> outs, bool isVarArg)
	{
		let locs = scope List<CCValAssign>();
		return CheckReturn(scope CCState(convention, isVarArg, func, mTLI, locs), outs, => X86CallingConv.RetCC_X86);
	}

	public override bool LowerReturn(MachineIRBuilder builder, Value value, Span<Register> regs, bool canLowerReturn, Register demoteRegister)
	{
		let func = builder.mFunc;
		let inst = builder.BuildInstrNoInsert(X86.RET).Imm(0);
		let retReg = Register(mSubtarget.Is64Bit ? X86.RAX : X86.EAX);
		let sretReg = ((X86MachineFunctionInfo)func.mInfo).mSRetReturnReg;
		if (!canLowerReturn)
		{
			InsertSRetStores(builder, value.mType, regs, demoteRegister);
			builder.BuildCopy(retReg, demoteRegister);
			inst.Use(retReg);
		}
		else if (sretReg.IsValid)
		{
			builder.BuildCopy(retReg, sretReg);
			inst.Use(retReg);
		}
		else if (!regs.IsEmpty)
		{
			let source = func.mSource;
			let whole = scope CallArgInfo(regs, value.mType, 0);
			SetArgFlags(whole, source.mAttributes.mRet, func.DataLayout);
			let parts = scope List<CallArgInfo>();
			defer { ClearAndDeleteItems!(parts); }
			SplitToValueTypes(whole, parts, func.DataLayout, source.mCallingConv);
			if (!DetermineAndHandleAssignments(scope OutgoingValueHandler(builder, inst), scope OutgoingValueAssigner(=> X86CallingConv.RetCC_X86), parts, builder,
				source.mCallingConv, source.FunctionType.mVarArg))
				return false;
		}
		builder.InsertInstr(inst);
		return true;
	}

	public override bool LowerFormalArguments(MachineIRBuilder builder, IRFunction source, List<List<Register>> regs, bool canLowerReturn, ref Register demoteRegister)
	{
		let func = builder.mFunc;
		let layout = func.DataLayout;
		let parts = scope List<CallArgInfo>();
		defer { ClearAndDeleteItems!(parts); }
		if (!canLowerReturn)
			InsertSRetIncomingArgument(source, parts, ref demoteRegister, func.mRegInfo, layout);
		// Upstream does not support these either. Arguments without a size have no entry among the registers.
		if (source.FunctionType.mVarArg || (regs.Count != source.mArgs.Count))
			return false;
		for (let arg in source.mArgs)
		{
			let index = arg.mIndex;
			if (arg.HasAttribute(.ByVal) || arg.HasAttribute(.InReg) || arg.HasAttribute(.SwiftSelf) || arg.HasAttribute(.SwiftError) || (regs[index].Count > 1))
				return false;
			if (arg.HasAttribute(.StructRet))
				((X86MachineFunctionInfo)func.mInfo).mSRetReturnReg = regs[index][0];
			let whole = scope CallArgInfo(regs[index], arg.mType, index);
			SetArgFlags(whole, source.mAttributes.GetParam(index), layout);
			SplitToValueTypes(whole, parts, layout, source.mCallingConv);
		}
		if (parts.IsEmpty)
			return true;
		let block = builder.mBlock;
		if (!block.IsEmpty)
			builder.SetInstr(block.mFirst);
		if (!DetermineAndHandleAssignments(scope FormalArgHandler(builder), scope OutgoingValueAssigner(=> X86CallingConv.CC_X86), parts, builder,
			source.mCallingConv, false))
			return false;
		builder.SetMBB(block);
		return true;
	}

	public override bool LowerCall(MachineIRBuilder builder, GCallInfo info)
	{
		let func = builder.mFunc;
		let layout = func.DataLayout;
		// Upstream only handles the conventions of C on Linux.
		if (!mSubtarget.IsTargetLinux || ((info.mCallConv != CallingConv.cC) && (info.mCallConv != CallingConv.cX86_64SysV)))
			return false;
		let start = builder.BuildInstr((.)func.mInstrInfo.mCallFrameSetupOpcode);
		// The call gets uses of the registers with arguments before it is in the block.
		let is64Bit = mSubtarget.Is64Bit;
		let opcode = info.mCallee.IsReg ? (is64Bit ? X86.CALL64r : X86.CALL32r) : (is64Bit ? X86.CALL64pcrel32 : X86.CALLpcrel32);
		let inst = builder.BuildInstrNoInsert(opcode).Add(info.mCallee).Add(.RegisterMask(func.mRegisterInfo.GetCallPreservedMask(func, info.mCallConv)));
		let parts = scope List<CallArgInfo>();
		defer { ClearAndDeleteItems!(parts); }
		for (let arg in info.mOrigArgs)
		{
			if (arg.mFlags[0].mIsByVal || (arg.mRegs.Count > 1))
				return false;
			SplitToValueTypes(arg, parts, layout, info.mCallConv);
		}
		let assigner = scope OutgoingValueAssigner(=> X86CallingConv.CC_X86);
		if (!DetermineAndHandleAssignments(scope OutgoingValueHandler(builder, inst), assigner, parts, builder, info.mCallConv, info.mIsVarArg))
			return false;
		let isFixed = info.mOrigArgs.IsEmpty || !info.mOrigArgs.Back.mFlags[0].mIsVarArg;
		if (is64Bit && !isFixed && !mSubtarget.IsCallingConvWin64(info.mCallConv))
		{
			// A function with variable arguments finds an upper bound of the number of vector registers that hold arguments in %al.
			builder.BuildInstr(X86.MOV8ri).Def(X86.AL).Imm(assigner.mNumXMMRegs);
			inst.Use(X86.AL, .Implicit);
		}
		builder.InsertInstr(inst);
		if (info.mCallee.IsReg)
			inst[0].Reg = GISel.ConstrainOperandRegClass(func, func.mRegisterInfo, func.mRegInfo, func.mInstrInfo, func.mSubtarget.RegBankInfo, inst, inst.mDesc, &inst[0], 0);
		if (info.mCanLowerReturn && !info.mOrigRet.IsVoid)
		{
			if (info.mOrigRet.mRegs.Count > 1)
				return false;
			ClearAndDeleteItems!(parts);
			SplitToValueTypes(info.mOrigRet, parts, layout, info.mCallConv);
			let returnAssigner = scope OutgoingValueAssigner(=> X86CallingConv.RetCC_X86);
			if (!DetermineAndHandleAssignments(scope CallReturnHandler(builder, inst), returnAssigner, parts, builder, info.mCallConv, info.mIsVarArg))
				return false;
		}
		start.Imm((.)assigner.mStackSize).Imm(0).Imm(0);
		builder.BuildInstr((.)func.mInstrInfo.mCallFrameDestroyOpcode).Imm((.)assigner.mStackSize).Imm(0);
		if (!info.mCanLowerReturn)
			InsertSRetLoads(builder, info.mOrigRet.mType, info.mOrigRet.mRegs, info.mDemoteRegister, info.mDemoteStackIndex);
		return true;
	}
}
