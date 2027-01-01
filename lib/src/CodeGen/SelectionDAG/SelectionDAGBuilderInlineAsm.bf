// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.cpp (inline assembly and variable arguments)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension SelectionDAGBuilder
{
	/// An input that has to be in memory but is not gets a constant pool entry or a stack slot.
	SDValue GetAddressForMemoryInput(SDValue chain, SDLoc loc, AsmLoweringInfo info)
	{
		let value = info.mValue;
		if ((value is ConstantFP) || (value is ConstantInt) || (value.mType.IsVector && (value is Constant) && !(value is ConstantExpr) && !(value is UndefValue)))
		{
			info.mCallOperand = mDAG.GetConstantPool((Constant)value, TLI.GetPointerTy(Layout));
			return chain;
		}
		let type = value.mType;
		let slot = MF.mFrame.CreateObject((.)Layout.AllocSize(type), Layout.PreferredAlign(type));
		let address = mDAG.GetFrameIndex(slot, TLI.GetFrameIndexTy(Layout));
		let result = mDAG.GetTruncStore(chain, loc, info.mCallOperand, address, .FixedStack(MF, slot), TLI.GetMemValueType(Layout, type));
		info.mCallOperand = address;
		return result;
	}

	/// Assigns registers to an operand. Returns one that does not suit its class.
	Register? GetRegistersForValue(SDLoc loc, AsmLoweringInfo info, AsmLoweringInfo reference)
	{
		if ((info.mConstraintType == .Memory) || (info.mConstraintType == .Address))
			return null;
		let (assigned, regClass) = TLI.GetRegForInlineAsmConstraint(reference.mCode, reference.mType);
		// The caller complains if there is no class.
		if (regClass == null)
			return null;
		let registerVT = Enum.Parse<MVT>(regClass.mTypes[0]).Value;
		if ((info.mType != .Other) && (registerVT != .Untyped))
		{
			// The value may have another type of the same size, like an integer in a vector register.
			if ((info.IsOutput || info.IsInput) && !TargetLowering.IsTypeLegalForClass(regClass, info.mType))
			{
				if (registerVT.Bits == info.mType.Bits)
				{
					if (info.IsInput && !info.IsIndirect)
						info.mCallOperand = mDAG.GetNode(ISD.BITCAST, loc, registerVT, info.mCallOperand);
					info.mType = registerVT;
				}
				// A smaller integer register can hold a floating-point value with an extension later.
				else if (registerVT.IsInteger && info.mType.IsFloatingPoint)
				{
					let type = MVT.Integer(info.mType.Bits);
					if (info.IsInput)
						info.mCallOperand = mDAG.GetNode(ISD.BITCAST, loc, type, info.mCallOperand);
					info.mType = type;
				}
			}
		}
		// These use the registers of the output.
		if (info.IsMatchingInput)
			return null;
		let valueVT = (info.mType == .Other) ? registerVT : info.mType;
		let count = (info.mType != .Other) ? TLI.GetNumRegistersIn(info.mType, registerVT) : 1;
		// A value that is wider than one register also takes the ones that follow in the class.
		int next = 0;
		if (assigned != 0)
		{
			next = -1;
			for (int i < regClass.mRegisters.Length)
			{
				if (regClass.mRegisters[i] == assigned)
				{
					next = i;
					break;
				}
			}
			if (next < 0)
				return assigned;
		}
		let registers = info.mAssignedRegs;
		registers.Clear();
		registers.mValueVTs.Add(valueVT);
		registers.mRegisterVTs.Add(registerVT);
		registers.mCounts.Add(count);
		for (int i < count)
			registers.mRegisters.Add((assigned != 0) ? Register(regClass.mRegisters[next + i]) : MF.CreateVirtual(regClass));
		return null;
	}

	/// Where the operands of an output are.
	static int FindMatchingInlineAsmOperand(int operandNo, List<SDValue> operands)
	{
		int current = cAsmFirstOperand;
		for (int i < operandNo)
			current += InlineAsmFlag((.)((ConstantSDNode)operands[current].mNode).ZExtValue).mCount + 1;
		return current;
	}
	/// Chain, text, !srcloc and flags come first.
	const int cAsmFirstOperand = 4;

	/// Functions of another module are left out, which are only reached through a pointer.
	static bool IsFunctionAddress(SDValue value)
	{
		if (!value.IsValid || (value.Opcode != ISD.GlobalAddress))
			return false;
		let func = ((GlobalAddressSDNode)value.mNode).mGlobal as IRFunction;
		return (func != null) && (func.mDLLStorage != .Import);
	}

	void FailForAsm(CallBase call, StringView message) => CodeGenError.Fatal(scope $"{message} in inline assembly of '{call.Func.Name}'");

	void VisitInlineAsm(CallBase call, BasicBlock ehPad = null)
	{
		let assembly = (InlineAsm)call.Callee;
		let infos = scope List<AsmLoweringInfo>();
		defer { ClearAndDeleteItems!(infos); }
		TLI.ParseConstraints(call, infos);

		// Accesses of memory that is visible outside have an order.
		bool hasSideEffect = assembly.mSideEffect;
		int extraInfo = (assembly.mSideEffect ? InlineAsmFlag.cExtraHasSideEffects : 0) | (assembly.mAlignStack ? InlineAsmFlag.cExtraIsAlignStack : 0) |
			(assembly.mCanThrow ? InlineAsmFlag.cExtraMayUnwind : 0) | (call.IsConvergent ? InlineAsmFlag.cExtraIsConvergent : 0) |
			(assembly.mIntelDialect ? InlineAsmFlag.cExtraIntelDialect : 0);
		for (let info in infos)
		{
			if (info.mValue != null)
				info.mCallOperand = GetValue(info.mValue);
			if (!hasSideEffect)
				hasSideEffect = info.AccessesMemory(TLI);
			TLI.ComputeConstraintToUse(info, .());
			if ((info.mConstraintType == .Immediate) && info.mCallOperand.IsValid && !(info.mCallOperand.mNode is ConstantSDNode))
				FailForAsm(call, scope $"constraint '{info.mCode}' expects an integer constant expression");
			if ((info.mConstraintType == .Memory) || (info.mConstraintType == .Other))
			{
				if (info.IsInput)
					extraInfo |= InlineAsmFlag.cExtraMayLoad;
				else if (info.IsOutput)
					extraInfo |= InlineAsmFlag.cExtraMayStore;
				else if (info.IsClobber)
					extraInfo |= InlineAsmFlag.cExtraMayLoad | InlineAsmFlag.cExtraMayStore;
			}
		}

		SDValue glue = .();
		// Without side effects, loads before need no order.
		var chain = hasSideEffect ? GetRoot() : mDAG.Root;
		let isInvoke = call.mOpcode == .Invoke, isCallBr = call.mOpcode == .CallBr;
		// The exports have to be complete before it leaves the block.
		if (isInvoke || isCallBr)
			chain = GetControlRoot();
		MCSymbol beginLabel = null;
		if (isInvoke)
			chain = LowerStartEH(chain, ehPad, out beginLabel);

		// Choose the constraints. Inputs that must be in memory go there.
		int operandNo = -1;
		for (let info in infos)
		{
			if ((info.mValue != null) || info.IsOutput)
				operandNo++;
			// An output and an input in the same register need the same type.
			if (info.HasMatchingInput)
				PatchMatchingInput(call, info, infos[info.mConstraint.MatchingInput]);
			TLI.ComputeConstraintToUse(info, info.mCallOperand, mDAG);
			if (((info.mConstraintType == .Memory) && info.IsClobber) || (info.mConstraintType == .Address))
				continue;
			// A direct call or jump to a function needs no memory operand.
			if (info.IsIndirect && IsFunctionAddress(info.mCallOperand) && TLI.IsInlineAsmTargetBranch(assembly.mAsm, operandNo) && (TLI.mTM.mCodeModel != .Large))
			{
				info.mConstraint.mIsIndirect = false;
				info.mConstraintType = .Address;
			}
			if ((info.mConstraintType == .Memory) && !info.IsIndirect)
			{
				chain = GetAddressForMemoryInput(chain, Loc, info);
				// There is no value for it anymore.
				info.mValue = null;
				info.mConstraint.mIsIndirect = true;
			}
		}

		let operands = scope List<SDValue>();
		operands.Add(.());
		operands.Add(mDAG.GetTargetExternalSymbol(assembly.mAsm, TLI.GetProgramPointerTy(Layout)));
		operands.Add(mDAG.GetMDNode(call.GetMetadata(call.mType.mContext.GetMDKind("srcloc"))));
		operands.Add(mDAG.GetTargetConstant((.)extraInfo, Loc, TLI.GetPointerTy(Layout)));

		// Assign registers and make the operands.
		for (let info in infos)
		{
			let reference = info.IsMatchingInput ? infos[info.MatchedOperand] : info;
			if (let wrong = GetRegistersForValue(Loc, info, reference))
				FailForAsm(call, scope $"register '{TLI.mRegisterInfo.GetName(wrong.Physical)}' allocated for constraint '{info.mCode}' does not match required type");
			switch (info.mConstraint.mKind)
			{
			case .Output:
				if (info.mConstraintType == .Memory)
				{
					var flag = InlineAsmFlag(.Mem, 1);
					flag.MemConstraint = TLI.GetInlineAsmMemConstraint(info.mCode);
					operands.Add(mDAG.GetTargetConstant(flag.mBits, Loc, MVT.i32));
					operands.Add(info.mCallOperand);
					break;
				}
				if (info.mAssignedRegs.IsEmpty)
					FailForAsm(call, scope $"couldn't allocate output register for constraint '{info.mCode}'");
				info.mAssignedRegs.AddInlineAsmOperands(info.mConstraint.mIsEarlyClobber ? .RegDefEarlyClobber : .RegDef, -1, Loc, mDAG, operands);
			case .Input, .Label:
				AddInlineAsmInput(call, info, operands, ref chain, ref glue);
			case .Clobber:
				if (!info.mAssignedRegs.IsEmpty)
					info.mAssignedRegs.AddInlineAsmOperands(.Clobber, -1, Loc, mDAG, operands);
			}
		}

		operands[0] = chain;
		if (glue.IsValid)
			operands.Add(glue);
		chain = mDAG.GetNode(isCallBr ? ISD.INLINEASM_BR : ISD.INLINEASM, Loc, mDAG.GetVTList(MVT.Other, MVT.Glue), operands);
		glue = chain.GetValue(1);

		// Copy the outputs out of their registers.
		let resultVTs = scope List<EVT>();
		let results = scope List<SDValue>(), stores = scope List<SDValue>();
		let resultTypes = scope List<IRType>();
		if (call.mType.IsStruct)
			resultTypes.AddRange(call.mType.mContained);
		else if (!call.mType.IsVoid)
			resultTypes.Add(call.mType);
		for (let info in infos)
		{
			// Memory outputs have no registers and are complete.
			if (!info.IsOutput || info.mAssignedRegs.IsEmpty)
			{
				if (!info.IsOutput || (info.mConstraintType != .Other) || info.IsIndirect)
					continue;
			}
			let value = ((info.mConstraintType == .Register) || (info.mConstraintType == .RegisterClass)) ?
				info.mAssignedRegs.GetCopyFromRegs(mDAG, mFuncInfo, Loc, ref chain, &glue, call) : TLI.LowerAsmOutputForConstraint(ref chain, ref glue, Loc, info, mDAG);
			if (info.IsIndirect)
			{
				stores.Add(mDAG.GetStore(chain, Loc, value, GetValue(info.mValue), .(info.mValue)));
				continue;
			}
			void AddResult(SDValue value)
			{
				var value;
				let resultVT = TLI.GetValueType(Layout, resultTypes[results.Count]);
				if ((resultVT != value.Type) && (resultVT.Bits == value.Type.Bits))
					value = mDAG.GetNode(ISD.BITCAST, Loc, resultVT, value);
				// The register may be wider than the value.
				else if ((resultVT != value.Type) && resultVT.IsInteger && value.Type.IsInteger)
					value = mDAG.GetNode(ISD.TRUNCATE, Loc, resultVT, value);
				resultVTs.Add(resultVT);
				results.Add(value);
			}
			if (value.Opcode == ISD.MERGE_VALUES)
			{
				for (int i < value.NumOperands)
					AddResult(value[i]);
			}
			else
				AddResult(value);
		}
		if (!results.IsEmpty)
			SetValues(call, resultVTs, results);
		if (!stores.IsEmpty)
			chain = mDAG.GetNode(ISD.TokenFactor, Loc, MVT.Other, stores);
		if (isInvoke)
			chain = LowerEndEH(chain, call, ehPad, beginLabel);
		// One that only computes values can stay unused.
		if (results.IsEmpty || hasSideEffect || !stores.IsEmpty || isCallBr || isInvoke)
			mDAG.SetRoot(chain);
	}

	/// The register that a result of the assembly at the end of the last block is in, behind the copies out of it.
	Register FollowCopies(Register copy)
	{
		let regInfo = MF.mRegInfo;
		let source = regInfo.GetVirtualDef(copy)[1].Reg;
		let def = regInfo.GetVirtualDef(source);
		// There is a second copy if the assembly wrote a certain register. Otherwise it defines the virtual one itself.
		if (!def.IsCopy)
			return source;
		Runtime.Assert(def[1].Reg.IsPhysical, "expected COPY of physical register");
		return def[1].Reg;
	}

	/// Reads the results of a callbr where one of its labels is. The copies that the last block makes are only good for the way to the default destination.
	void VisitCallBrLandingPad(CallBase inst)
	{
		// Preparing code for a second time adds another call in front.
		let asmCall = inst.GetOperand(0) as CallBase;
		if ((asmCall == null) || (asmCall.mOpcode != .CallBr))
			CodeGenError.Fatal("llvm.callbr.landingpad requires the result of a callbr");
		let pred = inst.mParent.UniquePredecessor;
		if ((pred == null) || (pred.Terminator.mOpcode != .CallBr))
			CodeGenError.Fatal("llvm.callbr.landingpad requires a callbr at the end of the only predecessor");
		let call = (CallBase)pred.Terminator;
		var copy = mFuncInfo.mValueMap[call];
		var chain = GetRoot();
		let infos = scope List<AsmLoweringInfo>();
		defer { ClearAndDeleteItems!(infos); }
		TLI.ParseConstraints(call, infos);
		let types = scope List<EVT>();
		let results = scope List<SDValue>();
		for (let info in infos)
		{
			if (!info.IsOutput)
				continue;
			TLI.ComputeConstraintToUse(info, info.mCallOperand, mDAG);
			switch (info.mConstraintType)
			{
			case .Register, .RegisterClass:
				GetRegistersForValue(Loc, info, info);
				for (var register in ref info.mAssignedRegs.mRegisters)
				{
					let original = FollowCopies(copy);
					copy = .(copy.mID + 1);
					if (original.IsPhysical)
						mFuncInfo.mBlock.AddLiveIn(original.Physical);
					register = original;
				}
				results.Add(info.mAssignedRegs.GetCopyFromRegs(mDAG, mFuncInfo, Loc, ref chain, null, call));
			case .Other:
				SDValue glue = .();
				results.Add(TLI.LowerAsmOutputForConstraint(ref chain, ref glue, Loc, info, mDAG));
				copy = .(copy.mID + 1);
			default: continue;
			}
			types.Add(info.mType);
		}
		SetValue(inst, mDAG.GetNode(ISD.MERGE_VALUES, Loc, mDAG.GetVTList(types), results));
	}

	void PatchMatchingInput(CallBase call, AsmLoweringInfo output, AsmLoweringInfo input)
	{
		if (output.mType == input.mType)
			return;
		// Upstream also compares the register classes, but before it has chosen constraints, which makes them equal.
		if ((output.mType.IsInteger || output.mType.IsFloatingPoint) != (input.mType.IsInteger || input.mType.IsFloatingPoint))
			FailForAsm(call, "input constraint with a matching output constraint of incompatible type");
		input.mType = output.mType;
	}

	void AddInlineAsmInput(CallBase call, AsmLoweringInfo info, List<SDValue> operands, ref SDValue chain, ref SDValue glue)
	{
		let value = info.mCallOperand;
		if (info.IsMatchingInput)
		{
			// It goes into the register of the output that it matches.
			let current = FindMatchingInlineAsmOperand(info.MatchedOperand, operands);
			var flag = InlineAsmFlag((.)((ConstantSDNode)operands[current].mNode).ZExtValue);
			if (flag.IsRegDef)
			{
				if (info.IsIndirect)
					FailForAsm(call, "tied indirect register input");
				let node = (RegisterSDNode)operands[current + 1].mNode;
				let tied = node.mRegister;
				let registerVT = SDValue(node, 0).SimpleType;
				if (tied.IsPhysical && (registerVT == .Untyped))
					FailForAsm(call, "tied operand of an untyped register");
				let regClass = tied.IsVirtual ? MF.GetClass(tied) : TLI.GetRegClassFor(registerVT);
				let matched = scope RegsForValue();
				matched.mValueVTs.Add(value.Type);
				matched.mRegisterVTs.Add(registerVT);
				matched.mCounts.Add(flag.mCount);
				for (int i < flag.mCount)
					matched.mRegisters.Add(MF.CreateVirtual(regClass));
				let loc = Loc;
				matched.GetCopyToRegs(value, mDAG, loc, ref chain, &glue, call);
				matched.AddInlineAsmOperands(.RegUse, info.MatchedOperand, loc, mDAG, operands);
				return;
			}
			flag.MemConstraint = 0;
			flag.MatchedGroup = info.MatchedOperand;
			operands.Add(mDAG.GetTargetConstant(flag.mBits, Loc, TLI.GetPointerTy(Layout)));
			operands.Add(operands[current + 1]);
			return;
		}

		// Treat an indirect 'X' as memory.
		if ((info.mConstraintType == .Other) && info.IsIndirect)
			info.mConstraintType = .Memory;
		switch (info.mConstraintType)
		{
		case .Immediate, .Other:
			let made = scope List<SDValue>();
			TLI.LowerAsmOperandForConstraint(value, info.mCode, made, mDAG);
			if (made.IsEmpty)
			{
				let isRange = (info.mConstraintType == .Immediate) && (value.mNode is ConstantSDNode);
				FailForAsm(call, isRange ? scope:: $"value out of range for constraint '{info.mCode}'" : scope:: $"invalid operand for inline asm constraint '{info.mCode}'");
			}
			operands.Add(mDAG.GetTargetConstant(InlineAsmFlag(.Imm, made.Count).mBits, Loc, TLI.GetPointerTy(Layout)));
			operands.AddRange(made);
		case .Memory:
			Runtime.Assert(info.IsIndirect, "operands in memory are addresses");
			var flag = InlineAsmFlag(.Mem, 1);
			flag.MemConstraint = TLI.GetInlineAsmMemConstraint(info.mCode);
			operands.Add(mDAG.GetTargetConstant(flag.mBits, Loc, MVT.i32));
			operands.Add(value);
		case .Address:
			var flag = InlineAsmFlag(.Mem, 1);
			var address = value;
			if (IsFunctionAddress(value))
			{
				let global = (GlobalAddressSDNode)value.mNode;
				flag = .(.Func, 1);
				address = mDAG.GetTargetGlobalAddress(global.mGlobal, Loc, value.Type, global.mOffset);
			}
			flag.MemConstraint = TLI.GetInlineAsmMemConstraint(info.mCode);
			operands.Add(mDAG.GetTargetConstant(flag.mBits, Loc, MVT.i32));
			operands.Add(address);
		case .Register, .RegisterClass:
			if (info.IsIndirect)
				FailForAsm(call, scope $"indirect register input for constraint '{info.mCode}'");
			if (info.mAssignedRegs.IsEmpty)
				FailForAsm(call, scope $"couldn't allocate input reg for constraint '{info.mCode}'");
			let loc = Loc;
			info.mAssignedRegs.GetCopyToRegs(value, mDAG, loc, ref chain, &glue, call);
			info.mAssignedRegs.AddInlineAsmOperands(.RegUse, -1, loc, mDAG, operands);
		default: FailForAsm(call, scope $"unknown asm constraint '{info.mCode}'");
		}
	}

	/// The call whose arguments setup, a call of llvm.call.preallocated.setup, is for.
	static CallBase FindPreallocatedCall(CallBase setup)
	{
		for (let user in setup.Users)
		{
			let call = (CallBase)user;
			if (call.IntrinsicID != .CallPreallocatedArg)
				return call;
		}
		CodeGenError.Fatal("call.preallocated.setup without a call for it");
	}

	// Variable arguments

	void VisitVAStart(CallBase call)
	{
		let root = GetRoot();
		mDAG.SetRoot(mDAG.GetNode(ISD.VASTART, Loc, MVT.Other, root, GetValue(call.GetOperand(0)), mDAG.GetSrcValue(call.GetOperand(0))));
	}

	void VisitVAEnd(CallBase call)
	{
		let root = GetRoot();
		mDAG.SetRoot(mDAG.GetNode(ISD.VAEND, Loc, MVT.Other, root, GetValue(call.GetOperand(0)), mDAG.GetSrcValue(call.GetOperand(0))));
	}

	void VisitVACopy(CallBase call)
	{
		let root = GetRoot();
		let dest = GetValue(call.GetOperand(0));
		mDAG.SetRoot(mDAG.GetNode(ISD.VACOPY, Loc, MVT.Other, SDValue[?](root, dest, GetValue(call.GetOperand(1)), mDAG.GetSrcValue(call.GetOperand(0)),
			mDAG.GetSrcValue(call.GetOperand(1)))));
	}

	void VisitVAArg(Instruction inst)
	{
		let root = GetRoot();
		let list = inst.GetOperand(0);
		var value = mDAG.GetNode(ISD.VAARG, Loc, mDAG.GetVTList(TLI.GetMemValueType(Layout, inst.mType), MVT.Other),
			SDValue[?](root, GetValue(list), mDAG.GetSrcValue(list), mDAG.GetTargetConstant((uint64)Layout.ABIAlign(inst.mType), Loc, MVT.i32)));
		mDAG.SetRoot(value.GetValue(1));
		if (inst.mType.IsPointer)
			value = mDAG.GetPtrExtOrTrunc(value, Loc, TypeOf(inst));
		SetValue(inst, value);
	}
}
