// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/Verifier.cpp: functions, blocks, terminators and what every instruction has to follow
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

extension Verifier
{
	// State of the function being checked.
	DominatorTree mDominators ~ delete _;
	bool mHasDebugInfo;
	IRType mLandingPadType;
	bool mSawFrameEscape;
	/// Objects passed to llvm.localescape and the largest index passed to llvm.localrecover.
	Dictionary<IRFunction, (int mEscaped, int mRecovered)> mFrameEscapes = new .() ~ delete _;
	/// Catchswitches and cleanuppads that unwind to siblings, with the instruction that does so.
	List<(Instruction mPad, Instruction mUnwind)> mSiblingUnwinds = new .() ~ delete _;
	List<CallBase> mScopeDeclarations = new .() ~ delete _;
	List<MDNode> mDebugArguments = new .() ~ delete _;
	/// The colors of each block, when the function has funclets and they were needed.
	Dictionary<BasicBlock, List<BasicBlock>> mFuncletColors ~ ClearColors(true);

	void ClearColors(bool isLast)
	{
		if (mFuncletColors != null)
		{
			for (let colors in mFuncletColors.Values)
				delete colors;
			DeleteAndNullify!(mFuncletColors);
		}
	}

	void VerifyFunction(IRFunction func)
	{
		for (let block in func.Blocks)
		{
			if (block.Terminator == null)
			{
				Fail(scope $"Basic Block in function '{func.Name}' does not have terminator!", block);
				return;
			}
		}
		if (!func.IsDeclaration)
		{
			delete mDominators;
			mDominators = new .(func);
		}
		mConvergence.Reset(func);
		mLandingPadType = null;
		mSawFrameEscape = false;
		mSiblingUnwinds.Clear();
		mScopeDeclarations.Clear();
		mDebugArguments.Clear();
		ClearColors(false);

		VisitFunction(func);
		for (let block in func.Blocks)
		{
			VisitBlock(block);
			for (let inst in block.Instructions)
			{
				VisitDebugRecords(inst);
				Visit(inst);
			}
		}
		VerifySiblingUnwinds();
		if (mConvergence.mKind == .Controlled)
			mConvergence.Verify(mDominators);
		VerifyScopeDeclarations();
	}

	static MDNode GetSubprogram(IRFunction func)
	{
		if (func.mMetadata != null)
		{
			for (let attachment in func.mMetadata)
			{
				if (attachment.mKind == (.)MDKind.Dbg)
					return (KindOf(attachment.mNode) == "DISubprogram") ? attachment.mNode : null;
			}
		}
		return null;
	}

	static bool HasStructReturn(IRFunction func) => func.mAttributes.HasParam(0, .StructRet) || func.mAttributes.HasParam(1, .StructRet);

	static bool FitsParameters(AttributeList attributes, int count)
	{
		for (int i = count; i < attributes.mParams.Count; i++)
		{
			if (attributes.mParams[i] != null)
				return false;
		}
		return true;
	}

	void VisitCallingConvention(IRFunction func)
	{
		let attributes = func.mAttributes;
		let convention = func.mCallingConv;
		const uint32 cSpirKernel = 76;
		switch (convention)
		{
		case 83: // x86_intrcc
			Check!(func.mArgs.IsEmpty || attributes.HasParam(0, .ByVal), "Calling convention parameter requires byval", func);
			return;
		case 124: // amdgpu_gfx_whole_wave
			Check!(!func.mArgs.IsEmpty && func.mArgs[0].mType.IsIntegerOf(1), "Calling convention requires first argument to be i1", func);
			Check!(!attributes.HasParam(0, .InReg), "Calling convention requires first argument to not be inreg", func);
		case 91, cSpirKernel, 104, 105, 87, 93, 88, 89, 90: // amdgpu_kernel, amdgpu_cs_chain(_preserve), amdgpu_{vs,hs,gs,ps,cs}
			if ((convention == 91) || (convention == cSpirKernel) || (convention >= 104))
				Check!(func.ReturnType.IsVoid, "Calling convention requires void return type", func);
			Check!(!HasStructReturn(func), "Calling convention does not allow sret", func);
			if (convention != cSpirKernel)
			{
				for (int i < func.mArgs.Count)
				{
					Check!(!attributes.HasParam(i, .ByVal), "Calling convention disallows byval", func);
					Check!(!attributes.HasParam(i, .Preallocated), "Calling convention disallows preallocated", func);
					Check!(!attributes.HasParam(i, .InAlloca), "Calling convention disallows inalloca", func);
					Check!(!attributes.HasParam(i, .ByRef) || (func.mArgs[i].mType.AddressSpace != mLayout.mAllocaAddressSpace),
						"Calling convention disallows stack byref", func);
				}
			}
		case CallingConv.cFast, CallingConv.cCold, 77, 71, 72: // intel_ocl_bicc, ptx_kernel, ptx_device
		default: return;
		}
		Check!(!func.FunctionType.mVarArg, "Calling convention does not support varargs or perfect forwarding!", func);
	}

	void VisitFunction(IRFunction func)
	{
		VisitGlobalValue(func);
		mHasDebugInfo = false;
		let type = func.FunctionType;
		Check!(func.mLinkage != .Common, "Functions may not have common linkage", func);
		Check!(type.NumParams == func.mArgs.Count, "# formal arguments must match # of arguments for function type!", func);
		let returnType = func.ReturnType;
		Check!(returnType.IsFirstClass || returnType.IsVoid || returnType.IsStruct, "Functions cannot return aggregate values!", func);
		Check!(!HasStructReturn(func) || returnType.IsVoid, "Invalid struct return type!", func);
		Check!(func.mAlign <= cMaxAlign, "huge alignment values are unsupported", func);
		let attributes = func.mAttributes;
		Check!(FitsParameters(attributes, type.NumParams), "Attribute after last parameter!", func);
		let isIntrinsic = func.IsIntrinsic;
		VerifyFunctionAttributes(type, attributes, func, isIntrinsic, false);
		Check!(!attributes.HasFn(.Builtin), "Attribute 'builtin' can only be applied to a callsite.", func);
		Check!(!HasAnywhere(attributes, .ElementType), "Attribute 'elementtype' can only be applied to a callsite.", func);
		Check!(!Has(attributes.mFn, "aarch64_zt0_undef"), "Attribute 'aarch64_zt0_undef' can only be applied to a callsite.");
		if (attributes.HasFn(.Naked))
		{
			for (let argument in func.mArgs)
				Check!(!argument.HasUses, "cannot use argument of naked function", argument);
		}
		{
			let wasBroken = mBroken;
			mBroken = false;
			VisitCallingConvention(func);
			let failed = mBroken;
			mBroken |= wasBroken;
			if (failed)
				return;
		}
		for (let argument in func.mArgs)
		{
			let argumentType = argument.mType;
			Check!(argumentType == type.GetParam(argument.mIndex), "Argument value does not match function argument type!", argument);
			Check!(argumentType.IsFirstClass, "Function arguments must have first-class types!", argument);
			if (!isIntrinsic)
			{
				Check!(!argumentType.IsMetadata, "Function takes metadata but isn't an intrinsic", argument);
				Check!(!IsTokenLike(argumentType), "Function takes token but isn't an intrinsic", argument);
				Check!(argumentType.mKind != .X86AMX, "Function takes x86_amx but isn't an intrinsic", argument);
			}
			if (attributes.HasParam(argument.mIndex, .SwiftError))
				VerifySwiftErrorValue(argument);
		}
		if (!isIntrinsic)
		{
			Check!(!IsTokenLike(returnType), "Function returns a token but isn't an intrinsic", func);
			Check!(returnType.mKind != .X86AMX, "Function returns a x86_amx but isn't an intrinsic", func);
		}
		VerifyFunctionMetadata(func);
		if (func.IsDeclaration)
		{
			if (func.mMetadata != null)
			{
				for (let attachment in func.mMetadata)
				{
					CheckDI!((attachment.mKind != (.)MDKind.Dbg) || !attachment.mNode.mDistinct,
						"function declaration may only have a unique !dbg attachment", func);
					Check!(attachment.mKind != (.)MDKind.Prof, "function declaration may not have a !prof attachment", func);
					VisitNode(attachment.mNode, true);
				}
			}
			Check!(func.Personality == null, "Function declaration shouldn't have a personality routine", func);
		}
		else
		{
			Check!(!isIntrinsic, "llvm intrinsics cannot be defined!", func);
			let entry = func.mFirst;
			let preds = scope List<BasicBlock>();
			entry.GetPredecessors(preds);
			Check!(preds.IsEmpty, "Entry block to function must not have predecessors!", entry);
			for (let use in entry.Uses)
			{
				if (use.mUser is BlockAddress)
					Check!(!IsConstantUsed((Constant)use.mUser), "blockaddress may not be used with the entry block!", entry);
			}
			let seen = scope HashSet<int>();
			if (func.mMetadata != null)
			{
				for (let attachment in func.mMetadata)
				{
					let node = attachment.mNode;
					bool allowLocations = false;
					switch ((MDKind)attachment.mKind)
					{
					case .Dbg:
						CheckDI!(seen.Add(attachment.mKind), "function must have a single !dbg attachment", func);
						CheckDI!(KindOf(node) == "DISubprogram", "function !dbg attachment must be a subprogram", func);
						CheckDI!(node.mDistinct, "function definition may only have a distinct !dbg attachment", func);
						CheckDI!(!mSubprograms.TryGetValue(node, let other) || (other == func), "DISubprogram attached to more than one function", func);
						mSubprograms[node] = func;
						allowLocations = true;
					case .Prof: Check!(seen.Add(attachment.mKind), "function must have a single !prof attachment", func);
					case .KCFIType: Check!(seen.Add(attachment.mKind), "function must have a single !kcfi_type attachment", func);
					default:
					}
					VisitNode(node, allowLocations);
				}
			}
		}
		if (isIntrinsic)
		{
			if (let user = FindAddressUser(func))
			{
				Fail("Invalid user of intrinsic instruction!", user);
				return;
			}
			switch (func.mIntrinsic?.mName ?? "")
			{
			case "llvm.experimental.gc.get.pointer.base":
				Check!(type.NumParams == 1, "wrong number of parameters", func);
				Check!(returnType.IsPointer, "gc.get.pointer.base must return a pointer", func);
				Check!(type.GetParam(0) == returnType, "gc.get.pointer.base operand and result must be of the same type", func);
			case "llvm.experimental.gc.get.pointer.offset":
				Check!(type.NumParams == 1, "wrong number of parameters", func);
				Check!(type.GetParam(0).IsPointer, "gc.get.pointer.offset operand must be a pointer", func);
				Check!(returnType.IsInteger, "gc.get.pointer.offset must return integer", func);
			default:
			}
		}
		let subprogram = GetSubprogram(func);
		mHasDebugInfo = subprogram != null;
		if (!mHasDebugInfo)
			return;
		let visited = scope HashSet<Metadata>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				VerifyLocation(inst, inst.GetMetadata((.)MDKind.Dbg), subprogram, visited);
				let loop = inst.GetMetadata((.)MDKind.Loop);
				if (loop != null)
				{
					for (int i = 1; i < loop.mOperands.Count; i++)
						VerifyLocation(inst, loop.mOperands[i] as MDNode, subprogram, visited);
				}
				if (mBrokenDebugInfo)
					return;
			}
		}
	}

	/// Checks that a location belongs to the function's subprogram.
	void VerifyLocation(Instruction inst, MDNode node, MDNode subprogram, HashSet<Metadata> visited)
	{
		if ((KindOf(node) != "DILocation") || !visited.Add(node))
			return;
		CheckDI!(IsLocalScope(node.GetField("scope")?.mNode), "DILocation's scope must be a DILocalScope", inst);
		let local = GetInlinedAtScope(node);
		if ((local == null) || !visited.Add(local))
			return;
		let owner = GetScopeSubprogram(local);
		if ((local != owner) && !visited.Add(owner))
			return;
		CheckDI!(owner == subprogram, "!dbg attachment points at wrong subprogram for function", inst);
	}

	/// Whether something other than a constant uses the constant, directly or not.
	static bool IsConstantUsed(Constant constant)
	{
		for (let use in constant.Uses)
		{
			let user = use.mUser as Constant;
			if ((user == null) || (user is GlobalValue) || IsConstantUsed(user))
				return true;
		}
		return false;
	}

	static bool IsAssumeLike(CallBase call)
	{
		let intrinsic = call.CalledFunction?.mIntrinsic;
		if (intrinsic == null)
			return false;
		switch (intrinsic.mName)
		{
		case "llvm.assume", "llvm.sideeffect", "llvm.pseudoprobe", "llvm.dbg.assign", "llvm.dbg.declare", "llvm.dbg.value", "llvm.dbg.label",
			"llvm.invariant.start", "llvm.invariant.end", "llvm.lifetime.start", "llvm.lifetime.end", "llvm.experimental.noalias.scope.decl",
			"llvm.objectsize", "llvm.ptr.annotation", "llvm.var.annotation":
			return true;
		default: return false;
		}
	}

	static bool IsBundleOperand(CallBase call, int operand, StringView tag)
	{
		if (call.mBundles != null)
		{
			for (let bundle in call.mBundles)
			{
				if ((bundle.mTag == tag) && (operand >= bundle.mBegin) && (operand < bundle.mBegin + bundle.mCount))
					return true;
			}
		}
		return false;
	}

	/// A user that does something else with an intrinsic than calling it, or null.
	static User FindAddressUser(IRFunction func)
	{
		for (let use in func.Uses)
		{
			let call = use.mUser as CallBase;
			if (call == null)
			{
				let opcode = OpcodeOf(use.mUser);
				bool isHarmless = (opcode == .BitCast) || (opcode == .AddrSpaceCast);
				if (isHarmless)
				{
					for (let castUse in use.mUser.Uses)
						isHarmless &= (castUse.mUser is CallBase) && IsAssumeLike((CallBase)castUse.mUser);
				}
				if (isHarmless)
					continue;
				return use.mUser;
			}
			if (IsAssumeLike(call))
				continue;
			let index = use.OperandIndex;
			let isCallee = (index == call.NumOperands - 1) && (call.mFunctionType == func.FunctionType);
			if (!isCallee && !IsBundleOperand(call, index, "clang.arc.attachedcall"))
				return call;
		}
		return null;
	}

	void VisitBlock(BasicBlock block)
	{
		mConvergence.VisitBlock();
		if (block.mFirst.mOpcode != .PHI)
			return;
		let preds = scope List<BasicBlock>();
		block.GetPredecessors(preds);
		let counts = scope Dictionary<BasicBlock, int>();
		for (let pred in preds)
		{
			counts.TryAdd(pred, 0);
			counts[pred]++;
		}
		let left = scope Dictionary<BasicBlock, int>();
		let values = scope Dictionary<BasicBlock, Value>();
		for (var inst = block.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
		{
			let phi = (PHINode)inst;
			Check!(phi.NumIncoming == preds.Count, "PHINode should have one entry for each predecessor of its parent basic block!", phi);
			left.Clear();
			values.Clear();
			for (let entry in counts)
				left[entry.key] = entry.value;
			for (int i < phi.NumIncoming)
			{
				let incoming = phi.GetIncomingBlock(i);
				Check!(values.TryAdd(incoming, phi.GetIncomingValue(i)) || (values[incoming] == phi.GetIncomingValue(i)),
					"PHI node has multiple entries for the same basic block with different incoming values!", phi);
				Check!(left.TryGetValue(incoming, let count) && (count > 0), "PHI node entries do not match predecessors!", phi);
				left[incoming] = count - 1;
			}
		}
	}

	void VisitTerminator(Instruction inst)
	{
		Check!(inst == inst.mParent.Terminator, "Terminator found in the middle of a basic block!", inst.mParent);
		VisitCommon(inst);
	}

	void VisitReturn(Instruction inst)
	{
		let returnType = inst.Func.ReturnType;
		if (returnType.IsVoid)
			Check!(inst.NumOperands == 0, "Found return instr that returns non-void in Function of void return type!", inst);
		else
			Check!((inst.NumOperands == 1) && (inst.GetOperand(0).mType == returnType), "Function return type does not match operand type of return inst!", inst);
		VisitTerminator(inst);
	}

	void VisitSwitch(Instruction inst)
	{
		let seen = scope HashSet<Value>();
		for (int i = 2; i < inst.NumOperands; i += 2)
		{
			let value = inst.GetOperand(i);
			Check!(value is ConstantInt, "Case value is not a constant integer.", inst);
			Check!(value.mType == inst.GetOperand(0).mType, "Switch constants must all be same type as switch value!", inst);
			Check!(seen.Add(value), "Duplicate integer as switch case", inst);
		}
		VisitTerminator(inst);
	}

	/// What every instruction has to follow, whatever its opcode.
	void VisitCommon(Instruction inst)
	{
		let block = inst.mParent;
		let func = block.mFunc;
		for (let use in inst.Uses)
		{
			let user = use.mUser as Instruction;
			Check!((user != inst) || (inst.mOpcode == .PHI) || !mDominators.IsReachable(block), "Only PHI nodes may reference their own value!", inst);
		}
		Check!(!inst.mType.IsVoid || !inst.HasName, "Instruction has a name, but provides a void value!", inst);
		Check!(inst.mType.IsVoid || inst.mType.IsFirstClass, "Instruction returns a non-scalar type!", inst);
		Check!(!inst.mType.IsMetadata || (inst.mOpcode == .Call) || (inst.mOpcode == .Invoke), "Invalid use of metadata!", inst);
		for (let use in inst.Uses)
		{
			let user = use.mUser as Instruction;
			Check!(user != null, "Use of instruction is not an instruction!", inst);
			Check!(user.mParent != null, "Instruction referencing instruction not embedded in a basic block!", inst);
		}
		let call = inst as CallBase;
		for (int i < inst.NumOperands)
		{
			let operand = inst.GetOperand(i);
			Check!(operand != null, "Instruction has null operand!", inst);
			Check!(operand.mType.IsFirstClass, "Instruction operands must be first-class values!", inst);
			let isCallee = (call != null) && (i == inst.NumOperands - 1);
			if (let used = operand as IRFunction)
			{
				if (used.IsIntrinsic)
				{
					let isAttached = (call != null) && IsBundleOperand(call, i, "clang.arc.attachedcall");
					Check!(isCallee || isAttached, "Cannot take the address of an intrinsic!", inst);
					Check!(isAttached || (inst.mOpcode == .Call) || (inst.mOpcode == .CallBr) || CanBeInvoked(used),
						"Cannot invoke an intrinsic other than donothing, patchpoint, statepoint, coro_resume, coro_destroy, clang.arc.attachedcall or wasm.(re)throw", inst);
				}
				Check!(used.mModule == mModule, "Referencing function in another module!", inst);
			}
			else if (let target = operand as BasicBlock)
				Check!(target.mFunc == func, "Referring to a basic block in another function!", inst);
			else if (let argument = operand as Argument)
				Check!(argument.mFunc == func, "Referring to an argument in another function!", inst);
			else if (let global = operand as GlobalValue)
				Check!(global.mModule == mModule, "Referencing global in another module!", inst);
			else if (let used = operand as Instruction)
			{
				Check!(used.Func == func, "Referring to an instruction in another function!", inst);
				let isInvalidInvoke = (used.mOpcode == .Invoke) && (used.GetSuccessor(0) == used.GetSuccessor(1));
				if (isInvalidInvoke || ((inst.mOpcode != .PHI) && (used.mParent == block) && used.ComesBefore(inst)))
					continue;
				if (!mDominators.Dominates(used, inst.mOperands + i))
					Fail("Instruction does not dominate all uses!", used);
			}
			else if (operand is InlineAsm)
				Check!(isCallee, "Cannot take the address of an inline asm!", inst);
			else if (let constant = operand as Constant)
				VisitConstantsRecursively(constant);
		}
		VisitInstructionMetadata(inst);
	}

	static bool CanBeInvoked(IRFunction func)
	{
		if (func.mIntrinsic == null)
			return false;
		switch (func.mIntrinsic.mName)
		{
		case "llvm.donothing", "llvm.seh.try.begin", "llvm.seh.try.end", "llvm.seh.scope.begin", "llvm.seh.scope.end", "llvm.coro.resume",
			"llvm.coro.destroy", "llvm.coro.await.suspend.void", "llvm.coro.await.suspend.bool", "llvm.coro.await.suspend.handle",
			"llvm.experimental.patchpoint.void", "llvm.experimental.patchpoint", "llvm.fake.use", "llvm.experimental.gc.statepoint",
			"llvm.wasm.throw", "llvm.wasm.rethrow":
			return true;
		default: return false;
		}
	}

	// Constants

	void VisitConstantsRecursively(Constant entry)
	{
		if ((entry.NumOperands == 0) || !mVisitedConstants.Add(entry))
			return;
		let stack = scope List<Constant>()..Add(entry);
		while (!stack.IsEmpty)
		{
			let constant = stack.PopBack();
			if (let expr = constant as ConstantExpr)
			{
				let from = expr.GetOperand(0).mType;
				if (expr.mOpcode == .BitCast)
				{
					if (!IsValidBitCast(from, expr.mType))
						Fail("Invalid bitcast", expr);
				}
				else if (expr.mOpcode == .PtrToAddr)
					CheckPtrToAddr(from, expr.mType, expr);
			}
			if (constant is ConstantPtrAuth)
				VisitPtrAuth(constant);
			if (let global = constant as GlobalValue)
			{
				Check!(global.mModule == mModule, "Referencing global in another module!", entry);
				continue;
			}
			for (int i < constant.NumOperands)
			{
				let operand = constant.GetOperand(i) as Constant;
				if ((operand != null) && mVisitedConstants.Add(operand))
					stack.Add(operand);
			}
		}
	}

	/// Operands: pointer, key, discriminator, address discriminator, deactivation symbol.
	void VisitPtrAuth(Constant auth)
	{
		Check!(auth.GetOperand(0).mType.IsPointer, "signed ptrauth constant base pointer must have pointer type");
		Check!(auth.mType == auth.GetOperand(0).mType, "signed ptrauth constant must have same type as its base pointer");
		Check!(auth.GetOperand(1).mType.IsIntegerOf(32), "signed ptrauth constant key must be i32 constant integer");
		Check!(auth.GetOperand(3).mType.IsPointer, "signed ptrauth constant address discriminator must be a pointer");
		Check!(auth.GetOperand(2).mType.IsIntegerOf(64), "signed ptrauth constant discriminator must be i64 constant integer");
		Check!(auth.GetOperand(4).mType.IsPointer, "signed ptrauth constant deactivation symbol must be a pointer");
		Check!((auth.GetOperand(4) is GlobalValue) || ((Constant)auth.GetOperand(4)).IsNullValue,
			"signed ptrauth constant deactivation symbol must be a global value or null");
	}

	void VerifyFrameRecoverIndices()
	{
		for (let entry in mFrameEscapes)
			Check!(entry.value.mRecovered <= entry.value.mEscaped,
				"all indices passed to llvm.localrecover must be less than the number of arguments passed to llvm.localescape in the parent function", entry.key);
	}

	void VerifyDeoptimizeCallingConvs()
	{
		IRFunction first = null;
		for (let func in mModule.mFunctions)
		{
			if ((func.mIntrinsic == null) || (func.mIntrinsic.mName != "llvm.experimental.deoptimize"))
				continue;
			if (first == null)
				first = func;
			Check!(first.mCallingConv == func.mCallingConv, "All llvm.experimental.deoptimize declarations must have the same calling convention", first);
		}
	}
}
