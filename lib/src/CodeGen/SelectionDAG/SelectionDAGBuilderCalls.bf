// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.cpp (calls)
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
	/// Whether a call can be a tail call as far as the IR says. The target decides about the rest.
	bool CanTailCall(CallBase call)
	{
		// Attributes do not hinder musttail.
		if (!call.IsMustTailCall && (call.Func.GetFnAttribute("disable-tail-calls")?.mString == "true"))
			return false;
		// We can't tail call inside a function with a swifterror argument. Lowering
		// does not support this yet. It would have to move into the swifterror
		// register before the call.
		if (mSwiftError.mArgument != null)
			return false;
		return CodeGenAnalysis.IsInTailCallPosition(call, TLI);
	}

	void LowerCallTo(CallBase call, SDValue callee, bool isTailCall, BasicBlock ehPad = null)
	{
		let info = scope CallLoweringInfo(mDAG);
		var isTailCall;
		if (isTailCall)
			isTailCall = CanTailCall(call);
		Value swiftError = null;
		for (int i < call.mNumArgs)
		{
			let arg = call.GetOperand(i);
			if (arg.mType.IsEmptyType)
				continue;
			var entry = ArgListEntry(GetValue(arg), arg.mType, arg);
			entry.SetAttributes(call, i);
			if (entry.mIsSwiftError && TLI.SupportSwiftError)
			{
				swiftError = arg;
				// We find the virtual register for the actual swifterror argument. Instead of using the Value, we use the virtual register instead.
				entry.mNode = mDAG.GetRegister(mSwiftError.GetUse(call, mFuncInfo.mBlock, arg), TLI.GetPointerTy(Layout));
			}
			info.mArgs.Add(entry);
			// The memory of a result cannot be one that lives in this frame.
			if (entry.mIsSRet && (arg is Instruction))
				isTailCall = false;
		}
		if (call.mBundles != null)
		{
			for (let bundle in call.mBundles)
			{
				if (bundle.mTag == "preallocated")
					info.mIsPreallocated = true;
				else if ((bundle.mTag == "kcfi") && call.IsIndirectCall)
					info.mCFIType = (ConstantInt)call.GetOperand(bundle.mBegin);
				else if (bundle.mTag == "cfguardtarget")
				{
					let target = call.GetOperand(bundle.mBegin);
					var entry = ArgListEntry(GetValue(target), target.mType, target);
					entry.mIsCFGuardTarget = true;
					info.mArgs.Add(entry);
				}
				else if ((bundle.mTag == "convergencectrl") || (bundle.mTag == "deactivation-symbol"))
					CodeGenError.Fatal(scope $"operand bundle '{bundle.mTag}' in the code generator");
			}
		}
		info.mLoc = Loc;
		info.mChain = GetRoot();
		info.SetCallee(call.mType, call.mFunctionType, callee, call);
		info.mIsTailCall = isTailCall;
		info.mIsConvergent = call.IsConvergent;
		let lowered = LowerInvokable(info, ehPad);
		var result = lowered.result;
		if (result.IsValid)
		{
			result = LowerRangeToAssertZExt(call, result);
			result = LowerNoFPClassToAssertNoFPClass(call, result);
			SetValue(call, result);
		}
		// The new value comes back after the results.
		if (swiftError != null)
			mDAG.SetRoot(mDAG.GetCopyToReg(lowered.chain, info.mLoc, mSwiftError.GetDef(call, mFuncInfo.mBlock, swiftError), info.mInValues.Back));
	}

	SDValue LowerNoFPClassToAssertNoFPClass(CallBase call, SDValue value)
	{
		let classes = call.RetNoFPClass;
		if (classes == .None)
			return value;
		let loc = Loc;
		let test = mDAG.GetTargetConstant((uint64)classes.Underlying, .(), MVT.i32);
		if (value.Opcode != ISD.MERGE_VALUES)
			return mDAG.GetNode(ISD.AssertNoFPClass, loc, value.Type, value, test);
		let parts = scope List<SDValue>();
		for (int i < value.NumOperands)
			parts.Add(mDAG.GetNode(ISD.AssertNoFPClass, loc, value[i].Type, value[i], test));
		return mDAG.GetMergeValues(parts, loc);
	}

	/// Marks where a call begins that can unwind to a block.
	SDValue LowerStartEH(SDValue chain, BasicBlock ehPad, out MCSymbol beginLabel)
	{
		beginLabel = MF.mContext.CreateTempSymbol();
		// For SjLj, keep track of which landing pads go with which invokes so as to maintain the ordering of pads in the LSDA.
		let callSite = mFuncInfo.mCurrentCallSite;
		if (callSite != 0)
		{
			MF.mCallSiteBeginLabels[beginLabel] = callSite;
			let pad = mFuncInfo.GetBlock(ehPad);
			if (!mLandingPadToCallSites.TryGetValue(pad, var sites))
				mLandingPadToCallSites[pad] = sites = new List<int>();
			sites.Add(callSite);
			mFuncInfo.mCurrentCallSite = 0;
		}
		return mDAG.GetEHLabel(Loc, chain, beginLabel);
	}

	/// The invoke may be null if the function has no funclets.
	SDValue LowerEndEH(SDValue chain, CallBase invoke, BasicBlock ehPad, MCSymbol beginLabel)
	{
		let endLabel = MF.mContext.CreateTempSymbol();
		let result = mDAG.GetEHLabel(Loc, chain, endLabel);
		// Inform MachineModuleInfo of range.
		// There is a platform (e.g. wasm) that uses funclet style IR but does not actually use outlined funclets and their LSDA info style.
		if (MF.mHasEHFunclets && (MF.mWinEHInfo != null))
		{
			MF.mWinEHInfo.AddIPToStateRange(invoke, beginLabel, endLabel);
			return result;
		}
		let pad = MF.GetLandingPad(mFuncInfo.GetBlock(ehPad));
		pad.mRanges.Add((beginLabel, endLabel));
		return result;
	}

	/// The chain is missing after a tail call.
	(SDValue result, SDValue chain) LowerInvokable(CallLoweringInfo info, BasicBlock ehPad = null)
	{
		MCSymbol beginLabel = null;
		if (ehPad != null)
		{
			// Both PendingLoads and PendingExports have to be before the label, since they may have to be there on the unwind path.
			mDAG.SetRoot(LowerStartEH(GetControlRoot(), ehPad, out beginLabel));
			info.mChain = GetRoot();
		}
		var result = TLI.LowerCallTo(info);
		if (!result.chain.IsValid)
		{
			// The values that are exported are not needed after the function.
			mHasTailCall = true;
			mPendingExports.Clear();
		}
		else
			mDAG.SetRoot(result.chain);
		if (ehPad != null)
		{
			mDAG.SetRoot(LowerEndEH(GetRoot(), ((info.mCall != null) && (info.mCall.mOpcode == .Invoke)) ? info.mCall : null, ehPad, beginLabel));
			result.chain = GetRoot();
		}
		return result;
	}

	void VisitCall(CallBase call)
	{
		if (call.IsInlineAsm)
		{
			VisitInlineAsm(call);
			return;
		}
		let func = call.CalledFunction;
		if (func != null)
		{
			for (let name in StringView[?]("dontcall-error", "dontcall-warn"))
			{
				if (func.HasFnAttribute(name) && (name == "dontcall-error"))
					CodeGenError.Fatal(scope $"call to '{func.Name}' declared with 'error' attribute: {func.GetFnAttribute(name).mString}");
			}
			if ((func.mIntrinsic != null) && func.IsDeclaration)
			{
				VisitIntrinsicCall(call);
				return;
			}
			if (!call.IsNoBuiltin && !func.mLinkage.IsLocal && !func.Name.IsEmpty && mLibInfo.GetLibFunc(func, let known) && mLibInfo.Has(known) &&
				VisitLibraryCall(call, known))
				return;
		}
		if (call.GetOperandBundle("ptrauth") != null)
			CodeGenError.Fatal("operand bundle 'ptrauth' in the code generator");
		FailForInvalidBundles(call, "calls", "deopt", "funclet", "cfguardtarget", "preallocated", "clang.arc.attachedcall", "kcfi", "convergencectrl", "deactivation-symbol");
		let callee = GetValue(call.Callee);
		if (call.GetOperandBundle("deopt") != null)
		{
			LowerCallSiteWithDeoptBundle(call, callee, null);
			return;
		}
		LowerCallTo(call, callee, call.IsTailCall);
	}

	// Functions of the C library

	/// Replaces a call with nodes, if there are some for the function. All of these are in TargetLibraryInfo::hasOptimizedCodeGen.
	bool VisitLibraryCall(CallBase call, LibFunc known)
	{
		switch (known)
		{
		case .Bcmp, .Memcmp: return VisitMemCmpBCmpCall(call);
		case .Copysign, .Copysignf, .Copysignl:
			// The verifier of prototypes has checked the arguments already.
			if (!call.OnlyReadsMemory())
				return false;
			let magnitude = GetValue(call.GetOperand(0));
			let sign = GetValue(call.GetOperand(1));
			SetValue(call, mDAG.GetNode(ISD.FCOPYSIGN, Loc, magnitude.Type, magnitude, sign));
			return true;
		case .Fabs, .Fabsf, .Fabsl: return VisitFloatCall(call, ISD.FABS);
		case .Sin, .Sinf, .Sinl: return VisitFloatCall(call, ISD.FSIN);
		case .Cos, .Cosf, .Cosl: return VisitFloatCall(call, ISD.FCOS);
		case .Tan, .Tanf, .Tanl: return VisitFloatCall(call, ISD.FTAN);
		case .Asin, .Asinf, .Asinl: return VisitFloatCall(call, ISD.FASIN);
		case .Acos, .Acosf, .Acosl: return VisitFloatCall(call, ISD.FACOS);
		case .Atan, .Atanf, .Atanl: return VisitFloatCall(call, ISD.FATAN);
		case .Atan2, .Atan2f, .Atan2l: return VisitFloatCall(call, ISD.FATAN2);
		case .Sinh, .Sinhf, .Sinhl: return VisitFloatCall(call, ISD.FSINH);
		case .Cosh, .Coshf, .Coshl: return VisitFloatCall(call, ISD.FCOSH);
		case .Tanh, .Tanhf, .Tanhl: return VisitFloatCall(call, ISD.FTANH);
		case .Sqrt, .Sqrtf, .Sqrtl, .SqrtFinite, .SqrtfFinite, .SqrtlFinite: return VisitFloatCall(call, ISD.FSQRT);
		case .Log2, .Log2f, .Log2l: return VisitFloatCall(call, ISD.FLOG2);
		case .Exp2, .Exp2f, .Exp2l: return VisitFloatCall(call, ISD.FEXP2);
		case .Exp10, .Exp10f, .Exp10l: return VisitFloatCall(call, ISD.FEXP10);
		case .Ldexp, .Ldexpf, .Ldexpl: return VisitFloatCall(call, ISD.FLDEXP);
		case .Mempcpy: return VisitMemPCpyCall(call);
		case .Memchr:
			let source = GetValue(call.GetOperand(0));
			let result = mDAG.mTSI.EmitTargetCodeForMemchr(mDAG, Loc, mDAG.Root, source, GetValue(call.GetOperand(1)), GetValue(call.GetOperand(2)), .(call.GetOperand(0)));
			return FinishStringCall(call, result, false, false);
		case .Strcpy, .Stpcpy:
			let root = GetRoot();
			let result = mDAG.mTSI.EmitTargetCodeForStrcpy(mDAG, Loc, root, GetValue(call.GetOperand(0)), GetValue(call.GetOperand(1)), .(call.GetOperand(0)), .(call.GetOperand(1)),
				known == .Stpcpy, call);
			if (!result.result.IsValid)
				return false;
			SetValue(call, result.result);
			mDAG.SetRoot(result.chain);
			return true;
		case .Strcmp:
			return FinishStringCall(call, mDAG.mTSI.EmitTargetCodeForStrcmp(mDAG, Loc, mDAG.Root, GetValue(call.GetOperand(0)), GetValue(call.GetOperand(1)),
				.(call.GetOperand(0)), .(call.GetOperand(1))), true, true);
		case .Strlen: return FinishStringCall(call, mDAG.mTSI.EmitTargetCodeForStrlen(mDAG, Loc, mDAG.Root, GetValue(call.GetOperand(0)), call), true, false);
		case .Strnlen:
			return FinishStringCall(call, mDAG.mTSI.EmitTargetCodeForStrnlen(mDAG, Loc, mDAG.Root, GetValue(call.GetOperand(0)), GetValue(call.GetOperand(1)),
				.(call.GetOperand(0))), true, false);
		default: return false;
		}
	}

	/// Uses what the target made for a function that only reads memory.
	bool FinishStringCall(CallBase call, (SDValue result, SDValue chain) made, bool isInteger, bool isSigned)
	{
		if (!made.result.IsValid)
			return false;
		if (isInteger)
			ProcessIntegerCallValue(call, made.result, isSigned);
		else
			SetValue(call, made.result);
		mPendingLoads.Add(made.chain);
		return true;
	}

	void ProcessIntegerCallValue(CallBase call, SDValue value, bool isSigned) =>
		SetValue(call, mDAG.GetExtOrTrunc(isSigned, value, Loc, TLI.GetValueType(Layout, call.mType, true)));

	bool VisitFloatCall(CallBase call, int32 opcode)
	{
		// One that sets errno has to stay.
		if (!call.OnlyReadsMemory() || call.IsStrictFP)
			return false;
		let first = GetValue(call.GetOperand(0));
		if (call.mNumArgs == 1)
			SetValue(call, mDAG.GetNode(opcode, Loc, first.Type, first, FlagsOf(call)));
		else
			SetValue(call, mDAG.GetNode(opcode, Loc, first.Type, first, GetValue(call.GetOperand(1)), FlagsOf(call)));
		return true;
	}

	bool VisitMemPCpyCall(CallBase call)
	{
		let dest = GetValue(call.GetOperand(0));
		let source = GetValue(call.GetOperand(1));
		var size = GetValue(call.GetOperand(2));
		let alignment = Math.Min(Math.Max(mDAG.InferPtrAlign(dest), 1), Math.Max(mDAG.InferPtrAlign(source), 1));
		let loc = Loc;
		// This cannot be a tail call since the address still has to be computed.
		let copy = mDAG.GetMemcpy(GetMemoryRoot(), loc, dest, source, size, alignment, false, false, null, null, .(call.GetOperand(0)), .(call.GetOperand(1)), AAMDNodes(call));
		mDAG.SetRoot(copy);
		size = mDAG.GetSExtOrTrunc(size, loc, dest.Type);
		SetValue(call, mDAG.GetMemBasePlusOffset(dest, size, loc));
		return true;
	}

	/// Loads what memcmp compares, or folds it if it is constant.
	SDValue GetMemCmpLoad(Value pointer, MVT type)
	{
		if (let constant = pointer as Constant)
		{
			let context = constant.mType.mContext;
			var loadType = context.GetInt(type.ScalarBits);
			if (type.IsVector)
				loadType = context.GetVector(loadType, (.)type.Count);
			if (let folded = ConstantFolding.ConstantFoldLoadFromConstPtr(constant, loadType, Layout))
				return GetValue(folded);
		}
		let isConstant = PointsToConstantMemory(.GetBeforeOrAfter(pointer));
		let root = isConstant ? mDAG.EntryNode : mDAG.Root;
		let address = GetValue(pointer);
		let load = mDAG.GetLoad(type, Loc, root, address, .(pointer), 1);
		if (!isConstant)
			mPendingLoads.Add(load.GetValue(1));
		return load;
	}

	bool VisitMemCmpBCmpCall(CallBase call)
	{
		let lhs = call.GetOperand(0), rhs = call.GetOperand(1), size = call.GetOperand(2);
		let sizeNode = GetValue(size).mNode as ConstantSDNode;
		if ((sizeNode != null) && (sizeNode.ZExtValue == 0))
		{
			SetValue(call, mDAG.GetConstant(0, Loc, TLI.GetValueType(Layout, call.mType, true)));
			return true;
		}
		if (FinishStringCall(call, mDAG.mTSI.EmitTargetCodeForMemcmp(mDAG, Loc, mDAG.Root, GetValue(lhs), GetValue(rhs), GetValue(size), call), true, true))
			return true;

		// memcmp(S1,S2,2) != 0 -> (*(short*)LHS != *(short*)RHS) != 0, and the same for others.
		if ((sizeNode == null) || !ValueTracking.IsOnlyUsedInZeroEqualityComparison(call))
			return false;
		let bits = (int)sizeNode.ZExtValue * 8;
		MVT type;
		switch (bits)
		{
		case 16: type = .i16;
		case 32: type = .i32;
		case 64, 128, 256:
			type = TLI.HasFastEqualityCompare(bits);
			if ((type == .Invalid) || !TLI.IsTypeLegal(type) || !TLI.AllowsMisalignedMemoryAccesses(type, rhs.mType.AddressSpace, 1, .None, ?) ||
				!TLI.AllowsMisalignedMemoryAccesses(type, lhs.mType.AddressSpace, 1, .None, ?))
				return false;
		default: return false;
		}
		var loadL = GetMemCmpLoad(lhs, type);
		var loadR = GetMemCmpLoad(rhs, type);
		if (type.IsVector)
		{
			let integerVT = EVT.Integer(type.Bits);
			loadL = mDAG.GetBitcast(integerVT, loadL);
			loadR = mDAG.GetBitcast(integerVT, loadR);
		}
		ProcessIntegerCallValue(call, mDAG.GetSetCC(Loc, MVT.i1, loadL, loadR, .SETNE), false);
		return true;
	}
}
