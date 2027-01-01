// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.{h,cpp}
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Turns the instructions of a block into a graph.
class SelectionDAGBuilder
{
	/// More loads or stores than this without a token factor would make the graph too wide.
	const int cMaxParallelChains = 64;
	/// Numbers below this belong to arguments and other nodes without an instruction.
	public const int32 cLowestOrder = 1;

	public readonly SelectionDAG mDAG;
	public readonly FunctionLoweringInfo mFuncInfo;
	public readonly SwitchLowering mSwitch ~ delete _;
	public AAResults mAA;
	public AssumptionCache mAC;
	public TargetLibraryInfo mLibInfo;
	public TargetTransformInfo mTTI;

	/// The instruction that is being lowered, or null.
	Instruction mCurInst;
	/// Its place in the function. Schedulers keep nodes in this order if they can.
	public int32 mOrder = cLowestOrder;
	/// The nodes for values of this block.
	Dictionary<Value, SDValue> mNodeMap = new .() ~ delete _;
	/// Arguments without a use, which only debug info may need.
	Dictionary<Value, SDValue> mUnusedArgNodeMap = new .() ~ delete _;
	/// Chains that the next root has to depend on: loads, copies to registers for other blocks, and constrained operations.
	public List<SDValue> mPendingLoads = new .() ~ delete _;
	public List<SDValue> mPendingExports = new .() ~ delete _;
	List<SDValue> mPendingConstrainedFP = new .() ~ delete _;
	List<SDValue> mPendingConstrainedFPStrict = new .() ~ delete _;
	/// The block ended with a tail call, so the return after it needs no code.
	public bool mHasTailCall;
	/// Call site numbers of landing pads for the SjLj model.
	public Dictionary<MachineBasicBlock, List<int>> mLandingPadToCallSites = new .() ~ DeleteDictionaryAndValues!(_);

	public TargetLowering TLI => mDAG.mTLI;
	public DataLayout Layout => mDAG.mDataLayout;
	public MachineFunction MF => mDAG.mMF;
	/// Where nodes for the current instruction come from.
	public SDLoc Loc => .(mCurInst, mOrder);
	/// Belongs to the selector.
	public SwiftErrorValueTracking mSwiftError;

	public this(SelectionDAG dag, FunctionLoweringInfo funcInfo)
	{
		mDAG = dag;
		mFuncInfo = funcInfo;
		mSwitch = new .(funcInfo);
		mSwitch.mAddSuccessor = new (source, dest, probability) => { AddSuccessorWithProb(source, dest, probability); };
	}

	/// Forgets what belongs to one block.
	public void Clear()
	{
		mNodeMap.Clear();
		mUnusedArgNodeMap.Clear();
		mPendingLoads.Clear();
		mPendingExports.Clear();
		mPendingConstrainedFP.Clear();
		mPendingConstrainedFPStrict.Clear();
		mCurInst = null;
		mHasTailCall = false;
		mOrder = cLowestOrder;
	}

	// Roots

	/// Makes the root depend on chains that wait.
	SDValue UpdateRoot(List<SDValue> pending)
	{
		var root = mDAG.Root;
		if (pending.IsEmpty)
			return root;
		if (root.Opcode != ISD.EntryToken)
		{
			// The root may be the chain of one of them already.
			bool isKnown = false;
			for (let chain in pending)
			{
				if (chain.mNode[0] == root)
				{
					isKnown = true;
					break;
				}
			}
			if (!isKnown)
				pending.Add(root);
		}
		root = (pending.Count == 1) ? pending[0] : mDAG.GetTokenFactor(Loc, pending);
		mDAG.SetRoot(root);
		pending.Clear();
		return root;
	}

	/// A root for operations that may only follow loads, for example other stores.
	SDValue GetMemoryRoot() => UpdateRoot(mPendingLoads);

	SDValue GetFPOperationRoot(ExceptionBehavior behavior)
	{
		// Operations with another behavior have to stay in order with this one.
		if (behavior == .Strict)
		{
			if (!mPendingConstrainedFP.IsEmpty)
				UpdateRoot(mPendingConstrainedFP);
		}
		else if (!mPendingConstrainedFPStrict.IsEmpty)
			UpdateRoot(mPendingConstrainedFPStrict);
		return mDAG.Root;
	}

	/// A root for operations with side effects.
	public SDValue GetRoot()
	{
		mPendingLoads.AddRange(mPendingConstrainedFP);
		mPendingLoads.AddRange(mPendingConstrainedFPStrict);
		mPendingConstrainedFP.Clear();
		mPendingConstrainedFPStrict.Clear();
		return GetMemoryRoot();
	}

	/// A root for the end of the block.
	public SDValue GetControlRoot()
	{
		mPendingExports.AddRange(mPendingConstrainedFPStrict);
		mPendingConstrainedFPStrict.Clear();
		return UpdateRoot(mPendingExports);
	}

	// Values

	public void SetValue(Value value, SDValue node)
	{
		Runtime.Assert(mNodeMap.TryAdd(value, node), "a value was lowered twice");
	}

	public void SetUnusedArgValue(Value value, SDValue node) => mUnusedArgNodeMap[value] = node;

	bool FindValue(Value value, out SDValue node) => mNodeMap.TryGetValue(value, out node) && node.IsValid;

	/// The value in the registers that other blocks put it into. Null if it has none.
	SDValue GetCopyFromRegs(Value value, IRType type)
	{
		if (!mFuncInfo.mValueMap.TryGetValue(value, let register))
			return default;
		let registers = scope RegsForValue(TLI, Layout, register, type, null);
		var chain = mDAG.EntryNode;
		let result = registers.GetCopyFromRegs(mDAG, mFuncInfo, Loc, ref chain, null, value);
		ResolveDanglingDebugInfo(value, result);
		return result;
	}

	/// The node for a value, made now if need be.
	public SDValue GetValue(Value value)
	{
		if (FindValue(value, let known))
			return known;
		// This has to come first: for an instruction of another block, the register is the only place that has the value.
		let copy = GetCopyFromRegs(value, value.mType);
		if (copy.IsValid)
			return copy;
		let result = GetValueImpl(value);
		mNodeMap[value] = result;
		ResolveDanglingDebugInfo(value, result);
		return result;
	}

	/// The same for a value that is about to get a register.
	public SDValue GetNonRegisterValue(Value value)
	{
		if (FindValue(value, let known))
		{
			// Constants of several blocks should not have the place of one use.
			if ((known.mNode is ConstantSDNode) || (known.mNode is ConstantFPSDNode))
				known.mNode.mDebugLoc = null;
			return known;
		}
		let result = GetValueImpl(value);
		mNodeMap[value] = result;
		ResolveDanglingDebugInfo(value, result);
		return result;
	}

	SDValue Zero(EVT type) => type.IsFloatingPoint ? mDAG.GetConstantFP(0.0, Loc, type) : mDAG.GetConstant(0, Loc, type);

	SDValue GetValueImpl(Value value)
	{
		if (let constant = value as Constant)
			return GetConstantValue(constant);
		if (let alloca = value as AllocaInst)
		{
			if (mFuncInfo.mStaticAllocaMap.TryGetValue(alloca, let index))
				return mDAG.GetFrameIndex(index, TLI.GetValueType(Layout, alloca.mType));
		}
		if (let inst = value as Instruction)
		{
			// Blocks are lowered in an order in which this only happens for unreachable definitions.
			let register = mFuncInfo.InitializeRegForValue(inst);
			let registers = scope RegsForValue(TLI, Layout, register, inst.mType, null);
			var chain = mDAG.EntryNode;
			return registers.GetCopyFromRegs(mDAG, mFuncInfo, Loc, ref chain, null, value);
		}
		if (let metadata = value as MetadataAsValue)
			return mDAG.GetMDNode((MDNode)metadata.mMetadata);
		if (let block = value as BasicBlock)
			return mDAG.GetBasicBlock(mFuncInfo.GetBlock(block));
		CodeGenError.Fatal(scope $"no register for the value '{value}'");
	}

	SDValue GetConstantValue(Constant constant)
	{
		let type = TLI.GetValueType(Layout, constant.mType, true);
		if (let integer = constant as ConstantInt)
			return mDAG.GetConstant(integer.mValue, Loc, type);
		if (let global = constant as GlobalValue)
			return mDAG.GetGlobalAddress(global, Loc, type);
		if (constant is ConstantPtrAuth)
			return mDAG.GetNode(ISD.PtrAuthGlobalAddress, Loc, type, GetValue(constant.GetOperand(0)), GetValue(constant.GetOperand(1)), GetValue(constant.GetOperand(3)),
				GetValue(constant.GetOperand(2)));
		if (constant is ConstantPointerNull)
			return mDAG.GetConstant(0, Loc, type);
		if (let float = constant as ConstantFP)
			return mDAG.GetConstantFP(float.mValue, Loc, type);
		if ((constant is UndefValue) && !constant.mType.IsAggregate)
			return (constant is PoisonValue) ? mDAG.GetPoison(type) : mDAG.GetUndef(type);
		if (let expr = constant as ConstantExpr)
		{
			Visit(expr.mOpcode, expr);
			return mNodeMap[expr];
		}
		if (constant is GlobalWrapper)
			return GetValue(constant.GetOperand(0));
		if (let address = constant as BlockAddress)
			return mDAG.GetBlockAddress(address, type);

		if (constant.mType.IsAggregate && ((constant is ConstantAggregateZero) || (constant is UndefValue)))
		{
			let types = scope List<EVT>();
			CodeGenAnalysis.ComputeValueVTs(TLI, Layout, constant.mType, types);
			if (types.IsEmpty)
				return default;
			let values = scope List<SDValue>(types.Count);
			for (let elementVT in types)
				values.Add((constant is UndefValue) ? mDAG.GetUndef(elementVT) : Zero(elementVT));
			return mDAG.GetMergeValues(values, Loc);
		}
		if (constant.mType.IsAggregate)
		{
			// Nested aggregates have several values.
			let values = scope List<SDValue>();
			let count = constant.mType.IsStruct ? constant.mType.mContained.Count : (int)constant.mType.NumElements;
			for (int i < count)
			{
				let node = GetValue(constant.GetElement(i)).mNode;
				if (node == null)
					continue;
				for (int result < node.NumValues)
					values.Add(.(node, (.)result));
			}
			return mDAG.GetMergeValues(values, Loc);
		}

		if (constant is ConstantAggregateZero)
			return mDAG.GetSplat(type, Loc, Zero(TLI.GetValueType(Layout, constant.mType.ElementType)));
		if (let splat = constant as ConstantSplat)
			return mDAG.GetSplat(type, Loc, GetValue(splat.Element));
		if (constant.mType.IsFixedVector)
		{
			let elements = scope List<SDValue>();
			for (int i < (int)constant.mType.NumElements)
				elements.Add(GetValue(constant.GetElement(i)));
			return mDAG.GetBuildVector(type, Loc, elements);
		}
		CodeGenError.Fatal(scope $"constant '{constant}' in the code generator");
	}

	// Registers for other blocks

	/// Copies a value to its registers if other blocks use it.
	public void CopyToExportRegsIfNeeded(Value value)
	{
		if (value.mType.IsEmptyType)
			return;
		if (mFuncInfo.mValueMap.TryGetValue(value, let register))
			CopyValueToVirtualRegister(value, register);
	}

	/// Makes a value available to blocks that are made for this one, like those of a switch.
	public void ExportFromCurrentBlock(Value value)
	{
		if (!(value is Instruction) && !(value is Argument))
			return;
		if (mFuncInfo.IsExported(value))
			return;
		CopyValueToVirtualRegister(value, mFuncInfo.InitializeRegForValue(value));
	}

	bool IsExportableFromCurrentBlock(Value value, BasicBlock from)
	{
		if (let inst = value as Instruction)
			return (inst.mParent == from) || mFuncInfo.IsExported(value);
		// Arguments are only in the entry block.
		if (value is Argument)
			return from.IsEntry || mFuncInfo.IsExported(value);
		return true;
	}

	public void CopyValueToVirtualRegister(Value value, Register register, int32 extendType = ISD.ANY_EXTEND)
	{
		let node = GetNonRegisterValue(value);
		// Without a value there is nothing to copy.
		if (!node.IsValid)
			return;
		let registers = scope RegsForValue(TLI, Layout, register, value.mType, null);
		var chain = mDAG.EntryNode;
		var kind = extendType;
		if (kind == ISD.ANY_EXTEND)
			kind = mFuncInfo.GetPreferredExtendType(value);
		registers.GetCopyToRegs(node, mDAG, Loc, ref chain, null, value, kind);
		mPendingExports.Add(chain);
	}

	// Instructions

	public void Visit(Instruction inst)
	{
		VisitDbgInfo(inst);
		if (inst.IsTerminator)
			HandlePHINodesInSuccessorBlocks(inst.mParent);
		mOrder++;
		mCurInst = inst;
		let sections = inst.GetMetadata((.)MDKind.PCSections);
		let mmra = inst.GetMetadata((.)MDKind.MMRA);
		Visit(inst.mOpcode, inst);
		// Statepoints export their results themselves.
		if (!inst.IsTerminator && !mHasTailCall && !((inst is CallBase) && ((CallBase)inst).IsStatepoint))
			CopyToExportRegsIfNeeded(inst);

		if (((sections != null) || (mmra != null)) && FindValue(inst, let result))
		{
			var info = mDAG.GetExtraInfo(result.mNode);
			info.mPCSections = sections ?? info.mPCSections;
			info.mMMRA = mmra ?? info.mMMRA;
			mDAG.SetExtraInfo(result.mNode, info);
		}
		mCurInst = null;
	}

	/// Also for constant expressions.
	void Visit(Opcode opcode, User user)
	{
		switch (opcode)
		{
		case .Ret: VisitRet((Instruction)user);
		case .Br: VisitBr((Instruction)user);
		case .Switch: VisitSwitch((Instruction)user);
		case .IndirectBr: VisitIndirectBr((Instruction)user);
		case .Invoke: VisitInvoke((CallBase)user);
		case .CallBr: VisitCallBr((CallBase)user);
		case .Unreachable: VisitUnreachable((Instruction)user);
		case .LandingPad: VisitLandingPad((LandingPadInst)user);
		case .CatchPad: VisitCatchPad();
		case .CatchRet: VisitCatchRet((Instruction)user);
		case .CleanupPad: VisitCleanupPad();
		case .CleanupRet: VisitCleanupRet((Instruction)user);
		case .FNeg: VisitUnary(user, ISD.FNEG);
		case .Add: VisitBinary(user, ISD.ADD);
		case .FAdd: VisitBinary(user, ISD.FADD);
		case .Sub: VisitBinary(user, ISD.SUB);
		case .FSub: VisitBinary(user, ISD.FSUB);
		case .Mul: VisitBinary(user, ISD.MUL);
		case .FMul: VisitBinary(user, ISD.FMUL);
		case .UDiv: VisitBinary(user, ISD.UDIV);
		case .SDiv: VisitBinary(user, ISD.SDIV);
		case .FDiv: VisitBinary(user, ISD.FDIV);
		case .URem: VisitBinary(user, ISD.UREM);
		case .SRem: VisitBinary(user, ISD.SREM);
		case .FRem: VisitBinary(user, ISD.FREM);
		case .And: VisitBinary(user, ISD.AND);
		case .Or: VisitBinary(user, ISD.OR);
		case .Xor: VisitBinary(user, ISD.XOR);
		case .Shl: VisitShift(user, ISD.SHL);
		case .LShr: VisitShift(user, ISD.SRL);
		case .AShr: VisitShift(user, ISD.SRA);
		case .Trunc: VisitTrunc(user);
		case .ZExt: VisitZExt(user);
		case .SExt: VisitSimpleCast(user, ISD.SIGN_EXTEND);
		case .FPTrunc: VisitFPTrunc(user);
		case .FPExt: VisitSimpleCast(user, ISD.FP_EXTEND, FlagsOf(user));
		case .FPToUI: VisitSimpleCast(user, ISD.FP_TO_UINT);
		case .FPToSI: VisitSimpleCast(user, ISD.FP_TO_SINT);
		case .UIToFP: VisitSimpleCast(user, ISD.UINT_TO_FP, SDNodeFlags.None.With(.NonNeg, user.HasNonNeg));
		case .SIToFP: VisitSimpleCast(user, ISD.SINT_TO_FP);
		case .PtrToInt: VisitPtrToInt(user);
		case .PtrToAddr: VisitSimpleCast(user, ISD.TRUNCATE);
		case .IntToPtr: VisitIntToPtr(user);
		case .BitCast: VisitBitCast(user);
		case .AddrSpaceCast: VisitAddrSpaceCast(user);
		case .ICmp: VisitICmp(user, ((CmpInst)user).mPredicate);
		case .FCmp: VisitFCmp(user, ((CmpInst)user).mPredicate);
		case .Select: VisitSelect((Instruction)user);
		case .ExtractElement: VisitExtractElement(user);
		case .InsertElement: VisitInsertElement(user);
		case .ShuffleVector: VisitShuffleVector(user);
		case .ExtractValue: VisitExtractValue((ValueIndexInst)user);
		case .InsertValue: VisitInsertValue((ValueIndexInst)user);
		case .GetElementPtr: VisitGetElementPtr(user);
		case .Alloca: VisitAlloca((AllocaInst)user);
		case .Load: VisitLoad((MemoryInst)user);
		case .Store: VisitStore((MemoryInst)user);
		case .Fence: VisitFence((MemoryInst)user);
		case .AtomicCmpXchg: VisitAtomicCmpXchg((MemoryInst)user);
		case .AtomicRMW: VisitAtomicRMW((MemoryInst)user);
		case .Call: VisitCall((CallBase)user);
		case .VAArg: VisitVAArg((Instruction)user);
		case .Freeze: VisitFreeze((Instruction)user);
		// These have been lowered with the blocks before.
		case .PHI:
		// Exception handling removes these before.
		default: CodeGenError.Fatal(scope $"instruction '{opcode}' in the code generator");
		}
	}
}
